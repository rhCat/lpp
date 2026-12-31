"""
L++ TLA+ Generator and Validator

Universal adaptor that generates TLA+ specifications from any L++ blueprint.
Automatically extracts domains from context_schema (enums, numbers, strings).
Can validate using TLC model checker if available.
"""

import json
import re
import subprocess
import tempfile
import warnings
from collections import deque
from pathlib import Path
from typing import Optional, Tuple, Dict


def _min_terminal_depth(bp: dict) -> Optional[int]:
    """Shortest transition path length from entry_state to any terminal state."""
    depths = _terminal_depths(bp)
    reachable = [d for d in depths.values() if d is not None]
    return min(reachable) if reachable else None


def _terminal_depths(bp: dict) -> Dict[str, Optional[int]]:
    """Shortest transition path length from entry_state to each terminal state."""
    term = bp.get("terminal_states", {})
    terminal = set(term.keys() if isinstance(term, dict) else term)
    if not terminal:
        return {}
    states = list(bp.get("states", {}).keys())
    entry = bp.get("entry_state", states[0] if states else "init")
    adj: Dict[str, list[str]] = {}
    for trans in bp.get("transitions", []):
        src = trans.get("from", "*")
        dst = trans.get("to", "")
        if dst:
            if src == "*":
                for s in states:
                    adj.setdefault(s, []).append(dst)
            else:
                adj.setdefault(src, []).append(dst)
    dist: Dict[str, int] = {entry: 0}
    q = deque([entry])
    while q:
        cur = q.popleft()
        for nxt in adj.get(cur, ()):
            if nxt not in dist:
                dist[nxt] = dist[cur] + 1
                q.append(nxt)
    return {t: dist.get(t) for t in sorted(terminal)}


class TLAValidationError(Exception):
    """Raised when TLA+ validation fails."""
    pass


def _extract_domains(bp: dict) -> Dict[str, dict]:
    """
    Extract type domains from blueprint context_schema.

    Returns dict mapping property name to domain info:
        {
            "prop_name": {
                "type": "number" | "string" | "enum" | "boolean",
                "enum_values": [...] if enum,
                "domain_name": "PropNameDomain" for TLA+
            }
        }
    """
    domains = {}
    context_schema = bp.get("context_schema", {})
    properties = context_schema.get("properties", {})

    for prop, spec in properties.items():
        ptype = spec.get("type", "string")
        enum_vals = spec.get("enum", [])

        domain_info = {
            "type": ptype,
            "nullable": True,  # All L++ context values can be NULL
        }

        if enum_vals:
            # Has explicit enum - create named domain
            domain_info["type"] = "enum"
            domain_info["enum_values"] = enum_vals
            # Create TLA+ safe domain name (PascalCase)
            domain_info["domain_name"] = _to_pascal_case(prop) + "Domain"
        elif ptype == "number":
            domain_info["domain_name"] = "BoundedInt"
        elif ptype == "boolean":
            domain_info["domain_name"] = "BOOLEAN"
        else:
            # String without enum - any string (use STRING placeholder)
            domain_info["domain_name"] = None  # Will use TRUE check

        domains[prop] = domain_info

    return domains


def _to_pascal_case(name: str) -> str:
    """Convert snake_case or kebab-case to PascalCase."""
    parts = re.split(r'[-_]', name)
    return ''.join(p.capitalize() for p in parts)


def _to_tla_safe(name: str) -> str:
    """Make identifier TLA+ safe (alphanumeric + underscore)."""
    return re.sub(r'[^a-zA-Z0-9_]', '_', name)


def _escape_tla_string(s: str) -> str:
    """
    Escape a string for TLA+ string literal.
    Handles special characters that conflict with TLA+ operators.
    """
    # "/" conflicts with TLA+ division - use "div" for division operator
    if s == "/":
        return "div"
    # Escape backslashes and quotes
    s = s.replace("\\", "\\\\")
    s = s.replace('"', '\\"')
    return s


_SIMPLE_EQUALITY = re.compile(
    r"^\s*([A-Za-z_][A-Za-z_0-9]*)\s*(==|!=)\s*(['\"])(.*?)\3\s*$"
)
_CONTEXT_NAME = re.compile(r"^[A-Za-z][A-Za-z_0-9]*$")


def _action_literal(value: object) -> str:
    if value is True:
        return "TRUE"
    if value is False:
        return "FALSE"
    if value is None:
        return "NULL"
    if isinstance(value, str) and value != "/":
        return f'"{_escape_tla_string(value)}"'
    if isinstance(value, int) and not isinstance(value, bool):
        return str(value)
    raise TLAValidationError("unsupported set literal in formal transition")


def _proof_context(bp: dict, transitions: list, gates: dict,
                   int_min: int, int_max: int) -> tuple[dict, set[str]]:
    """Bound external equality inputs; retain the loader's ordered set effects.

    The executable blueprint is not rewritten. Unsupported untyped inputs and
    effects are refused, never represented by a state-only approximation.
    """
    properties = dict(bp.get("context_schema", {}).get("properties", {}))
    inputs: dict[str, list[str]] = {}
    output_values: dict[str, list] = {}
    actions = bp.get("actions", {})
    for trans in transitions:
        for gate_id in trans.get("gates", []):
            gate = gates.get(gate_id.lstrip("~"))
            if gate is None:
                raise TLAValidationError(f"unknown gate: {gate_id}")
            match = _SIMPLE_EQUALITY.fullmatch(gate.get("expression", ""))
            if match:
                name, _, _, literal = match.groups()
                if literal == "/" or "\\" in literal:
                    raise TLAValidationError(f"unsupported formal guard literal: {gate_id}")
                if name not in ("state", "_state"):
                    declared = properties.get(name)
                    if declared is not None:
                        if (not isinstance(declared, dict)
                                or declared.get("type") not in ("string", "enum")
                                or (declared.get("type") == "enum" and not isinstance(declared.get("enum"), list))):
                            raise TLAValidationError(f"unsupported string guard domain: {gate_id}")
                        enum = declared.get("enum")
                        if enum is not None and literal not in enum:
                            raise TLAValidationError(f"guard value outside declared enum: {gate_id}")
                    inputs.setdefault(name, [])
                    if literal not in inputs[name]:
                        inputs[name].append(literal)
            elif not properties:
                raise TLAValidationError(f"unmodeled guard input: {gate_id}")
        for action_id in trans.get("actions", []):
            action = actions.get(action_id)
            if action is None:
                raise TLAValidationError(f"unknown action: {action_id}")
            name = action.get("target")
            if (action.get("type", "set") != "set" or
                    not isinstance(name, str) or not _CONTEXT_NAME.fullmatch(name) or
                    name in ("state", "event_history", "NULL") or
                    action.get("value_from") is not None):
                raise TLAValidationError(f"unsupported formal action: {action_id}")
            value = action.get("value")
            _action_literal(value)
            if isinstance(value, int) and not isinstance(value, bool) and not int_min <= value <= int_max:
                raise TLAValidationError(f"set value outside model bounds: {action_id}")
            output_values.setdefault(name, [])
            if not any(type(value) is type(prior) and value == prior
                       for prior in output_values[name]):
                output_values[name].append(value)

    for name, literals in inputs.items():
        if name in properties and properties[name].get("enum") is not None:
            continue  # Keep the declared domain; admission above checked the guard.
        if name not in properties:
            properties[name] = {"type": "string"}
        values = output_values.get(name, [])
        if any(not isinstance(value, str) for value in values):
            raise TLAValidationError(f"mixed input/set domain: {name}")
        domain = list(literals)
        for value in values:
            if value not in domain:
                domain.append(value)
        other = "__LPP_OTHER__"
        while other in domain:
            other += "_"
        properties[name] = {**properties[name], "enum": domain + [other]}
    for name, values in output_values.items():
        if name in properties:
            declared = bp.get("context_schema", {}).get("properties", {}).get(name, {}).get("enum", [])
            if declared and any(value not in declared for value in values):
                raise TLAValidationError(f"set value outside declared domain: {name}")
            continue
        if all(isinstance(value, bool) for value in values):
            properties[name] = {"type": "boolean"}
        elif all(isinstance(value, str) for value in values):
            properties[name] = {"type": "string", "enum": values}
        elif all(isinstance(value, int) and not isinstance(value, bool) for value in values):
            properties[name] = {"type": "number"}
        else:
            raise TLAValidationError(f"mixed or unsupported set domain: {name}")
    return properties, set(inputs)


def generate_tla(
    bp: dict,
    int_min: int = -10,
    int_max: int = 10,
    max_history: int = 5
) -> str:
    """
    Generate TLA+ specification from any L++ blueprint.

    Automatically extracts:
    - States from states dict
    - Events from transitions
    - Domains from context_schema (numbers, enums, strings)
    - Gates and their expressions

    Args:
        bp: Blueprint dictionary
        int_min: Minimum integer value for bounded model checking
        int_max: Maximum integer value for bounded model checking
        max_history: Maximum event history length

    Returns:
        TLA+ specification as string
    """
    lines = []

    # Extract blueprint components
    name = _to_tla_safe(bp.get("id", "Blueprint"))
    states = list(bp.get("states", {}).keys())
    entry = bp.get("entry_state", states[0] if states else "init")
    # Handle both v0.2.0 (object) and legacy (array) terminal_states
    termStates = bp.get("terminal_states", {})
    terminal = list(termStates.keys()) if isinstance(termStates, dict) else termStates
    transitions = bp.get("transitions", [])
    gates = bp.get("gates", {})
    # Formal inputs are bounded equivalence classes for equality-only guards.
    # They do not alter the executable blueprint or its runtime context.
    properties, formal_inputs = _proof_context(
        bp, transitions, gates, int_min, int_max
    )
    domains = _extract_domains({"context_schema": {"properties": properties}})

    # Module header
    lines.append(
        "---------------------------- "
        f"MODULE {name} ----------------------------"
    )
    lines.append(f"\\* L++ Blueprint: {bp.get('name', 'Unnamed')}")
    lines.append(f"\\* Version: {bp.get('version', '0.0.0')}")
    lines.append("\\* Auto-generated TLA+ specification (universal adaptor)")
    lines.append("")
    lines.append("EXTENDS Integers, Sequences, TLC")
    lines.append("")

    # Bounds for state space
    lines.append(
        "\\* =========================================================")
    lines.append("\\* BOUNDS - Constrain state space for model checking")
    lines.append(
        "\\* =========================================================")
    lines.append(f"INT_MIN == {int_min}")
    lines.append(f"INT_MAX == {int_max}")
    lines.append(f"MAX_HISTORY == {max_history}")
    lines.append("BoundedInt == INT_MIN..INT_MAX")
    lines.append("")

    # NULL constant
    lines.append("\\* NULL constant for uninitialized values")
    lines.append("CONSTANT NULL")
    lines.append("")

    # Generate domain sets for enums (dynamically from schema)
    enum_domains = {
        prop: info for prop, info in domains.items()
        if info.get("type") == "enum"
    }
    if enum_domains:
        lines.append(
            "\\* =========================================================")
        lines.append("\\* DOMAINS - Auto-extracted from context_schema")
        lines.append(
            "\\* =========================================================")
        for prop, info in enum_domains.items():
            enum_vals = info["enum_values"]
            # Escape values for TLA+
            escaped = [f'"{_escape_tla_string(v)}"' for v in enum_vals]
            domain_name = info["domain_name"]
            lines.append(f"{domain_name} == {{{', '.join(escaped)}}}")
        lines.append("")

    # States (include terminal states for TypeInvariant)
    lines.append("\\* States")
    all_states = sorted(set(states) | set(terminal))
    state_set = ", ".join(f'"{s}"' for s in all_states)
    lines.append(f"States == {{{state_set}}}")
    lines.append("")

    # Events from transitions
    events = set(t.get("on_event", "") for t in transitions)
    events.discard("")  # Remove empty
    event_set = ", ".join(f'"{e}"' for e in sorted(events))
    lines.append(f"Events == {{{event_set}}}")
    lines.append("")

    # Terminal states
    if terminal:
        term_set = ", ".join(f'"{s}"' for s in terminal)
        lines.append(f"TerminalStates == {{{term_set}}}")
        term_depths = _terminal_depths(bp)
        truncated = {t: d for t, d in term_depths.items() if d is not None and d > max_history}
        if truncated:
            detail = ", ".join(f"{t} (depth {d})" for t, d in truncated.items())
            warnings.warn(
                f"Blueprint '{name}' has terminal state(s) beyond max_history={max_history}: "
                f"{detail}; TLC will truncate paths before reaching them.",
                RuntimeWarning,
                stacklevel=2,
            )
    else:
        lines.append("TerminalStates == {}")
    lines.append("")

    # Variables
    lines.append("VARIABLES")
    lines.append("    state,           \\* Current state")
    for prop in properties.keys():
        safe_prop = _to_tla_safe(prop)
        desc = properties[prop].get("description", "Context variable")
        lines.append(f"    {safe_prop},           \\* {desc}")
    lines.append("    event_history    \\* Trace of events")
    lines.append("")

    var_list = ["state"] + [_to_tla_safe(p) for p in properties.keys()] + \
        ["event_history"]
    lines.append(f"vars == <<{', '.join(var_list)}>>")
    lines.append("")

    # Type invariant (structural correctness)
    lines.append("\\* Type invariant - structural correctness")
    lines.append("TypeInvariant ==")
    lines.append("    /\\ state \\in States")
    for prop, info in domains.items():
        safe_prop = _to_tla_safe(prop)
        domain_name = info.get("domain_name")
        if domain_name:
            lines.append(
                f"    /\\ ({safe_prop} \\in {domain_name}) \\/ "
                f"({safe_prop} = NULL)"
            )
        else:
            # String without enum - accept anything
            lines.append(f"    /\\ TRUE  \\* {safe_prop}: any string or NULL")
    lines.append("")

    # State constraint (bounds exploration)
    lines.append("\\* State constraint - limits TLC exploration depth")
    lines.append("StateConstraint ==")
    lines.append("    /\\ Len(event_history) <= MAX_HISTORY")
    for prop, info in domains.items():
        safe_prop = _to_tla_safe(prop)
        if info.get("type") == "number":
            lines.append(
                f"    /\\ ({safe_prop} = NULL) \\/ "
                f"({safe_prop} \\in BoundedInt)"
            )
    lines.append("")

    # Initial state
    # Boolean context props (branch conditions) are initialised nondeterministically
    # so TLC explores all possible truth values — both the "then" and "else" branches.
    # Enum props are likewise drawn from their full domain.  Numeric and string props
    # start as NULL (unknown) and may be constrained via StateConstraint.
    lines.append("\\* Initial state")
    lines.append("Init ==")
    lines.append(f'    /\\ state = "{entry}"')
    for prop, info in domains.items():
        safe_prop = _to_tla_safe(prop)
        ptype = info.get("type", "string")
        if prop in formal_inputs:
            lines.append(f"    /\\ {safe_prop} \\in {info['domain_name']}")
        elif prop not in bp.get("context_schema", {}).get("properties", {}):
            lines.append(f"    /\\ {safe_prop} = NULL")
        elif ptype == "boolean":
            declared_default = (
                bp.get("context_schema", {})
                .get("properties", {})
                .get(prop, {})
                .get("default")
            )
            if isinstance(declared_default, bool):
                lines.append(
                    f"    /\\ {safe_prop} = {'TRUE' if declared_default else 'FALSE'}"
                )
            else:
                # Nondeterministic: TLC will fork and explore both TRUE and FALSE branches
                lines.append(f"    /\\ {safe_prop} \\in {{TRUE, FALSE}}")
        elif ptype == "enum":
            domain_name = info.get("domain_name")
            if domain_name:
                lines.append(f"    /\\ {safe_prop} \\in {domain_name}")
            else:
                lines.append(f"    /\\ {safe_prop} = NULL")
        else:
            lines.append(f"    /\\ {safe_prop} = NULL")
    lines.append("    /\\ event_history = <<>>")
    lines.append("")

    # Generate transition actions
    lines.append("\\* Transitions")
    for i, trans in enumerate(transitions):
        tid = trans.get("id", f"trans_{i}")
        from_state = trans.get("from", "*")
        to_state = trans.get("to", "")
        event = trans.get("on_event", "")
        gate_ids = trans.get("gates", [])

        lines.append(f"\\* {tid}: {from_state} --({event})--> {to_state}")
        lines.append(f"{tid} ==")

        # From state condition
        if from_state == "*":
            lines.append("    /\\ TRUE  \\* from any state")
        else:
            lines.append(f'    /\\ state = "{from_state}"')

        # Gate conditions
        for gid in gate_ids:
            negated = gid.startswith("~")
            actual_gid = gid[1:] if negated else gid
            gate = gates.get(actual_gid, {})
            expr = gate.get("expression", "TRUE")
            tla_expr = _python_to_tla(expr, properties, domains)
            if negated:
                tla_expr = f"~({tla_expr})"
            lines.append(f"    /\\ {tla_expr}  \\* gate: {gid}")

        # State transition
        lines.append(f'    /\\ state\' = "{to_state}"')

        # The loader executes set actions in order; the last write to a target
        # is the one visible at this transition's publication boundary.
        assignments = {}
        for action_id in trans.get("actions", []):
            action = bp["actions"][action_id]
            assignments[action["target"]] = _action_literal(action.get("value"))
        for prop in properties.keys():
            safe_prop = _to_tla_safe(prop)
            lines.append(f"    /\\ {safe_prop}' = {assignments.get(prop, safe_prop)}")

        # Event history
        lines.append(
            f'    /\\ event_history\' = Append(event_history, "{event}")')
        lines.append("")

    # Next state relation
    lines.append("\\* Next state relation")
    lines.append("Next ==")
    trans_ids = [t.get("id", f"trans_{i}") for i, t in enumerate(transitions)]
    if trans_ids:
        lines.append("    \\/ " + "\n    \\/ ".join(trans_ids))
    else:
        lines.append("    FALSE")
    lines.append("")

    # Spec
    lines.append("\\* Specification")
    lines.append("Spec == Init /\\ [][Next]_vars")
    lines.append("")
    lines.append("\\* Conditional progress only under fair delivery of enabled local events")
    lines.append("FairSpec == Spec /\\ WF_vars(Next)")
    lines.append("TerminalProgress == <>(state \\in TerminalStates)")
    lines.append("")

    # Safety properties
    lines.append("\\* Safety: Always in valid state")
    lines.append("AlwaysValidState == state \\in States")
    lines.append("")
    for invariant in bp.get("safety_invariants", []):
        name = invariant.get("id", "")
        if not _CONTEXT_NAME.fullmatch(name):
            raise TLAValidationError("invalid safety invariant name")
        lines.append(f"{name} == {_python_to_tla(invariant['expression'], properties, domains)}")
        lines.append("")

    # Deadlock freedom (if no terminal states, should always have next)
    if not terminal:
        lines.append("\\* Liveness: No deadlock (always can make progress)")
        lines.append("NoDeadlock == <>(ENABLED Next)")
        lines.append("")

    # Reachability
    lines.append("\\* Reachability: Entry state is reachable")
    lines.append(f'EntryReachable == state = "{entry}"')
    lines.append("")

    # Terminal reachability (if terminal states exist)
    if terminal:
        lines.append("\\* Terminal states are reachable")
        term_cond = " \\/ ".join(f'state = "{t}"' for t in terminal)
        lines.append(f"TerminalReachable == <>({term_cond})")
        lines.append("")

    lines.append(
        "============================"
        "=================================================")

    return "\n".join(lines)


def _python_to_tla(
    expr: str,
    properties: dict,
    domains: Optional[Dict[str, dict]] = None
) -> str:
    """
    Universal Python to TLA+ expression converter.

    Handles:
    - None/null checks -> NULL
    - Boolean operators (and, or, not)
    - Comparison operators (==, !=, <, >, <=, >=)
    - 'in' membership tests -> \\in {set} or \\in DomainName
    - String literals ('x' or "x") -> "x"
    - Special characters (/ -> div in string literals)
    - Domain-aware: uses domain names when available
    """
    tla = expr
    domains = domains or {}

    # First, convert Python string literals to TLA+ format
    def convert_string_literal(m):
        s = m.group(1)
        # Escape special TLA+ characters
        escaped = _escape_tla_string(s)
        return f'"{escaped}"'

    # Single-quoted strings: 'value'
    tla = re.sub(r"'([^']*)'(?!')", convert_string_literal, tla)

    # Handle 'in' operator for tuples/lists/sets
    # If we have a domain for the variable, use the domain name
    in_pattern = r"(\w+)\s+in\s+\(([^)]+)\)"

    def replace_in(m):
        var = m.group(1)
        items = m.group(2)
        # Check if this variable has a known domain
        if var in domains and domains[var].get("domain_name"):
            domain_name = domains[var]["domain_name"]
            return f"{var} \\in {domain_name}"
        # Otherwise, build inline set
        return f"{var} \\in {{{items}}}"

    tla = re.sub(in_pattern, replace_in, tla)

    # Also handle list syntax: x in ['a', 'b']
    list_pattern = r"(\w+)\s+in\s+\[([^\]]+)\]"
    tla = re.sub(list_pattern, replace_in, tla)

    # Python to TLA+ operator translations
    translations = [
        (" is not None", " /= NULL"),
        (" is None", " = NULL"),
        (" != None", " /= NULL"),
        (" == None", " = NULL"),
        ("!= None", " /= NULL"),
        ("== None", " = NULL"),
        (" and ", " /\\ "),
        (" or ", " \\/ "),
        ("not ", "~"),
        (" == ", " = "),
        (" != ", " /= "),
        (" >= ", " >= "),
        (" <= ", " <= "),
        (" > ", " > "),
        (" < ", " < "),
        ("True", "TRUE"),
        ("False", "FALSE"),
        ("None", "NULL"),  # Standalone None -> NULL
        ("_state", "state"),  # L++ uses _state for current state
    ]

    for py_op, tla_op in translations:
        # Use word boundary for _state to avoid matching sim_state -> simstate
        if py_op == "_state":
            tla = re.sub(r'\b_state\b', tla_op, tla)
        else:
            tla = tla.replace(py_op, tla_op)

    # Handle len() -> Len() for TLA+ (case-sensitive)
    tla = re.sub(r'\blen\(', 'Len(', tla)

    return tla


def generate_cfg(bp: dict, check_deadlock: bool = False) -> str:
    """
    Generate TLC configuration file.

    Note: CHECK_DEADLOCK defaults to FALSE because L++ state machines
    may intentionally allow states with no outgoing transitions.
    """
    lines = []
    name = _to_tla_safe(bp.get("id", "Blueprint"))

    lines.append(f"\\* TLC Configuration for {name}")
    lines.append("\\* Bounded model checking configuration")
    lines.append("")
    lines.append("SPECIFICATION Spec")
    lines.append("")
    lines.append("\\* State constraint to bound exploration")
    lines.append("CONSTRAINT StateConstraint")
    lines.append("")
    lines.append("INVARIANT TypeInvariant")
    lines.append("INVARIANT AlwaysValidState")
    for invariant in bp.get("safety_invariants", []):
        name = invariant.get("id", "")
        if not _CONTEXT_NAME.fullmatch(name):
            raise TLAValidationError("invalid safety invariant name")
        lines.append(f"INVARIANT {name}")
    lines.append("")

    if check_deadlock:
        lines.append("CHECK_DEADLOCK TRUE")
    else:
        lines.append("CHECK_DEADLOCK FALSE")

    lines.append("")
    lines.append("\\* Constants")
    lines.append("CONSTANT")
    lines.append("NULL = NULL")

    return "\n".join(lines)


def validate_with_tlc(
    bp: dict,
    tlc_path: str = "tlc",
    timeout: int = 60
) -> Tuple[bool, str]:
    """
    Validate blueprint using TLC model checker.

    Args:
        bp: Blueprint dictionary
        tlc_path: Path to TLC executable (default assumes in PATH)
        timeout: Timeout in seconds

    Returns:
        Tuple of (success, output_message)
    """
    # Generate TLA+ spec
    tla_spec = generate_tla(bp)
    cfg_spec = generate_cfg(bp)

    name = _to_tla_safe(bp.get("id", "Blueprint"))

    # Write to temp files
    with tempfile.TemporaryDirectory() as tmpdir:
        tla_path = Path(tmpdir) / f"{name}.tla"
        cfg_path = Path(tmpdir) / f"{name}.cfg"

        tla_path.write_text(tla_spec)
        cfg_path.write_text(cfg_spec)

        # Check if TLC is available
        try:
            result = subprocess.run(
                [tlc_path, "-h"],
                capture_output=True,
                timeout=5
            )
        except FileNotFoundError:
            return False, \
                "TLC not found. Install TLA+ tools or specify tlc_path."
        except subprocess.TimeoutExpired:
            pass  # -h might hang, that's ok

        # Run TLC
        try:
            result = subprocess.run(
                [tlc_path, "-config", str(cfg_path), str(tla_path)],
                capture_output=True,
                text=True,
                timeout=timeout,
                cwd=tmpdir
            )

            output = result.stdout + result.stderr

            if result.returncode == 0 and "Error" not in output:
                return True, "TLC validation passed.\n" + output
            else:
                return False, "TLC validation failed.\n" + output

        except subprocess.TimeoutExpired:
            return False, f"TLC timed out after {timeout}s"
        except Exception as e:
            return False, f"TLC error: {str(e)}"


def save_tla(
    bp: dict,
    output_dir: str,
    int_min: int = -10,
    int_max: int = 10,
    max_history: int = 5
) -> Tuple[str, str]:
    """
    Save TLA+ spec and config to files.

    Args:
        bp: Blueprint dictionary
        output_dir: Directory to save files
        int_min: Minimum integer bound
        int_max: Maximum integer bound
        max_history: Maximum event history length

    Returns:
        Tuple of (tla_path, cfg_path)
    """
    name = _to_tla_safe(bp.get("id", "Blueprint"))

    output_path = Path(output_dir)
    output_path.mkdir(parents=True, exist_ok=True)

    tla_path = output_path / f"{name}.tla"
    cfg_path = output_path / f"{name}.cfg"

    tla_path.write_text(generate_tla(bp, int_min, int_max, max_history))
    cfg_path.write_text(generate_cfg(bp))

    return str(tla_path), str(cfg_path)


# CLI
if __name__ == "__main__":
    import sys

    usage = """
Usage: python -m frame_py.tla_validator <blueprint.json> [options]

Options:
    --output, -o DIR    Save TLA+ files to directory
    --validate, -v      Run TLC validation (requires TLC installed)
    --tlc PATH          Path to TLC executable
    --int-min N         Minimum integer value (default: -10)
    --int-max N         Maximum integer value (default: 10)
    --max-history N     Maximum event history length (default: 5)

Bounds control state space explosion:
    Small bounds (e.g., -3..3, history=3) = fast checking, limited coverage
    Large bounds (e.g., -100..100, history=10) = thorough but slow

Examples:
    python -m frame_py.tla_validator blueprint.json
    python -m frame_py.tla_validator blueprint.json -o ./tla_specs
    python -m frame_py.tla_validator blueprint.json --validate
"""

    if len(sys.argv) < 2 or "-h" in sys.argv or "--help" in sys.argv:
        print(usage)
        sys.exit(0)

    # Parse args
    bp_path = None
    output_dir = None
    do_validate = False
    tlc_path = "tlc"
    int_min = -10
    int_max = 10
    max_history = 5

    i = 1
    while i < len(sys.argv):
        arg = sys.argv[i]
        if arg in ("--output", "-o") and i + 1 < len(sys.argv):
            output_dir = sys.argv[i + 1]
            i += 2
        elif arg in ("--validate", "-v"):
            do_validate = True
            i += 1
        elif arg == "--tlc" and i + 1 < len(sys.argv):
            tlc_path = sys.argv[i + 1]
            i += 2
        elif arg == "--int-min" and i + 1 < len(sys.argv):
            int_min = int(sys.argv[i + 1])
            i += 2
        elif arg == "--int-max" and i + 1 < len(sys.argv):
            int_max = int(sys.argv[i + 1])
            i += 2
        elif arg == "--max-history" and i + 1 < len(sys.argv):
            max_history = int(sys.argv[i + 1])
            i += 2
        elif not arg.startswith("-"):
            bp_path = arg
            i += 1
        else:
            i += 1

    if not bp_path:
        print("Error: No blueprint file specified")
        sys.exit(1)

    # Load blueprint
    with open(bp_path) as f:
        bp = json.load(f)

    # Print bounds info
    print(
        f"Bounds: integers [{int_min}..{int_max}], history max {max_history}")

    # Generate TLA+
    tla_spec = generate_tla(bp, int_min, int_max, max_history)

    if output_dir:
        tla_path, cfg_path = save_tla(
            bp, output_dir, int_min, int_max, max_history)
        print(f"TLA+ spec saved to: {tla_path}")
        print(f"TLC config saved to: {cfg_path}")
    else:
        print(tla_spec)

    # Validate if requested
    if do_validate:
        print("\nRunning TLC validation...")
        success, message = validate_with_tlc(bp, tlc_path)
        print(message)
        sys.exit(0 if success else 1)
