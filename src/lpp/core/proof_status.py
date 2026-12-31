"""Per-node proof status labels and weakest-child fractal rollup for L++.

Turns verification receipts (`lpp-seal.json`) into a bisection tree so any
parent node exposes the weakest unverified/opaque leaf beneath it rather than
collapsing mixed evidence into a single green badge.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Iterable

# Weakest -> strongest severity order (fail closed on unknown/empty status).
STATUS_ORDER = (
    "UNVERIFIED",
    "OPAQUE",
    "TLC_ONLY",
    "DIFF_TESTED",
    "PROVED",
)

STATUS_RANK = {name: idx for idx, name in enumerate(STATUS_ORDER)}

STATUS_COLORS = {
    "UNVERIFIED": "#ff4d4f",
    "OPAQUE": "#fa8c16",
    "TLC_ONLY": "#fadb14",
    "DIFF_TESTED": "#38bdf8",
    "PROVED": "#22c55e",
}


def normalize_status(status: str | None) -> str:
    """Return a canonical status label; unknown or empty values fail closed."""
    if not isinstance(status, str):
        return "UNVERIFIED"
    upper = status.strip().upper()
    return upper if upper in STATUS_RANK else "UNVERIFIED"


def weakest_status(statuses: Iterable[str | None]) -> str:
    """Return the lowest-rank status across `statuses` (empty -> UNVERIFIED)."""
    normalized = [normalize_status(s) for s in statuses]
    if not normalized:
        return "UNVERIFIED"
    return min(normalized, key=lambda s: STATUS_RANK[s])


def status_color(status: str | None) -> str:
    return STATUS_COLORS[normalize_status(status)]


def rollup_node(node: dict) -> dict:
    """Recursively compute weakest-child `effective_status` and bisection trails."""
    node_id = str(node.get("id", ""))
    own = normalize_status(node.get("own_status", node.get("status")))
    raw_children = node.get("children") or []
    rolled_children = [rollup_node(c) for c in raw_children]

    if not rolled_children:
        unverified = [] if own == "PROVED" else [node_id]
        return {
            **node,
            "id": node_id,
            "own_status": own,
            "effective_status": own,
            "color": STATUS_COLORS[own],
            "dashed": own in ("UNVERIFIED", "OPAQUE"),
            "non_proved_children": [],
            "unverified_leaves": unverified,
            "children": [],
        }

    eff = weakest_status([own] + [c["effective_status"] for c in rolled_children])
    non_proved_children = [
        c["id"] for c in rolled_children if c["effective_status"] != "PROVED"
    ]
    unverified_leaves: list[str] = []
    if own != "PROVED" and not non_proved_children:
        unverified_leaves.append(node_id)
    for c in rolled_children:
        for leaf in c["unverified_leaves"]:
            if leaf not in unverified_leaves:
                unverified_leaves.append(leaf)

    return {
        **node,
        "id": node_id,
        "own_status": own,
        "effective_status": eff,
        "color": STATUS_COLORS[eff],
        "dashed": eff in ("UNVERIFIED", "OPAQUE"),
        "non_proved_children": non_proved_children,
        "unverified_leaves": unverified_leaves,
        "children": rolled_children,
    }


def verify_seal_integrity(seal: dict, repo_root: Path | None = None) -> tuple[bool, list[str]]:
    """Verify `seal_sha256` and (when `repo_root` exists) every listed file hash."""
    issues: list[str] = []
    if not isinstance(seal, dict) or "seal_sha256" not in seal:
        return False, ["missing seal_sha256"]
    body = {k: v for k, v in seal.items() if k != "seal_sha256"}
    expected = hashlib.sha256(json.dumps(body, sort_keys=True).encode()).hexdigest()
    if expected != seal.get("seal_sha256"):
        issues.append(f"seal_sha256 mismatch: expected {expected}")

    root = repo_root or (Path(seal["repo"]) if seal.get("repo") else None)
    if root is not None and root.exists():
        for rel, meta in (seal.get("files") or {}).items():
            fp = root / rel
            if not fp.is_file():
                issues.append(f"missing stamped file: {rel}")
                continue
            actual = hashlib.sha256(fp.read_bytes()).hexdigest()
            if actual != meta.get("sha256"):
                issues.append(f"drifted file hash: {rel}")
    return (len(issues) == 0), issues


def status_from_seal(seal: dict, repo_root: Path | None = None) -> dict:
    """Build a fractal rollup tree directly from an `lpp-seal.json` receipt."""
    ok, issues = verify_seal_integrity(seal, repo_root=repo_root)

    tlaps = seal.get("tlaps") or {}
    tlaps_ok = (
        ok
        and tlaps.get("exit_code") == 0
        and isinstance(tlaps.get("obligations_proved"), int)
        and tlaps.get("obligations_proved", 0) > 0
        and tlaps.get("omitted", 1) == 0
    )

    lean = seal.get("lean") or {}
    lean_ok = (
        ok
        and lean.get("theorems_exported", 0) > 0
        and lean.get("sorry_count", 1) == 0
        and lean.get("custom_axiom_count", 1) == 0
        and "accepts the solution" in str(lean.get("leanchecker", ""))
        and "accepts the solution" in str(lean.get("leanchecker_paranoid", ""))
    )

    diff = seal.get("differential") or {}
    diff_cases = diff.get("cases_compared", 0)
    diff_ok = ok and isinstance(diff_cases, int) and diff_cases > 0 and diff.get("exact_matches") == diff_cases
    comp_cases = diff.get("compiler_cases_compared", 0)
    comp_ok = ok and isinstance(comp_cases, int) and comp_cases > 0 and diff.get("compiler_exact_matches") == comp_cases

    tree = {
        "id": "lpp_system",
        "label": "L++ Contractual Backbone",
        "own_status": "UNVERIFIED" if not ok else "PROVED",
        "evidence": "seal verified" if ok else "; ".join(issues),
        "children": [
            {
                "id": "formal_specs",
                "label": "Formal Kernel Proofs",
                "own_status": "PROVED" if (tlaps_ok and lean_ok) else "UNVERIFIED",
                "children": [
                    {
                        "id": "formal/LppCore.lean",
                        "own_status": "PROVED" if lean_ok else "UNVERIFIED",
                        "evidence": f"{lean.get('theorems_exported', 0)} theorems; leanchecker + paranoid",
                    },
                    {
                        "id": "formal/GrhCompactAreas.lean",
                        "own_status": "PROVED" if lean_ok else "UNVERIFIED",
                        "evidence": "5-SCC inductive safety + reachability",
                    },
                    {
                        "id": "formal/LppCore.tla",
                        "own_status": "PROVED" if tlaps_ok else "UNVERIFIED",
                        "evidence": f"tlapm {tlaps.get('obligations_proved', 0)} obligations proved",
                    },
                ],
            },
            {
                "id": "python_runtime",
                "label": "Python Runtime (CPython)",
                "own_status": "DIFF_TESTED" if diff_ok else "UNVERIFIED",
                "children": [
                    {
                        "id": "src/lpp/core/orchestrator.py",
                        "own_status": "DIFF_TESTED" if diff_ok else "UNVERIFIED",
                        "evidence": f"{diff.get('exact_matches', 0)}/{diff_cases} vs Lean #eval",
                    },
                    {
                        "id": "src/lpp/core/safe_eval.py",
                        "own_status": "OPAQUE",
                        "evidence": "not formally proved; outside differential matrix",
                    },
                    {
                        "id": "src/lpp/core/compiler.py",
                        "own_status": "DIFF_TESTED" if comp_ok else "OPAQUE",
                        "evidence": (
                            f"{diff.get('compiler_exact_matches', 0)}/{comp_cases} compiled Operator == run_frame == Lean #eval"
                            if comp_ok
                            else "not formally proved"
                        ),
                    },
                ],
            },
            {
                "id": "external_dispatch",
                "label": "External atom_DISPATCH Units",
                "own_status": "OPAQUE",
                "evidence": "opaque compute boundary by design; verified per-leaf via receipts",
            },
        ],
    }
    rolled = rollup_node(tree)
    rolled["seal_valid"] = ok
    rolled["seal_issues"] = issues
    return rolled


def annotate_blueprint_states(blueprint: dict, status_map: dict[str, str] | None = None) -> dict[str, dict]:
    """Return per-state `{status, color, dashed, evidence}` for graph rendering.

    Any state whose outgoing transitions call a `compute` action or `compute`
    gate with no explicit status entry defaults to `OPAQUE` (never green).
    """
    explicit = dict(blueprint.get("proof_status") or {})
    if status_map:
        explicit.update(status_map)
    actions = blueprint.get("actions") or {}
    gates = blueprint.get("gates") or {}
    states = blueprint.get("states") or {}

    out: dict[str, dict] = {}
    for sid, sinfo in states.items():
        if sid in explicit:
            st = normalize_status(explicit[sid])
            ev = "receipt/explicit status"
        elif isinstance(sinfo, dict) and "proof_status" in sinfo:
            st = normalize_status(sinfo["proof_status"])
            ev = "state proof_status"
        else:
            has_opaque_dispatch = False
            for tr in blueprint.get("transitions") or []:
                if not isinstance(tr, dict):
                    continue
                if tr.get("from") not in (sid, "*"):
                    continue
                for aid in tr.get("actions") or []:
                    if isinstance(actions.get(aid), dict) and actions[aid].get("type") == "compute":
                        has_opaque_dispatch = True
                for gid in tr.get("gates") or []:
                    if isinstance(gates.get(gid), dict) and gates[gid].get("type") == "compute":
                        has_opaque_dispatch = True
            if has_opaque_dispatch:
                st = "OPAQUE"
                ev = "invokes unverified compute/DISPATCH seam"
            else:
                st = "UNVERIFIED"
                ev = "no proof receipt attached"
        out[sid] = {
            "status": st,
            "color": STATUS_COLORS[st],
            "dashed": st in ("UNVERIFIED", "OPAQUE"),
            "evidence": ev,
        }
    return out
