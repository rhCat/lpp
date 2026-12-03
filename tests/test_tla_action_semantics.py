"""Formal-emission controls: the blueprint's executed set effects must survive."""
import json
import sys
import tempfile
from pathlib import Path
import unittest

from lpp.core.validators.tla import TLAValidationError, generate_tla, generate_cfg
from lpp.util.tlaps_prover.compute import generate as generate_for_tlaps

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "utils/tlaps_prover"))
from tlaps_proof_generator import generateTlapsSpec, runTlaps


def blueprint():
    return {
        "id": "formal_hello", "entry_state": "idle",
        "states": {s: {} for s in ("idle", "proposed", "completed", "refused")},
        "terminal_states": {"completed": {}, "refused": {}},
        "gates": {
            "right": {"expression": "cue == 'hello_world'"},
            "wrong": {"expression": "cue != 'hello_world'"},
            "seen": {"expression": "observed == 'Hello, world!'"},
            "not_seen": {"expression": "observed != 'Hello, world!'"},
        },
        "actions": {
            "propose": {"type": "set", "target": "text", "value": "Hello, world!"},
            "refuse_cue": {"type": "set", "target": "refusal_code", "value": "CUE_MISMATCH"},
            "complete": {"type": "set", "target": "observed_match", "value": True},
            "refuse_obs": {"type": "set", "target": "refusal_code", "value": "OBSERVATION_MISMATCH"},
        },
        "transitions": [
            {"id": "t_propose", "from": "idle", "to": "proposed", "on_event": "INVOKE", "gates": ["right"], "actions": ["propose"]},
            {"id": "t_refuse_cue", "from": "idle", "to": "refused", "on_event": "INVOKE", "gates": ["wrong"], "actions": ["refuse_cue"]},
            {"id": "t_complete", "from": "proposed", "to": "completed", "on_event": "OBSERVE", "gates": ["seen"], "actions": ["complete"]},
            {"id": "t_refuse_obs", "from": "proposed", "to": "refused", "on_event": "OBSERVE", "gates": ["not_seen"], "actions": ["refuse_obs"]},
        ],
        "safety_invariants": [{"id": "no_unobserved_completion", "expression": "state /= 'completed' \\/ observed_match"}],
    }


class TLAActionSemantics(unittest.TestCase):
    def test_hello_guards_effects_and_input_domains(self):
        spec = generate_tla(blueprint())
        self.assertIn("vars == <<state, cue, observed, text, refusal_code, observed_match, event_history>>", spec)
        self.assertIn('cue = "hello_world"', spec)
        self.assertIn('observed = "Hello, world!"', spec)
        for value in ('text\' = "Hello, world!"',
                      'refusal_code\' = "CUE_MISMATCH"',
                      'refusal_code\' = "OBSERVATION_MISMATCH"',
                      "observed_match' = TRUE"):
            self.assertIn(value, spec)
        self.assertIn("cue \\in CueDomain", spec)
        self.assertIn("observed \\in ObservedDomain", spec)
        self.assertIn("text = NULL", spec)
        self.assertIn("WF_vars(Next)", spec)
        self.assertIn("no_unobserved_completion", generate_cfg(blueprint()))

    def test_negative_action_change_changes_model(self):
        source = blueprint()
        original = generate_tla(source)
        source["actions"]["propose"]["value"] = "NOT_THE_GREETING"
        changed = generate_tla(source)
        self.assertNotEqual(original, changed)
        self.assertIn('text\' = "NOT_THE_GREETING"', changed)

    def test_unsupported_effect_fails_closed(self):
        source = blueprint()
        source["actions"]["propose"] = {"type": "compute", "compute_unit": "something"}
        with self.assertRaises(TLAValidationError):
            generate_tla(source)

    def test_undeclared_complex_guard_fails_closed(self):
        source = blueprint()
        source["gates"]["right"]["expression"] = "cue.startswith('hello')"
        with self.assertRaises(TLAValidationError):
            generate_tla(source)

    def test_proof_entry_uses_one_relation_and_refuses_zero_obligations(self):
        source = blueprint()
        proof_module = generateTlapsSpec(source, "formal_hello")
        self.assertEqual(generate_tla({**source, "id": "formal_hello_proofs"}), proof_module)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bp_path = root / "blueprint.json"
            bp_path.write_text(json.dumps(source))
            result = generate_for_tlaps({"blueprintPath": str(bp_path),
                                         "outputDir": str(root)})
            self.assertIn("TLAPS_OBLIGATIONS_UNDEFINED", result.get("error", ""))
            model = root / "formal_hello_proofs.tla"
            model.write_text(proof_module)
            self.assertIn("TLAPS_OBLIGATIONS_UNDEFINED", runTlaps(str(model))[1])


if __name__ == "__main__":
    unittest.main()
