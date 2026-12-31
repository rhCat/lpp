"""Fail-closed gate evaluation tests matching LppCore.runFrameStrict."""
import json
import unittest
from pathlib import Path

from lpp.core.loader import load_blueprint
from lpp.core.orchestrator import run_frame
from lpp.core.schema import Blueprint, Transition


class OrchestratorGateSoundnessTest(unittest.TestCase):
    def test_undefined_gate_fails_closed(self):
        # Loader already rejects unknown gates at load time.
        _, load_err = load_blueprint({
            "$schema": "lpp/v0.2.0",
            "id": "missing_gate_demo",
            "name": "Missing gate demo",
            "version": "1.0.0",
            "entry_state": "start",
            "states": {"start": {}, "done": {}},
            "terminal_states": {"done": {}},
            "gates": {},
            "actions": {},
            "transitions": [{
                "id": "t0",
                "from": "start",
                "to": "done",
                "on_event": "GO",
                "gates": ["g_nonexistent"],
            }],
        })
        self.assertIsNotNone(load_err)
        self.assertIn("Unknown gate: 'g_nonexistent'", load_err)

        # Direct Blueprint construction bypassing loader must STILL fail closed.
        bp = Blueprint(
            id="missing_gate_demo",
            name="Missing gate demo",
            version="1.0.0",
            schema_version="lpp/v0.2.0",
            description="",
            context_schema={},
            entry_state="start",
            states={"start": {}, "done": {}},
            terminal_states={"done"},
            gates={},
            actions={},
            transitions=(
                Transition(
                    id="t0",
                    from_state="start",
                    to_state="done",
                    on_event="GO",
                    gates=("g_nonexistent",),
                ),
            ),
        )
        st, ctx, traces, error = run_frame(bp, {}, "GO", {}, {})
        self.assertEqual(st, "start")
        self.assertEqual(ctx, {})
        self.assertEqual(traces, [])
        self.assertIsNotNone(error)
        self.assertIn("undefined gate 'g_nonexistent'", error)

    def test_compute_gate_is_evaluated_and_fails_closed(self):
        bp, err = load_blueprint({
            "$schema": "lpp/v0.2.0",
            "id": "compute_gate_demo",
            "name": "Compute gate demo",
            "version": "1.0.0",
            "entry_state": "start",
            "states": {"start": {}, "done": {}},
            "terminal_states": {"done": {}},
            "gates": {
                "g_ok": {
                    "type": "compute",
                    "compute_unit": "chk:flag",
                    "input_map": {"field": "'ready'"},
                }
            },
            "actions": {},
            "transitions": [{
                "id": "t0",
                "from": "start",
                "to": "done",
                "on_event": "GO",
                "gates": ["g_ok"],
            }],
        })
        self.assertIsNone(err)

        reg = {("chk", "flag"): lambda p: {"result": bool(p.get(p["field"]))}}

        # Missing from registry -> fails closed
        st, _, traces, error = run_frame(bp, {"ready": True}, "GO", {}, {})
        self.assertEqual(st, "start")
        self.assertEqual(traces, [])
        self.assertIn("GATES_FAILED", error)

        # Evaluates false -> fails closed
        st, _, traces, error = run_frame(bp, {"ready": False}, "GO", {}, reg)
        self.assertEqual(st, "start")
        self.assertEqual(traces, [])
        self.assertIn("blocked", error)

        # Evaluates true -> transitions
        st, _, traces, error = run_frame(bp, {"ready": True}, "GO", {}, reg)
        self.assertEqual(st, "done")
        self.assertEqual(len(traces), 1)
        self.assertIsNone(error)

    def test_service_router_has_no_undefined_gate_refs(self):
        path = Path(__file__).resolve().parents[1] / "src/lpp/policies/service_router.json"
        raw = json.loads(path.read_text())
        for tr in raw["transitions"]:
            for gid in tr.get("gates", []):
                self.assertIn(gid, raw["gates"])


if __name__ == "__main__":
    unittest.main()
