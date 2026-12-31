"""Parity tests confirming compiled Operators match orchestrator.run_frame."""
import copy
import unittest

from lpp.core.compiler import compile_blueprint_dict
from lpp.core.loader import load_blueprint
from lpp.core.orchestrator import run_frame
from tests.test_lean_differential import EVENTS, GRH_AREAS_RAW, STAGE_CONTEXTS


def _exec_compiled(bp_dict: dict, compute_registry: dict | None = None):
    code, err = compile_blueprint_dict(bp_dict)
    if err is not None:
        raise AssertionError(f"compile failed: {err}")
    assert "frame_py" not in code
    ns: dict = {}
    exec(compile(code, "<compiled_lpp>", "exec"), ns)
    return code, ns, ns["create_operator"](compute_registry)


class CompilerParityTest(unittest.TestCase):
    def test_compiled_matches_run_frame_on_all_49_grh_pairs(self):
        _, _, op = _exec_compiled(GRH_AREAS_RAW)
        bp, err = load_blueprint(GRH_AREAS_RAW)
        self.assertIsNone(err)
        for st, base_ctx in STAGE_CONTEXTS.items():
            for ev in EVENTS:
                ctx = dict(base_ctx)
                ctx["_state"] = st
                op.context = dict(ctx)
                op.traces = []
                ok, c_state, c_err = op.dispatch(ev, {})
                r_state, r_ctx, r_traces, r_err = run_frame(bp, dict(ctx), ev, {}, {})
                self.assertEqual(ok, r_err is None, (st, ev))
                self.assertEqual(c_state, r_state, (st, ev))
                self.assertEqual(c_err, r_err, (st, ev))
                self.assertEqual(len(op.traces), len(r_traces), (st, ev))
                if ok:
                    self.assertEqual(op.context, r_ctx, (st, ev))
                else:
                    self.assertEqual(op.context, ctx, (st, ev))

    def test_compile_rejects_undefined_gate_ref(self):
        bad = copy.deepcopy(GRH_AREAS_RAW)
        bad["transitions"][0]["gates"] = ["g_nonexistent"]
        code, err = compile_blueprint_dict(bad)
        self.assertIsNone(code)
        self.assertIsNotNone(err)
        self.assertIn("g_nonexistent", err)

    def test_defaults_and_compute_gate_fail_closed_in_compiled_operator(self):
        bp_dict = {
            "$schema": "lpp/v0.2.0",
            "id": "comp_gate",
            "name": "Compiler's Gate",
            "version": "1.0.0",
            "entry_state": "s0",
            "context_schema": {
                "properties": {
                    "ready": {"type": "boolean", "default": False},
                    "count": {"type": "integer", "default": 7},
                }
            },
            "states": {"s0": {}, "s1": {}},
            "terminal_states": {"s1": {}},
            "gates": {
                "g_ready": {
                    "type": "compute",
                    "compute_unit": "chk:flag",
                    "input_map": {"field": "'ready'"},
                }
            },
            "actions": {
                "a_io": {
                    "type": "compute",
                    "compute_unit": "chk:boom",
                    "input_map": {},
                    "output_map": {"count": "val"},
                }
            },
            "transitions": [
                {"id": "t0", "from": "s0", "to": "s1", "on_event": "GO", "gates": ["g_ready"], "actions": ["a_io"]},
            ],
            "display": {"rules": [{"gate": "g_ready", "template": "READY"}]},
        }
        reg = {
            ("chk", "flag"): lambda p: {"result": bool(p.get(p["field"]))},
            ("chk", "boom"): lambda p: (_ for _ in ()).throw(RuntimeError("boom")),
        }
        _, ns, op = _exec_compiled(bp_dict, reg)
        # Never compiles compute gate to 'True'
        self.assertIsNone(ns["GATES"]["g_ready"])
        # Honors explicit defaults
        self.assertFalse(op.context["ready"])
        self.assertEqual(op.context["count"], 7)
        # display() skips compute/missing gates instead of throwing or faking True
        self.assertEqual(op.display(), "")
        # Compute gate blocks when False
        ok, st, err = op.dispatch("GO")
        self.assertFalse(ok)
        self.assertEqual(st, "s0")
        self.assertIn("blocked", err)
        # When gate passes but action fails, state + context roll back cleanly
        op.context["ready"] = True
        before = dict(op.context)
        ok, st, err = op.dispatch("GO")
        self.assertFalse(ok)
        self.assertEqual(st, "s0")
        self.assertEqual(op.context, before)
        self.assertEqual(op.traces, [])
        self.assertIsNotNone(err)

    def test_compiled_name_with_quote_is_valid_python(self):
        bp = copy.deepcopy(GRH_AREAS_RAW)
        bp["name"] = "O'Brien's \"Test\" Blueprint"
        code, _, op = _exec_compiled(bp)
        self.assertIn("O'Brien", code)
        self.assertEqual(op.state, "opened")


if __name__ == "__main__":
    unittest.main()
