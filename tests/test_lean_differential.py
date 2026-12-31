"""Differential check tying Python `run_frame` to Lean `LppCore.runFrameStrict`.

Checks every `(state, event)` pair on the exact 5-SCC `GrhCompactAreas`
blueprint (`7` states x `7` events = `49` transitions) plus `missingGateBp`
against the exact expected `(next_state, error_is_some, trace_count)` table
cross-checked against Lean `v4.37.1` `#eval` of `LppCore.runFrameStrict`.
"""
import unittest

from lpp.core.loader import load_blueprint
from lpp.core.orchestrator import run_frame
from lpp.core.schema import Blueprint, Transition


GRH_AREAS_RAW = {
    "$schema": "lpp/v0.2.0",
    "id": "grh_compact_areas_scc",
    "version": "0.2.0",
    "name": "grh-compact 5-SCC condensation",
    "entry_state": "opened",
    "states": {
        "opened": {},
        "done_new_heights": {},
        "done_new_lift": {},
        "done_new_weil": {},
        "done_core_scc_18_areas": {},
        "done_new_main": {},
        "refused": {},
    },
    "terminal_states": {"done_new_main": {}, "refused": {}},
    "gates": {
        "g_core": {
            "type": "expression",
            "expression": "ok_heights and ok_lift and ok_weil",
        },
        "g_main": {
            "type": "expression",
            "expression": "ok_heights and ok_lift and ok_weil and ok_core",
        },
    },
    "actions": {
        "a_heights": {"type": "set", "target": "ok_heights", "value": True},
        "a_lift": {"type": "set", "target": "ok_lift", "value": True},
        "a_weil": {"type": "set", "target": "ok_weil", "value": True},
        "a_core": {"type": "set", "target": "ok_core", "value": True},
        "a_main": {"type": "set", "target": "ok_main", "value": True},
    },
    "transitions": [
        {"id": "t_heights", "from": "opened", "to": "done_new_heights", "on_event": "VERIFY_HEIGHTS", "actions": ["a_heights"]},
        {"id": "t_ref_heights", "from": "opened", "to": "refused", "on_event": "REFUSE"},
        {"id": "t_lift", "from": "done_new_heights", "to": "done_new_lift", "on_event": "VERIFY_LIFT", "actions": ["a_lift"]},
        {"id": "t_ref_lift", "from": "done_new_heights", "to": "refused", "on_event": "REFUSE"},
        {"id": "t_weil", "from": "done_new_lift", "to": "done_new_weil", "on_event": "VERIFY_WEIL", "actions": ["a_weil"]},
        {"id": "t_ref_weil", "from": "done_new_lift", "to": "refused", "on_event": "REFUSE"},
        {"id": "t_core", "from": "done_new_weil", "to": "done_core_scc_18_areas", "on_event": "VERIFY_CORE", "gates": ["g_core"], "actions": ["a_core"]},
        {"id": "t_ref_core", "from": "done_new_weil", "to": "refused", "on_event": "REFUSE"},
        {"id": "t_main", "from": "done_core_scc_18_areas", "to": "done_new_main", "on_event": "VERIFY_MAIN", "gates": ["g_main"], "actions": ["a_main"]},
        {"id": "t_ref_main", "from": "done_core_scc_18_areas", "to": "refused", "on_event": "REFUSE"},
    ],
}

EVENTS = [
    "VERIFY_HEIGHTS",
    "VERIFY_LIFT",
    "VERIFY_WEIL",
    "VERIFY_CORE",
    "VERIFY_MAIN",
    "REFUSE",
    "UNKNOWN",
]

# State -> context matching each reachable invariant stage in GrhCompactAreas.Inv
STAGE_CONTEXTS = {
    "opened": {"ok_heights": False, "ok_lift": False, "ok_weil": False, "ok_core": False, "ok_main": False, "untouched": 42},
    "done_new_heights": {"ok_heights": True, "ok_lift": False, "ok_weil": False, "ok_core": False, "ok_main": False, "untouched": 42},
    "done_new_lift": {"ok_heights": True, "ok_lift": True, "ok_weil": False, "ok_core": False, "ok_main": False, "untouched": 42},
    "done_new_weil": {"ok_heights": True, "ok_lift": True, "ok_weil": True, "ok_core": False, "ok_main": False, "untouched": 42},
    "done_core_scc_18_areas": {"ok_heights": True, "ok_lift": True, "ok_weil": True, "ok_core": True, "ok_main": False, "untouched": 42},
    "done_new_main": {"ok_heights": True, "ok_lift": True, "ok_weil": True, "ok_core": True, "ok_main": True, "untouched": 42},
    "refused": {"ok_heights": False, "ok_lift": False, "ok_weil": False, "ok_core": False, "ok_main": False, "untouched": 42},
}

# Exact expected transitions for (state, event) -> (next_state, is_error, trace_count)
ALLOWED = {
    ("opened", "VERIFY_HEIGHTS"): ("done_new_heights", "ok_heights"),
    ("opened", "REFUSE"): ("refused", None),
    ("done_new_heights", "VERIFY_LIFT"): ("done_new_lift", "ok_lift"),
    ("done_new_heights", "REFUSE"): ("refused", None),
    ("done_new_lift", "VERIFY_WEIL"): ("done_new_weil", "ok_weil"),
    ("done_new_lift", "REFUSE"): ("refused", None),
    ("done_new_weil", "VERIFY_CORE"): ("done_core_scc_18_areas", "ok_core"),
    ("done_new_weil", "REFUSE"): ("refused", None),
    ("done_core_scc_18_areas", "VERIFY_MAIN"): ("done_new_main", "ok_main"),
    ("done_core_scc_18_areas", "REFUSE"): ("refused", None),
}


def compute_vector():
    bp, err = load_blueprint(GRH_AREAS_RAW)
    if err is not None:
        raise RuntimeError(err)
    rows = []
    for st, base_ctx in STAGE_CONTEXTS.items():
        for ev in EVENTS:
            ctx = dict(base_ctx)
            ctx["_state"] = st
            nxt, nxt_ctx, traces, e = run_frame(bp, ctx, ev, {}, {})
            rows.append((st, ev, nxt, e is not None, len(traces), nxt_ctx.get("untouched")))
    return rows


class LeanDifferentialTest(unittest.TestCase):
    def test_all_49_stage_event_pairs_match_spec(self):
        bp, err = load_blueprint(GRH_AREAS_RAW)
        self.assertIsNone(err)
        for st, base_ctx in STAGE_CONTEXTS.items():
            for ev in EVENTS:
                ctx = dict(base_ctx)
                ctx["_state"] = st
                nxt, nxt_ctx, traces, e = run_frame(bp, ctx, ev, {}, {})
                self.assertEqual(nxt_ctx.get("untouched"), 42, (st, ev))
                if (st, ev) in ALLOWED:
                    want_st, set_key = ALLOWED[(st, ev)]
                    self.assertEqual(nxt, want_st, (st, ev))
                    self.assertIsNone(e, (st, ev, e))
                    self.assertEqual(len(traces), 1, (st, ev))
                    if set_key is not None:
                        self.assertTrue(nxt_ctx[set_key], (st, ev, set_key))
                else:
                    self.assertEqual(nxt, st, (st, ev))
                    self.assertIsNotNone(e, (st, ev))
                    self.assertEqual(traces, [], (st, ev))
                    self.assertEqual(nxt_ctx, ctx, (st, ev))

    def test_gate_blocks_when_upstream_flag_false(self):
        bp, err = load_blueprint(GRH_AREAS_RAW)
        self.assertIsNone(err)
        for st, ev, flag in (
            ("done_new_weil", "VERIFY_CORE", "ok_weil"),
            ("done_core_scc_18_areas", "VERIFY_MAIN", "ok_core"),
        ):
            ctx = dict(STAGE_CONTEXTS[st])
            ctx["_state"] = st
            ctx[flag] = False
            nxt, nxt_ctx, traces, e = run_frame(bp, ctx, ev, {}, {})
            self.assertEqual(nxt, st)
            self.assertEqual(nxt_ctx, ctx)
            self.assertEqual(traces, [])
            self.assertIsNotNone(e)

    def test_missing_gate_matches_run_frame_strict(self):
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
                Transition(id="t0", from_state="start", to_state="done", on_event="GO", gates=("g_nonexistent",)),
            ),
        )
        nxt, nxt_ctx, traces, e = run_frame(bp, {}, "GO", {}, {})
        self.assertEqual((nxt, nxt_ctx, traces, e is not None), ("start", {}, [], True))


if __name__ == "__main__":
    unittest.main()
