"""Tests for per-node proof status badges and weakest-child fractal rollup."""
import copy
import json
import tempfile
import unittest
from pathlib import Path

from lpp.core.proof_status import (
    annotate_blueprint_states,
    rollup_node,
    status_from_seal,
    weakest_status,
)
from lpp.util.graph_visualizer.compute import process as visualize_process


class ProofStatusRollupTest(unittest.TestCase):
    def test_weakest_status_fail_closed_ordering(self):
        self.assertEqual(weakest_status([]), "UNVERIFIED")
        self.assertEqual(weakest_status(["PROVED", "DIFF_TESTED"]), "DIFF_TESTED")
        self.assertEqual(weakest_status(["PROVED", "OPAQUE", "TLC_ONLY"]), "OPAQUE")
        self.assertEqual(weakest_status(["PROVED", "bogus"]), "UNVERIFIED")

    def test_recursive_rollup_exposes_bisection_trail(self):
        tree = {
            "id": "root",
            "own_status": "PROVED",
            "children": [
                {"id": "clean_branch", "own_status": "PROVED", "children": [
                    {"id": "leaf_a", "own_status": "PROVED"},
                ]},
                {"id": "mixed_branch", "own_status": "PROVED", "children": [
                    {"id": "leaf_b", "own_status": "DIFF_TESTED"},
                    {"id": "leaf_c", "own_status": "OPAQUE"},
                ]},
            ],
        }
        rolled = rollup_node(tree)
        self.assertEqual(rolled["effective_status"], "OPAQUE")
        self.assertEqual(rolled["non_proved_children"], ["mixed_branch"])
        self.assertEqual(rolled["unverified_leaves"], ["leaf_b", "leaf_c"])
        self.assertTrue(rolled["dashed"])
        self.assertEqual(rolled["children"][0]["effective_status"], "PROVED")
        self.assertFalse(rolled["children"][0]["dashed"])

    def test_real_lpp_seal_rolls_up_honestly(self):
        seal_path = Path(__file__).resolve().parents[1] / "formal" / "lpp-seal.json"
        seal = json.loads(seal_path.read_text(encoding="utf-8"))
        rolled = status_from_seal(seal)
        self.assertTrue(rolled["seal_valid"], rolled["seal_issues"])
        # Root must NOT falsely claim PROVED while safe_eval/DISPATCH are OPAQUE.
        self.assertEqual(rolled["effective_status"], "OPAQUE")
        by_id = {c["id"]: c for c in rolled["children"]}
        self.assertEqual(by_id["formal_specs"]["effective_status"], "PROVED")
        self.assertEqual(by_id["python_runtime"]["effective_status"], "OPAQUE")
        py_kids = {c["id"]: c for c in by_id["python_runtime"]["children"]}
        self.assertEqual(py_kids["src/lpp/core/orchestrator.py"]["effective_status"], "DIFF_TESTED")
        self.assertEqual(py_kids["src/lpp/core/compiler.py"]["effective_status"], "DIFF_TESTED")
        self.assertEqual(by_id["external_dispatch"]["effective_status"], "OPAQUE")
        self.assertIn("external_dispatch", rolled["unverified_leaves"])
        self.assertIn("src/lpp/core/safe_eval.py", rolled["unverified_leaves"])

    def test_tampered_seal_drops_to_unverified(self):
        seal_path = Path(__file__).resolve().parents[1] / "formal" / "lpp-seal.json"
        seal = copy.deepcopy(json.loads(seal_path.read_text(encoding="utf-8")))
        seal["seal_sha256"] = "0" * 64
        rolled = status_from_seal(seal)
        self.assertFalse(rolled["seal_valid"])
        self.assertEqual(rolled["effective_status"], "UNVERIFIED")
        self.assertEqual(
            {c["id"]: c["effective_status"] for c in rolled["children"]}["formal_specs"],
            "UNVERIFIED",
        )

    def test_annotate_marks_compute_dispatch_states_opaque(self):
        bp = {
            "states": {"s0": {}, "s1": {}, "s2": {}},
            "actions": {"a_io": {"type": "compute", "compute_unit": "ext:op"}},
            "gates": {},
            "transitions": [
                {"from": "s0", "to": "s1", "on_event": "GO", "actions": ["a_io"]},
                {"from": "s1", "to": "s2", "on_event": "NEXT"},
            ],
        }
        badges = annotate_blueprint_states(bp, {"s2": "PROVED"})
        self.assertEqual(badges["s0"]["status"], "OPAQUE")
        self.assertTrue(badges["s0"]["dashed"])
        self.assertEqual(badges["s1"]["status"], "UNVERIFIED")
        self.assertEqual(badges["s2"]["status"], "PROVED")
        self.assertFalse(badges["s2"]["dashed"])

    def test_graph_visualizer_emits_status_badges_and_dashed_strokes(self):
        bp = {
            "$schema": "lpp/v0.2.0",
            "id": "status_viz",
            "name": "Status Viz",
            "entry_state": "s0",
            "states": {"s0": {"description": "entry"}, "s1": {"description": "end"}},
            "terminal_states": {"s1": {}},
            "actions": {"a_io": {"type": "compute", "compute_unit": "ext:op"}},
            "gates": {},
            "transitions": [{"id": "t0", "from": "s0", "to": "s1", "on_event": "GO", "actions": ["a_io"]}],
        }
        with tempfile.TemporaryDirectory(prefix="lpp-viz-") as td:
            out_html = Path(td) / "viz.html"
            res = visualize_process({
                "blueprint": json.dumps(bp),
                "html_path": str(out_html),
                "proof_status_map": {"s1": "PROVED"},
            })
            self.assertTrue(res["has_html"], res)
            html_txt = out_html.read_text(encoding="utf-8")
            self.assertIn('"proofStatus": "OPAQUE"', html_txt)
            self.assertIn('"proofStatus": "PROVED"', html_txt)
            self.assertIn("stroke-dasharray", html_txt)
            self.assertIn("proofEvidence", html_txt)


if __name__ == "__main__":
    unittest.main()
