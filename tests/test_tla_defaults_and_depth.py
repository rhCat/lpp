"""Checks that generate_tla respects explicit boolean defaults and warns on truncation."""
import unittest
import warnings

from lpp.core.validators.tla import _min_terminal_depth, generate_tla


def make_chain(length: int, with_default: bool) -> dict:
    names = [f"s{i}" for i in range(length + 1)]
    props = {"flag": {"type": "boolean"}}
    if with_default:
        props["flag"]["default"] = False
    return {
        "$schema": "lpp/v0.2.0",
        "id": "chain_test",
        "name": "Chain test",
        "version": "1.0.0",
        "entry_state": names[0],
        "states": {n: {} for n in names},
        "terminal_states": {names[-1]: {}},
        "context_schema": {"properties": props},
        "gates": {},
        "actions": {},
        "transitions": [
            {"id": f"t_{i}", "from": names[i], "to": names[i + 1], "on_event": f"E{i}"}
            for i in range(length)
        ],
    }


class TLADefaultsAndDepthTest(unittest.TestCase):
    def test_explicit_boolean_default_false_is_honored(self):
        spec = generate_tla(make_chain(2, with_default=True))
        self.assertIn("/\\ flag = FALSE", spec)
        self.assertNotIn("/\\ flag \\in {TRUE, FALSE}", spec)

    def test_missing_boolean_default_stays_nondeterministic(self):
        spec = generate_tla(make_chain(2, with_default=False))
        self.assertIn("/\\ flag \\in {TRUE, FALSE}", spec)

    def test_warns_when_max_history_truncates_terminal_path(self):
        bp = make_chain(7, with_default=True)
        self.assertEqual(7, _min_terminal_depth(bp))
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            generate_tla(bp, max_history=5)
        self.assertTrue(any("s7 (depth 7)" in str(w.message) for w in caught))

    def test_warns_even_when_refused_terminal_is_depth_one(self):
        bp = make_chain(7, with_default=True)
        bp["states"]["refused"] = {}
        bp["terminal_states"]["refused"] = {}
        bp["transitions"].append({"id": "t_ref", "from": "s0", "to": "refused", "on_event": "REF"})
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            generate_tla(bp, max_history=5)
        self.assertTrue(any("s7 (depth 7)" in str(w.message) for w in caught))

    def test_no_warning_when_max_history_covers_terminal_path(self):
        bp = make_chain(7, with_default=True)
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            generate_tla(bp, max_history=7)
        self.assertFalse(any("exceeding max_history" in str(w.message) for w in caught))


if __name__ == "__main__":
    unittest.main()
