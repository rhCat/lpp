"""Real TLAPS CLI controls: zero obligations must never be a proof receipt."""
from __future__ import annotations
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

from lpp.util.tlaps_prover.compute import verify

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'utils/tlaps_prover'))
from tlaps_proof_generator import runTlaps, proof_summary


@unittest.skipUnless(shutil.which('tlapm'), 'real TLAPS binary required')
class TlapsResultContract(unittest.TestCase):
    def test_summary_requires_named_positive_target(self):
        other = 'File "./Other.tla", line 1, character 1 to line 3, character 4:\n[INFO]: All 1 obligation proved.\n'
        self.assertEqual('TLAPS_WRONG_MODULE_SUMMARY', proof_summary(0, other, 'Target.tla')[2])
        self.assertEqual('TLAPS_FAILED: exit=2', proof_summary(2, other, 'Other.tla')[2])
        zero = other.replace('All 1 obligation', 'All 0 obligation')
        self.assertEqual('TLAPS_ZERO_OBLIGATIONS', proof_summary(0, zero, 'Other.tla')[2])

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='lpp-tlaps-result-')
        self.addCleanup(self.temp.cleanup)
        self.before = os.getcwd()
        os.chdir(self.temp.name)
        self.addCleanup(os.chdir, self.before)

    def module(self, name: str, body: str) -> Path:
        p = Path(self.temp.name) / (name + '.tla')
        p.write_text('---- MODULE ' + name + ' ----\nEXTENDS Naturals\n' + body + '\n====\n')
        return p

    def test_theorem_in_comment_is_not_proof(self):
        p = self.module('CommentOnly', '(*\nTHEOREM Phantom == TRUE\n*)')
        checked = verify({'tlaSpec': str(p)})['proofResult']
        self.assertFalse(checked['success'], checked)
        self.assertEqual('TLAPS_ZERO_OBLIGATIONS', checked['error'])
        passed, detail = runTlaps(str(p))
        self.assertFalse(passed, detail)
        self.assertEqual('TLAPS_ZERO_OBLIGATIONS', detail)

    def test_one_real_obligation(self):
        p = self.module('OneTheorem', 'THEOREM One == 1 = 1\nPROOF OBVIOUS')
        checked = verify({'tlaSpec': str(p)})['proofResult']
        self.assertTrue(checked['success'], checked)
        self.assertEqual(1, checked['obligations'])
        passed, detail = runTlaps(str(p))
        self.assertTrue(passed, detail)
        self.assertIn('1 obligation', detail)


if __name__ == '__main__':
    unittest.main()
