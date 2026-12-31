"""Fail-closed controls for tlaps_seal.compute (runTlc / runTlaps)."""
import os
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from lpp.util.tlaps_seal import compute as seal_compute


class TlapsSealFailClosedTest(unittest.TestCase):
    def test_run_tlc_missing_binary_rejects(self):
        with tempfile.TemporaryDirectory(prefix="lpp-seal-tlc-") as td:
            spec = Path(td) / "M.tla"
            spec.write_text("---- MODULE M ----\n====\n")
            with mock.patch.object(seal_compute.subprocess, "run", side_effect=FileNotFoundError("tlc")):
                out = seal_compute.runTlc({"tlaPath": str(spec)})
            self.assertFalse(out["tlcResult"]["passed"])
            self.assertEqual(out["sealStatus"], "rejected")
            self.assertEqual(out["error"], "TLC not installed")

    def test_run_tlaps_missing_binary_rejects_without_assumed(self):
        with tempfile.TemporaryDirectory(prefix="lpp-seal-tlaps-") as td:
            spec = Path(td) / "M.tla"
            spec.write_text("---- MODULE M ----\nEXTENDS Naturals\nTHEOREM T == 1 = 1\nPROOF OBVIOUS\n====\n")
            with mock.patch.object(seal_compute.subprocess, "run", side_effect=FileNotFoundError("tlapm")):
                out = seal_compute.runTlaps({"tlaPath": str(spec)})
            self.assertFalse(out["tlapsResult"]["passed"])
            self.assertEqual(out["sealStatus"], "rejected")
            self.assertEqual(out["error"], "TLAPS not installed")
            self.assertNotIn("assumed", out["tlapsResult"]["theorems"].values())

    def test_run_tlaps_rejects_proof_omitted(self):
        with tempfile.TemporaryDirectory(prefix="lpp-seal-omit-") as td:
            spec = Path(td) / "M.tla"
            spec.write_text("---- MODULE M ----\nTHEOREM T == TRUE\nPROOF OMITTED\n====\n")
            out = seal_compute.runTlaps({"tlaPath": str(spec)})
            self.assertFalse(out["tlapsResult"]["passed"])
            self.assertEqual(out["sealStatus"], "rejected")
            self.assertEqual(out["error"], "TLAPS_OMITTED_PROOF")

    @unittest.skipUnless(shutil.which("tlapm"), "real TLAPS binary required")
    def test_run_tlaps_real_zero_obligations_rejected(self):
        with tempfile.TemporaryDirectory(prefix="lpp-seal-zero-") as td:
            before = os.getcwd()
            os.chdir(td)
            try:
                spec = Path(td) / "CommentOnly.tla"
                spec.write_text("---- MODULE CommentOnly ----\nEXTENDS Naturals\n(*\nTHEOREM P == TRUE\n*)\n====\n")
                out = seal_compute.runTlaps({"tlaPath": str(spec)})
            finally:
                os.chdir(before)
            self.assertFalse(out["tlapsResult"]["passed"])
            self.assertEqual(out["sealStatus"], "rejected")
            self.assertEqual(out["error"], "TLAPS_ZERO_OBLIGATIONS")

    @unittest.skipUnless(shutil.which("tlapm"), "real TLAPS binary required")
    def test_run_tlaps_real_lpp_core_passes_43(self):
        src = Path(__file__).resolve().parents[1] / "formal" / "LppCore.tla"
        with tempfile.TemporaryDirectory(prefix="lpp-seal-core-") as td:
            before = os.getcwd()
            os.chdir(td)
            try:
                dst = Path(td) / "LppCore.tla"
                dst.write_text(src.read_text(encoding="utf-8"), encoding="utf-8")
                out = seal_compute.runTlaps({"tlaPath": str(dst)})
            finally:
                os.chdir(before)
            self.assertTrue(out["tlapsResult"]["passed"], out)
            self.assertEqual(out["sealStatus"], "tlaps_certified")
            self.assertEqual(out["tlapsResult"]["provedObligations"], 43)
            self.assertIsNone(out["error"])


if __name__ == "__main__":
    unittest.main()
