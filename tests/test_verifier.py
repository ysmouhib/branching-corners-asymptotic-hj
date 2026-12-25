#!/usr/bin/env python3
"""Unit and mandatory 1-byte negative tamper-rejection tests (zero floats)."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_all  # noqa: E402


class TestBranchingCornersVerifier(unittest.TestCase):
    def _clone_pkg(self, tmp: str) -> Path:
        dst = Path(tmp) / "pkg"
        shutil.copytree(
            ROOT,
            dst,
            ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__", "*.pyc"),
        )
        return dst

    def test_01_full_positive_verification(self) -> None:
        res = verify_all.verify_package(ROOT, check_manifest=True)
        self.assertEqual(res["manifest_files"], len(verify_all.REQUIRED_MANIFEST_FILES))

    def test_02_manifest_detects_1byte_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json"
            raw = p.read_text(encoding="utf-8").replace('"109/192"', '"110/192"', 1)
            p.write_bytes(raw.encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=True)

    def test_03_rejects_json_float_token(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad.json"
            p.write_bytes(b'{"x": 1}\n'.replace(b"1", b"1" + b"." + b"5"))
            with self.assertRaises(ValueError):
                verify_all.load_json_zero_float(p)

    def test_04_rejects_tampered_continuous_volume(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            doc["continuous_2copy_and_brw"]["explicit_2strip_vol_frac"] = "111/192"
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)

    def test_05_rejects_tampered_z2_4_potential(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            doc["specialized_finite_group_kernels"]["z2_4_B3"]["potential"][0] = 0
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)

    def test_06_rejects_tampered_duality_base(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            doc["specialized_finite_group_kernels"]["z2_4_B3"]["duality_cert"]["base_lb_frac"] = "39/10"
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)

    def test_07_rejects_tampered_f3_4d_potential(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_ODD_MODULUS_CORNER_POTENTIALS.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            doc["higher_dim_f3_global_optima"][1]["points_and_potential"][0]["f"] += 500
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)

    def test_08_rejects_tampered_torus_palette_weight(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_TORUS_PALETTE_BASES_R2_TO_R20.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            first_key = sorted(doc["atomic_blocks"].keys())[0]
            doc["atomic_blocks"][first_key]["S0"][1] = 0
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)

    def test_09_rejects_tampered_cyclic_z35_coloring(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            doc["fiber_shifted_3color_product_witness"]["product_coloring_Z35"][0] = 2
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)

    def test_10_rejects_tampered_hj3r_bound(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = self._clone_pkg(tmp)
            p = pkg / "certificates" / "CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json"
            doc = json.loads(p.read_text(encoding="utf-8"))
            doc["hj3r_records_r3_to_r11"][2]["new_upper_bound_str"] = "100"
            p.write_bytes((json.dumps(doc, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(ValueError):
                verify_all.verify_package(pkg, check_manifest=False)


if __name__ == "__main__":
    unittest.main()
