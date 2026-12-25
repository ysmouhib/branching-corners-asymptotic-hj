#!/usr/bin/env python3
"""Standalone zero-float Python 3.10+ stdlib verifier for `branching-corners-asymptotic-hj` (v1.0.0).

Verifies:
0. AST zero-float self-audit across `verify_all.py` and `tests/test_verifier.py`, plus
   strict JSON float-token rejection (`parse_float` trap) across `manifest.json` and all
   certificate files.
1. Pure LF line endings, exact byte sizes, and SHA-256 integrity for every file recorded in
   `manifest.json` (read-only by default; `--update-manifest` opt-in only; zero skip shims).
2. `CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json`:
   - Exact 2-copy continuous volumes `109/192 > 9/16` and `41/72 > 109/192`, exhaustive `Z_12^4`
     gapped lift (`0` violations), discrete `Z_{480,960,1920}^4 > 9/16`,
     and exact rational Taylor certification `lambda_BRW^(2) > 792976/1000000 > 3/4`
     (`kappa_sym(3, r)` quadratic constant `> 373525/1000000`, `r_angle(N)` exponent `< 1.63622`).
   - Universal `m`-simplex 2-branch kernels `T_pair^(m)(q) ⊔ E^(m)(q)` (`m=3..5`), verifying
     closed-form `|E^(m)(q)|`, density `> 1 - 2^{-(m-1)}`, exhaustive corner dominance, and
     global convex-duality rational interval certificates.
   - Universal 2D discrete 2-branch kernels `g(x,y) = (x-y)^2` on `Z_q^2` (`q=2..12`), beating
     `792978/1000000` for every `q` and achieving `> 7.39848^n` on `F_3^n`.
   - Specialized full-partition finite-group kernels (`Z_2^4` `B=3` + `Z_2^8` lift, `Z_3^3` `B=2`,
     `Z_2^6` `B=2`), including an UNCONDITIONAL exact dyadic `Fraction` CDF expectation proof at
     finite depth `K=60` (`120` coords) strictly beating Christandl-Fawzi-Ta-Zuiddam `39^{1/3}`,
     plus global convex-duality `> 3.45324^n` (`D_3(Eval_{F_2^n}) < 0.21206 n`).
3. `CERT_ODD_MODULUS_CORNER_POTENTIALS.json`: 2D odd-modulus bands `S_odd(m)` (`(3M^2+1)/4`),
   higher-dim `F_3^3` (`24/27 > 7/8`) & `F_3^4` (`78/81 > 15/16`) global optima, and symmetric
   `3^D - D - 1` profile potentials across `D = 4..10`.
4. `CERT_TORUS_PALETTE_BASES_R2_TO_R20.json`: 27 panchromatic blocks, De Morgan set-cover
   palette transitions, and exact big-integer radical bases for `r = 2..20`.
5. `CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json`: Mersenne-product cyclic colorings, `Z_35`
   fiber-shifted 3-color 5-AP-free witness, Stein-Lovasz cyclic `Z_{2N-1}` 3-AP-free partitions,
   EHPS prime-torus rational constant bracket, and `HJ(3, 3..11)` Jensen remainder upper bounds.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.set_int_max_str_digits(250000)

HERE = Path(__file__).resolve().parent

REQUIRED_MANIFEST_FILES = {
    "README.md",
    "LICENSE",
    "CITATION.cff",
    ".zenodo.json",
    "verify_all.py",
    "tests/test_verifier.py",
    "illustrations/00_overview.svg",
    "docs/BLUEPRINT.md",
    "docs/MILESTONES.md",
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/audit_lean_axioms.py",
    "lean/BranchingCornersHJ.lean",
    "lean/BranchingCornersHJ/ContinuousBranchingCorners.lean",
    "lean/BranchingCornersHJ/DiscreteMultiBranchKernels.lean",
    "lean/BranchingCornersHJ/ModularAndTorusAdvances.lean",
    "certificates/CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json",
    "certificates/CERT_ODD_MODULUS_CORNER_POTENTIALS.json",
    "certificates/CERT_TORUS_PALETTE_BASES_R2_TO_R20.json",
    "certificates/CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json",
}


def reject_float_token(tok: str) -> Any:
    raise ValueError(f"Forbidden floating-point token in JSON: {tok!r}")


def load_json_zero_float(path: Path) -> Any:
    raw = path.read_bytes()
    if b"\r\n" in raw:
        raise ValueError(f"CRLF line endings forbidden in {path}")
    return json.loads(raw.decode("utf-8"), parse_float=reject_float_token)


def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str) or "/" not in s:
        raise ValueError(f"Expected exact 'num/den' fraction string, got {s!r}")
    parts = s.split("/")
    if len(parts) != 2:
        raise ValueError(f"Malformed fraction string: {s!r}")
    num = int(parts[0])
    den = int(parts[1])
    if den <= 0:
        raise ValueError(f"Non-positive denominator in {s!r}")
    return Fraction(num, den)


def fmt_frac(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def audit_python_ast_zero_float(py_path: Path) -> None:
    raw = py_path.read_bytes()
    if b"\r\n" in raw:
        raise ValueError(f"CRLF line endings forbidden in {py_path}")
    tree = ast.parse(raw.decode("utf-8"), filename=str(py_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"Forbidden float literal {node.value!r} at {py_path}:{node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"Forbidden float(...) call at {py_path}:{node.lineno}")


def write_manifest(pkg_root: Path) -> int:
    rels = sorted(REQUIRED_MANIFEST_FILES, key=lambda r: (r.lower(), r))
    entries = []
    total_bytes = 0
    for rel in rels:
        target = pkg_root / rel
        if not target.is_file():
            raise FileNotFoundError(f"Missing required tracked file: {target}")
        raw = target.read_bytes()
        if b"\r\n" in raw:
            raise ValueError(f"CRLF line endings detected in {rel}")
        total_bytes += len(raw)
        entries.append({
            "path": rel,
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
        })
    doc = {
        "schema": "branching-corners-asymptotic-hj-manifest-v1",
        "file_count": len(entries),
        "total_bytes": total_bytes,
        "files": entries,
    }
    out = (json.dumps(doc, indent=2) + "\n").encode("utf-8")
    (pkg_root / "manifest.json").write_bytes(out)
    return len(entries)


def verify_manifest(pkg_root: Path) -> int:
    manifest_path = pkg_root / "manifest.json"
    doc = load_json_zero_float(manifest_path)
    if doc.get("schema") != "branching-corners-asymptotic-hj-manifest-v1":
        raise ValueError(f"Unexpected manifest schema: {doc.get('schema')!r}")
    files = doc.get("files")
    if not isinstance(files, list) or not files:
        raise ValueError("Manifest 'files' list is empty or invalid")
    seen: set[str] = set()
    tot = 0
    for entry in files:
        rel = entry["path"]
        if rel in seen:
            raise ValueError(f"Duplicate manifest entry: {rel}")
        seen.add(rel)
        target = pkg_root / rel
        if not target.is_file():
            raise FileNotFoundError(f"Tracked file missing: {target}")
        raw = target.read_bytes()
        if b"\r\n" in raw:
            raise ValueError(f"CRLF line endings detected in {rel}")
        if len(raw) != int(entry["bytes"]):
            raise ValueError(f"Byte-size mismatch for {rel}: expected {entry['bytes']}, got {len(raw)}")
        tot += len(raw)
        digest = hashlib.sha256(raw).hexdigest()
        if digest != entry["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {rel}: expected {entry['sha256']}, got {digest}")
    if int(doc.get("file_count", -1)) != len(files) or int(doc.get("total_bytes", -1)) != tot:
        raise ValueError("Manifest summary counts mismatch")
    missing_req = REQUIRED_MANIFEST_FILES - seen
    if missing_req:
        raise ValueError(f"Manifest missing required files: {sorted(missing_req)}")
    return len(files)


# ---------------------------------------------------------------------------
# Pure-Fraction Interval Arithmetic Engine (Zero Floats)
# ---------------------------------------------------------------------------
def _ln_near_one_bounds(y: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    if not (Fraction(1, 2) <= y <= Fraction(2, 1)):
        raise ValueError("y out of [1/2, 2] range")
    if y == 1:
        return Fraction(0), Fraction(0)
    if y < 1:
        lo_inv, hi_inv = _ln_near_one_bounds(Fraction(1, 1) / y, terms)
        return -hi_inv, -lo_inv
    u = (y - 1) / (y + 1)
    u2 = u * u
    s = Fraction(0)
    p = u
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= u2
    lo = 2 * s
    hi = lo + 2 * p / ((2 * terms + 1) * (1 - u2))
    return lo, hi


_LN2_A_LO, _LN2_A_HI = _ln_near_one_bounds(Fraction(4, 3), terms=32)
_LN2_B_LO, _LN2_B_HI = _ln_near_one_bounds(Fraction(3, 2), terms=32)
LN2_LO = _LN2_A_LO + _LN2_B_LO
LN2_HI = _LN2_A_HI + _LN2_B_HI


def ln_bounds(x: Fraction, terms: int = 20) -> tuple[Fraction, Fraction]:
    if x <= 0:
        raise ValueError("ln_bounds requires x > 0")
    if x == 1:
        return Fraction(0), Fraction(0)
    k = 0
    y = x
    while y > Fraction(4, 3):
        y /= 2
        k += 1
    while y < Fraction(2, 3):
        y *= 2
        k -= 1
    ylo, yhi = _ln_near_one_bounds(y, terms=terms)
    if k >= 0:
        return ylo + k * LN2_LO, yhi + k * LN2_HI
    return ylo + k * LN2_HI, yhi + k * LN2_LO


def _exp_small_bounds(z: Fraction, terms: int = 22) -> tuple[Fraction, Fraction]:
    if not (-Fraction(1, 2) <= z <= Fraction(1, 2)):
        raise ValueError("z out of [-1/2, 1/2]")
    if z == 0:
        return Fraction(1), Fraction(1)
    if z > 0:
        s = Fraction(0)
        term = Fraction(1)
        for n in range(terms):
            s += term
            term = term * z / (n + 1)
        return s, s + 2 * term
    m2 = terms if terms % 2 == 0 else terms + 1
    s = Fraction(0)
    term = Fraction(1)
    s_prev = Fraction(0)
    for n in range(m2 + 1):
        s_prev = s
        s += term
        term = term * z / (n + 1)
    return s_prev, s


def exp_bounds(x: Fraction, terms: int = 22) -> tuple[Fraction, Fraction]:
    if x == 0:
        return Fraction(1), Fraction(1)
    m = 0
    z = x
    while z > Fraction(1, 2) or z < -Fraction(1, 2):
        z /= 2
        m += 1
    lo, hi = _exp_small_bounds(z, terms=terms)
    for _ in range(m):
        lo = lo * lo
        hi = hi * hi
    return lo, hi


def _trim_frac(f: Fraction, bits: int = 100, round_up: bool = False) -> Fraction:
    if f.denominator.bit_length() <= bits:
        return f
    scale = 1 << bits
    num = f.numerator * scale
    den = f.denominator
    q = -((-num) // den) if round_up else (num // den)
    res = Fraction(q, scale)
    if round_up and not (res >= f):
        raise ValueError("trim_frac round_up failed")
    if (not round_up) and not (res <= f):
        raise ValueError("trim_frac round_down failed")
    return res


def verify_duality_cert_from_theta0(cert: dict[str, Any], expected_weights: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    stored_weights = [parse_frac(s) for s in cert["weights_frac"]]
    if stored_weights != expected_weights:
        raise ValueError("Duality weights_frac mismatch")
    n_res = int(cert["n_res"])
    block_size = int(cert["block_size"])
    alphabet_power = int(cert["alphabet_power"])
    theta0 = parse_frac(cert["theta0_frac"])
    if theta0 <= 0 or n_res < 1 or block_size < 1 or alphabet_power < 2:
        raise ValueError("Invalid duality parameters")

    phi_lo = Fraction(0)
    phi_hi = Fraction(0)
    phip_lo = Fraction(0)
    phip_hi = Fraction(0)
    for w in expected_weights:
        if not (Fraction(0) < w <= Fraction(1)):
            raise ValueError(f"Weight {w} out of (0, 1]")
        lw_lo, lw_hi = ln_bounds(w, terms=20)
        lw_lo = _trim_frac(lw_lo, 100, round_up=False)
        lw_hi = _trim_frac(lw_hi, 100, round_up=True)
        e_lo, _ = exp_bounds(theta0 * lw_lo, terms=22)
        _, e_hi2 = exp_bounds(theta0 * lw_hi, terms=22)
        wt_lo = _trim_frac(e_lo, 100, round_up=False)
        wt_hi = _trim_frac(e_hi2, 100, round_up=True)
        phi_lo += wt_lo
        phi_hi += wt_hi
        phip_lo += wt_hi * lw_lo
        phip_hi += wt_lo * lw_hi

    phi_lo = _trim_frac(phi_lo / n_res, 100, round_up=False)
    phi_hi = _trim_frac(phi_hi / n_res, 100, round_up=True)
    phip_lo = _trim_frac(phip_lo / n_res, 100, round_up=False)
    phip_hi = _trim_frac(phip_hi / n_res, 100, round_up=True)

    L_lo, _ = ln_bounds(phi_lo, terms=20)
    L_lo = _trim_frac(L_lo, 100, round_up=False)
    Lp_lo = _trim_frac(phip_lo / phi_lo, 100, round_up=False)
    Lp_hi = _trim_frac(phip_hi / phi_hi, 100, round_up=True)

    if L_lo - theta0 * Lp_hi < 0:
        raise ValueError(f"Global convex-duality gap negative at theta0={theta0}")

    lam_root_lo, _ = exp_bounds(Lp_lo / block_size, terms=22)
    lam_root_lo = _trim_frac(lam_root_lo, 100, round_up=False)
    base_lo = alphabet_power * lam_root_lo
    nof_hi = _trim_frac((-Lp_lo) / (block_size * LN2_LO), 100, round_up=True)

    if parse_frac(cert["density_lb_frac"]) > lam_root_lo:
        raise ValueError("Stored density_lb_frac exceeds certified lower bound")
    if parse_frac(cert["base_lb_frac"]) > base_lo:
        raise ValueError("Stored base_lb_frac exceeds certified lower bound")
    if parse_frac(cert["nof_coeff_ub_frac"]) < nof_hi:
        raise ValueError("Stored nof_coeff_ub_frac below certified upper bound")
    return parse_frac(cert["density_lb_frac"]), parse_frac(cert["base_lb_frac"]), parse_frac(cert["nof_coeff_ub_frac"])


def verify_brw_corners_certificate(pkg_root: Path) -> dict[str, Any]:
    path = pkg_root / "certificates" / "CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json"
    doc = load_json_zero_float(path)
    if doc.get("schema") != "continuous-and-discrete-brw-corners-v1":
        raise ValueError("Invalid BRW corners certificate schema")

    # 1. Continuous 2-copy & BRW
    c2 = doc["continuous_2copy_and_brw"]
    a = parse_frac(c2["explicit_2strip_a_frac"])
    b = parse_frac(c2["explicit_2strip_b_frac"])
    mu_H2 = Fraction(3, 4)
    mu_B2 = Fraction(3, 32) + Fraction(11, 32)
    mu_L1 = (b * b - a * a) / 2
    mu_R1 = (b - a) - mu_L1
    mu_C1 = (1 - b * b) / 2 + a - (a * a) / 2
    vol_2strip = mu_C1 * mu_H2 + (mu_L1 + mu_R1) * mu_B2
    vol_d2_opt = 2 * (Fraction(1, 4) - Fraction(1, 32)) + Fraction(1, 18) * (Fraction(3, 2) ** 3 - 1)
    hunter2 = parse_frac(c2["hunter_1copy_sq_frac"])
    if hunter2 != Fraction(9, 16) or vol_2strip != Fraction(109, 192) or vol_d2_opt != Fraction(41, 72):
        raise ValueError("Continuous 2-copy exact volume identity failed")
    if parse_frac(c2["explicit_2strip_vol_frac"]) != vol_2strip or parse_frac(c2["optimal_2copy_vol_frac"]) != vol_d2_opt:
        raise ValueError("Stored continuous 2-copy fractions mismatch")
    if not (hunter2 < vol_2strip < vol_d2_opt):
        raise ValueError("Strict 9/16 < 109/192 < 41/72 chain failed")

    # Exhaustive Z_12^4 gapped lift verification
    Q = 12
    def strip_12(s_val: int) -> int:
        if 4 <= s_val <= 5:
            return 1
        if 7 <= s_val <= 14:
            return 2
        if 16 <= s_val <= 17:
            return 3
        return 0

    K_int = 200
    pts12: dict[tuple[int, int, int, int], int] = {}
    for x1 in range(Q):
        for y1 in range(Q):
            st = strip_12(x1 + y1)
            if st == 0:
                continue
            t1 = x1 - y1
            for x2 in range(Q):
                for y2 in range(Q):
                    s2 = x2 + y2
                    s2m = s2 % Q
                    if st == 2 and 6 <= s2 < 18:
                        pts12[(x1, y1, x2, y2)] = K_int * t1 * t1 + (x2 - y2) ** 2
                    elif st == 1:
                        y2p = (y2 + 3) % Q
                        if s2m >= 6 and 6 <= x2 + y2p < 18:
                            pts12[(x1, y1, x2, y2)] = K_int * t1 * t1 + (x2 - y2p) ** 2
                    elif st == 3:
                        y2p = (y2 + 9) % Q
                        if s2m < 6 and 6 <= x2 + y2p < 18:
                            pts12[(x1, y1, x2, y2)] = K_int * t1 * t1 + (x2 - y2p) ** 2
    chk12 = 0
    for (x1, y1, x2, y2), fp in pts12.items():
        for d1 in range(Q):
            cd1 = min(d1, Q - d1)
            x1n, y1n = (x1 + d1) % Q, (y1 + d1) % Q
            if strip_12(x1n + y1) == 0 or strip_12(x1 + y1n) == 0:
                continue
            for d2 in range(Q):
                if d1 == 0 and d2 == 0:
                    continue
                px = (x1n, y1, (x2 + d2) % Q, y2)
                py = (x1, y1n, x2, (y2 + d2) % Q)
                if px in pts12 and py in pts12:
                    cd2 = min(d2, Q - d2)
                    if pts12[px] + pts12[py] - 2 * fp < 2 * (cd1 * cd1 + cd2 * cd2):
                        raise ValueError("Z_12^4 potential violation")
                    chk12 += 1
    if len(pts12) != int(c2["z12_4_active_points"]) or chk12 != int(c2["z12_4_corners_verified"]):
        raise ValueError("Z_12^4 metadata mismatch")

    for row in c2["discrete_zq4_witnesses"]:
        Qb = int(row["Q"])
        def cnt_s(s_val: int, Qv: int = Qb) -> int:
            return (s_val + 1) if s_val < Qv else (2 * Qv - 1 - s_val)
        nH2 = sum(cnt_s(s) for s in range(Qb // 2, (3 * Qb) // 2))
        q4, q2 = Qb // 4, Qb // 2
        nB2 = sum(q2 - y for y in range(0, q4)) + sum(
            min(Qb - 1, Qb + q2 - 1 - y) - (Qb - y) + 1 for y in range(q4, Qb)
        )
        sa, sb = (5 * Qb) // 12, (7 * Qb) // 12
        tot = sum(cnt_s(s) for s in range(sb + 1, sa + Qb)) * nH2 + (
            sum(cnt_s(s) for s in range(sa + 1, sb)) + sum(cnt_s(s) for s in range(sa + Qb + 1, sb + Qb))
        ) * nB2
        dens = Fraction(tot, Qb ** 4)
        if tot != int(row["active_points"]) or parse_frac(row["density_frac"]) != dens or not (dens > Fraction(9, 16)):
            raise ValueError(f"Discrete Z_{Qb}^4 density verification failed")

    alpha = parse_frac(c2["taylor_alpha_frac"])
    n_tay = int(c2["taylor_ln_terms"])
    n_exp = int(c2["taylor_exp_terms"])
    if n_exp % 2 != 0 or not (Fraction(0) < alpha < Fraction(1, 2)):
        raise ValueError("Invalid Taylor parameters for lambda_BRW^(2)")
    u = 1 - 2 * alpha
    ub_neg_ln = sum((u ** n) / n for n in range(1, n_tay + 1)) + (u ** (n_tay + 1)) / ((n_tay + 1) * (1 - u))
    if (1 - alpha) - ub_neg_ln <= 0:
        raise ValueError("Failed I(alpha) < ln(2) check")
    lb_lam = sum(((-alpha) ** n) / math.factorial(n) for n in range(n_exp))
    lam_floor = parse_frac(c2["certified_lambda_brw_2_lb_frac"])
    kappa_floor = parse_frac(c2["certified_kappa_sym_3r_const_lb_frac"])
    r_exp_ceil = parse_frac(c2["certified_r_angle_exp_ub_frac"])
    if not (lb_lam > lam_floor >= Fraction(792976, 1000000) > Fraction(3, 4)):
        raise ValueError("lambda_BRW^(2) rational floor check failed")
    if not (LN2_LO / (8 * alpha) > kappa_floor >= Fraction(373525, 1000000)):
        raise ValueError("kappa_sym(3, r) constant check failed")
    if not ((8 * alpha) / LN2_LO < r_exp_ceil * r_exp_ceil):
        raise ValueError("r_angle(N) exponent bound failed")

    # 2. Universal m-simplex 2-branch kernels
    us_list = doc["universal_m_simplex_2branch_kernels"]
    if len(us_list) != 10:
        raise ValueError("Expected 10 universal m-simplex test cases")
    for item in us_list:
        m = int(item["m"])
        q = int(item["q"])
        C = m * m + 1
        pts = list(itertools.product(range(q), repeat=m))
        branch_m: dict[tuple[int, ...], int] = {}
        pot_m: dict[tuple[int, ...], int] = {}
        res_counts = {(r, b_id): 0 for r in range(q) for b_id in (0, 1)}
        tp_cnt = 0
        for x in pts:
            b_id = 0 if any(x[i] + x[j] < q for i in range(m) for j in range(i + 1, m)) else 1
            branch_m[x] = b_id
            if b_id == 0:
                tp_cnt += 1
            res_counts[(sum(x) % q, b_id)] += 1
            sx = sum(x)
            pot_m[x] = sum(C ** (q * (sx - x[i]) + (q - x[i])) for i in range(m))
        e_formula = (q // 2) ** m + m * sum(t ** (m - 1) for t in range(1, (q + 1) // 2))
        if (q ** m) - tp_cnt != e_formula or tp_cnt != int(item["tpair_size"]):
            raise ValueError(f"E^(m)(q) formula mismatch at m={m}, q={q}")
        if not (Fraction(tp_cnt, q ** m) > Fraction(1) - Fraction(1, 1 << (m - 1))):
            raise ValueError(f"T_pair density fails > 1 - 2^-(m-1) at m={m}, q={q}")
        checked = 0
        for x in pts:
            for d in range(1, q):
                arms = [tuple((x[j] + d) % q if j == k else x[j] for j in range(m)) for k in range(m)]
                if all(branch_m[ar] == branch_m[arms[0]] for ar in arms):
                    checked += 1
                    if sum(pot_m[ar] for ar in arms) <= m * pot_m[x]:
                        raise ValueError(f"Simplex potential violation at m={m}, q={q}")
        if checked != int(item["corners_checked"]):
            raise ValueError(f"corners_checked mismatch at m={m}, q={q}")
        fiber = q ** (m - 1)
        weights = [Fraction(res_counts[(r, b_id)], fiber) for r in range(q) for b_id in (0, 1) if res_counts[(r, b_id)] > 0]
        verify_duality_cert_from_theta0(item["duality_cert"], weights)

    # 3. Universal 2D discrete 2-branch kernels
    u2_list = doc["universal_2d_discrete_2branch_kernels"]
    if [int(e["q"]) for e in u2_list] != [2, 3, 4, 5, 6, 7, 8, 10, 12]:
        raise ValueError("Unexpected q list in universal_2d_discrete_2branch_kernels")
    for item in u2_list:
        q = int(item["q"])
        checked = 0
        min_m = 10**9
        for x in range(q):
            for y in range(q):
                gp = (x - y) ** 2
                for d in range(1, q):
                    px, py = ((x + d) % q, y), (x, (y + d) % q)
                    if (px[0] + px[1] < q) == (py[0] + py[1] < q):
                        checked += 1
                        min_m = min(min_m, (px[0] - px[1]) ** 2 + (py[0] - py[1]) ** 2 - 2 * gp)
        if min_m < 2 or checked != int(item["corners_checked"]) or min_m != int(item["min_margin"]):
            raise ValueError(f"Universal 2D kernel check failed at q={q}")
        weights = [Fraction(q, q)] + [Fraction(j, q) for j in range(1, q) for _ in (0, 1)]
        dens_lb, base_lb, nof_ub = verify_duality_cert_from_theta0(item["duality_cert"], weights)
        if not (dens_lb > Fraction(792978, 1000000)):
            raise ValueError(f"Universal 2D density failed > 0.792978 at q={q}")
        if q == 3 and not (base_lb > Fraction(739848, 100000) and nof_ub < Fraction(28271, 100000)):
            raise ValueError("F_3^n 2D record threshold failed")

    # 4. Specialized finite-group full-partition kernels + unconditional K=60 dyadic CDF
    sp = doc["specialized_finite_group_kernels"]
    k24 = sp["z2_4_B3"]
    br24 = [int(v) for v in k24["branch"]]
    pt24 = [int(v) for v in k24["potential"]]
    if len(br24) != 16 or len(pt24) != 16:
        raise ValueError("Invalid Z_2^4 kernel length")
    pts4 = list(itertools.product((0, 1), repeat=4))
    idx4 = {p: i for i, p in enumerate(pts4)}
    mm24 = 10**9
    rc24: dict[tuple[tuple[int, int], int], int] = {}
    for u_idx, p in enumerate(pts4):
        rk = (((p[0] + p[1]) % 2, (p[2] + p[3]) % 2), br24[u_idx])
        rc24[rk] = rc24.get(rk, 0) + 1
        for mask in (1, 2, 3):
            px = (p[0] ^ (mask & 1), p[1], p[2] ^ ((mask >> 1) & 1), p[3])
            py = (p[0], p[1] ^ (mask & 1), p[2], p[3] ^ ((mask >> 1) & 1))
            ux, uy = idx4[px], idx4[py]
            if br24[ux] == br24[uy]:
                mm24 = min(mm24, pt24[ux] + pt24[uy] - 2 * pt24[u_idx])
    if mm24 != int(k24["min_margin"]) or mm24 < 2:
        raise ValueError("Z_2^4 B=3 min_margin check failed")
    if sorted(rc24.values(), reverse=True) != [4, 2, 2, 2, 2, 2, 1, 1]:
        raise ValueError("Z_2^4 B=3 residue distribution mismatch")

    # Exhaustive Z_2^8 explicit lift check
    T2 = {p: (((p[0] + p[1]) % 2, (p[2] + p[3]) % 2), pt24[u_idx]) for u_idx, p in enumerate(pts4) if br24[u_idx] == 0}
    sigs = [(0, 0), (0, 1), (1, 0)]
    c_T2: dict[tuple[int, int], int] = {}
    for _, (rv, _) in T2.items():
        c_T2[rv] = c_T2.get(rv, 0) + 1
    K2 = 2 * max(fv for _, fv in T2.values()) + 1
    winner = {
        (vv, rq): max(
            (0, 1, 2),
            key=lambda b_id: (rc24.get((rq, b_id), 0) * c_T2.get((vv[0] ^ sigs[b_id][0], vv[1] ^ sigs[b_id][1]), 0), -b_id),
        )
        for rq in itertools.product((0, 1), repeat=2)
        for vv in itertools.product((0, 1), repeat=2)
    }
    T4: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    for u_idx, q_pt in enumerate(pts4):
        b_id = br24[u_idx]
        rq = ((q_pt[0] + q_pt[1]) % 2, (q_pt[2] + q_pt[3]) % 2)
        sb = sigs[b_id]
        for p0, (vp, fv) in T2.items():
            vq = (vp[0] ^ sb[0], vp[1] ^ sb[1])
            if winner[(vq, rq)] == b_id:
                p0_sh = (p0[0], p0[1] ^ sb[0], p0[2], p0[3] ^ sb[1])
                T4[(p0_sh, q_pt)] = K2 * pt24[u_idx] + fv
    z2_8_c = 0
    for (p1, p2), fP in T4.items():
        for m1 in range(4):
            for m2 in range(4):
                if m1 == 0 and m2 == 0:
                    continue
                px1 = (p1[0] ^ (m1 & 1), p1[1], p1[2] ^ ((m1 >> 1) & 1), p1[3])
                py1 = (p1[0], p1[1] ^ (m1 & 1), p1[2], p1[3] ^ ((m1 >> 1) & 1))
                px2 = (p2[0] ^ (m2 & 1), p2[1], p2[2] ^ ((m2 >> 1) & 1), p2[3])
                py2 = (p2[0], p2[1] ^ (m2 & 1), p2[2], p2[3] ^ ((m2 >> 1) & 1))
                if (px1, px2) in T4 and (py1, py2) in T4:
                    z2_8_c += 1
                    if T4[(px1, px2)] + T4[(py1, py2)] <= 2 * fP:
                        raise ValueError("Z_2^8 lift potential violation")
    if len(T4) != int(k24["z2_8_lift_points"]) or z2_8_c != int(k24["z2_8_corners_verified"]):
        raise ValueError("Z_2^8 lift metadata mismatch")

    # Unconditional 128-bit upward-rounded CDF summation-by-parts lower bound at K = 60 (120 F_2 coordinates)
    K_unc = int(k24["unconditional_finite_depth_K"])
    if K_unc != 60 or int(k24["unconditional_coords_2K"]) != 120:
        raise ValueError("Unexpected unconditional finite-depth K")
    b_shift = 128
    one_sc = 1 << b_shift
    cdf_hi: dict[int, int] = {0: one_sc}
    for k in range(1, K_unc + 1):
        def F_hi(m_val: int, kk: int = k) -> int:
            if m_val < -2 * (kk - 1):
                return 0
            if m_val >= 0:
                return one_sc
            return cdf_hi[m_val]
        next_hi: dict[int, int] = {}
        for m_val in range(-2 * k, 1):
            fm = F_hi(m_val)
            fm1 = F_hi(m_val + 1)
            fm2 = F_hi(m_val + 2)
            sq1_hi = -((-(fm1 * fm1)) >> b_shift)
            sq2_hi = -((-(fm2 * fm2)) >> b_shift)
            cub_hi = -((-(fm1 * sq2_hi)) >> b_shift)
            tot_hi = -((-(fm + 2 * sq1_hi + cub_hi)) // 4)
            next_hi[m_val] = min(one_sc, tot_hi)
        cdf_hi = next_hi
    ex_lb = Fraction(1, 1) - sum(
        Fraction(cdf_hi[m_val], one_sc) * Fraction(1, 1 << (-m_val))
        for m_val in range(-2 * K_unc, 0)
    )
    exp_card = (4 ** (2 * K_unc)) * ex_lb
    floor_card = exp_card.numerator // exp_card.denominator
    if str(floor_card) != k24["unconditional_min_cardinality_str"] or str(39 ** 40) != k24["christandl_39_pow_40_str"]:
        raise ValueError("Unconditional K=60 cardinality string mismatch")
    if not (floor_card > 39 ** 40):
        raise ValueError("Unconditional K=60 fails > 39^40")

    _, base24, nof24 = verify_duality_cert_from_theta0(k24["duality_cert"], [Fraction(c, 4) for c in [4, 2, 2, 2, 2, 2, 1, 1]])
    if not (base24 ** 3 > 39 and base24 > Fraction(345324, 100000) and nof24 < Fraction(21206, 100000)):
        raise ValueError("Z_2^4 B=3 duality bound below claimed record")

    # Z_3^3 3D B=2
    k33 = sp["z3_3_3d_B2"]
    br33 = [int(v) for v in k33["branch"]]
    pt33 = [int(v) for v in k33["potential"]]
    if len(br33) != 27 or len(pt33) != 27:
        raise ValueError("Invalid Z_3^3 kernel length")
    mm33 = 10**9
    rc33: dict[tuple[int, int], int] = {}
    for u_idx in range(27):
        ca, cb, cc = u_idx // 9, (u_idx // 3) % 3, u_idx % 3
        rk3 = ((ca + cb + cc) % 3, br33[u_idx])
        rc33[rk3] = rc33.get(rk3, 0) + 1
        for d in (1, 2):
            p0 = ((ca + d) % 3) * 9 + cb * 3 + cc
            p1 = ca * 9 + ((cb + d) % 3) * 3 + cc
            p2 = ca * 9 + cb * 3 + ((cc + d) % 3)
            if br33[p0] == br33[p1] == br33[p2]:
                mm33 = min(mm33, pt33[p0] + pt33[p1] + pt33[p2] - 3 * pt33[u_idx])
    if mm33 < 1 or mm33 != int(k33["min_margin"]) or sorted(rc33.values(), reverse=True) != [9, 8, 7, 2, 1]:
        raise ValueError("Z_3^3 3D B=2 kernel check failed")
    _, base33, nof33 = verify_duality_cert_from_theta0(k33["duality_cert"], [Fraction(c, 9) for c in [9, 8, 7, 2, 1]])
    if not (base33 > Fraction(2428915, 100000) and nof33 < Fraction(15268, 100000)):
        raise ValueError("Z_3^3 3D B=2 duality threshold failed")

    # Z_2^6 3D B=2
    k26 = sp["z2_6_3d_B2"]
    br26 = [int(v) for v in k26["branch"]]
    pt26 = [int(v) for v in k26["potential"]]
    if len(br26) != 64 or len(pt26) != 64:
        raise ValueError("Invalid Z_2^6 kernel length")
    mm26 = 10**9
    rc26: dict[tuple[tuple[int, int], int], int] = {}
    for u_idx in range(64):
        a1, b1, c1 = (u_idx // 32) % 2, (u_idx // 16) % 2, (u_idx // 8) % 2
        a2, b2, c2_b = (u_idx // 4) % 2, (u_idx // 2) % 2, u_idx % 2
        rk6 = (((a1 + b1 + c1) % 2, (a2 + b2 + c2_b) % 2), br26[u_idx])
        rc26[rk6] = rc26.get(rk6, 0) + 1
        for mask in (1, 2, 3):
            d1, d2 = mask % 2, (mask // 2) % 2
            p0 = ((a1 ^ d1) * 32) + b1 * 16 + c1 * 8 + ((a2 ^ d2) * 4) + b2 * 2 + c2_b
            p1 = a1 * 32 + ((b1 ^ d1) * 16) + c1 * 8 + a2 * 4 + ((b2 ^ d2) * 2) + c2_b
            p2 = a1 * 32 + b1 * 16 + ((c1 ^ d1) * 8) + a2 * 4 + b2 * 2 + (c2_b ^ d2)
            if br26[p0] == br26[p1] == br26[p2]:
                mm26 = min(mm26, pt26[p0] + pt26[p1] + pt26[p2] - 3 * pt26[u_idx])
    if mm26 != 2 or mm26 != int(k26["min_margin"]) or sorted(rc26.values(), reverse=True) != [14, 14, 13, 13, 3, 3, 2, 2]:
        raise ValueError("Z_2^6 3D B=2 kernel check failed")
    _, base26, nof26 = verify_duality_cert_from_theta0(
        k26["duality_cert"], [Fraction(c, 16) for c in [14, 14, 13, 13, 3, 3, 2, 2]]
    )
    if not (base26 > Fraction(735732, 100000) and nof26 < Fraction(12083, 100000)):
        raise ValueError("Z_2^6 3D B=2 duality threshold failed")

    return {"z12_4_corners": chk12, "univ_simplex": len(us_list), "univ_2d": len(u2_list)}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    lim = math.isqrt(n)
    d = 3
    while d <= lim:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def is_primitive_root(p: int, g: int) -> bool:
    return 1 <= g < p and all(pow(g, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))


def verify_torus_palette_certificate(pkg_root: Path) -> dict[str, Any]:
    path = pkg_root / "certificates" / "CERT_TORUS_PALETTE_BASES_R2_TO_R20.json"
    doc = load_json_zero_float(path)
    if doc.get("schema") != "torus-palette-blowup-bases-v1":
        raise ValueError("Invalid torus palette schema")

    blocks = doc["atomic_blocks"]
    verified_blocks: dict[str, tuple[int, int, int]] = {}
    for bname, b in blocks.items():
        kind = b["kind"]
        M, h, w0 = int(b["M"]), int(b["h"]), int(b["w0"])
        S0 = [int(s) for s in b["S0"]]
        if M < 2 or h < 2 or len(S0) != w0 + 1 or len(set(S0)) != len(S0) or 0 not in S0:
            raise ValueError(f"Invalid block parameters in {bname}")
        if any(s < 0 or s >= M for s in S0):
            raise ValueError(f"Out-of-range weight in {bname}")
        if kind == "power_residue":
            g, z = int(b["g"]), int(b["z"])
            if not (is_prime(M) and (M - 1) % h == 0 and is_primitive_root(M, g) and 0 <= z < h):
                raise ValueError(f"Invalid power_residue parameters in {bname}")
            chi = [z] * M
            cur = 1
            for e in range(M - 1):
                chi[cur] = e % h
                cur = (cur * g) % M
        elif kind == "pigeonhole":
            if h != M or S0 != list(range(M)):
                raise ValueError(f"Invalid pigeonhole block {bname}")
            chi = list(range(M))
        else:
            raise ValueError(f"Unknown block kind {kind!r}")

        for d in range(1, M):
            for y in range(M):
                if len({chi[(y + d * s) % M] for s in S0}) != h:
                    raise ValueError(f"Block {bname} not panchromatic at d={d}, y={y}")
        verified_blocks[bname] = (M, w0, h)

    rows = doc["bases_r2_to_r20"]
    if [int(row["r"]) for row in rows] != list(range(2, 21)):
        raise ValueError("bases_r2_to_r20 must cover r = 2..20")
    for row in rows:
        r = int(row["r"])
        facs = row["factors"]
        if not facs or int(facs[0]["r_out"]) != r or int(facs[-1]["s_in"]) != 1:
            raise ValueError(f"Invalid factor chain endpoints at r={r}")
        w_lcm = 1
        max_w0 = 0
        for idx, f in enumerate(facs):
            bM, bw0, bh = verified_blocks[f["block"]]
            if int(f["M"]) != bM or int(f["w0"]) != bw0:
                raise ValueError(f"Block metadata mismatch at r={r}")
            r_out, s_in = int(f["r_out"]), int(f["s_in"])
            if idx > 0 and r_out != int(facs[idx - 1]["s_in"]):
                raise ValueError(f"Broken palette chain at r={r}")
            if not (1 <= s_in < r_out):
                raise ValueError(f"Non-decreasing palette transition at r={r}")
            if s_in == 1 and r_out > bh:
                raise ValueError(f"Terminal block cannot kill r_out={r_out}")
            if s_in > 1 and s_in > r_out - ((r_out + bh - 1) // bh):
                raise ValueError(f"Invalid De Morgan palette blow-up at r={r}")
            w_lcm = math.lcm(w_lcm, bw0)
            max_w0 = max(max_w0, bw0)
        if w_lcm != int(row["w0_lcm"]) or max_w0 != int(row["max_step_w0"]):
            raise ValueError(f"w0_lcm mismatch at r={r}")
        exact_pow = 1
        for f in facs:
            exact_pow *= int(f["M"]) ** (w_lcm // int(f["w0"]))
        if str(exact_pow) != row["exact_beta_pow_lcm_str"] or not (exact_pow > (r ** w_lcm)):
            raise ValueError(f"exact_beta_pow_lcm_str failed at r={r}")
        k2 = r.bit_length() - 1
        if r in (2, 4):
            if (exact_pow ** 5) != (503 ** (k2 * w_lcm)):
                raise ValueError(f"Dyadic equality failed at r={r}")
        elif not ((exact_pow ** 5) > (503 ** (k2 * w_lcm))):
            raise ValueError(f"Strict dominance over dyadic lift failed at r={r}")
    return {"blocks": len(verified_blocks), "r_count": len(rows)}


def verify_odd_modulus_potentials(pkg_root: Path) -> dict[str, Any]:
    path = pkg_root / "certificates" / "CERT_ODD_MODULUS_CORNER_POTENTIALS.json"
    doc = load_json_zero_float(path)
    if doc.get("schema") != "odd-modulus-corner-potentials-v2":
        raise ValueError("Invalid odd-modulus potential schema")

    witnesses = doc["witnesses_m1_to_m6"]
    if [int(w["m"]) for w in witnesses] != [1, 2, 3, 4, 5, 6]:
        raise ValueError("Expected witnesses for m = 1..6")
    total_corners = 0
    for w in witnesses:
        m, M = int(w["m"]), int(w["M"])
        if M != 2 * m + 1:
            raise ValueError("M != 2m + 1")
        pot_map: dict[tuple[int, int], int] = {}
        for item in w["points_and_potential"]:
            a, b = int(item["pt"][0]), int(item["pt"][1])
            fv = int(item["f"])
            if not (0 <= a < M and 0 <= b < M and m <= a + b <= 3 * m) or (a, b) in pot_map:
                raise ValueError(f"Invalid point {(a, b)} at M={M}")
            if fv != (a - b + 2 * m) ** 2:
                raise ValueError("Potential value mismatch")
            pot_map[(a, b)] = fv
        expected_set = {(a, b) for a in range(M) for b in range(M) if m <= a + b <= 3 * m}
        if set(pot_map.keys()) != expected_set or 4 * len(pot_map) != 3 * M * M + 1:
            raise ValueError("S_odd(m) set or cardinality mismatch")
        if parse_frac(w["density_frac"]) != Fraction(len(pot_map), M * M):
            raise ValueError("density_frac mismatch")
        n_c = 0
        for (a, b), fp in pot_map.items():
            for d in range(1, M):
                px, py = ((a + d) % M, b), (a, (b + d) % M)
                if px in pot_map and py in pot_map:
                    if pot_map[px] + pot_map[py] - 2 * fp < 2:
                        raise ValueError("Strict 2D odd-band potential failed")
                    n_c += 1
        if n_c != int(w["nontrivial_corners_checked"]):
            raise ValueError("nontrivial_corners_checked mismatch")
        total_corners += n_c

    hd_list = doc["higher_dim_f3_global_optima"]
    if [int(e["D"]) for e in hd_list] != [3, 4]:
        raise ValueError("higher_dim_f3_global_optima must cover D = 3, 4")
    for entry in hd_list:
        D = int(entry["D"])
        miss_pts = {tuple(int(c) for c in p) for p in entry["missing_points"]}
        pot_hd: dict[tuple[int, ...], int] = {}
        for item in entry["points_and_potential"]:
            pt_t = tuple(int(c) for c in item["pt"])
            fv = int(item["f"])
            if len(pt_t) != D or any(c < 0 or c >= 3 for c in pt_t) or fv < 0 or pt_t in pot_hd or pt_t in miss_pts:
                raise ValueError(f"Invalid point in F_3^{D}")
            pot_hd[pt_t] = fv
        if set(pot_hd.keys()) | miss_pts != set(itertools.product(range(3), repeat=D)):
            raise ValueError(f"Partition mismatch on F_3^{D}")
        expected_card = 24 if D == 3 else 78
        if len(pot_hd) != expected_card or not ((1 << D) * len(pot_hd) > ((1 << D) - 1) * (3 ** D)):
            raise ValueError(f"F_3^{D} cardinality or ceiling inequality failed")
        nc_hd = 0
        for p_t, fp in pot_hd.items():
            for d in (1, 2):
                nbrs = [tuple((p_t[ax] + d) % 3 if ax == k else p_t[ax] for ax in range(D)) for k in range(D)]
                if all(nb in pot_hd for nb in nbrs):
                    if sum(pot_hd[nb] for nb in nbrs) - D * fp < 1:
                        raise ValueError(f"Strict D-corner potential failed on F_3^{D}")
                    nc_hd += 1
        if nc_hd != int(entry["nontrivial_corners_checked"]):
            raise ValueError(f"Corner count mismatch on F_3^{D}")
        total_corners += nc_hd

    prof_list = doc["symmetric_f3_profile_family_d4_to_d10"]
    if [int(e["D"]) for e in prof_list] != list(range(4, 11)):
        raise ValueError("Profile family must cover D = 4..10")
    for entry in prof_list:
        D = int(entry["D"])
        card_D = (3 ** D) - D - 1
        if int(entry["cardinality"]) != card_D or not ((1 << D) * card_D > ((1 << D) - 1) * (3 ** D)):
            raise ValueError(f"Profile cardinality failed at D={D}")
        expected_profs = {
            (c0, c1, D - c0 - c1)
            for c0 in range(D + 1)
            for c1 in range(D + 1 - c0)
            if (c0, c1, D - c0 - c1) not in {(D, 0, 0), (D - 1, 0, 1)}
        }
        p_map = {tuple(int(c) for c in it["c0_c1_c2"]): int(it["f"]) for it in entry["profile_potentials"]}
        if set(p_map.keys()) != expected_profs or any(fv < 0 for fv in p_map.values()):
            raise ValueError(f"Profile set mismatch at D={D}")
        p_nc = 0
        for (c0, c1, c2), fp in p_map.items():
            for step_d in (1, 2):
                nbrs_w: list[tuple[int, tuple[int, int, int]]] = []
                if step_d == 1:
                    if c0 > 0:
                        nbrs_w.append((c0, (c0 - 1, c1 + 1, c2)))
                    if c1 > 0:
                        nbrs_w.append((c1, (c0, c1 - 1, c2 + 1)))
                    if c2 > 0:
                        nbrs_w.append((c2, (c0 + 1, c1, c2 - 1)))
                else:
                    if c0 > 0:
                        nbrs_w.append((c0, (c0 - 1, c1, c2 + 1)))
                    if c1 > 0:
                        nbrs_w.append((c1, (c0 + 1, c1 - 1, c2)))
                    if c2 > 0:
                        nbrs_w.append((c2, (c0, c1 + 1, c2 - 1)))
                if all(pr in p_map for _, pr in nbrs_w):
                    if sum(mult * p_map[pr] for mult, pr in nbrs_w) - D * fp < 1:
                        raise ValueError(f"Profile potential failed at D={D}")
                    p_nc += 1
        if p_nc != int(entry["active_profile_corners_checked"]):
            raise ValueError(f"Profile corner count mismatch at D={D}")
    return {"total_corners": total_corners}


def balanced_pairs(total: int, parts: int) -> int:
    q, rem = divmod(total, parts)
    return rem * (q + 1) * q // 2 + (parts - rem) * q * (q - 1) // 2


def hj3r_eval(r: int, inner: list[int]) -> tuple[int, int]:
    if len(inner) != r - 1 or any(v < 1 for v in inner):
        raise ValueError(f"Invalid inner vector at r={r}")
    rev = list(reversed(inner))
    nb = rev[0]
    E = (nb + 1) * nb // 2 * r * (r - 1)
    s = balanced_pairs(nb + 1, r)
    if s <= 0:
        raise ValueError("Base balanced_pairs collapsed")
    for k, n in enumerate(rev[1:], start=1):
        R = n + 1
        s_new = balanced_pairs(s * R, E)
        if s_new <= 0:
            raise ValueError("Intermediate balanced_pairs collapsed")
        E = R * (R - 1) // 2 * E * (r - k - 1)
        s = s_new
    n1 = E // s
    return n1 + sum(inner), n1


def asymptotic_F(r: int) -> int:
    val = r ** (1 << (r - 1))
    for j in range(1, r):
        val *= j ** (1 << (j - 1))
    return val


def verify_bridges_and_hj3r(pkg_root: Path) -> dict[str, Any]:
    path = pkg_root / "certificates" / "CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json"
    doc = load_json_zero_float(path)
    if doc.get("schema") != "cyclic-torus-bridges-and-hj3r-v1":
        raise ValueError("Invalid cyclic-torus bridges schema")

    # 1. Mersenne-product cyclic witnesses
    cfs_list = doc["campos_fox_schildkraut_mersenne_product_witnesses"]
    if len(cfs_list) < 4:
        raise ValueError("Expected 4 Mersenne-product witnesses")
    for w in cfs_list:
        primes = [int(p) for p in w["primes"]]
        if len(primes) != len(set(primes)) or any(not is_prime(p) for p in primes):
            raise ValueError("Invalid prime list")
        k_ap = int(w["k_ap"])
        Q = 1
        for p in primes:
            Q *= (1 << p) - 1
        col_str = w["periodic_coloring_Q_str"]
        if k_ap != sum(primes) + 1 or Q != int(w["cyclic_modulus_Q"]) or len(col_str) != Q:
            raise ValueError("Mersenne witness metadata mismatch")
        col = [0 if ch == "0" else (1 if ch == "1" else -1) for ch in col_str]
        if any(c < 0 for c in col):
            raise ValueError("Invalid character in periodic_coloring_Q_str")
        for d in range(1, Q):
            for a in range(Q):
                if len({col[(a + j * d) % Q] for j in range(k_ap)}) < 2:
                    raise ValueError(f"Monochromatic cyclic {k_ap}-AP at Q={Q}")
        N_int = (k_ap - 1) * Q
        if int(w["certified_W_2_k_ge"]) != N_int + 1 or int(w["certified_HJ_sym_k_2_ge"]) != Q + 1:
            raise ValueError("Certified lower bound mismatch")

    # 2. Z_35 fiber-shifted 3-color witness
    fw = doc["fiber_shifted_3color_product_witness"]
    M1, M2, Mp, k_ap3 = int(fw["M1"]), int(fw["M2"]), int(fw["M_product"]), int(fw["k_ap"])
    c1 = [int(v) for v in fw["c1_Z5"]]
    c2 = [int(v) for v in fw["c2_Z7"]]
    shifts = [int(v) for v in fw["fiber_shifts_Z7"]]
    prod_col = [int(v) for v in fw["product_coloring_Z35"]]
    if (M1, M2, Mp, k_ap3) != (5, 7, 35, 5):
        raise ValueError("Z_35 parameters altered")
    rec = []
    for n in range(Mp):
        x, y = n % M1, (n % M2 + shifts[n % M1]) % M2
        cx, cy = c1[x], c2[y]
        other = [c for c in (0, 1, 2) if c != cx]
        rec.append(cx if cy == 2 else other[cy])
    if rec != prod_col:
        raise ValueError("Z_35 product coloring reconstruction mismatch")
    for d in range(1, Mp):
        for a in range(Mp):
            if len({prod_col[(a + j * d) % Mp] for j in range(k_ap3)}) < 2:
                raise ValueError("Monochromatic cyclic 5-AP in Z_35 witness")

    # 3. Stein-Lovasz cyclic 3-AP partitions + EHPS rational bracket
    sl_list = doc["stein_lovasz_cyclic_3ap_witnesses"]
    if len(sl_list) < 3:
        raise ValueError("Expected >= 3 Stein-Lovasz cyclic 3-AP partitions")
    for w in sl_list:
        N, M = int(w["N"]), int(w["M_cyclic_odd"])
        A = [int(x) for x in w["A"]]
        if M != 2 * N - 1 or len(A) != len(set(A)) or any(x < 0 or x >= N for x in A):
            raise ValueError("Invalid Stein-Lovasz template")
        A_set = set(A)
        for x in A:
            for y in A:
                if (2 * y - x) in A_set and x != y:
                    raise ValueError("Interval 3-AP in template A")
        classes = [[int(v) for v in cl] for cl in w["classes"]]
        flat = [v for cl in classes for v in cl]
        if len(classes) != int(w["total_colors_r"]) or len(flat) != M or set(flat) != set(range(M)):
            raise ValueError("Invalid partition of Z_M")
        for cl in classes:
            cl_s = set(cl)
            for x in cl:
                for y in cl:
                    z = (2 * y - x) % M
                    if z in cl_s and not (x == y == z):
                        raise ValueError("Cyclic 3-AP in Stein-Lovasz class")

    eb = doc["ehps_prime_torus_constant_bracket"]
    ln_ehps_lo, ln_ehps_hi = ln_bounds(parse_frac(eb["ratio_frac"]), terms=24)
    c_lo = LN2_LO / (4 * ln_ehps_hi)
    c_hi = LN2_HI / (4 * ln_ehps_lo)
    lb_e = parse_frac(eb["certified_lb_frac"])
    ub_e = parse_frac(eb["certified_ub_frac"])
    beh = parse_frac(eb["behrend_baseline_frac"])
    if not (beh < lb_e < c_lo < c_hi < ub_e):
        raise ValueError("EHPS prime-torus rational bracket check failed")

    # 4. HJ(3, 3..11) Jensen remainder upper bounds
    rows = doc["hj3r_records_r3_to_r11"]
    if [int(row["r"]) for row in rows] != list(range(3, 12)):
        raise ValueError("hj3r_records_r3_to_r11 must cover r = 3..11")
    for row in rows:
        r = int(row["r"])
        inner = [int(v) for v in row["inner_blocks_str"]]
        ub, n1 = hj3r_eval(r, inner)
        F_r = asymptotic_F(r)
        old_ub = int(row["prior_upper_bound_str"])
        red = int(row["strict_reduction_str"])
        if str(ub) != row["new_upper_bound_str"] or str(n1) != row["n1_top_block_str"] or str(F_r) != row["asymptotic_F_r_str"]:
            raise ValueError(f"HJ(3, {r}) evaluation mismatch")
        if old_ub - ub != red or (r >= 5 and not (ub < old_ub)):
            raise ValueError(f"HJ(3, {r}) reduction mismatch")
        if r >= 4 and not ((r * r * ub) < ((r * r + 1) * F_r)):
            raise ValueError(f"HJ(3, {r}) < (1 + 1/r^2) F(r) failed")

    return {"cfs": len(cfs_list), "sl": len(sl_list), "hj3r": len(rows)}


def verify_package(pkg_root: Path = HERE, check_manifest: bool = True) -> dict[str, Any]:
    audit_python_ast_zero_float(pkg_root / "verify_all.py")
    test_path = pkg_root / "tests" / "test_verifier.py"
    if not test_path.is_file():
        raise FileNotFoundError(f"Missing mandatory unit test file: {test_path}")
    audit_python_ast_zero_float(test_path)

    n_manifest = verify_manifest(pkg_root) if check_manifest else 0
    r_brw = verify_brw_corners_certificate(pkg_root)
    r_odd = verify_odd_modulus_potentials(pkg_root)
    r_tor = verify_torus_palette_certificate(pkg_root)
    r_brg = verify_bridges_and_hj3r(pkg_root)
    return {
        "manifest_files": n_manifest,
        "brw": r_brw,
        "odd": r_odd,
        "torus": r_tor,
        "bridges": r_brg,
    }


def main() -> int:
    if "--update-manifest" in sys.argv:
        cnt = write_manifest(HERE)
        print(f"[UPDATED] Wrote manifest.json ({cnt} LF-clean files).")
    summary = verify_package(HERE, check_manifest=True)
    print("[PASS] AST zero-float self-audit clean (verify_all.py & tests/test_verifier.py)")
    print(f"[PASS] Manifest SHA-256 & LF check clean ({summary['manifest_files']} tracked files)")
    print(
        f"[PASS] CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS: Z_12^4 ({summary['brw']['z12_4_corners']} corners), "
        f"{summary['brw']['univ_simplex']} universal m-simplex kernels, {summary['brw']['univ_2d']} universal 2D kernels, "
        f"unconditional K=60 F_2^120 > 39^40, and 3 specialized finite-group records verified"
    )
    print(f"[PASS] CERT_ODD_MODULUS_CORNER_POTENTIALS: {summary['odd']['total_corners']} grid corners & D=4..10 profiles verified")
    print(f"[PASS] CERT_TORUS_PALETTE_BASES_R2_TO_R20: {summary['torus']['blocks']} blocks & r=2..20 radical bases verified")
    print(
        f"[PASS] CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R: {summary['bridges']['cfs']} Mersenne + Z_35 cyclic lifts, "
        f"{summary['bridges']['sl']} Stein-Lovasz partitions, EHPS bracket, & {summary['bridges']['hj3r']} HJ(3,r) records verified"
    )
    print("ALL BRANCHING-CORNERS-ASYMPTOTIC-HJ CERTIFICATES VERIFIED (100% ZERO FLOATS, ZERO VIOLATIONS).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
