# `branching-corners-asymptotic-hj` (`v1.0.1`)

[![CI](https://github.com/ysmouhib/branching-corners-asymptotic-hj/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/branching-corners-asymptotic-hj/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(Init--only)-blue.svg)](./lean)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25621190-007ec6.svg)](https://doi.org/10.5281/zenodo.25621190)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](./LICENSE)

Self-contained zero-float certificate archive (`int` / `fractions.Fraction`) and `Init`-only **Lean 4.35.0** formalization (`0` Mathlib dependencies, `0 sorry`, `0 native_decide`, `0` custom axioms) advancing asymptotic bounds for **2D and $`m`$-simplex corner-free sets** ($`r_\angle(N)`$, $`r_\angle(\mathbb{Z}_q^n)`$, $`r_{\angle_m}(G)`$), **multiparty Number-on-Forehead (NOF) communication complexity** ($`D_{m+1}(\mathrm{Eval}_G)`$), and **Hales–Jewett / van der Waerden torus blow-ups** ($`\mathrm{HJ}`$, $`\mathrm{HJ}_{\mathrm{sym}}`$, $`\kappa_{\mathrm{sym}}`$).

![Overview](./illustrations/00_overview.svg)

---

## Headline Verified Advances At a Glance

| Regime / Quantity | Prior Literature / Portfolio Baseline | **New Certified Bound (`v1.0.1`)** | Provenance Tier & Artifact |
| :--- | :--- | :--- | :--- |
| **Integer 2D Corners** $`r_\angle(N) \subseteq [N]^2`$ | $`N^2 \cdot 2^{-(1.82217 + o(1))\sqrt{\log_2 N}}`$ (Hunter 2022, `arXiv:2209.10012`, $`\lambda = 3/4`$) | **$`N^2 \cdot 2^{-(1.63621 + o(1))\sqrt{\log_2 N}}`$** ($`\lambda_{\mathrm{BRW}}^{(2)} = e^{W_0(-1/(2e))} > 0.792976`$, **$`-10.21\%`$** exponent) | **Tier 1** (`branching_shift_corner_lift`) + **Tier 3** (`CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json`) |
| **Symmetric 3-Letter Hales–Jewett** $`\log_2 \mathrm{HJ}_{\mathrm{sym}}(3, r) > \log_2 \kappa_{\mathrm{sym}}(3, r)`$ | $`(0.301178 - o(1))(\log_2 r)^2`$ (`hj-vdw-reproducibility` `v3.0.0`) | **$`(0.373526 - o(1))(\log_2 r)^2`$** (**$`+24.02\%`$** leading constant; $`0.373526\lfloor\frac{t-1}{2}\rfloor(\log_2 r)^2`$ for fixed $`t`$) | **Tier 1** (`branching_shift_corner_lift`) + **Tier 3** (`taylor_alpha_frac = 231961/1000000`) |
| **Corners in $`\mathbb{F}_2^n \times \mathbb{F}_2^n`$ & 3-Player NOF** $`D_3(\mathrm{Eval}_{\mathbb{F}_2^n})`$ | $`39^{n/3 - o(n)} \approx 3.391211^n`$, $`D_3 \le 0.23820\,n`$ (Christandl–Fawzi–Ta–Zuiddam, ITCS 2022, `arXiv:2111.08262`) | **$`r_\angle(\mathbb{F}_2^n) \ge 3.45324^{n - o(n)}`$** (unconditional exact finite-depth $`2K=120`$ $`> 39^{1/3}`$), **$`D_3(\mathrm{Eval}_{\mathbb{F}_2^n}) \le 0.21206\,n + o(n)`$** (**$`-11.0\%`$**) | **Tier 1** (`z2_4_3branch_kernel_valid`, `multi_branch_simplex_lift`, `simplex_level_set_corner_free`) + **Tier 3** |
| **Corners in $`\mathbb{F}_3^n \times \mathbb{F}_3^n`$ & All $`\mathbb{Z}_q^n \times \mathbb{Z}_q^n`$** ($`q \ge 2`$) | $`\mathbb{F}_3^n: 7^{n - o(n)}`$, $`D_3 \le 0.36257\,n`$ (`arXiv:2111.08262`); general $`\mathbb{Z}_q^n: (0.75\,q^2)^n`$ (`arXiv:2209.10012`) | **$`\mathbb{F}_3^n: \ge 7.39848^{n - o(n)}`$**, **$`D_3 \le 0.28270\,n + o(n)`$** (**$`-22.0\%`$**); **$`> (0.792978\,q^2)^{n-o(n)}`$ for all $`q \ge 2`$** | **Tier 1** (`universal_2d_corner_2branch_kernel`, $`g(x,y)=(x-y)^2`$) + **Tier 3** |
| **Universal $m$-Simplex Corners in $\mathbb{Z}_q^{mn}$ & $(m+1)$-Player NOF** ($m \ge 3, q \ge 2$) | Hyperplane strip density $\sim \sqrt{6/(\pi m)} \to 0$ as $m \to \infty$ | **$\lvert T_{\mathrm{pair}}^{(m)}(q) \rvert / q^m > 1 - 2^{-(m-1)} \to 1$** ($D_{m+1}(\mathrm{Eval}) \le \frac{2^{1-m}}{\ln 2} n + o(n) \to 0$); $\mathbb{F}_2^{3n}: 7.35732^n$, $\mathbb{F}_3^{3n}: 24.28915^n$ | **Tier 1** (`universal_simplex_corner_2branch_kernel`, `z2_6_3d_2branch_kernel_valid`, `z3_3_3d_2branch_kernel_valid`) + **Tier 3** |
| **1-Copy Odd-vs-Even Modular Corner Dichotomy** | 2D even ceiling $`\le 3/4`$ only; $`D \ge 3`$ unexplored | All-$`D`$ even ceiling **$`1 - 2^{-D}`$** proved; broken by 2D odd **$`\frac{3M^2+1}{4}`$**, $`\mathbb{F}_3^3`$ **$`24/27 > 7/8`$**, $`\mathbb{F}_3^4`$ **$`78/81 > 15/16`$**, & $`S_D`$ of size **$`3^D - D - 1`$** ($`D=4..10`$) | **Tier 1** (`even_modulus_all_dim_coset_obstruction`, `odd_modulus_corner_strict_potential`, `f3_4d_78_of_81_strict_potential`) + **Tier 3** |
| **Zero-Loss Cyclic-to-Torus Lift & Palette Blow-Up Bases** ($r = 2..20$) | `periodic_wrap_lemma` doubled colors ($r \to 2r$), leaving $r=2,3$ $\kappa_{\mathrm{sym}}(t,r)$ exponential; palette bases $r \le 9$ | Staircase lift (`w_i = i+1`) closes **$r = 2, 3$ super-exponential $\kappa_{\mathrm{sym}}(t,r)$ gap** directly from published cyclic vdW bounds; carry-immune palette bases **$r = 2..20$** ($\beta_{16} \approx 234.42$, $\beta_{20} \approx 447.59$) | **Tier 1** (`cyclic_ap_to_torus_zero_loss`, `cyclic_2a3b_to_torus`, `torus_palette_blowup_lift`, `palette_blowup_dim_pad`) + **Tier 3** |
| **Half-Height Symmetric Shelah, Mod-$`3N`$ Zero-Wrap & $`\mathrm{HJ}(3, r)`$ Law** | 2D mod-$`3N`$ only; $`\mathrm{HJ}(3,r) < r^{2^r}`$ | All-$`t`$ $`(L+1)^d`$ symmetric profile determination, any-dim mod-$`3N`$ zero-wrap, and doubly-exponential saving law **$`\mathrm{HJ}(3,r) < (1 + r^{-2}) F(r) = e^{-(1+o(1))2^r/r} r^{2^r-1}`$** | **Tier 1** (`symmetric_profile_determined_by_prefix_counts`, `no_wrap_mod_3N_any_dim`, `balancedPairs_exact_identity`) + **Tier 3** |

---

## Notation & Quantifier Conventions

- **Abelian $`m`$-Simplex Corners ($`r_{\angle_m}(G)`$):** For a finite abelian group $`G`$ (e.g. $`G = \mathbb{Z}_q^n`$) and $`m \ge 2`$, an $`m`$-simplex corner in $`G^m`$ is an $`(m+1)`$-tuple $`(x_1, \dots, x_m), (x_1 + d, x_2, \dots, x_m), \dots, (x_1, \dots, x_m + d)`$ with **vector step** $`d \in G \setminus \{0\}`$. For $`m = 2`$, $`r_\angle(G) = r_{\angle_2}(G)`$ and $`r_\angle(N)`$ denotes the maximum corner-free subset size in $`[N]^2 \subseteq \mathbb{Z}^2`$ ($`d \in \mathbb{Z}_{>0}`$).
- **Strict-Potential Sets vs. Corner-Free Slices:** A strict-potential system $(T, g)$ on $G^m$ (or multi-branch partition $G^m = \bigsqcup_{b < B} T_b$) satisfies $m \cdot g(x) < \sum_{i=0}^{m-1} g(x + d e_i)$ on active corners; its $k$-fold product **level sets** $A_L = \{P \in T^k : \sum_{j=0}^{k-1} g(P_j) = L\}$ are **genuinely corner-free** (`simplex_level_set_corner_free`).
- **NOF Group Evaluation ($`D_{m+1}(\mathrm{Eval}_G)`$):** Deterministic $`(m+1)`$-player Number-on-Forehead communication complexity of $`\mathbf{1}[x_0 + x_1 + \dots + x_m = 0 \text{ in } G]`$; by greedy Stein–Lovász translate covering (`stein_lovasz_greedy_translate_step`) and Chandra–Furst–Lipton reduction, $`r_{\angle_m}(\mathbb{Z}_q^n) \ge (\lambda q^m)^{n - o(n)}`$ implies $`D_{m+1}(\mathrm{Eval}_{\mathbb{Z}_q^n}) \le \log_2(1/\lambda)\,n + o(n)`$.
- **van der Waerden & Hales–Jewett Parameters:** $`W(r, k)`$ denotes the colors-first interval van der Waerden number ($`r`$ colors, $`k`$-APs), $`W_c(k, r)`$ the length-first eventual cyclic threshold on $`\mathbb{Z}_M`$, and $`\kappa_{\mathrm{sym}}(t, r) < \mathrm{HJ}_{\mathrm{sym}}(t, r) \le \mathrm{HJ}(t, r)`$ the symmetric Hales–Jewett hierarchy on $`[t]^n`$.

---

## 60-Second Quickstart

```bash
git clone --depth 1 https://github.com/ysmouhib/branching-corners-asymptotic-hj.git
cd branching-corners-asymptotic-hj

# 1. Run standalone zero-float verifier (Python 3.10+ stdlib only, zero pip packages)
python3 verify_all.py

# 2. Run 10/10 positive + 1-byte negative tamper-rejection unit tests
python3 -m unittest discover -s tests -v

# 3. Build Init-only Lean 4.35.0 library & run dynamic Lean.collectAxioms audit
python3 lean/audit_lean_axioms.py
```

---

## 5-Tier Verification & Trust Architecture

| Layer | Gate | Guarantee |
| :--- | :--- | :--- |
| **Tier 0** | **AST & JSON Zero-Float Gate** | `verify_all.py` parses the Python AST of `verify_all.py` and `tests/test_verifier.py` to forbid `float` literals and `float(...)`, and parses all JSON files with `parse_float=reject_float_token`. |
| **Tier 1** | **Pure-Kernel Lean 4.35.0 (`BranchingCornersHJ`)** | 3 `Init`-only modules (`590` `.thmInfo` declarations: `85` constructive `[]`, `505` standard, `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0` custom axioms), dynamically audited via `Lean.collectAxioms`. |
| **Tier 2** | **SHA-256 & Pure-LF Manifest (`manifest.json`)** | Read-only default check verifying pure LF (`\n`), exact byte count, and SHA-256 digest of all 20 tracked files (`0` `.exists()` skip shims). |
| **Tier 3** | **Zero-Float Exact Rational Replay** | All Taylor/atanh log-exp brackets, global convex-duality `theta0` certificates, unconditional $K=60$ dyadic CDF expectations, finite-grid corner checks, 20,995-digit torus radical bases, and `HJ(3,r)` bounds recomputed from scratch in Python `int` and `fractions.Fraction`. |
| **Tier 4** | **1-Byte Tamper-Rejection Suite (`tests/test_verifier.py`)** | Sandboxed negative tests mutating single potentials, fractions, duality bounds, palette weights, cyclic colorings, and manifest digests, asserting deterministic rejection. |

See [`docs/BLUEPRINT.md`](./docs/BLUEPRINT.md) for the claim-to-artifact traceability matrix and Mermaid dependency graph, and [`docs/MILESTONES.md`](./docs/MILESTONES.md) for literature context and scope boundaries.

---

## References & Primary Literature

- **M. Christandl, O. Fawzi, H. Ta, J. Zuiddam (ITCS 2022):** *Larger Corner-Free Sets from Combinatorial Degenerations*, `arXiv:2111.08262`.
- **Z. Hunter (2022):** *Corner-free sets via the torus*, `arXiv:2209.10012`.
- **C. Elsholtz, Z. Hunter, L. Proske, L. Sauermann (2024):** *Improving Behrend's construction: Sets without arithmetic progressions in integers and over finite fields*, `arXiv:2406.12290`.
- **M. Jaber, Y. P. Liu, S. Lovett, A. Ostuni, M. Sawhney (2025):** *Quasipolynomial bounds for the corners theorem*, `arXiv:2504.07006`.
- **J. Fox, Z. Hunter (June 2026):** *Three-color van der Waerden numbers grow super-exponentially*, `arXiv:2606.02541`.
- **M. Campos, J. Fox, C. Schildkraut (Aug 2026):** *A new lower bound for two-color van der Waerden numbers*, `arXiv:2608.20824`.
- **OpenAI (`openai/math`, Family 160, Sept 2026):** Super-exponential lower bounds $W_r(k) > k^{10^{-5} k \lfloor \log_2 r \rfloor}$ for van der Waerden numbers.
- **J. D. Biggins (1977):** *Martingale convergence in the branching random walk*, J. Appl. Probab. 14(1), 25–37.
