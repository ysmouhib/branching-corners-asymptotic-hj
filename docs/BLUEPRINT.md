# Formal Blueprint & Claim-to-Artifact Traceability (`branching-corners-asymptotic-hj`)

```mermaid
flowchart TD
  A["corner_mod_sum_invariant &amp; zero_wrap_diff_potential"] --> B["branching_shift_corner_lift (Continuous 2-Copy &amp; BRW > 0.792976)"]
  C["simplex_arm_mod_sum_invariant"] --> D["multi_branch_simplex_lift (General B-Branch Discrete Lift)"]
  E["universal_simplex_corner_2branch_kernel (T_pair + E, m >= 3)"] --> D
  F["universal_2d_corner_2branch_kernel (g = (x-y)^2, q >= 2)"] --> D
  G["z2_4_3branch_kernel_valid &amp; z3_3 / z2_6 Kernels"] --> D
  D --> H["simplex_level_set_corner_free (Exact Corner-Free Slices &amp; NOF Eval)"]
  I["even_modulus_all_dim_coset_obstruction (<= 1 - 2^{-D})"] --> J["1-Copy Odd-vs-Even Dichotomy (S_odd, F_3^3 24/27, F_3^4 78/81)"]
  K["cyclic_ap_to_torus_zero_loss &amp; torus_palette_blowup_lift"] --> L["Zero-Loss r=2,3 kappa_sym &amp; Palette Bases r=2..20"]
```

## Claim-to-Artifact Ledger

| Mathematical Claim | Lean 4.35.0 Theorem (`lean/BranchingCornersHJ/`) | Zero-Float Certificate (`certificates/`) | Standalone Verifier Function | Tier |
| :--- | :--- | :--- | :--- | :--- |
| Continuous multi-copy branching-shift lift & explicit `9/16 < 109/192 < 41/72` (`lambda_BRW^(2) > 0.792976`) | `ContinuousBranchingCorners.lean`: `corner_mod_sum_invariant`, `branching_shift_corner_lift`, `exact_corner_volume_certificates` | `CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json` | `verify_brw_corners_certificate` | Tier 1 + Tier 3 |
| Universal $m$-simplex 2-branch kernel (`\|T_pair\|/q^m > 1 - 2^{-(m-1)}`, $m \ge 3, q \ge 2$) | `DiscreteMultiBranchKernels.lean`: `universal_simplex_corner_2branch_kernel`, `multi_branch_simplex_lift`, `simplex_level_set_corner_free` | `CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json` | `verify_brw_corners_certificate` | Tier 1 + Tier 3 |
| Universal 2D discrete 2-branch kernel ($g(x,y)=(x-y)^2$, $\mathbb{F}_3^n \ge 7.39848^{n-o(n)}$, all $q \ge 2 > 0.792978 q^2$) | `DiscreteMultiBranchKernels.lean`: `universal_2d_corner_2branch_kernel` | `CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json` | `verify_brw_corners_certificate` | Tier 1 + Tier 3 |
| $\mathbb{F}_2^n \times \mathbb{F}_2^n$ 3-branch record ($3.45324^{n-o(n)} > 39^{n/3}$, unconditional $2K=120$ exact dyadic CDF, $D_3 \le 0.21206 n$) | `DiscreteMultiBranchKernels.lean`: `z2_4_3branch_kernel_valid`, `wave4_record_comparisons` | `CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json` | `verify_brw_corners_certificate` | Tier 1 + Tier 3 |
| 3D specialized records on $\mathbb{F}_3^{3n}$ ($24.28915^n$) & $\mathbb{F}_2^{3n}$ ($7.35732^n$) | `DiscreteMultiBranchKernels.lean`: `z3_3_3d_2branch_kernel_valid`, `z2_6_3d_2branch_kernel_valid` | `CERT_CONTINUOUS_AND_DISCRETE_BRW_CORNERS.json` | `verify_brw_corners_certificate` | Tier 1 + Tier 3 |
| 1-copy odd-vs-even modular corner dichotomy ($\le 1 - 2^{-D}$ even ceiling vs $(3M^2+1)/4$, $24/27$, $78/81$, $3^D-D-1$) | `ModularAndTorusAdvances.lean`: `even_modulus_all_dim_coset_obstruction`, `odd_modulus_corner_strict_potential`, `f3_3d_24_of_27_strict_potential`, `f3_4d_78_of_81_strict_potential` | `CERT_ODD_MODULUS_CORNER_POTENTIALS.json` | `verify_odd_modulus_potentials` | Tier 1 + Tier 3 |
| Zero-loss staircase cyclic-to-torus lift ($r=2,3$ gap closure) & carry-immune palette blow-up bases ($r=2..20$) | `ContinuousBranchingCorners.lean`: `cyclic_ap_to_torus_zero_loss`, `cyclic_2a3b_to_torus`; `ModularAndTorusAdvances.lean`: `torus_palette_blowup_lift`, `palette_blowup_dim_pad`, `fhCol35_is_cyclic_5ap_free` | `CERT_TORUS_PALETTE_BASES_R2_TO_R20.json`, `CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json` | `verify_torus_palette_certificate`, `verify_bridges_and_hj3r` | Tier 1 + Tier 3 |
| Stein–Lovász cyclic 3-AP covering, half-height symmetric Shelah, any-dim mod-$`3N`$ zero-wrap & $`\mathrm{HJ}(3,r)`$ Jensen law | `ModularAndTorusAdvances.lean`: `interval_no3ap_embeds_cyclic_odd`, `stein_lovasz_greedy_translate_step`, `symmetric_profile_determined_by_prefix_counts`, `no_wrap_mod_3N_any_dim`, `balancedPairs_exact_identity`, `hj35_and_hj36_v2_polished_records` | `CERT_CYCLIC_TORUS_BRIDGES_AND_HJ3R.json` | `verify_bridges_and_hj3r` | Tier 1 + Tier 3 |
