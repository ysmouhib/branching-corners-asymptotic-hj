# Research Scope, Progression & Referee Filtering Notes

1. **1-Copy vs. Multi-Copy / Multi-Branch Progression:**
   - 1-copy continuous torus strips (Hunter 2022, `arXiv:2209.10012`) and 1-copy even-modulus sets $(\mathbb{Z}_{2h})^D$ are locked at density $\le 1 - 2^{-D}$ (`3/4` for $D=2$).
   - 1-copy odd moduli escape to $(3M^2 + 1)/4$ in 2D (`7/9 = 0.7778` on $\mathbb{F}_3^2$) and $24/27, 78/81, 3^D - D - 1$ in $D \ge 3$.
   - Multi-copy continuous branching shifts break `3/4` uniformly for integer corners $`[N]^2`$ (`0.792977 > 3/4`), while discrete multi-branch Galton–Watson lifts push finite-group capacities strictly higher (`3.45324^n` on $`\mathbb{F}_2^n`$, `7.39849^n` on $`\mathbb{F}_3^n`$, and $`> 0.792978\,q^2`$ for every finite $`q \ge 2`$). Note that because discrete potential height $`M_q`$ grows exponentially with $`q`$ across step-1 boundary wraps, continuous $`\lambda_{\mathrm{BRW}}^{(2)}`$ remains the state of the art for integer corners $`[N]^2`$ (where $`q = 2^{\Theta(\sqrt{\log N})}`$), whereas discrete multi-branch kernels dominate all fixed finite abelian groups $`\mathbb{Z}_q^n`$.
2. **Strict Self-Containment Filter:**
   - Every theorem promoted in this repository is 100% self-contained in `Init`-only Lean 4.35.0 and exact zero-float `int`/`Fraction` arithmetic, without unformalized modifications to internal lemmas of external preprints.
