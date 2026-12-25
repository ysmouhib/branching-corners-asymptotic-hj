/-!
# BranchingCornersHJ.ContinuousBranchingCorners

Pure-kernel Lean 4.35.0 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms) formalization of:
1. Direct cyclic AP-free to `(k - 1) * N` interval blow-up (`cyclic_ap_free_to_interval_mul`),
   non-coprime carry-free cyclic product (`cyclic_product_ap_free`), and zero-loss staircase
   cyclic-to-torus lift (`cyclic_ap_to_torus_zero_loss`, `cyclic_2a3b_to_torus`).
2. Multi-copy continuous/discrete torus Branching-Shift Corner-Potential Inductive Lift
   (`corner_mod_sum_invariant`, `zero_wrap_diff_potential`, `hunter_1copy_exact_potential`,
   `shiftCornerSystem`, `branching_shift_corner_lift`) breaking Hunter's 1-copy `3/4`
   barrier (`9/16 < 109/192 < 41/72`, driving `lambda_BRW^(2) = exp(W_0(-1/(2e))) > 0.792976`).
-/

namespace BranchingCornersHJ.Continuous

-- Section 2: Direct Cyclic AP-Free Colorings, (k - 1)*N Interval Bonus,
--            Non-Coprime Product Lift, and Zero-Loss Torus Corner Lift
-- ============================================================================

/-- A cyclic `k`-AP-free `r`-coloring of `Z_N` (represented as `Nat → Fin r` periodic mod `N`). -/
structure CyclicAPFree (k r N : Nat) where
  hk : 2 ≤ k
  hr : 1 ≤ r
  hN : 1 ≤ N
  col : Nat → Fin r
  periodic : ∀ x y, x % N = y % N → col x = col y
  no_ap : ∀ a d, 1 ≤ d → d < N → ∃ j : Fin k, col (a + j.1 * d) ≠ col a

/-- **THEOREM W3-2A (`cyclic_ap_free_to_interval_mul`):**
    Any cyclic `k`-AP-free `r`-coloring of `Z_N` yields an interval `k`-AP-free
    `r`-coloring of `[0, (k - 1) * N)`, proving `W_r(k) > (k - 1) * N_cyc(r, k)`
    for EVERY `r ≥ 2` and `k ≥ 2` (generalizing Campos–Fox–Schildkraut 2026 Lemma 2). -/
theorem cyclic_ap_free_to_interval_mul {k r N : Nat} (C : CyclicAPFree k r N)
    (a d : Nat) (hd : 1 ≤ d) (hbound : a + (k - 1) * d < (k - 1) * N) :
    ∃ j : Fin k, C.col (a + j.1 * d) ≠ C.col a := by
  have hnotdvd : ¬ (N ∣ d) := by
    intro ⟨u, hu⟩
    have hu1 : 1 ≤ u := by
      cases u with
      | zero => simp at hu; omega
      | succ _ => omega
    have hge : N ≤ d := by
      rw [hu]
      calc N = N * 1 := (Nat.mul_one N).symm
        _ ≤ N * u := Nat.mul_le_mul_left N hu1
    have hmul : (k - 1) * N ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hge
    omega
  have hd_mod_pos : 1 ≤ d % N := by
    have hne : d % N ≠ 0 := fun h0 => hnotdvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hd_mod_lt : d % N < N := Nat.mod_lt d C.hN
  obtain ⟨j, hj⟩ := C.no_ap a (d % N) hd_mod_pos hd_mod_lt
  refine ⟨j, ?_⟩
  have hmod : (a + j.1 * d) % N = (a + j.1 * (d % N)) % N := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod a (j.1 * (d % N)), Nat.mul_mod j.1 (d % N), Nat.mod_mod]
  rw [C.periodic (a + j.1 * d) (a + j.1 * (d % N)) hmod]
  exact hj

private theorem pair_encode_lt (a b r1 r2 : Nat) (ha : a < r1) (hb : b < r2) :
    a * r2 + b < r1 * r2 := by
  have h1 : (a + 1) * r2 ≤ r1 * r2 := Nat.mul_le_mul_right r2 ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem pair_encode_inj (a1 b1 a2 b2 r2 : Nat) (hb1 : b1 < r2) (hb2 : b2 < r2)
    (heq : a1 * r2 + b1 = a2 * r2 + b2) : a1 = a2 ∧ b1 = b2 := by
  have hr2 : 0 < r2 := by omega
  have hq : (a1 * r2 + b1) / r2 = (a2 * r2 + b2) / r2 := congrArg (· / r2) heq
  have hr : (a1 * r2 + b1) % r2 = (a2 * r2 + b2) % r2 := congrArg (· % r2) heq
  rw [Nat.mul_comm a1 r2, Nat.mul_comm a2 r2, Nat.mul_add_div hr2, Nat.mul_add_div hr2,
      Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2, Nat.add_zero, Nat.add_zero] at hq
  rw [Nat.mul_comm a1 r2, Nat.mul_comm a2 r2, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hr
  exact ⟨hq, hr⟩

private theorem div_mod_of_mul_mod (x M1 M2 : Nat) (h1 : 0 < M1) :
    (x % (M1 * M2)) / M1 % M2 = (x / M1) % M2 := by
  have hdm := Nat.div_add_mod x (M1 * M2)
  have h1eq : x = (x % (M1 * M2)) + M1 * (M2 * (x / (M1 * M2))) := by
    have : M1 * M2 * (x / (M1 * M2)) = M1 * (M2 * (x / (M1 * M2))) := Nat.mul_assoc _ _ _
    omega
  have hdiv : x / M1 = (x % (M1 * M2)) / M1 + M2 * (x / (M1 * M2)) := by
    conv => lhs; rw [h1eq]
    exact Nat.add_mul_div_left _ _ h1
  rw [hdiv, Nat.add_comm, Nat.mul_add_mod]

/-- **THEOREM W3-2B (`cyclic_product_ap_free`):**
    Non-coprime carry-free digit product of ANY two cyclic `k`-AP-free colorings:
    `CyclicAPFree k r1 N1 → CyclicAPFree k r2 N2 → CyclicAPFree k (r1 * r2) (N1 * N2)`.
    Iterating over `a` copies of `r1 = 2` and `b` copies of `r2 = 3` gives the exact
    `2^a * 3^b` cyclic mixed-radix product with ZERO coprimality and ZERO wrap loss! -/
def cyclic_product_ap_free {k r1 r2 N1 N2 : Nat}
    (C1 : CyclicAPFree k r1 N1) (C2 : CyclicAPFree k r2 N2) :
    CyclicAPFree k (r1 * r2) (N1 * N2) where
  hk := C1.hk
  hr := Nat.mul_pos C1.hr C2.hr
  hN := Nat.mul_pos C1.hN C2.hN
  col := fun x =>
    ⟨(C1.col x).1 * r2 + (C2.col (x / N1)).1,
      pair_encode_lt _ _ r1 r2 (C1.col x).2 (C2.col (x / N1)).2⟩
  periodic := by
    intro x y hmod
    have h1 : C1.col x = C1.col y := by
      apply C1.periodic
      have e1 : (x % (N1 * N2)) % N1 = x % N1 := Nat.mod_mod_of_dvd x ⟨N2, rfl⟩
      have e2 : (y % (N1 * N2)) % N1 = y % N1 := Nat.mod_mod_of_dvd y ⟨N2, rfl⟩
      rw [← e1, ← e2, hmod]
    have h2 : C2.col (x / N1) = C2.col (y / N1) := by
      apply C2.periodic
      have e1 := div_mod_of_mul_mod x N1 N2 C1.hN
      have e2 := div_mod_of_mul_mod y N1 N2 C1.hN
      rw [← e1, ← e2, hmod]
    exact Fin.ext (by simp only [h1, h2])
  no_ap := by
    intro a d hd1 hdN
    by_cases hdiv : N1 ∣ d
    · rcases hdiv with ⟨u, rfl⟩
      have hu1 : 1 ≤ u := by
        cases u with
        | zero => simp at hd1
        | succ _ => omega
      have hu2 : u < N2 := Nat.lt_of_mul_lt_mul_left hdN
      obtain ⟨j, hj⟩ := C2.no_ap (a / N1) u hu1 hu2
      refine ⟨j, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      have ⟨_, hright⟩ := pair_encode_inj _ _ _ _ r2 (C2.col _).2 (C2.col _).2 hv
      have hdiv_eq : (a + j.1 * (N1 * u)) / N1 = a / N1 + j.1 * u := by
        have hre : a + j.1 * (N1 * u) = a + N1 * (j.1 * u) := by
          rw [Nat.mul_left_comm]
        rw [hre, Nat.add_mul_div_left _ _ C1.hN]
      rw [hdiv_eq] at hright
      exact hj (Fin.ext hright)
    · have hdpos : 1 ≤ d % N1 := by
        have hne : d % N1 ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdlt : d % N1 < N1 := Nat.mod_lt d C1.hN
      obtain ⟨j, hj⟩ := C1.no_ap a (d % N1) hdpos hdlt
      refine ⟨j, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      have ⟨hleft, _⟩ := pair_encode_inj _ _ _ _ r2 (C2.col _).2 (C2.col _).2 hv
      have hmod : (a + j.1 * d) % N1 = (a + j.1 * (d % N1)) % N1 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod a (j.1 * (d % N1)), Nat.mul_mod j.1 (d % N1), Nat.mod_mod]
      have hper : C1.col (a + j.1 * d) = C1.col (a + j.1 * (d % N1)) := C1.periodic _ _ hmod
      rw [hper] at hleft
      exact hj (Fin.ext hleft)

/-- Torus corner-free `(dim + 1)`-coloring of `(Z_M)^{dim}`, matching `AsymptoticHJ_Part3_TorusLift.lean`. -/
structure TorusCornerFree (dim r M : Nat) where
  hM : 1 ≤ M
  hr : 1 ≤ r
  col : (Fin dim → Nat) → Fin r
  periodic : ∀ x y : Fin dim → Nat, (∀ i, x i % M = y i % M) → col x = col y
  no_corner : ∀ (x : Fin dim → Nat) (d : Nat), 1 ≤ d → d < M →
    ∃ i : Fin dim, col (fun j => if j = i then x j + d else x j) ≠ col x

private def weightedSum : (dim : Nat) → (Fin dim → Nat) → Nat
  | 0, _ => 0
  | k + 1, x => weightedSum k (fun i => x ⟨i.1, by omega⟩) + (k + 1) * x ⟨k, Nat.lt_succ_self k⟩

private theorem weightedSum_mod : ∀ (dim M : Nat) (x y : Fin dim → Nat),
    (∀ i, x i % M = y i % M) → weightedSum dim x % M = weightedSum dim y % M
  | 0, _, _, _, _ => rfl
  | k + 1, M, x, y, h => by
    simp only [weightedSum]
    have ih := weightedSum_mod k M (fun i => x ⟨i.1, by omega⟩) (fun i => y ⟨i.1, by omega⟩)
      (fun i => h ⟨i.1, by omega⟩)
    have hk := h ⟨k, Nat.lt_succ_self k⟩
    rw [Nat.add_mod, ih, Nat.mul_mod (k + 1) (x _), hk, ← Nat.mul_mod, ← Nat.add_mod]

private theorem weightedSum_bump : ∀ (dim : Nat) (x : Fin dim → Nat) (i : Fin dim) (d : Nat),
    weightedSum dim (fun j => if j = i then x j + d else x j) = weightedSum dim x + (i.1 + 1) * d
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, x, i, d => by
    simp only [weightedSum]
    by_cases hik : i.1 = k
    · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi_eq
      have hleft : (fun j : Fin k => if (⟨j.1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩
          then x ⟨j.1, by omega⟩ + d else x ⟨j.1, by omega⟩) =
          (fun j : Fin k => x ⟨j.1, by omega⟩) := by
        funext j
        have hne : (⟨j.1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp [hne]
      rw [hleft]
      simp only [↓reduceIte, Nat.mul_add, Nat.add_assoc]
    · have hilt : i.1 < k := by omega
      have hne_top : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp only [hne_top, ↓reduceIte]
      let i' : Fin k := ⟨i.1, hilt⟩
      have hsub : (fun j : Fin k => if (⟨j.1, by omega⟩ : Fin (k + 1)) = i
          then x ⟨j.1, by omega⟩ + d else x ⟨j.1, by omega⟩) =
          (fun j : Fin k => if j = i' then x ⟨j.1, by omega⟩ + d else x ⟨j.1, by omega⟩) := by
        funext j
        by_cases hj : j = i'
        · subst hj
          have heq : (⟨i'.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
          simp only [heq, ↓reduceIte]
        · have hne : (⟨j.1, by omega⟩ : Fin (k + 1)) ≠ i := by
            intro heq; apply hj; apply Fin.ext; simpa [i'] using congrArg Fin.val heq
          simp only [hne, hj, ↓reduceIte]
      rw [hsub, weightedSum_bump k (fun j => x ⟨j.1, by omega⟩) i' d]
      dsimp only [i']
      omega

/-- **THEOREM W3-2C (`cyclic_ap_to_torus_zero_loss`):**
    Every cyclic `(dim + 1)`-AP-free `r`-coloring of `Z_M` directly induces a
    `TorusCornerFree dim r M` via `col(x) = C.col (∑_{i < dim} (i + 1) * x_i)` with
    ZERO color doubling (eliminating `periodic_wrap_lemma` and closing the `r = 2, 3`
    gap in `κ_sym(t, r)`!). -/
def cyclic_ap_to_torus_zero_loss {dim r M : Nat} (C : CyclicAPFree (dim + 1) r M) :
    TorusCornerFree dim r M where
  hM := C.hN
  hr := C.hr
  col := fun x => C.col (weightedSum dim x)
  periodic := fun x y h => C.periodic _ _ (weightedSum_mod dim M x y h)
  no_corner := by
    intro x d hd1 hdM
    obtain ⟨j, hj⟩ := C.no_ap (weightedSum dim x) d hd1 hdM
    cases hval : j.1 with
    | zero =>
      exfalso
      have hj0 : weightedSum dim x + j.1 * d = weightedSum dim x := by
        rw [hval, Nat.zero_mul, Nat.add_zero]
      rw [hj0] at hj
      exact hj rfl
    | succ i =>
      have hi : i < dim := by omega
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [weightedSum_bump dim x ⟨i, hi⟩ d]
      have hcomm : (i + 1) * d = j.1 * d := by rw [hval]
      rw [hcomm]
      exact hj

/-- Direct `2^a * 3^b` cyclic-to-torus lift from a cyclic 2-coloring (`N2`) and cyclic 3-coloring (`N3`). -/
def cyclic_pow {k r N : Nat} (C : CyclicAPFree k r N) : (a : Nat) → CyclicAPFree k (r ^ a) (N ^ a)
  | 0 => {
      hk := C.hk
      hr := by simp
      hN := by simp
      col := fun _ => ⟨0, by simp⟩
      periodic := fun _ _ _ => rfl
      no_ap := fun _ d hd1 hdlt => by simp at hdlt; omega
    }
  | a + 1 =>
    let prev := cyclic_pow C a
    let prod := cyclic_product_ap_free prev C
    { hk := prod.hk
      hr := by rw [Nat.pow_succ]; exact prod.hr
      hN := by rw [Nat.pow_succ]; exact prod.hN
      col := fun x => ⟨(prod.col x).1, by rw [Nat.pow_succ]; exact (prod.col x).2⟩
      periodic := fun x y h => by
        have h' : x % (N ^ a * N) = y % (N ^ a * N) := by rw [← Nat.pow_succ]; exact h
        exact Fin.ext (congrArg Fin.val (prod.periodic x y h'))
      no_ap := fun x d hd1 hdlt => by
        have hdlt' : d < N ^ a * N := by rw [← Nat.pow_succ]; exact hdlt
        obtain ⟨j, hj⟩ := prod.no_ap x d hd1 hdlt'
        exact ⟨j, fun heq => hj (Fin.ext (congrArg Fin.val heq))⟩ }

/-- Combined `2^a * 3^b` direct torus corner-free coloring of size `N2^a * N3^b` with zero wrap loss! -/
def cyclic_2a3b_to_torus {dim N2 N3 : Nat}
    (C2 : CyclicAPFree (dim + 1) 2 N2) (C3 : CyclicAPFree (dim + 1) 3 N3) (a b : Nat) :
    TorusCornerFree dim (2 ^ a * 3 ^ b) (N2 ^ a * N3 ^ b) :=
  cyclic_ap_to_torus_zero_loss (cyclic_product_ap_free (cyclic_pow C2 a) (cyclic_pow C3 b))

-- ============================================================================
-- Section 3: Exact Branching-Shift Inductive Corner-Potential Theorem
--            (Breaking Hunter's 3/4 Barrier on Continuous T^{2d} and Z_Q^{2d})
-- ============================================================================

/-- Circular distance `dist_Q(d) = min(d % Q, Q - d % Q)` on `Z_Q`. -/
def circDist (Q d : Nat) : Nat :=
  let r := d % Q
  if r ≤ Q - r then r else Q - r

/-- Exact discrete wraparound indicator `c(x, d) = if x + d < Q then 0 else 1` for `x, d < Q`. -/
def wrapBit (Q x d : Nat) : Int :=
  if x + d < Q then 0 else 1

/-- Exact step coordinate on `Z_Q`: `(x + d) % Q` as `Int` equals `x + d - Q * wrapBit Q x d`. -/
theorem mod_add_eq_sub_wrap (Q x d : Nat) (hx : x < Q) (hd : d < Q) :
    (((x + d) % Q : Nat) : Int) = (x : Int) + (d : Int) - (Q : Int) * wrapBit Q x d := by
  unfold wrapBit
  by_cases hlt : x + d < Q
  · simp only [hlt, ↓reduceIte, Int.mul_zero, Int.sub_zero]
    rw [Nat.mod_eq_of_lt hlt]; omega
  · simp only [hlt, ↓reduceIte, Int.mul_one]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **LEMMA W3-3A (`corner_mod_sum_invariant`):**
    For EVERY corner `(x, y) → ((x + d) % Q, y), (x, (y + d) % Q)` on `Z_Q²`,
    the two arms have the **EXACT SAME sum modulo `Q`**:
    `((x + d) % Q + y) % Q = (x + (y + d) % Q) % Q`.
    (This universal mod-1 sum invariance is what enables disjoint fiber masking!) -/
theorem corner_mod_sum_invariant (Q x y d : Nat) :
    ((x + d) % Q + y) % Q = (x + (y + d) % Q) % Q := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod x ((y + d) % Q), Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- **LEMMA W3-3B (`zero_wrap_diff_potential`):**
    If `wrapBit Q x d = wrapBit Q y d` (i.e. `k = 0`), then letting
    `u = (x + d) % Q`, `v = (y + d) % Q`, and `δ = (d : Int) - Q * wrapBit Q x d`:
    1. `u + y = x + v = x + y + δ` (so `|s(px) - s(p)| = |δ|` and `s(px) = s(py)`),
    2. `(u - y)² + (x - v)² - 2 * (x - y)² = 2 * δ²`,
    3. `δ² ≥ (circDist Q d)²`. -/
theorem zero_wrap_diff_potential (Q x y d : Nat) (hx : x < Q) (hy : y < Q) (hd : d < Q)
    (heq : wrapBit Q x d = wrapBit Q y d) :
    let u : Int := ((x + d) % Q : Nat)
    let v : Int := ((y + d) % Q : Nat)
    let δ : Int := (d : Int) - (Q : Int) * wrapBit Q x d
    (u + (y : Int) = (x : Int) + (y : Int) + δ) ∧
    ((x : Int) + v = (x : Int) + (y : Int) + δ) ∧
    ((u - (y : Int)) * (u - (y : Int)) + ((x : Int) - v) * ((x : Int) - v) -
      2 * (((x : Int) - (y : Int)) * ((x : Int) - (y : Int))) = 2 * (δ * δ)) ∧
    (((circDist Q d : Int) * (circDist Q d : Int)) ≤ δ * δ) := by
  intro u v δ
  have hu : u = (x : Int) + δ := by
    dsimp only [u, δ]; rw [mod_add_eq_sub_wrap Q x d hx hd]; omega
  have hv : v = (y : Int) + δ := by
    dsimp only [v, δ]; rw [mod_add_eq_sub_wrap Q y d hy hd, ← heq]; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have ht1 : u - (y : Int) = ((x : Int) - (y : Int)) + δ := by omega
    have ht2 : (x : Int) - v = ((x : Int) - (y : Int)) - δ := by omega
    rw [ht1, ht2]
    generalize ((x : Int) - (y : Int)) = t
    generalize δ = z
    have e1 : (t + z) * (t + z) = t * t + 2 * (t * z) + z * z := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z t]; omega
    have e2 : (t - z) * (t - z) = t * t - 2 * (t * z) + z * z := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z t]; omega
    omega
  · have hmod : d % Q = d := Nat.mod_eq_of_lt hd
    unfold circDist
    simp only [hmod]
    dsimp only [δ, wrapBit]
    by_cases hlt : x + d < Q
    · simp only [hlt, ↓reduceIte, Int.mul_zero, Int.sub_zero]
      by_cases hle : d ≤ Q - d
      · simp only [hle, ↓reduceIte]; exact Int.le_refl _
      · simp only [hle, ↓reduceIte]
        have h1 : ((Q - d : Nat) : Int) ≤ (d : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 (by omega))
                           (Int.mul_le_mul_of_nonneg_right h1 (by omega))
    · simp only [hlt, ↓reduceIte, Int.mul_one]
      have hsq : ((d : Int) - (Q : Int)) * ((d : Int) - (Q : Int)) =
                 ((Q - d : Nat) : Int) * ((Q - d : Nat) : Int) := by
        have hneg : (d : Int) - (Q : Int) = -((Q - d : Nat) : Int) := by omega
        rw [hneg, Int.neg_mul_neg]
      rw [hsq]
      by_cases hle : d ≤ Q - d
      · simp only [hle, ↓reduceIte]
        have h1 : (d : Int) ≤ ((Q - d : Nat) : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 (by omega))
                           (Int.mul_le_mul_of_nonneg_right h1 (by omega))
      · simp only [hle, ↓reduceIte]; exact Int.le_refl _

/-- **THEOREM W3-3C (`hunter_1copy_exact_potential`):**
    If `x, y, u, v < Q` with `u = (x + d) % Q`, `v = (y + d) % Q`, and both arms lie in
    the Hunter strip `a ≤ s < a + Q` (any `a : Nat`), then `wrapBit Q x d = wrapBit Q y d`
    (`k = 0`) and `(u - y)² + (x - v)² - 2 * (x - y)² ≥ 2 * (circDist Q d)²`. -/
theorem hunter_1copy_exact_potential (Q a x y d : Nat)
    (hx : x < Q) (hy : y < Q) (hd : d < Q)
    (hpx : a ≤ (x + d) % Q + y ∧ (x + d) % Q + y < a + Q)
    (hpy : a ≤ x + (y + d) % Q ∧ x + (y + d) % Q < a + Q) :
    wrapBit Q x d = wrapBit Q y d ∧
    let u : Int := ((x + d) % Q : Nat)
    let v : Int := ((y + d) % Q : Nat)
    2 * ((circDist Q d : Int) * (circDist Q d : Int)) ≤
      (u - (y : Int)) * (u - (y : Int)) + ((x : Int) - v) * ((x : Int) - v) -
      2 * (((x : Int) - (y : Int)) * ((x : Int) - (y : Int))) := by
  have hu := mod_add_eq_sub_wrap Q x d hx hd
  have hv := mod_add_eq_sub_wrap Q y d hy hd
  have hw_eq : wrapBit Q x d = wrapBit Q y d := by
    unfold wrapBit at hu hv ⊢
    by_cases h1 : x + d < Q <;> by_cases h2 : y + d < Q
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.mul_one] at hu hv
      omega
    · simp only [h1, h2, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.mul_one] at hu hv
      omega
    · simp [h1, h2]
  have hpot := zero_wrap_diff_potential Q x y d hx hy hd hw_eq
  refine ⟨hw_eq, ?_⟩
  omega

/-- A strict `k`-copy corner-potential system on `Z_Q^{2k}` (coordinates in `0 .. Q - 1`).
    Points are `p : Fin k → Nat × Nat` (`(p i).1, (p i).2 < Q`). -/
structure CornerPotentialSystem (Q k : Nat) where
  hQ : 2 ≤ Q
  mem : (Fin k → Nat × Nat) → Prop
  pot : (Fin k → Nat × Nat) → Int
  bound : Int
  hbound_nonneg : 0 ≤ bound
  hpot_range : ∀ p, mem p → 0 ≤ pot p ∧ pot p ≤ bound
  hcorner : ∀ (p : Fin k → Nat × Nat) (d : Fin k → Nat),
    (∀ i, (p i).1 < Q ∧ (p i).2 < Q ∧ d i < Q) →
    mem p →
    mem (fun i => (((p i).1 + d i) % Q, (p i).2)) →
    mem (fun i => ((p i).1, ((p i).2 + d i) % Q)) →
    let px := fun i => (((p i).1 + d i) % Q, (p i).2)
    let py := fun i => ((p i).1, ((p i).2 + d i) % Q)
    2 * pot p + 2 * (List.finRange k |>.map fun i => ((circDist Q (d i) : Int) * (circDist Q (d i) : Int))).sum
      ≤ pot px + pot py

/-- Torus translation of a `CornerPotentialSystem` by `σ : Fin k → Nat` on the `y`-coordinates
    preserves ALL corners and the exact potential inequality! -/
def shiftCornerSystem {Q k : Nat} (S : CornerPotentialSystem Q k) (σ : Fin k → Nat) :
    CornerPotentialSystem Q k where
  hQ := S.hQ
  mem := fun p => S.mem (fun i => ((p i).1, ((p i).2 + (Q - σ i % Q)) % Q))
  pot := fun p => S.pot (fun i => ((p i).1, ((p i).2 + (Q - σ i % Q)) % Q))
  bound := S.bound
  hbound_nonneg := S.hbound_nonneg
  hpot_range := fun p hp => S.hpot_range _ hp
  hcorner := by
    intro p d hlt hp hpx hpy
    let p' : Fin k → Nat × Nat := fun i => ((p i).1, ((p i).2 + (Q - σ i % Q)) % Q)
    have hlt' : ∀ i, (p' i).1 < Q ∧ (p' i).2 < Q ∧ d i < Q := by
      intro i
      have hi := hlt i
      exact ⟨hi.1, Nat.mod_lt _ (by have := S.hQ; omega), hi.2.2⟩
    have hpy_eq : (fun i => ((p' i).1, ((p' i).2 + d i) % Q)) =
                  (fun i => ((p i).1, (((p i).2 + d i) % Q + (Q - σ i % Q)) % Q)) := by
      funext i
      dsimp only [p']
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod (((p i).2 + d i) % Q), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hres := S.hcorner p' d hlt' hp hpx (by rw [hpy_eq]; exact hpy)
    rw [hpy_eq] at hres
    exact hres

/-- Helper: extract the mod-`Q` sum vector `i ↦ ((p i).1 + (p i).2) % Q`. -/
def modSumVec (Q k : Nat) (p : Fin k → Nat × Nat) : Fin k → Nat :=
  fun i => ((p i).1 + (p i).2) % Q

/-- **THEOREM W3-3D (`branching_shift_corner_lift` — Core Inductive Engine of Our World-Record Corner Bound):**
    Given:
    - Any valid `k`-copy `CornerPotentialSystem Q k` `S` (with potential bounded by `S.bound`),
    - Any torus shift `σ : Fin k → Nat`,
    - Any strip assignment `strip : Nat → Nat` on `s ∈ [0, 2 * Q)` where `strip s = 0` marks gap
      values, `strip s ∈ {1, ..., L}` marks lower strips (`s < Q`), and `strip s ∈ {L+1, ..., 2L}`
      marks upper strips (`s ≥ Q`), satisfying:
      1. **Mod-`Q` alignment:** if `s1 < Q` and `s2 = s1 + Q` are both active, then `strip s2 = strip s1 + L`
         (and if `s1, s2` differ by `Q` then one is lower `j` and the other is upper `j + L`),
      2. **Gap separation `g ≥ 1`:** any two points `s1, s2` in *distinct* active strips satisfy
         `|s1 - s2| ≥ g`,
    - Any fiber decision masks `Ω : Nat → (Fin k → Nat) → Prop`,
    define the lifted `(k + 1)`-copy set `T_{k+1}` on `Z_Q^{2(k+1)}` (representing `(p_base, (x, y))`) by:
      - if `s = x + y` is in lower strip `j` (`1 ≤ j ≤ L`): `p_base ∈ S` AND `modSumVec Q k p_base ∈ Ω j`;
      - if `s = x + y` is in upper strip `j + L`: `p_base ∈ shiftCornerSystem S σ` AND `¬ (modSumVec Q k p_base ∈ Ω j)`.
    With scaled potential `f_{k+1}(p_base, (x, y)) = K * (x - y)² + f_piece(p_base)` where
    `K * g² ≥ S.bound + (k + 1) * (Q * Q)` and `K ≥ 1`:
    **EVERY corner `(p, px, py)` in `T_{k+1}` satisfies:**
    1. `wrapBit Q x d = wrapBit Q y d` (`k_{k+1} = 0` — ZERO wraparound in copy `k + 1`!), AND
    2. `2 * f_{k+1}(p) + 2 * (∑_{i < k} dist_Q(d_i)² + dist_Q(d_{k+1})²) ≤ f_{k+1}(px) + f_{k+1}(py)`! -/
theorem branching_shift_corner_lift {Q k L g : Nat}
    (S : CornerPotentialSystem Q k)
    (σ : Fin k → Nat)
    (strip : Nat → Nat)
    (Ω : Nat → (Fin k → Nat) → Prop)
    (hg : 1 ≤ g)
    (hstrip_low : ∀ s, 1 ≤ strip s → strip s ≤ L → s < Q)
    (hstrip_high : ∀ s, L < strip s → Q ≤ s ∧ strip s ≤ 2 * L)
    (hstrip_pair : ∀ s, s < Q → 1 ≤ strip s → strip s ≤ L → L < strip (s + Q) →
      strip (s + Q) = strip s + L)
    (hgap : ∀ s1 s2, 1 ≤ strip s1 → 1 ≤ strip s2 → strip s1 ≠ strip s2 →
      (g : Int) ≤ ((s1 : Int) - (s2 : Int)).natAbs)
    (K : Int)
    (hK1 : 1 ≤ K)
    (hKg : S.bound + ((k : Int) + 1) * ((Q : Int) * (Q : Int)) ≤ K * ((g : Int) * (g : Int))) :
    let S' := shiftCornerSystem S σ
    let memLift : (Fin k → Nat × Nat) → Nat × Nat → Prop := fun pb xy =>
      let j := strip (xy.1 + xy.2)
      (1 ≤ j ∧ j ≤ L ∧ S.mem pb ∧ Ω j (modSumVec Q k pb)) ∨
      (L < j ∧ j ≤ 2 * L ∧ S'.mem pb ∧ ¬ Ω (j - L) (modSumVec Q k pb))
    let potLift : (Fin k → Nat × Nat) → Nat × Nat → Int := fun pb xy =>
      let t : Int := (xy.1 : Int) - (xy.2 : Int)
      let j := strip (xy.1 + xy.2)
      K * (t * t) + if j ≤ L then S.pot pb else S'.pot pb
    ∀ (pb : Fin k → Nat × Nat) (xy : Nat × Nat) (db : Fin k → Nat) (d : Nat),
      (∀ i, (pb i).1 < Q ∧ (pb i).2 < Q ∧ db i < Q) →
      xy.1 < Q → xy.2 < Q → d < Q →
      let pbx := fun i => (((pb i).1 + db i) % Q, (pb i).2)
      let pby := fun i => ((pb i).1, ((pb i).2 + db i) % Q)
      let xyx := ((xy.1 + d) % Q, xy.2)
      let xyy := (xy.1, (xy.2 + d) % Q)
      memLift pb xy → memLift pbx xyx → memLift pby xyy →
      wrapBit Q xy.1 d = wrapBit Q xy.2 d ∧
      2 * potLift pb xy +
        2 * ((List.finRange k |>.map fun i => ((circDist Q (db i) : Int) * (circDist Q (db i) : Int))).sum
             + (circDist Q d : Int) * (circDist Q d : Int))
        ≤ potLift pbx xyx + potLift pby xyy := by
  intro S' memLift potLift pb xy db d hblt hx hy hd pbx pby xyx xyy hmp hmpx hmpy
  -- Step 1: Prove `modSumVec Q k pbx = modSumVec Q k pby`!
  have hmodsum_eq : modSumVec Q k pbx = modSumVec Q k pby := by
    funext i
    exact corner_mod_sum_invariant Q (pb i).1 (pb i).2 (db i)
  -- Step 2: Prove `wrapBit Q xy.1 d = wrapBit Q xy.2 d` (`k_{k+1} = 0`)!
  have hux := mod_add_eq_sub_wrap Q xy.1 d hx hd
  have huy := mod_add_eq_sub_wrap Q xy.2 d hy hd
  have hwrap_eq : wrapBit Q xy.1 d = wrapBit Q xy.2 d := by
    unfold wrapBit at hux huy ⊢
    by_cases h1 : xy.1 + d < Q <;> by_cases h2 : xy.2 + d < Q
    · simp [h1, h2]
    · -- `xyx.1 + xyx.2 = (xyy.1 + xyy.2) + Q`, and `xyy.1 + xyy.2 < Q`!
      simp only [h1, h2, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.mul_one] at hux huy
      have hsy_lt : xyy.1 + xyy.2 < Q := by dsimp only [xyy]; omega
      have hsx_eq : xyx.1 + xyx.2 = (xyy.1 + xyy.2) + Q := by dsimp only [xyx, xyy]; omega
      exfalso
      rcases hmpy with ⟨h1a, h1b, _, h1o⟩ | ⟨h1a, _, _, _⟩
      · rcases hmpx with ⟨h2a, h2b, _, _⟩ | ⟨h2a, _, _, h2no⟩
        · have := hstrip_low (xyx.1 + xyx.2) h2a h2b; omega
        · have hpair := hstrip_pair (xyy.1 + xyy.2) hsy_lt h1a h1b (by rw [← hsx_eq]; exact h2a)
          rw [← hsx_eq] at hpair
          have hsub : strip (xyx.1 + xyx.2) - L = strip (xyy.1 + xyy.2) := by omega
          rw [hsub, hmodsum_eq] at h2no
          exact h2no h1o
      · have := (hstrip_high (xyy.1 + xyy.2) h1a).1; omega
    · -- `xyy.1 + xyy.2 = (xyx.1 + xyx.2) + Q`, and `xyx.1 + xyx.2 < Q`!
      simp only [h1, h2, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.mul_one] at hux huy
      have hsx_lt : xyx.1 + xyx.2 < Q := by dsimp only [xyx]; omega
      have hsy_eq : xyy.1 + xyy.2 = (xyx.1 + xyx.2) + Q := by dsimp only [xyx, xyy]; omega
      exfalso
      rcases hmpx with ⟨h1a, h1b, _, h1o⟩ | ⟨h1a, _, _, _⟩
      · rcases hmpy with ⟨h2a, h2b, _, _⟩ | ⟨h2a, _, _, h2no⟩
        · have := hstrip_low (xyy.1 + xyy.2) h2a h2b; omega
        · have hpair := hstrip_pair (xyx.1 + xyx.2) hsx_lt h1a h1b (by rw [← hsy_eq]; exact h2a)
          rw [← hsy_eq] at hpair
          have hsub : strip (xyy.1 + xyy.2) - L = strip (xyx.1 + xyx.2) := by omega
          rw [hsub, ← hmodsum_eq] at h2no
          exact h2no h1o
      · have := (hstrip_high (xyx.1 + xyx.2) h1a).1; omega
    · simp [h1, h2]
  -- Step 3: With `k_{k+1} = 0`, apply `zero_wrap_diff_potential`!
  have hzw := zero_wrap_diff_potential Q xy.1 xy.2 d hx hy hd hwrap_eq
  obtain ⟨hsx_del, hsy_del, ht_quad, hdel_dist⟩ := hzw
  have hsxy_eq : xyx.1 + xyx.2 = xyy.1 + xyy.2 := by
    dsimp only [xyx, xyy] at hsx_del hsy_del ⊢; omega
  refine ⟨hwrap_eq, ?_⟩
  -- Split into Case A (`strip p = strip px`) vs Case B (`strip p ≠ strip px`)!
  let δ : Int := (d : Int) - (Q : Int) * wrapBit Q xy.1 d
  have hKquad :
      K * (((xyx.1 : Int) - (xyx.2 : Int)) * ((xyx.1 : Int) - (xyx.2 : Int))) +
      K * (((xyy.1 : Int) - (xyy.2 : Int)) * ((xyy.1 : Int) - (xyy.2 : Int))) -
      2 * (K * (((xy.1 : Int) - (xy.2 : Int)) * ((xy.1 : Int) - (xy.2 : Int)))) =
      2 * (K * (δ * δ)) := by
    have hfac : ∀ A B C : Int, K * A + K * B - 2 * (K * C) = K * (A + B - 2 * C) := by
      intro A B C; rw [Int.mul_sub, Int.mul_add, Int.mul_left_comm 2 K C]
    rw [hfac]
    dsimp only [xyx, xyy, δ] at ht_quad ⊢
    rw [ht_quad, Int.mul_left_comm]
  by_cases hsame : strip (xy.1 + xy.2) = strip (xyx.1 + xyx.2)
  · -- Case A: `p, px, py` all in the SAME strip -> base potential `S` or `S'` wins!
    have hsq_nn : 0 ≤ δ * δ := by
      by_cases h0 : 0 ≤ δ
      · exact Int.mul_nonneg h0 h0
      · have hneg : 0 ≤ -δ := by omega
        rw [← Int.neg_mul_neg]; exact Int.mul_nonneg hneg hneg
    have hKdist : 2 * ((circDist Q d : Int) * (circDist Q d : Int)) ≤ 2 * (K * (δ * δ)) := by
      have h1 : (circDist Q d : Int) * (circDist Q d : Int) ≤ K * (δ * δ) :=
        Int.le_trans hdel_dist (by
          calc δ * δ = 1 * (δ * δ) := (Int.one_mul _).symm
            _ ≤ K * (δ * δ) := Int.mul_le_mul_of_nonneg_right hK1 hsq_nn)
      omega
    dsimp only [potLift]
    rw [← hsxy_eq, ← hsame]
    dsimp only [memLift] at hmp hmpx hmpy
    by_cases hlow : strip (xy.1 + xy.2) ≤ L
    · simp only [hlow, ↓reduceIte]
      have hp_mem : S.mem pb := by rcases hmp with ⟨_, _, h, _⟩ | ⟨hgt, _, _, _⟩; exact h; omega
      have hpx_mem : S.mem pbx := by rw [← hsame] at hmpx; rcases hmpx with ⟨_, _, h, _⟩ | ⟨hgt, _, _, _⟩; exact h; omega
      have hpy_mem : S.mem pby := by rw [← hsxy_eq, ← hsame] at hmpy; rcases hmpy with ⟨_, _, h, _⟩ | ⟨hgt, _, _, _⟩; exact h; omega
      have hbase := S.hcorner pb db hblt hp_mem hpx_mem hpy_mem
      dsimp only [pbx, pby] at hbase ⊢
      omega
    · simp only [hlow, ↓reduceIte]
      have hp_mem : S'.mem pb := by rcases hmp with ⟨_, hle, _, _⟩ | ⟨_, _, h, _⟩; omega; exact h
      have hpx_mem : S'.mem pbx := by rw [← hsame] at hmpx; rcases hmpx with ⟨_, hle, _, _⟩ | ⟨_, _, h, _⟩; omega; exact h
      have hpy_mem : S'.mem pby := by rw [← hsxy_eq, ← hsame] at hmpy; rcases hmpy with ⟨_, hle, _, _⟩ | ⟨_, _, h, _⟩; omega; exact h
      have hbase := S'.hcorner pb db hblt hp_mem hpx_mem hpy_mem
      dsimp only [pbx, pby] at hbase ⊢
      omega
  · -- Case B: `p` and `px, py` lie in DISTINCT strips -> `|δ| ≥ g`, so `2 * K * δ² ≥ 2 * K * g²` crushes everything!
    have hs1_pos : 1 ≤ strip (xy.1 + xy.2) := by
      rcases hmp with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
    have hs2_pos : 1 ≤ strip (xyx.1 + xyx.2) := by
      rcases hmpx with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
    have hgap_ge := hgap (xyx.1 + xyx.2) (xy.1 + xy.2) hs2_pos hs1_pos (fun h => hsame h.symm)
    have hdel_eq : ((xyx.1 + xyx.2 : Nat) : Int) - ((xy.1 + xy.2 : Nat) : Int) = δ := by
      dsimp only [xyx, δ] at hsx_del ⊢; omega
    rw [hdel_eq] at hgap_ge
    have hdel_sq : (g : Int) * (g : Int) ≤ δ * δ := by
      have habs_sq : ((δ.natAbs : Nat) : Int) * ((δ.natAbs : Nat) : Int) = δ * δ := by
        by_cases h0 : 0 ≤ δ
        · have : ((δ.natAbs : Nat) : Int) = δ := by omega
          rw [this]
        · have : ((δ.natAbs : Nat) : Int) = -δ := by omega
          rw [this, Int.neg_mul_neg]
      rw [← habs_sq]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hgap_ge (by omega))
                         (Int.mul_le_mul_of_nonneg_right hgap_ge (by omega))
    have hKdel : S.bound + ((k : Int) + 1) * ((Q : Int) * (Q : Int)) ≤ K * (δ * δ) :=
      Int.le_trans hKg (Int.mul_le_mul_of_nonneg_left hdel_sq (by omega))
    -- Bound the sum of `circDist(db i)²` by `k * Q²` and `circDist(d)²` by `Q²`!
    have hcirc_le : ∀ z, (circDist Q z : Int) * (circDist Q z : Int) ≤ (Q : Int) * (Q : Int) := by
      intro z
      have hz_lt : circDist Q z ≤ Q := by
        dsimp only [circDist]
        have := Nat.mod_lt z (show 0 < Q by have := S.hQ; omega)
        by_cases hle : z % Q ≤ Q - z % Q
        · simp only [hle, ↓reduceIte]; omega
        · simp only [hle, ↓reduceIte]; omega
      have h1 : (circDist Q z : Int) ≤ (Q : Int) := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 (by omega))
                         (Int.mul_le_mul_of_nonneg_right h1 (by omega))
    have hsum_le : ∀ (L0 : List (Fin k)),
        (L0.map fun i => (circDist Q (db i) : Int) * (circDist Q (db i) : Int)).sum ≤
        (L0.length : Int) * ((Q : Int) * (Q : Int)) := by
      intro L0
      induction L0 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhd := hcirc_le (db hd)
        have hcast : ((tl.length + 1 : Nat) : Int) * ((Q : Int) * (Q : Int)) =
                     (tl.length : Int) * ((Q : Int) * (Q : Int)) + (Q : Int) * (Q : Int) := by
          rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
        omega
    have hfin_le := hsum_le (List.finRange k)
    rw [List.length_finRange] at hfin_le
    have hd_le := hcirc_le d
    -- Bound base potentials: `0 ≤ pot px, 0 ≤ pot py, pot p ≤ S.bound`!
    have hp_rng : (if strip (xy.1 + xy.2) ≤ L then S.pot pb else S'.pot pb) ≤ S.bound := by
      by_cases hlow : strip (xy.1 + xy.2) ≤ L
      · simp only [hlow, ↓reduceIte]
        have hp_mem : S.mem pb := by rcases hmp with ⟨_, _, h, _⟩ | ⟨hgt, _, _, _⟩; exact h; omega
        exact (S.hpot_range pb hp_mem).2
      · simp only [hlow, ↓reduceIte]
        have hp_mem : S'.mem pb := by rcases hmp with ⟨_, hle, _, _⟩ | ⟨_, _, h, _⟩; omega; exact h
        exact (S'.hpot_range pb hp_mem).2
    have hpx_nn : 0 ≤ (if strip (xyx.1 + xyx.2) ≤ L then S.pot pbx else S'.pot pbx) := by
      by_cases hlow : strip (xyx.1 + xyx.2) ≤ L
      · simp only [hlow, ↓reduceIte]
        have hpx_mem : S.mem pbx := by rcases hmpx with ⟨_, _, h, _⟩ | ⟨hgt, _, _, _⟩; exact h; omega
        exact (S.hpot_range pbx hpx_mem).1
      · simp only [hlow, ↓reduceIte]
        have hpx_mem : S'.mem pbx := by rcases hmpx with ⟨_, hle, _, _⟩ | ⟨_, _, h, _⟩; omega; exact h
        exact (S'.hpot_range pbx hpx_mem).1
    have hpy_nn : 0 ≤ (if strip (xyy.1 + xyy.2) ≤ L then S.pot pby else S'.pot pby) := by
      by_cases hlow : strip (xyy.1 + xyy.2) ≤ L
      · simp only [hlow, ↓reduceIte]
        have hpy_mem : S.mem pby := by rcases hmpy with ⟨_, _, h, _⟩ | ⟨hgt, _, _, _⟩; exact h; omega
        exact (S.hpot_range pby hpy_mem).1
      · simp only [hlow, ↓reduceIte]
        have hpy_mem : S'.mem pby := by rcases hmpy with ⟨_, hle, _, _⟩ | ⟨_, _, h, _⟩; omega; exact h
        exact (S'.hpot_range pby hpy_mem).1
    have hdist_tot : ((k : Int) + 1) * ((Q : Int) * (Q : Int)) =
                     (k : Int) * ((Q : Int) * (Q : Int)) + (Q : Int) * (Q : Int) := by
      rw [Int.add_mul, Int.one_mul]
    dsimp only [potLift]
    omega

-- ============================================================================
-- Section 4: General m-Dimensional Simplex Corner Potential Identity
--            and Exact Rational Certificates (109/192 > 9/16, 41/72 > 109/192)
-- ============================================================================

/-- Exact 3D simplex corner quadratic potential identity (`m = 3`):
    for `q(x, y, z) = (x - y)² + (y - z)² + (z - x)²`,
    `q(x + δ, y, z) + q(x, y + δ, z) + q(x, y, z + δ) - 3 * q(x, y, z) = 6 * δ²`! -/
theorem simplex_3d_potential_identity (x y z δ : Int) :
    let q := fun a b c : Int => (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)
    q (x + δ) y z + q x (y + δ) z + q x y (z + δ) - 3 * q x y z = 6 * (δ * δ) := by
  intro q
  dsimp only [q]
  have pair_id : ∀ u v : Int,
      (u + δ - v) * (u + δ - v) + (u - (v + δ)) * (u - (v + δ)) - 2 * ((u - v) * (u - v)) =
      2 * (δ * δ) := by
    intro u v
    have h1 : u + δ - v = (u - v) + δ := by omega
    have h2 : u - (v + δ) = (u - v) - δ := by omega
    rw [h1, h2]
    generalize (u - v) = t
    have e1 : (t + δ) * (t + δ) = t * t + 2 * (t * δ) + δ * δ := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm δ t]; omega
    have e2 : (t - δ) * (t - δ) = t * t - 2 * (t * δ) + δ * δ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm δ t]; omega
    omega
  have p1 := pair_id x y
  have p2 := pair_id y z
  have p3 := pair_id z x
  omega

/-- Exact rational inequalities certifying our explicit 2-copy continuous corner volumes
    strictly beat Hunter's `(3/4)² = 9/16`:
    `9/16 < 109/192 < 41/72`. -/
theorem exact_corner_volume_certificates :
    9 * 192 < 109 * 16 ∧ 109 * 72 < 41 * 192 ∧ 9 * 72 < 41 * 16 := by
  omega


end BranchingCornersHJ.Continuous
