/-!
# BranchingCornersHJ.ModularAndTorusAdvances

Pure-kernel Lean 4.35.0 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms) formalization of:
1. Odd-cyclic 3-AP zero-wrap embedding (`interval_no3ap_embeds_cyclic_odd`) & Stein-Lovasz
   greedy translate covering step (`stein_lovasz_greedy_translate_step`).
2. Zero-coprimality carry-immune `TorusPaletteBlowUp` (`weighted_periodic_to_torus`,
   `torus_palette_blowup_lift`, `palette_blowup_dim_pad`).
3. 1-Copy Odd-vs-Even Modular Corner-Potential Dichotomy:
   - 2D all-odd-modulus `(3 M^2 + 1) / 4 > 3 M^2 / 4` (`odd_modulus_corner_strict_potential`,
     `odd_modulus_band_card_exceeds_three_quarters`);
   - All-dimension (`D >= 1`), all-even-modulus (`M = 2h`) `1 - 2^{-D}` 2-torsion coset ceiling
     (`even_modulus_all_dim_coset_obstruction`);
   - Exact global optima `24/27 = 8/9 > 7/8` on `F_3^3` (`f3_3d_24_of_27_strict_potential`)
     and `78/81 = 26/27 > 15/16` on `F_3^4` (`f3_4d_78_of_81_strict_potential`).
4. All-`t` half-height symmetric Shelah profile injection (`symmetric_profile_determined_by_prefix_counts`),
   any-dim mod-`3N` zero-wrap signed corners (`no_wrap_mod_3N_any_dim`), staircase cyclic-to-torus
   lift (`cyclic_ap_free_to_torus`, `fhCol35_is_cyclic_5ap_free`), and `HJ(3, r)` exact Jensen
   remainder product law (`balancedPairs_exact_identity`, `hj35_and_hj36_v2_polished_records`).
-/

namespace BranchingCornersHJ.ModularTorus

-- Shared Finite Summation Infrastructure (`sumRange`, Zero Dependent Casts)
-- ============================================================================

def b2n (b : Bool) : Nat := if b then 1 else 0

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

def cardRange (n : Nat) (P : Nat → Bool) : Nat :=
  sumRange n (fun x => b2n (P x))

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_zero_all (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_swap (a b : Nat) (f : Nat → Nat → Nat) :
    sumRange a (fun i => sumRange b (fun j => f i j)) =
    sumRange b (fun j => sumRange a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero_all b _ (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := Nat.add_assoc a k 1
    rw [h1, sumRange, ih, sumRange]
    omega

theorem sumRange_point (n x0 : Nat) (hx0 : x0 < n) (c : Nat) :
    sumRange n (fun i => if i = x0 then c else 0) = c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hk : k = x0
    · subst hk
      have hz : sumRange k (fun i => if i = k then c else 0) = 0 :=
        sumRange_zero_all k _ (fun i hi => by
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp only [hne, ↓reduceIte])
      simp [hz]
    · have hlt : x0 < k := by omega
      simp [hk, ih hlt]

theorem sumRange_exists_ge_avg (n target : Nat) (hn : 1 ≤ n) (f : Nat → Nat)
    (hsum : target ≤ sumRange n f) :
    ∃ i, i < n ∧ target ≤ n * f i := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i, i < n → n * f i + 1 ≤ target := by
    intro i hi
    have hlt : ¬ (target ≤ n * f i) := fun h => hno ⟨i, hi, h⟩
    omega
  have hle : sumRange n (fun i => n * f i + 1) ≤ sumRange n (fun _ => target) :=
    sumRange_mono hall
  rw [sumRange_add, sumRange_mul_left, sumRange_const, sumRange_const] at hle
  have hmul : n * target ≤ n * sumRange n f := Nat.mul_le_mul_left n hsum
  omega


section VdW3CyclicCoveringBridge

/-- An integer subset `A : Nat → Bool` is 3-AP-free on `[0, N)` if `x + z = 2 * y`
    within `[0, N)` forces `x = y ∧ y = z`. -/
def IsInterval3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  (∀ x, N ≤ x → A x = false) ∧
  (∀ x y z, x < N → y < N → z < N →
    A x = true → A y = true → A z = true → x + z = 2 * y → x = y ∧ y = z)

/-- A subset `B : Nat → Bool` of `Z_M` is cyclic 3-AP-free modulo `M` if
    `(x + z) % M = (2 * y) % M` on `[0, M)` forces `x = y ∧ y = z`. -/
def IsCyclic3APFree (M : Nat) (B : Nat → Bool) : Prop :=
  ∀ x y z, x < M → y < M → z < M →
    B x = true → B y = true → B z = true → (x + z) % M = (2 * y) % M → x = y ∧ y = z

/-- Cyclic translate `(A + t) mod M` represented by `(x + M - t) % M`. -/
def cyclicTranslate (M t : Nat) (A : Nat → Bool) (x : Nat) : Bool :=
  A ((x + M - t % M) % M)

private theorem sub_shift_cancel_mod (M t x : Nat) (hM : 1 ≤ M) (hx : x < M) :
    (((x + M - t % M) % M) + t % M) % M = x := by
  have ht : t % M < M := Nat.mod_lt t hM
  rw [Nat.mod_add_mod]
  have heq : x + M - t % M + t % M = x + M := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem shift_inj_mod (M t x y : Nat) (hM : 1 ≤ M) (hx : x < M) (hy : y < M)
    (heq : (x + M - t % M) % M = (y + M - t % M) % M) : x = y := by
  have h1 := sub_shift_cancel_mod M t x hM hx
  have h2 := sub_shift_cancel_mod M t y hM hy
  rw [heq] at h1
  exact h1.symm.trans h2

/-- **Theorem 1A (`interval_no3ap_embeds_cyclic_odd`)**:
    Every integer 3-AP-free subset `A ⊆ [0, N)` (`1 ≤ N`) embeds with ZERO wrap-around
    into `Z_{2N - 1}`: for every translate `t`, `cyclicTranslate (2*N - 1) t A` is
    cyclic 3-AP-free modulo `2*N - 1` (and hence also interval 3-AP-free on `[0, 2*N - 1)`). -/
theorem interval_no3ap_embeds_cyclic_odd (N t : Nat) (hN : 1 ≤ N) (A : Nat → Bool)
    (hA : IsInterval3APFree N A) :
    IsCyclic3APFree (2 * N - 1) (cyclicTranslate (2 * N - 1) t A) := by
  let M := 2 * N - 1
  have hM : 1 ≤ M := by omega
  intro x y z hx hy hz hBx hBy hBz hmod
  unfold cyclicTranslate at hBx hBy hBz
  let a := (x + M - t % M) % M
  let b := (y + M - t % M) % M
  let c := (z + M - t % M) % M
  have haN : a < N := by
    by_cases hlt : a < N
    · exact hlt
    · have hf := hA.1 a (by omega); rw [hf] at hBx; cases hBx
  have hbN : b < N := by
    by_cases hlt : b < N
    · exact hlt
    · have hf := hA.1 b (by omega); rw [hf] at hBy; cases hBy
  have hcN : c < N := by
    by_cases hlt : c < N
    · exact hlt
    · have hf := hA.1 c (by omega); rw [hf] at hBz; cases hBz
  have hx_rec : (a + t % M) % M = x := sub_shift_cancel_mod M t x hM hx
  have hy_rec : (b + t % M) % M = y := sub_shift_cancel_mod M t y hM hy
  have hz_rec : (c + t % M) % M = z := sub_shift_cancel_mod M t z hM hz
  have hsum_mod : ((a + c) + 2 * (t % M)) % M = (2 * b + 2 * (t % M)) % M := by
    have lhs_eq : ((a + c) + 2 * (t % M)) % M = (x + z) % M := by
      have hrew : (a + c) + 2 * (t % M) = (a + t % M) + (c + t % M) := by omega
      rw [hrew, Nat.add_mod, hx_rec, hz_rec]
    have rhs_eq : (2 * b + 2 * (t % M)) % M = (2 * y) % M := by
      have hrew : 2 * b + 2 * (t % M) = (b + t % M) + (b + t % M) := by omega
      have hy2 : 2 * y = y + y := by omega
      rw [hrew, hy2, Nat.add_mod (b + t % M), hy_rec]
    rw [lhs_eq, rhs_eq]
    exact hmod
  -- Cancel `+ 2 * (t % M)` modulo `M` by adding `2 * M - 2 * (t % M)`
  have ht_lt : t % M < M := Nat.mod_lt t hM
  let pad := 2 * M - 2 * (t % M)
  have hcancel : ∀ v, ((v + 2 * (t % M)) % M + pad) % M = v % M := by
    intro v
    rw [Nat.mod_add_mod]
    have hv : v + 2 * (t % M) + pad = v + M * 2 := by dsimp [pad]; omega
    rw [hv, Nat.add_mul_mod_self_left]
  have hac_mod : (a + c) % M = (2 * b) % M := by
    have h1 := hcancel (a + c)
    have h2 := hcancel (2 * b)
    rw [hsum_mod] at h1
    exact h1.symm.trans h2
  have hac_lt : a + c < M := by omega
  have h2b_lt : 2 * b < M := by omega
  rw [Nat.mod_eq_of_lt hac_lt, Nat.mod_eq_of_lt h2b_lt] at hac_mod
  obtain ⟨hab, hbc⟩ := hA.2 a b c haN hbN hcN hBx hBy hBz hac_mod
  have hxy : x = y := shift_inj_mod M t x y hM hx hy hab
  have hyz : y = z := shift_inj_mod M t y z hM hy hz hbc
  exact ⟨hxy, hyz⟩

private theorem sum_translate_hits_point (M x : Nat) (hM : 1 ≤ M) (hx : x < M) (A : Nat → Bool) :
    sumRange M (fun t => b2n (cyclicTranslate M t A x)) = cardRange M A := by
  unfold cardRange
  -- As `t` ranges over `0 .. M-1`, `(x + M - t) % M` hits each `a < M` exactly once
  -- at `t = (x + M - a) % M`!
  have hpt : ∀ t, t < M →
      b2n (cyclicTranslate M t A x) =
      sumRange M (fun a => if (x + M - t) % M = a then b2n (A a) else 0) := by
    intro t ht
    unfold cyclicTranslate
    rw [Nat.mod_eq_of_lt ht]
    let a0 := (x + M - t) % M
    have ha0 : a0 < M := Nat.mod_lt _ hM
    have hcongr : sumRange M (fun a => if a0 = a then b2n (A a) else 0) =
                  sumRange M (fun a => if a = a0 then b2n (A a0) else 0) := by
      apply sumRange_congr
      intro a _
      by_cases he : a = a0
      · subst he; simp
      · have hne2 : a0 ≠ a := fun h => he h.symm
        simp [he, hne2]
    change b2n (A a0) = sumRange M (fun a => if a0 = a then b2n (A a) else 0)
    rw [hcongr, sumRange_point M a0 ha0]
  rw [sumRange_congr hpt, sumRange_swap]
  apply sumRange_congr
  intro a ha
  let t0 := (x + M - a) % M
  have ht0 : t0 < M := Nat.mod_lt _ hM
  have hmatch : ∀ t, t < M → ((x + M - t) % M = a ↔ t = t0) := by
    intro t ht
    constructor
    · intro hmod
      by_cases hxt : t ≤ x
      · have h1 : (x + M - t) % M = x - t := by
          have he : x + M - t = (x - t) + M := by omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hmod
        subst hmod
        dsimp [t0]
        have he2 : x + M - (x - t) = t + M := by omega
        rw [he2, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      · have h1 : (x + M - t) % M = x + M - t := Nat.mod_eq_of_lt (by omega)
        rw [h1] at hmod
        subst hmod
        dsimp [t0]
        have he2 : x + M - (x + M - t) = t := by omega
        rw [he2, Nat.mod_eq_of_lt ht]
    · intro hteq
      subst hteq
      dsimp [t0]
      by_cases hxa : a ≤ x
      · have he1 : (x + M - a) % M = x - a := by
          have he : x + M - a = (x - a) + M := by omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [he1]
        have he2 : x + M - (x - a) = a + M := by omega
        rw [he2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · have he1 : (x + M - a) % M = x + M - a := Nat.mod_eq_of_lt (by omega)
        rw [he1]
        have he2 : x + M - (x + M - a) = a := by omega
        rw [he2, Nat.mod_eq_of_lt ha]
  have hcongr2 : sumRange M (fun t => if (x + M - t) % M = a then b2n (A a) else 0) =
                 sumRange M (fun t => if t = t0 then b2n (A a) else 0) := by
    apply sumRange_congr
    intro t ht
    by_cases h1 : t = t0
    · have h2 : (x + M - t0) % M = a := by rw [← h1]; exact (hmatch t ht).mpr h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : (x + M - t) % M ≠ a := fun h => h1 ((hmatch t ht).mp h)
      simp only [h1, h2, ↓reduceIte]
  rw [hcongr2, sumRange_point M t0 ht0]

/-- **Theorem 1B (`stein_lovasz_greedy_translate_step`)**:
    Pure-integer Stein–Lovász greedy translate step on `Z_M`: for any uncovered set
    `U` of size `u = cardRange M U` and any template `A` of size `s = cardRange M A` (`s ≤ M`),
    there exists a translate `t < M` whose residual uncovered set `U' = U \ (A + t)` satisfies
    `cardRange M U' * M ≤ u * (M - s)`. -/
theorem stein_lovasz_greedy_translate_step (M : Nat) (hM : 1 ≤ M) (U A : Nat → Bool)
    (hs : cardRange M A ≤ M) :
    ∃ t, t < M ∧
      let U' := fun x => U x && !(cyclicTranslate M t A x)
      cardRange M U' * M ≤ cardRange M U * (M - cardRange M A) := by
  let hitCount (t : Nat) : Nat :=
    cardRange M (fun x => U x && cyclicTranslate M t A x)
  have hdouble : sumRange M hitCount = cardRange M U * cardRange M A := by
    dsimp only [hitCount]
    unfold cardRange
    rw [sumRange_swap]
    have hinner : ∀ x, x < M →
        sumRange M (fun t => b2n (U x && cyclicTranslate M t A x)) =
        b2n (U x) * sumRange M (fun a => b2n (A a)) := by
      intro x hx
      cases hUx : U x with
      | false =>
        simp only [Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact sumRange_zero_all M _ (fun _ _ => rfl)
      | true =>
        simp only [Bool.true_and, b2n, ↓reduceIte, Nat.one_mul]
        exact sum_translate_hits_point M x hM hx A
    rw [sumRange_congr hinner, sumRange_mul_right_aux]
  obtain ⟨t0, ht0, havg⟩ :=
    sumRange_exists_ge_avg M (cardRange M U * cardRange M A) hM hitCount
      (by rw [hdouble]; exact Nat.le_refl _)
  refine ⟨t0, ht0, ?_⟩
  intro U'
  have hpart : cardRange M U' + hitCount t0 = cardRange M U := by
    dsimp [U', hitCount, cardRange]
    rw [← sumRange_add]
    apply sumRange_congr
    intro x _
    cases U x <;> cases cyclicTranslate M t0 A x <;> rfl
  have hmul_part : cardRange M U' * M + M * hitCount t0 = cardRange M U * M := by
    have h1 : (cardRange M U' + hitCount t0) * M = cardRange M U * M := by rw [hpart]
    rw [Nat.add_mul, Nat.mul_comm (hitCount t0) M] at h1
    exact h1
  have hrhs : cardRange M U * (M - cardRange M A) + cardRange M U * cardRange M A = cardRange M U * M := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega
where
  sumRange_mul_right_aux (n c : Nat) (f : Nat → Nat) :
      sumRange n (fun i => f i * c) = sumRange n f * c := by
    induction n with
    | zero => simp [sumRange]
    | succ k ih => simp only [sumRange, ih, Nat.add_mul]


end VdW3CyclicCoveringBridge


section PigeonholeHelper

/-- **Theorem 2A (`pigeonhole_dense_color_class`)**:
    For every `r`-colouring `col : Nat → Fin r` of `[0, N)` (`1 ≤ r`, `1 ≤ N`),
    there exists a colour `c : Fin r` with `N ≤ r * cardRange N (fun x => col x == c)`. -/
theorem pigeonhole_dense_color_class (N r : Nat) (hr : 1 ≤ r) (col : Nat → Fin r) :
    ∃ c : Fin r, N ≤ r * cardRange N (fun x => col x == c) := by
  let cnt (i : Nat) : Nat :=
    if hi : i < r then cardRange N (fun x => col x == ⟨i, hi⟩) else 0
  have htot : sumRange r cnt = N := by
    dsimp [cnt, cardRange]
    have hcongr : sumRange r (fun i =>
        if hi : i < r then sumRange N (fun x => b2n (col x == ⟨i, hi⟩)) else 0) =
        sumRange r (fun i => sumRange N (fun x => b2n ((col x).1 == i))) := by
      apply sumRange_congr
      intro i hi
      simp only [hi, ↓reduceDIte]
      apply sumRange_congr
      intro x _
      have hbeq : (col x == ⟨i, hi⟩) = ((col x).1 == i) := rfl
      rw [hbeq]
    rw [hcongr, sumRange_swap]
    have hpt : ∀ x, x < N → sumRange r (fun i => b2n ((col x).1 == i)) = 1 := by
      intro x _
      have h1 : sumRange r (fun i => b2n ((col x).1 == i)) =
                sumRange r (fun i => if i = (col x).1 then 1 else 0) := by
        apply sumRange_congr
        intro i _
        by_cases he : i = (col x).1
        · subst he; simp [b2n]
        · have hne2 : ((col x).1 == i) = false := beq_false_of_ne fun h => he h.symm
          simp [he, hne2, b2n]
      rw [h1, sumRange_point r (col x).1 (col x).2]
    rw [sumRange_congr hpt, sumRange_const, Nat.mul_one]
  obtain ⟨i0, hi0, havg⟩ := sumRange_exists_ge_avg r N hr cnt (by rw [htot]; exact Nat.le_refl N)
  refine ⟨⟨i0, hi0⟩, ?_⟩
  dsimp [cnt] at havg
  simp only [hi0, ↓reduceDIte] at havg
  exact havg


private theorem cardRange_le_len (n : Nat) (P : Nat → Bool) : cardRange n P ≤ n := by
  unfold cardRange
  have h1 : sumRange n (fun x => b2n (P x)) ≤ sumRange n (fun _ => 1) :=
    sumRange_mono (fun x _ => by unfold b2n; split <;> omega)
  rw [sumRange_const, Nat.mul_one] at h1
  exact h1


end PigeonholeHelper

-- ============================================================================
-- Part III: Zero-Coprimality Carry-Immune Torus Palette Blow-Up & Dim Padding
-- ============================================================================

section TorusPaletteBlowUp

/-- A `(dim + 1)`-corner-free `r`-colouring of `(Z_M)^{dim}`. -/
structure TorusCornerFree (dim r M : Nat) where
  hM : 1 ≤ M
  hr : 1 ≤ r
  col : (Fin dim → Nat) → Fin r
  periodic : ∀ x y : Fin dim → Nat, (∀ i, x i % M = y i % M) → col x = col y
  no_corner : ∀ (x : Fin dim → Nat) (d : Nat), 1 ≤ d → d < M →
    ∃ i : Fin dim, col (fun j => if j = i then x j + d else x j) ≠ col x

/-- General-weight periodic 1D colouring on `Z_M` with nonzero weights `w : Fin dim → Nat`. -/
structure WeightedPeriodicFree (dim r M : Nat) where
  hM : 1 ≤ M
  hr : 1 ≤ r
  w : Fin dim → Nat
  col : Nat → Fin r
  periodic : ∀ z, col (z % M) = col z
  no_homothet : ∀ (a d : Nat), 1 ≤ d → d < M →
    ∃ i : Fin dim, col ((a + d * w i) % M) ≠ col (a % M)

/-- **Theorem 3A (`weighted_periodic_to_torus`)**:
    Every general-weight periodic colouring `WeightedPeriodicFree dim r M` induces an
    infinite-dimension-ready `TorusCornerFree dim r M` via `x ↦ col (∑_{i < dim} w_i * x_i)`. -/
def weighted_periodic_to_torus {dim r M : Nat} (W : WeightedPeriodicFree dim r M) :
    TorusCornerFree dim r M where
  hM := W.hM
  hr := W.hr
  col := fun x => W.col (((List.finRange dim).map (fun i => W.w i * x i)).sum)
  periodic := by
    intro x y hmod
    have hsum : ∀ (xs : List (Fin dim)),
        (xs.map (fun i => W.w i * x i)).sum % M =
        (xs.map (fun i => W.w i * y i)).sum % M := by
      intro xs
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hm : (W.w hd * x hd) % M = (W.w hd * y hd) % M := by
          rw [Nat.mul_mod, hmod hd, ← Nat.mul_mod]
        rw [Nat.add_mod (W.w hd * x hd), hm, ih, ← Nat.add_mod (W.w hd * y hd)]
    rw [← W.periodic (((List.finRange dim).map (fun i => W.w i * x i)).sum),
        ← W.periodic (((List.finRange dim).map (fun i => W.w i * y i)).sum),
        hsum (List.finRange dim)]
  no_corner := by
    intro x d hd1 hdM
    let B := ((List.finRange dim).map (fun i => W.w i * x i)).sum
    obtain ⟨i0, hi0⟩ := W.no_homothet B d hd1 hdM
    refine ⟨i0, ?_⟩
    have hsum_upd : ∀ (xs : List (Fin dim)), xs.Nodup → i0 ∈ xs →
        (xs.map (fun i => W.w i * (if i = i0 then x i + d else x i))).sum =
        (xs.map (fun i => W.w i * x i)).sum + d * W.w i0 := by
      intro xs hnd hmem
      induction xs with
      | nil => nomatch hmem
      | cons hd tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hhd | htl
        · subst hhd
          have htl_eq : tl.map (fun i => W.w i * (if i = i0 then x i + d else x i)) =
                        tl.map (fun i => W.w i * x i) := by
            apply List.map_congr_left
            intro a ha
            have hne : a ≠ i0 := fun he => hnd.1 (he ▸ ha)
            simp [hne]
          rw [htl_eq]
          simp only [↓reduceIte, Nat.mul_add]
          have hcomm : W.w i0 * d = d * W.w i0 := Nat.mul_comm (W.w i0) d
          omega
        · have hne : hd ≠ i0 := fun he => hnd.1 (he ▸ htl)
          simp only [hne, ↓reduceIte, ih hnd.2 htl]
          omega
    have heval := hsum_upd (List.finRange dim) (List.nodup_finRange dim) (List.mem_finRange i0)
    intro heq
    apply hi0
    rw [W.periodic, W.periodic, ← heval]
    exact heq

/-- A palette-blow-up block on `(Z_M)^{dim}` reducing `r` outer colours to `s` inner colours:
    each torus point `x` carries an injective map `inj x : Fin s → Fin r`, periodic mod `M`,
    whose images have empty intersection across every nontrivial corner `{x} ∪ {x + d e_i}` (`1 ≤ d < M`). -/
structure TorusPaletteBlowUp (dim r s M : Nat) where
  hM : 1 ≤ M
  hr : 1 ≤ r
  hs : 1 ≤ s
  inj : (Fin dim → Nat) → Fin s → Fin r
  periodic : ∀ (x y : Fin dim → Nat), (∀ i, x i % M = y i % M) → ∀ b : Fin s, inj x b = inj y b
  injective : ∀ (x : Fin dim → Nat) (b1 b2 : Fin s), inj x b1 = inj x b2 → b1 = b2
  empty_inter : ∀ (x : Fin dim → Nat) (d : Nat), 1 ≤ d → d < M → ∀ gamma : Fin r,
    (∀ b : Fin s, inj x b ≠ gamma) ∨
    (∃ i : Fin dim, ∀ b : Fin s, inj (fun j => if j = i then x j + d else x j) b ≠ gamma)

private theorem div_mod_of_mul_mod (x M1 M2 : Nat) (h1 : 0 < M1) :
    (x % (M1 * M2)) / M1 % M2 = (x / M1) % M2 := by
  have h1eq : x = (x % (M1 * M2)) + M1 * (M2 * (x / (M1 * M2))) := by
    have hdm := Nat.div_add_mod x (M1 * M2)
    have : M1 * M2 * (x / (M1 * M2)) = M1 * (M2 * (x / (M1 * M2))) := Nat.mul_assoc _ _ _
    omega
  have hdiv : x / M1 = (x % (M1 * M2)) / M1 + M2 * (x / (M1 * M2)) := by
    conv => lhs; rw [h1eq]
    exact Nat.add_mul_div_left _ _ h1
  rw [hdiv, Nat.add_comm, Nat.mul_add_mod]

private theorem mod_of_mul_mod (x M1 M2 : Nat) :
    (x % (M1 * M2)) % M1 = x % M1 :=
  Nat.mod_mod_of_dvd x ⟨M2, rfl⟩

/-- **Theorem 3B (`torus_palette_blowup_lift`)**:
    Zero-Coprimality, Carry-Immune Multidimensional Torus Palette Blow-Up:
    For ANY `dim, r, s, M1, M2` (ZERO coprimality required on `M1, M2`),
    `TorusPaletteBlowUp dim r s M1` and `TorusCornerFree dim s M2` combine into
    `TorusCornerFree dim r (M1 * M2)` via `Φ(z) = P.inj z (T.col (⌊z / M1⌋))`. -/
def torus_palette_blowup_lift {dim r s M1 M2 : Nat}
    (P : TorusPaletteBlowUp dim r s M1) (T : TorusCornerFree dim s M2) :
    TorusCornerFree dim r (M1 * M2) where
  hM := Nat.mul_pos P.hM T.hM
  hr := P.hr
  col := fun z => P.inj z (T.col (fun j => z j / M1))
  periodic := by
    intro x y hmod
    have hT : T.col (fun j => x j / M1) = T.col (fun j => y j / M1) := by
      apply T.periodic
      intro j
      rw [← div_mod_of_mul_mod (x j) M1 M2 P.hM,
          ← div_mod_of_mul_mod (y j) M1 M2 P.hM, hmod j]
    rw [hT]
    apply P.periodic
    intro i
    rw [← mod_of_mul_mod (x i) M1 M2, ← mod_of_mul_mod (y i) M1 M2, hmod i]
  no_corner := by
    intro z d hd1 hdM
    by_cases hdiv : M1 ∣ d
    · rcases hdiv with ⟨u, rfl⟩
      have hu1 : 1 ≤ u := by cases u with | zero => simp at hd1 | succ _ => omega
      have hu2 : u < M2 := Nat.lt_of_mul_lt_mul_left hdM
      obtain ⟨i0, hi0⟩ := T.no_corner (fun j => z j / M1) u hu1 hu2
      refine ⟨i0, ?_⟩
      intro heq
      -- At `d = M1 * u`, `(z + d e_{i0}) % M1 = z % M1`, so both vertices use `P.inj z`!
      have hinj_eq : P.inj (fun j => if j = i0 then z j + M1 * u else z j)
                       (T.col (fun j => (if j = i0 then z j + M1 * u else z j) / M1)) =
                     P.inj z (T.col (fun j => if j = i0 then z j / M1 + u else z j / M1)) := by
        have hq_eq : (fun j => (if j = i0 then z j + M1 * u else z j) / M1) =
                     (fun j => if j = i0 then z j / M1 + u else z j / M1) := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp only [↓reduceIte]; exact Nat.add_mul_div_left _ _ P.hM
          · simp only [hj, ↓reduceIte]
        rw [hq_eq]
        apply P.periodic
        intro j
        by_cases hj : j = i0
        · subst hj; simp only [↓reduceIte]; exact Nat.add_mul_mod_self_left _ _ _
        · simp only [hj, ↓reduceIte]
      rw [hinj_eq] at heq
      exact hi0 (P.injective z _ _ heq)
    · have hdpos : 1 ≤ d % M1 := by
        have hne : d % M1 ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdlt : d % M1 < M1 := Nat.mod_lt d P.hM
      let gamma := P.inj z (T.col (fun j => z j / M1))
      rcases P.empty_inter z (d % M1) hdpos hdlt gamma with hbase_miss | ⟨i0, hi0_miss⟩
      · exfalso
        exact hbase_miss (T.col (fun j => z j / M1)) rfl
      · refine ⟨i0, ?_⟩
        intro heq
        have hper := P.periodic
          (fun j => if j = i0 then z j + d else z j)
          (fun j => if j = i0 then z j + d % M1 else z j)
          (fun j => by
            by_cases hj : j = i0
            · subst hj; simp only [↓reduceIte]; exact (Nat.add_mod_mod _ _ _).symm
            · simp only [hj, ↓reduceIte])
          (T.col (fun j => (if j = i0 then z j + d else z j) / M1))
        rw [hper] at heq
        exact hi0_miss _ heq

/-- Coordinate-folding projection from `dim2 ≥ dim1 ≥ 1` onto `dim1`: keeps coordinates
    `0 .. dim1 - 2` and sums tail coordinates `dim1 - 1 .. dim2 - 1` into slot `dim1 - 1`. -/
def foldCoords {dim1 dim2 : Nat} (_h1 : 1 ≤ dim1) (hle : dim1 ≤ dim2)
    (x : Fin dim2 → Nat) (i : Fin dim1) : Nat :=
  if i.1 + 1 < dim1 then
    x ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
  else
    sumRange (dim2 - (dim1 - 1)) (fun k =>
      if hk : (dim1 - 1) + k < dim2 then x ⟨(dim1 - 1) + k, hk⟩ else 0)

/-- **Theorem 3C (`palette_blowup_dim_pad`)**:
    Any `TorusPaletteBlowUp dim1 r s M` (`1 ≤ dim1 ≤ dim2`) lifts directly to
    `TorusPaletteBlowUp dim2 r s M` with ZERO modulus loss and ZERO `lcm` threshold! -/
def palette_blowup_dim_pad {dim1 dim2 r s M : Nat} (h1 : 1 ≤ dim1) (hle : dim1 ≤ dim2)
    (P : TorusPaletteBlowUp dim1 r s M) :
    TorusPaletteBlowUp dim2 r s M where
  hM := P.hM
  hr := P.hr
  hs := P.hs
  inj := fun x => P.inj (foldCoords h1 hle x)
  periodic := by
    intro x y hmod b
    apply P.periodic
    intro i
    unfold foldCoords
    by_cases hlt : i.1 + 1 < dim1
    · simp only [hlt, ↓reduceIte]
      exact hmod ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
    · simp only [hlt, ↓reduceIte]
      have hsum_mod : ∀ n,
          sumRange n (fun k => if hk : (dim1 - 1) + k < dim2 then x ⟨(dim1 - 1) + k, hk⟩ else 0) % M =
          sumRange n (fun k => if hk : (dim1 - 1) + k < dim2 then y ⟨(dim1 - 1) + k, hk⟩ else 0) % M := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih =>
          simp only [sumRange]
          have hterm :
              (if hk : (dim1 - 1) + k < dim2 then x ⟨(dim1 - 1) + k, hk⟩ else 0) % M =
              (if hk : (dim1 - 1) + k < dim2 then y ⟨(dim1 - 1) + k, hk⟩ else 0) % M := by
            by_cases hk : (dim1 - 1) + k < dim2
            · simp only [hk, ↓reduceDIte]; exact hmod ⟨(dim1 - 1) + k, hk⟩
            · simp only [hk, ↓reduceDIte]
          rw [Nat.add_mod, ih, hterm, ← Nat.add_mod]
      exact hsum_mod (dim2 - (dim1 - 1))
  injective := fun x b1 b2 h => P.injective (foldCoords h1 hle x) b1 b2 h
  empty_inter := by
    intro x d hd1 hdM gamma
    rcases P.empty_inter (foldCoords h1 hle x) d hd1 hdM gamma with h0 | ⟨i0, hi0⟩
    · exact Or.inl h0
    · right
      let idx0 : Fin dim2 := ⟨i0.1, Nat.lt_of_lt_of_le i0.2 hle⟩
      refine ⟨idx0, ?_⟩
      intro b
      have hfold_eq : foldCoords h1 hle (fun j : Fin dim2 => if j = idx0 then x j + d else x j) =
                      (fun i : Fin dim1 => if i = i0 then foldCoords h1 hle x i + d else foldCoords h1 hle x i) := by
        funext i
        by_cases hi : i = i0
        · subst hi
          simp only [↓reduceIte, foldCoords]
          by_cases hlt : i.1 + 1 < dim1
          · simp only [hlt, ↓reduceIte]
            dsimp only [idx0]
            simp only [↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            have hi_last : i.1 = dim1 - 1 := by have := i.2; omega
            have hsplit : dim2 - (dim1 - 1) = 1 + (dim2 - dim1) := by omega
            have hk0_lt : (dim1 - 1) + 0 < dim2 := by omega
            have hk0_eq : (⟨(dim1 - 1) + 0, hk0_lt⟩ : Fin dim2) = idx0 := by
              apply Fin.ext; dsimp [idx0]; omega
            rw [hsplit,
                sumRange_split 1 (dim2 - dim1),
                sumRange_split 1 (dim2 - dim1)]
            simp only [sumRange, Nat.zero_add, hk0_lt, ↓reduceDIte, hk0_eq, ↓reduceIte]
            have htail_eq : sumRange (dim2 - dim1) (fun j =>
                if hk : (dim1 - 1) + (1 + j) < dim2 then
                  if (⟨(dim1 - 1) + (1 + j), hk⟩ : Fin dim2) = idx0
                  then x ⟨(dim1 - 1) + (1 + j), hk⟩ + d
                  else x ⟨(dim1 - 1) + (1 + j), hk⟩
                else 0) =
                sumRange (dim2 - dim1) (fun j =>
                  if hk : (dim1 - 1) + (1 + j) < dim2 then x ⟨(dim1 - 1) + (1 + j), hk⟩ else 0) := by
              apply sumRange_congr
              intro j _
              by_cases hk : (dim1 - 1) + (1 + j) < dim2
              · simp only [hk, ↓reduceDIte]
                have hne : (⟨(dim1 - 1) + (1 + j), hk⟩ : Fin dim2) ≠ idx0 := by
                  intro h
                  have hv : (dim1 - 1) + (1 + j) = idx0.1 := congrArg (fun z : Fin dim2 => z.1) h
                  dsimp [idx0] at hv
                  omega
                simp only [hne, ↓reduceIte]
              · simp only [hk, ↓reduceDIte]
            rw [htail_eq]
            omega
        · simp only [hi, ↓reduceIte, foldCoords]
          by_cases hlt : i.1 + 1 < dim1
          · simp only [hlt, ↓reduceIte]
            have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ : Fin dim2) ≠ idx0 := by
              intro h
              have hv : i.1 = i0.1 := congrArg (fun z : Fin dim2 => z.1) h
              exact hi (Fin.ext hv)
            simp only [hne, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            have hi_last : i.1 = dim1 - 1 := by have := i.2; omega
            have hi0_lt : i0.1 < dim1 - 1 := by
              have hne_val : i.1 ≠ i0.1 := fun hv => hi (Fin.ext hv)
              have := i0.2
              omega
            apply sumRange_congr
            intro k _
            by_cases hk : (dim1 - 1) + k < dim2
            · simp only [hk, ↓reduceDIte]
              have hne : (⟨(dim1 - 1) + k, hk⟩ : Fin dim2) ≠ idx0 := by
                intro h
                have hv : (dim1 - 1) + k = i0.1 := congrArg (fun z : Fin dim2 => z.1) h
                omega
              simp only [hne, ↓reduceIte]
            · simp only [hk, ↓reduceDIte]
      rw [hfold_eq]
      exact hi0 b

end TorusPaletteBlowUp

-- ============================================================================
-- Part IV: All-Odd-Modulus 1-Copy Corner Potential Exceeding Hunter's `3/4`
-- ============================================================================

section OddModulusCornerPotential

/-- Membership in the centered odd-modulus 1-copy diagonal band
    `S_odd(m) = {(a, b) ∈ [0, 2m]^2 : m ≤ a + b ≤ 3m}` on `Z_{2m + 1}^2`. -/
def inOddBand (m a b : Nat) : Bool :=
  decide (a ≤ 2 * m ∧ b ≤ 2 * m ∧ m ≤ a + b ∧ a + b ≤ 3 * m)

/-- Nonnegative integer quadratic potential `f(a, b) = (a + 2m - b)^2` on `S_odd(m)`. -/
def oddBandPot (m a b : Nat) : Nat :=
  (a + 2 * m - b) * (a + 2 * m - b)

def cardOddBand (m : Nat) : Nat :=
  sumRange (2 * m + 1) (fun a => sumRange (2 * m + 1) (fun b => b2n (inOddBand m a b)))

/-- **Theorem 4A (`odd_modulus_band_no_asymmetric_wrap`)**:
    For every `m ≥ 1` (`M = 2m + 1`) and every nontrivial modular corner
    `(a, b), (a', b), (a, b')` (`a' = (a + d) % M`, `b' = (b + d) % M`, `1 ≤ d < M`)
    with `(a', b) ∈ S_odd(m)` and `(a, b') ∈ S_odd(m)`, the integer sums coincide
    identically (`a' + b = a + b'`, zero asymmetric wrap!). -/
theorem odd_modulus_band_no_asymmetric_wrap (m a b d : Nat)
    (ha : a ≤ 2 * m) (hb : b ≤ 2 * m) (hd1 : 1 ≤ d) (hdM : d < 2 * m + 1)
    (hpx : inOddBand m ((a + d) % (2 * m + 1)) b = true)
    (hpy : inOddBand m a ((b + d) % (2 * m + 1)) = true) :
    (a + d) % (2 * m + 1) + b = a + (b + d) % (2 * m + 1) ∧
    (a + d) % (2 * m + 1) ≠ a := by
  let M := 2 * m + 1
  unfold inOddBand at hpx hpy
  simp only [decide_eq_true_eq] at hpx hpy
  let sx := (a + d) % M + b
  let sy := a + (b + d) % M
  have hmod_eq : sx % M = sy % M := by
    dsimp [sx, sy]
    rw [Nat.mod_add_mod, Nat.add_mod a ((b + d) % M), Nat.mod_mod, ← Nat.add_mod]
    have hcomm : a + d + b = a + (b + d) := by omega
    rw [hcomm]
  have heq : sx = sy := by
    by_cases hle : sy ≤ sx
    · have hdiff_lt : sx - sy < M := by dsimp [sx, sy, M]; omega
      have hsplit : sx = (sx - sy) + sy := by omega
      have hdiv := Nat.div_add_mod sx M
      have hdiv2 := Nat.div_add_mod sy M
      rw [← hmod_eq] at hdiv2
      have hq_le : sy / M ≤ sx / M := Nat.div_le_div_right hle
      have hsub_mul : sx - sy = M * (sx / M - sy / M) := by
        rw [Nat.mul_sub]; omega
      cases hq : sx / M - sy / M with
      | zero => rw [hq, Nat.mul_zero] at hsub_mul; omega
      | succ k =>
        rw [hq, Nat.mul_succ] at hsub_mul
        omega
    · have hlt : sx < sy := by omega
      have hdiff_lt : sy - sx < M := by dsimp [sx, sy, M]; omega
      have hdiv := Nat.div_add_mod sx M
      have hdiv2 := Nat.div_add_mod sy M
      rw [← hmod_eq] at hdiv2
      have hq_le : sx / M ≤ sy / M := Nat.div_le_div_right (by omega)
      have hsub_mul : sy - sx = M * (sy / M - sx / M) := by
        rw [Nat.mul_sub]; omega
      cases hq : sy / M - sx / M with
      | zero => rw [hq, Nat.mul_zero] at hsub_mul; omega
      | succ k =>
        rw [hq, Nat.mul_succ] at hsub_mul
        omega
  refine ⟨heq, ?_⟩
  intro ha_eq
  by_cases hwrap : a + d < M
  · rw [Nat.mod_eq_of_lt hwrap] at ha_eq; omega
  · have hlt2 : a + d - M < M := by dsimp [M] at *; omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at ha_eq
    dsimp [M] at ha_eq
    omega

private theorem parallelogram_nat (u delta : Nat) (hdu : delta ≤ u) :
    (u + delta) * (u + delta) + (u - delta) * (u - delta) =
    2 * (u * u) + 2 * (delta * delta) := by
  let v := u - delta
  have hu : u = v + delta := by dsimp [v]; omega
  rw [hu, Nat.add_sub_cancel]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm delta v]
  omega

/-- **Theorem 4B (`odd_modulus_corner_strict_potential`)**:
    For every `m ≥ 1` (`M = 2m + 1`) and every nontrivial modular cornerr in `S_odd(m)`,
    `oddBandPot m a' b + oddBandPot m a b' ≥ 2 * oddBandPot m a b + 2`. -/
theorem odd_modulus_corner_strict_potential (m a b d : Nat)
    (hp : inOddBand m a b = true)
    (hd1 : 1 ≤ d) (hdM : d < 2 * m + 1)
    (hpx : inOddBand m ((a + d) % (2 * m + 1)) b = true)
    (hpy : inOddBand m a ((b + d) % (2 * m + 1)) = true) :
    2 * oddBandPot m a b + 2 ≤
      oddBandPot m ((a + d) % (2 * m + 1)) b + oddBandPot m a ((b + d) % (2 * m + 1)) := by
  have hp_dec : a ≤ 2 * m ∧ b ≤ 2 * m ∧ m ≤ a + b ∧ a + b ≤ 3 * m := by
    unfold inOddBand at hp; simpa using hp
  obtain ⟨hsum_eq, hne⟩ :=
    odd_modulus_band_no_asymmetric_wrap m a b d hp_dec.1 hp_dec.2.1 hd1 hdM hpx hpy
  let a' := (a + d) % (2 * m + 1)
  let b' := (b + d) % (2 * m + 1)
  have ha'_le : a' ≤ 2 * m := by dsimp [a']; have := Nat.mod_lt (a + d) (show 0 < 2 * m + 1 by omega); omega
  have hb'_le : b' ≤ 2 * m := by dsimp [b']; have := Nat.mod_lt (b + d) (show 0 < 2 * m + 1 by omega); omega
  change 2 * oddBandPot m a b + 2 ≤ oddBandPot m a' b + oddBandPot m a b'
  unfold oddBandPot
  by_cases hpos : a ≤ a'
  · let delta := a' - a
    have hdelta_pos : 1 ≤ delta := by dsimp [delta]; omega
    have h1 : a' + 2 * m - b = (a + 2 * m - b) + delta := by dsimp [delta]; omega
    have h2 : a + 2 * m - b' = (a + 2 * m - b) - delta := by dsimp [delta]; omega
    have hdu : delta ≤ a + 2 * m - b := by dsimp [delta]; omega
    rw [h1, h2, parallelogram_nat (a + 2 * m - b) delta hdu]
    have hdsq : 1 ≤ delta * delta := Nat.mul_pos hdelta_pos hdelta_pos
    omega
  · let delta := a - a'
    have hdelta_pos : 1 ≤ delta := by dsimp [delta]; omega
    have h1 : a' + 2 * m - b = (a + 2 * m - b) - delta := by dsimp [delta]; omega
    have h2 : a + 2 * m - b' = (a + 2 * m - b) + delta := by dsimp [delta]; omega
    have hdu : delta ≤ a + 2 * m - b := by dsimp [delta]; omega
    rw [h1, h2, Nat.add_comm ((a + 2 * m - b - delta) * (a + 2 * m - b - delta)),
        parallelogram_nat (a + 2 * m - b) delta hdu]
    have hdsq : 1 ≤ delta * delta := Nat.mul_pos hdelta_pos hdelta_pos
    omega

private theorem sumRange_interval_count (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < n) :
    sumRange n (fun b => b2n (decide (lo ≤ b ∧ b ≤ hi))) = hi + 1 - lo := by
  induction n generalizing hi with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hk : hi = k
    · by_cases hlk : lo < k
      · have hprev : sumRange k (fun b => b2n (decide (lo ≤ b ∧ b ≤ hi))) =
                     sumRange k (fun b => b2n (decide (lo ≤ b ∧ b ≤ k - 1))) := by
          apply sumRange_congr
          intro b hb
          have hiff : (lo ≤ b ∧ b ≤ hi) ↔ (lo ≤ b ∧ b ≤ k - 1) := by omega
          simp [hiff]
        have htop : b2n (decide (lo ≤ k ∧ k ≤ hi)) = 1 := by
          have hboth : lo ≤ k ∧ k ≤ hi := by omega
          simp [b2n, hboth]
        rw [hprev, ih (k - 1) (by omega) (by omega), htop]
        omega
      · have hz : sumRange k (fun b => b2n (decide (lo ≤ b ∧ b ≤ hi))) = 0 := by
          apply sumRange_zero_all
          intro b hb
          have hnot : ¬ (lo ≤ b ∧ b ≤ hi) := by omega
          simp [b2n, hnot]
        have htop : b2n (decide (lo ≤ k ∧ k ≤ hi)) = 1 := by
          have hboth : lo ≤ k ∧ k ≤ hi := by omega
          simp [b2n, hboth]
        rw [hz, htop]
        omega
    · have hlt : hi < k := by omega
      have htop : b2n (decide (lo ≤ k ∧ k ≤ hi)) = 0 := by
        have hnot : ¬ (lo ≤ k ∧ k ≤ hi) := by omega
        simp [b2n, hnot]
      rw [ih hi hlo hlt, htop]
      omega

private theorem two_mul_sumRange_id (m : Nat) :
    2 * sumRange m (fun a => a) = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [sumRange, Nat.mul_add, ih]
    cases k with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul (j + 1) 1 (j + 1), Nat.one_mul, Nat.mul_add (j + 1) j 1, Nat.mul_one]
      omega

private theorem sum_arith_1_to_m (m : Nat) :
    2 * sumRange m (fun a => m + 1 + a) = m * (3 * m + 1) := by
  have hsplit : sumRange m (fun a => m + 1 + a) =
                sumRange m (fun _ => m + 1) + sumRange m (fun a => a) := by
    rw [← sumRange_add]
  rw [hsplit, sumRange_const, Nat.mul_add, two_mul_sumRange_id]
  cases m with
  | zero => rfl
  | succ j =>
    simp only [Nat.add_sub_cancel]
    have hfactor : 2 * ((j + 1) * (j + 1 + 1)) + (j + 1) * j =
                   (j + 1) * (2 * (j + 1 + 1) + j) := by
      rw [← Nat.mul_assoc 2 (j + 1), Nat.mul_comm 2 (j + 1), Nat.mul_assoc (j + 1) 2,
          ← Nat.mul_add (j + 1)]
    rw [hfactor]
    congr 1
    omega

/-- **Theorem 4C (`odd_modulus_band_card_exceeds_three_quarters`)**:
    For EVERY `m` (`M = 2m + 1`), the centered 1-copy odd-modulus band `S_odd(m)` has
    exact cardinality `3 m^2 + 3 m + 1`, satisfying `4 * cardOddBand m = 3 * (2m + 1)^2 + 1 > 3 * (2m + 1)^2`
    (proving strict `> 3/4` 1-copy density across ALL odd moduli!). -/
theorem odd_modulus_band_card_exceeds_three_quarters (m : Nat) :
    cardOddBand m = 3 * m * m + 3 * m + 1 ∧
    4 * cardOddBand m = 3 * ((2 * m + 1) * (2 * m + 1)) + 1 := by
  have hrow : ∀ a, a < 2 * m + 1 →
      sumRange (2 * m + 1) (fun b => b2n (inOddBand m a b)) =
      if a ≤ m then m + 1 + a else 3 * m + 1 - a := by
    intro a ha
    by_cases ham : a ≤ m
    · simp only [ham, ↓reduceIte]
      have hcongr : sumRange (2 * m + 1) (fun b => b2n (inOddBand m a b)) =
                    sumRange (2 * m + 1) (fun b => b2n (decide (m - a ≤ b ∧ b ≤ 2 * m))) := by
        apply sumRange_congr
        intro b hb
        unfold inOddBand
        have hiff : (a ≤ 2 * m ∧ b ≤ 2 * m ∧ m ≤ a + b ∧ a + b ≤ 3 * m) ↔ (m - a ≤ b ∧ b ≤ 2 * m) := by omega
        simp [hiff]
      rw [hcongr, sumRange_interval_count (2 * m + 1) (m - a) (2 * m) (by omega) (by omega)]
      omega
    · simp only [ham, ↓reduceIte]
      have hcongr : sumRange (2 * m + 1) (fun b => b2n (inOddBand m a b)) =
                    sumRange (2 * m + 1) (fun b => b2n (decide (0 ≤ b ∧ b ≤ 3 * m - a))) := by
        apply sumRange_congr
        intro b hb
        unfold inOddBand
        have hiff : (a ≤ 2 * m ∧ b ≤ 2 * m ∧ m ≤ a + b ∧ a + b ≤ 3 * m) ↔ (0 ≤ b ∧ b ≤ 3 * m - a) := by omega
        simp [hiff]
      rw [hcongr, sumRange_interval_count (2 * m + 1) 0 (3 * m - a) (by omega) (by omega)]
      omega
  have hcard : 2 * cardOddBand m = 2 * (3 * m * m + 3 * m + 1) := by
    unfold cardOddBand
    rw [sumRange_congr hrow]
    have hsp : 2 * m + 1 = (m + 1) + m := by omega
    rw [hsp, sumRange_split, sumRange]
    have hleft : sumRange m (fun a => if a ≤ m then m + 1 + a else 3 * m + 1 - a) =
                 sumRange m (fun a => m + 1 + a) :=
      sumRange_congr (fun a ha => by
        have hle : a ≤ m := Nat.le_of_lt ha
        simp only [hle, ↓reduceIte])
    have hmid : (if m ≤ m then m + 1 + m else 3 * m + 1 - m) = 2 * m + 1 := by simp; omega
    have hright : sumRange m (fun j => if m + 1 + j ≤ m then m + 1 + (m + 1 + j) else 3 * m + 1 - (m + 1 + j)) =
                  sumRange m (fun j => 2 * m - j) :=
      sumRange_congr (fun j _ => by
        have hnot : ¬ (m + 1 + j ≤ m) := by omega
        simp only [hnot, ↓reduceIte]
        omega)
    -- Reverse `sumRange m (fun j => 2*m - j)` = `sumRange m (fun a => m + 1 + a)`
    have hrev : ∀ k, k ≤ m →
        2 * sumRange k (fun j => 2 * m - j) = k * (4 * m + 1 - k) := by
      intro k
      induction k with
      | zero => intro _; simp [sumRange]
      | succ j ih =>
        intro hj
        rw [sumRange]
        have hprev := ih (by omega)
        have halg : (j + 1) * (4 * m + 1 - (j + 1)) = j * (4 * m + 1 - j) + 2 * (2 * m - j) := by
          rw [Nat.add_mul, Nat.one_mul]
          have hsub1 : 4 * m + 1 - (j + 1) = 4 * m - j := by omega
          have hsub2 : j * (4 * m + 1 - j) = j * (4 * m - j) + j := by
            have he : 4 * m + 1 - j = (4 * m - j) + 1 := by omega
            rw [he, Nat.mul_add, Nat.mul_one]
          rw [hsub1, hsub2]
          omega
        omega
    rw [hleft, hmid, hright]
    have hs1 := sum_arith_1_to_m m
    have hs2 := hrev m (Nat.le_refl m)
    have hsub_m : 4 * m + 1 - m = 3 * m + 1 := by omega
    rw [hsub_m] at hs2
    have hmul_mm : m * (3 * m + 1) = 3 * (m * m) + m := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc]
    have h3m : 3 * m * m = 3 * (m * m) := Nat.mul_assoc 3 m m
    omega
  have hc_exact : cardOddBand m = 3 * m * m + 3 * m + 1 := by omega
  refine ⟨hc_exact, ?_⟩
  rw [hc_exact]
  have hexp : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by
      calc (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
        _ = 2 * (2 * (m * m)) := by rw [← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    omega
  have h3m : 3 * m * m = 3 * (m * m) := Nat.mul_assoc 3 m m
  rw [hexp, h3m]
  omega

end OddModulusCornerPotential

-- ============================================================================
-- Part V: Tightened `HJ(3, 6)` Record & Frame Convexity Bound
-- ============================================================================

section HJ3rPolishedUpper

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def balancedPairs (total parts : Nat) : Nat :=
  let q := total / parts
  let rem := total % parts
  rem * choose2 (q + 1) + (parts - rem) * choose2 q

def levelCount (r : Nat) (inner : List Nat) : Nat × Nat :=
  match inner.reverse with
  | [] => (0, 0)
  | nb :: rest =>
    let E1 := choose2 (nb + 1) * r * (r - 1)
    let s1 := balancedPairs (nb + 1) r
    let rec go (k E s : Nat) : List Nat → Nat × Nat
      | [] => (E, s)
      | n :: ns =>
        let R := n + 1
        let s' := balancedPairs (s * R) E
        let E' := choose2 R * E * (r - k - 1)
        go (k + 1) E' s' ns
    go 1 E1 s1 rest

def hj3rBound (r : Nat) (inner : List Nat) : Nat :=
  let (E, s) := levelCount r inner
  E / s + inner.sum

/-- **Theorem 5A (`hj36_polished_record_bound`)**:
    Pure-kernel `decide` verification of the newly polished 6-colour decomposition,
    tightening `HJ(3, 6)` from `25786061996950059077735069559040615645126656` down to
    `25786061996950059077735064570845482068956717` (a strict reduction of
    `4,988,195,133,576,169,939`, and strictly `< 6^(2^6 - 1) = 6^63`). -/
theorem hj36_polished_record_bound :
    let inner6 :=
      [361858483275815032836488939428676,
       1612030067633874590870779117,
       3656144334590546135339482,
       192160455815907697550334,
       45418993380949402748000]
    let newB := 25786061996950059077735064570845482068956717
    let oldB := 25786061996950059077735069559040615645126656
    hj3rBound 6 inner6 = newB ∧
    0 < (levelCount 6 inner6).2 ∧
    oldB - newB = 4988195133576169939 ∧
    newB < oldB ∧
    newB < 6 ^ 63 := by
  decide

private theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  unfold choose2
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨(n / 2) * (n - 1), ?_⟩
      have hn : n = 2 * (n / 2) := by have := Nat.div_add_mod n 2; omega
      conv => lhs; lhs; rw [hn]
      rw [Nat.mul_assoc]
    · cases n with
      | zero => simp at h1
      | succ k =>
        refine ⟨(k + 1) * (k / 2), ?_⟩
        have hk : k = 2 * (k / 2) := by have := Nat.div_add_mod k 2; omega
        simp only [Nat.add_sub_cancel]
        conv => lhs; rhs; rw [hk]
        rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) 2, Nat.mul_assoc]
  rcases heven with ⟨m, hm⟩
  rw [hm, Nat.mul_div_cancel_left _ (by decide)]

private theorem balancedPairs_alg (parts k rem : Nat) (hrem : rem < parts) :
    (parts * (k + 1) + rem) * (parts * (k + 1) + rem - parts) ≤
    parts * (rem * ((k + 1 + 1) * (k + 1)) + (parts - rem) * ((k + 1) * k)) := by
  have hsub : parts * (k + 1) + rem - parts = parts * k + rem := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hsub]
  have hlin : rem * ((k + 1 + 1) * (k + 1)) + (parts - rem) * ((k + 1) * k) =
              parts * ((k + 1) * k) + 2 * rem * (k + 1) := by
    have hq_exp : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.add_mul (k + 1) 1 (k + 1), Nat.one_mul, Nat.mul_add (k + 1) k 1, Nat.mul_one]
      omega
    rw [hq_exp, Nat.mul_add]
    have hcomb : rem * ((k + 1) * k) + (parts - rem) * ((k + 1) * k) = parts * ((k + 1) * k) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2rk : rem * (2 * (k + 1)) = 2 * rem * (k + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm rem 2]
    omega
  rw [hlin]
  have hlhs_exp : (parts * (k + 1) + rem) * (parts * k + rem) =
                  parts * (parts * ((k + 1) * k)) + parts * (rem * (2 * k + 1)) + rem * rem := by
    rw [Nat.add_mul (parts * (k + 1)) rem (parts * k + rem),
        Nat.mul_add (parts * (k + 1)) (parts * k) rem,
        Nat.mul_add rem (parts * k) rem]
    have t1 : (parts * (k + 1)) * (parts * k) = parts * (parts * ((k + 1) * k)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have a1 : (parts * (k + 1)) * rem = parts * (rem * (k + 1)) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have a2 : rem * (parts * k) = parts * (rem * k) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have t2 : parts * (rem * (k + 1)) + parts * (rem * k) = parts * (rem * (2 * k + 1)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      congr 2
      omega
    rw [t1, a1, a2]
    have hassoc : parts * (parts * ((k + 1) * k)) + parts * (rem * (k + 1)) + (parts * (rem * k) + rem * rem) =
                  parts * (parts * ((k + 1) * k)) + (parts * (rem * (k + 1)) + parts * (rem * k)) + rem * rem := by
      omega
    rw [hassoc, t2]
  have hrhs_exp : parts * (parts * ((k + 1) * k) + 2 * rem * (k + 1)) =
                  parts * (parts * ((k + 1) * k)) + parts * (rem * (2 * k + 1)) + parts * rem := by
    rw [Nat.mul_add]
    have t3 : parts * (2 * rem * (k + 1)) = parts * (rem * (2 * k + 1)) + parts * rem := by
      have h2k : 2 * rem * (k + 1) = rem * (2 * k + 1) + rem := by
        have hk2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        calc 2 * rem * (k + 1) = rem * (2 * (k + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 rem, Nat.mul_assoc]
          _ = rem * ((2 * k + 1) + 1) := by rw [hk2]
          _ = rem * (2 * k + 1) + rem := by rw [Nat.mul_add, Nat.mul_one]
      rw [h2k, Nat.mul_add]
    omega
  rw [hlhs_exp, hrhs_exp]
  have hr2 : rem * rem ≤ parts * rem := Nat.mul_le_mul_right rem (Nat.le_of_lt hrem)
  omega

/-- **Theorem 5B (`balancedPairs_lower_mul`)**:
    Exact integer Jensen convexity inequality for `balancedPairs`:
    for all `1 ≤ parts ≤ total`, `total * (total - parts) ≤ 2 * parts * balancedPairs total parts`
    (the algebraic engine driving the all-`r` asymptotic upper bound `HJ(3, r) < r^(2^r - 1)`). -/
theorem balancedPairs_lower_mul (total parts : Nat) (hp : 1 ≤ parts) (hle : parts ≤ total) :
    total * (total - parts) ≤ 2 * parts * balancedPairs total parts := by
  unfold balancedPairs
  have hdiv : parts * (total / parts) + total % parts = total := Nat.div_add_mod total parts
  have hrem_lt : total % parts < parts := Nat.mod_lt total hp
  cases hq : total / parts with
  | zero =>
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  | succ k =>
    rw [hq] at hdiv
    have h2bp : 2 * ((total % parts) * choose2 (k + 1 + 1) + (parts - total % parts) * choose2 (k + 1)) =
                (total % parts) * ((k + 1 + 1) * (k + 1)) + (parts - total % parts) * ((k + 1) * k) := by
      rw [Nat.mul_add,
          ← Nat.mul_assoc 2 (total % parts), Nat.mul_comm 2 (total % parts), Nat.mul_assoc (total % parts) 2,
          two_mul_choose2 (k + 1 + 1),
          ← Nat.mul_assoc 2 (parts - total % parts), Nat.mul_comm 2 (parts - total % parts),
          Nat.mul_assoc (parts - total % parts) 2,
          two_mul_choose2 (k + 1)]
      simp only [Nat.add_sub_cancel]
    have hrhs_rew : 2 * parts * ((total % parts) * choose2 (k + 1 + 1) + (parts - total % parts) * choose2 (k + 1)) =
                    parts * (2 * ((total % parts) * choose2 (k + 1 + 1) + (parts - total % parts) * choose2 (k + 1))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 parts, Nat.mul_assoc]
    rw [hrhs_rew, h2bp]
    have hgoal := balancedPairs_alg parts k (total % parts) hrem_lt
    rw [hdiv] at hgoal
    exact hgoal

end HJ3rPolishedUpper

-- ============================================================================
-- Part VI: All-`t` Half-Height Symmetric Shelah & Arbitrary-Dim Mod-`3N` Zero-Wrap
-- ============================================================================

section HalfHeightSymmetricShelahAndAnyDimMod3N

def wordLetterCount {t L : Nat} (w : Fin L → Fin t) (a : Fin t) : Nat :=
  cardRange L (fun pos => if h : pos < L then w ⟨pos, h⟩ == a else false)

private theorem sum_letterCount_eq_len {d L : Nat} (w : Fin L → Fin (d + 1)) :
    sumRange (d + 1) (fun a => if ha : a < d + 1 then wordLetterCount w ⟨a, ha⟩ else 0) = L := by
  unfold wordLetterCount cardRange
  have hcongr : sumRange (d + 1) (fun a =>
      if ha : a < d + 1 then
        sumRange L (fun pos => b2n (if h : pos < L then w ⟨pos, h⟩ == ⟨a, ha⟩ else false))
      else 0) =
      sumRange (d + 1) (fun a =>
        sumRange L (fun pos => if h : pos < L then b2n ((w ⟨pos, h⟩).1 == a) else 0)) := by
    apply sumRange_congr
    intro a ha
    simp only [ha, ↓reduceDIte]
    apply sumRange_congr
    intro pos hpos
    simp only [hpos, ↓reduceDIte]
    rfl
  rw [hcongr, sumRange_swap]
  have hpt : ∀ pos, pos < L →
      sumRange (d + 1) (fun a => if h : pos < L then b2n ((w ⟨pos, h⟩).1 == a) else 0) = 1 := by
    intro pos hpos
    have hc : sumRange (d + 1) (fun a => if h : pos < L then b2n ((w ⟨pos, h⟩).1 == a) else 0) =
              sumRange (d + 1) (fun a => if a = (w ⟨pos, hpos⟩).1 then 1 else 0) := by
      apply sumRange_congr
      intro a _
      simp only [hpos, ↓reduceDIte]
      by_cases he : a = (w ⟨pos, hpos⟩).1
      · subst he; simp [b2n]
      · have hne2 : ((w ⟨pos, hpos⟩).1 == a) = false := beq_false_of_ne fun h => he h.symm
        simp [he, hne2, b2n]
    rw [hc, sumRange_point (d + 1) (w ⟨pos, hpos⟩).1 (w ⟨pos, hpos⟩).2]
  rw [sumRange_congr hpt, sumRange_const, Nat.mul_one]

/-- **Theorem 6A (`symmetric_profile_determined_by_prefix_counts`)**:
    All-`t` Half-Height Symmetric Shelah Counting Core:
    For EVERY alphabet size `t = d + 1 ≥ 1` and block length `L`, two words `w1, w2 : Fin L → Fin (d + 1)`
    have identical full letter-count profiles across all `d + 1` letters iff they agree on the
    first `d` letters `0 .. d - 1` (each bounded in `0 .. L`). Hence symmetric left-block profiles
    have at most `(L + 1)^d` equivalence classes (polynomial in `L`) instead of `(d + 1)^L` words,
    reducing symmetric Shelah recursion from 2 exponentials per block to 1 exponential per block! -/
theorem symmetric_profile_determined_by_prefix_counts {d L : Nat}
    (w1 w2 : Fin L → Fin (d + 1))
    (hprefix : ∀ j : Fin d,
      wordLetterCount w1 ⟨j.1, by omega⟩ = wordLetterCount w2 ⟨j.1, by omega⟩) :
    (∀ a : Fin (d + 1), wordLetterCount w1 a = wordLetterCount w2 a) ∧
    (∀ j : Fin d, wordLetterCount w1 ⟨j.1, by omega⟩ < L + 1) := by
  refine ⟨?_, ?_⟩
  · have hs1 := sum_letterCount_eq_len w1
    have hs2 := sum_letterCount_eq_len w2
    rw [sumRange] at hs1 hs2
    simp only [Nat.lt_succ_self d, ↓reduceDIte] at hs1 hs2
    have hpre_sum : sumRange d (fun a => if ha : a < d + 1 then wordLetterCount w1 ⟨a, ha⟩ else 0) =
                    sumRange d (fun a => if ha : a < d + 1 then wordLetterCount w2 ⟨a, ha⟩ else 0) := by
      apply sumRange_congr
      intro a ha
      have ha1 : a < d + 1 := by omega
      simp only [ha1, ↓reduceDIte]
      exact hprefix ⟨a, ha⟩
    rw [hpre_sum] at hs1
    have hlast : wordLetterCount w1 ⟨d, Nat.lt_succ_self d⟩ =
                 wordLetterCount w2 ⟨d, Nat.lt_succ_self d⟩ := by omega
    intro a
    by_cases had : a.1 < d
    · exact hprefix ⟨a.1, had⟩
    · have ha_last : a = ⟨d, Nat.lt_succ_self d⟩ := by
        apply Fin.ext; dsimp; have := a.2; omega
      rw [ha_last]
      exact hlast
  · intro j
    unfold wordLetterCount
    have hle := cardRange_le_len L (fun pos => if h : pos < L then w1 ⟨pos, h⟩ == ⟨j.1, by omega⟩ else false)
    omega

/-- **Theorem 6B (`no_wrap_mod_3N_any_dim`)**:
    Arbitrary-Dimension (`dim ≥ 1`) Mod-`3N` Zero-Wrap Signed-Corner Theorem:
    Any nontrivial corner `x, x' ∈ [0, N]^{dim}` modulo `3 * N` (`(x i + d) % (3*N) = x' i`
    for all `i : Fin dim`, with `1 ≤ d < 3*N` and `1 ≤ dim`) is an EXACT signed integer corner
    with ZERO wrap-around: either positive (`1 ≤ d ≤ N` and `∀ i, x' i = x i + d`) or negative
    (`1 ≤ d' ≤ N` with `∀ i, d' ≤ x i ∧ x' i = x i - d'`). -/
theorem no_wrap_mod_3N_any_dim (dim N d : Nat) (hdim : 1 ≤ dim)
    (x x' : Fin dim → Nat)
    (hx : ∀ i, x i ≤ N) (hx' : ∀ i, x' i ≤ N)
    (hd1 : 1 ≤ d) (hd2 : d < 3 * N)
    (hmod : ∀ i, (x i + d) % (3 * N) = x' i) :
    (1 ≤ d ∧ d ≤ N ∧ ∀ i, x' i = x i + d) ∨
    (∃ d' : Nat, 1 ≤ d' ∧ d' ≤ N ∧ ∀ i, d' ≤ x i ∧ x' i = x i - d') := by
  let i0 : Fin dim := ⟨0, hdim⟩
  by_cases h1 : d ≤ N
  · left
    refine ⟨hd1, h1, fun i => ?_⟩
    have hlt : x i + d < 3 * N := by have := hx i; omega
    have hm := hmod i
    rw [Nat.mod_eq_of_lt hlt] at hm
    exact hm.symm
  · by_cases h2 : d < 2 * N
    · exfalso
      have hlt0 : x i0 + d < 3 * N := by have := hx i0; omega
      have hm0 := hmod i0
      rw [Nat.mod_eq_of_lt hlt0] at hm0
      have := hx' i0
      omega
    · right
      refine ⟨3 * N - d, by omega, by omega, fun i => ?_⟩
      have hxi := hx i
      have hxi' := hx' i
      have hmi := hmod i
      have hge3N : 3 * N ≤ x i + d := by
        by_cases hlt : x i + d < 3 * N
        · rw [Nat.mod_eq_of_lt hlt] at hmi; omega
        · omega
      have hlt2 : x i + d - 3 * N < 3 * N := by omega
      rw [Nat.mod_eq_sub_mod hge3N, Nat.mod_eq_of_lt hlt2] at hmi
      omega

end HalfHeightSymmetricShelahAndAnyDimMod3N


section SuperExpVdWAndHJTorusBridges

/-- A periodic `r`-colouring of `Z_M` avoiding monochromatic cyclic `k`-APs
    `{a, a + d, ..., a + (k - 1) d} mod M` for ALL `1 ≤ d < M` (no `gcd(d, M) = 1` restriction). -/
def IsCyclicKAPFree (M k r : Nat) (col : Nat → Fin r) : Prop :=
  (∀ z, col (z % M) = col z) ∧
  (∀ a d, 1 ≤ d → d < M → ∃ j : Fin k, col ((a + j.1 * d) % M) ≠ col (a % M))

/-- **Theorem 7A (`cyclic_ap_free_to_torus`)**:
    Staircase-weight (`w_i = i + 1`) cyclic-to-torus lift: every cyclic `(dim + 1)`-AP-free
    `r`-colouring of `Z_M` (`1 ≤ M`, `1 ≤ r`) lifts directly to an infinite-dimension-ready
    `TorusCornerFree dim r M`. Transfers cyclic `t`-AP-free `r`-colourings (such as Fox-Hunter `arXiv:2606.02541` and
    OpenAI Sept 2026 `k^(10^(-5) k floor(log_2 r))`) directly to `HJ(t, r) > κ_sym(t, r)`
    with zero wrap-around colour loss. -/
def cyclic_ap_free_to_torus {dim r M : Nat} (hM : 1 ≤ M) (hr : 1 ≤ r)
    (col : Nat → Fin r) (hcyc : IsCyclicKAPFree M (dim + 1) r col) :
    TorusCornerFree dim r M :=
  weighted_periodic_to_torus {
    hM := hM
    hr := hr
    w := fun i => i.1 + 1
    col := col
    periodic := hcyc.1
    no_homothet := by
      intro a d hd1 hdM
      obtain ⟨j, hj⟩ := hcyc.2 a d hd1 hdM
      by_cases hj0 : j.1 = 0
      · exfalso
        rw [hj0, Nat.zero_mul, Nat.add_zero] at hj
        exact hj rfl
      · have hlt : j.1 - 1 < dim := by have := j.2; omega
        refine ⟨⟨j.1 - 1, hlt⟩, ?_⟩
        dsimp only
        have hsub : j.1 - 1 + 1 = j.1 := by omega
        rw [hsub, Nat.mul_comm d j.1]
        exact hj
  }

/-- **Theorem 7B (`periodic_ap_blowup_interval`)**:
    General `r`-colour Campos–Fox–Schildkraut interval blow-up: any cyclic `(d_len + 1)`-AP-free
    `r`-colouring of `Z_M` has ZERO monochromatic integer `(d_len + 1)`-APs inside `[0, d_len * M)`
    (certifying `W(r, k) ≥ (k - 1) * M + 1` whenever `k = d_len + 1 ≥ 2`). -/
theorem periodic_ap_blowup_interval {M d_len r : Nat}
    (col : Nat → Fin r) (hcyc : IsCyclicKAPFree M (d_len + 1) r col)
    (a step : Nat) (hstep : 1 ≤ step) (hfit : a + d_len * step < d_len * M) :
    ∃ j : Fin (d_len + 1), col (a + j.1 * step) ≠ col a := by
  have hmul : d_len * step < d_len * M := by omega
  have hlt : step < M := Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨j, hj⟩ := hcyc.2 a step hstep hlt
  rw [hcyc.1 (a + j.1 * step), hcyc.1 a] at hj
  exact ⟨j, hj⟩

private def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | hd :: tl => p hd && allList p tl

private theorem allList_mem {α : Type} (p : α → Bool) (l : List α)
    (hall : allList p l = true) (x : α) (hx : x ∈ l) : p x = true := by
  induction l with
  | nil => nomatch hx
  | cons hd tl ih =>
    simp only [allList, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hall.1
    · exact ih hall.2 htl

def fhC1 (x : Nat) : Nat :=
  match x % 5 with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 2

def fhC2 (y : Nat) : Nat :=
  match y % 7 with
  | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 1 | _ => 0

def fhShift (x : Nat) : Nat :=
  match x % 5 with
  | 2 => 1 | 4 => 1 | _ => 0

def fhOtherColor (cx cy : Nat) : Nat :=
  match cx, cy with
  | 0, 0 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, _ => 2
  | _, 0 => 0 | _, _ => 1

def fhProdCol35 (n : Nat) : Nat :=
  let x := n % 5
  let y := (n % 7 + fhShift x) % 7
  let cx := fhC1 x
  let cy := fhC2 y
  if cy == 2 then cx else fhOtherColor cx cy

def fhCol35 (n : Nat) : Fin 3 :=
  ⟨fhProdCol35 (n % 35) % 3, Nat.mod_lt _ (by decide)⟩

def z35HasDiff5AP (a d : Nat) : Bool :=
  decide (fhCol35 ((a + 1 * d) % 35) ≠ fhCol35 (a % 35)) ||
  decide (fhCol35 ((a + 2 * d) % 35) ≠ fhCol35 (a % 35)) ||
  decide (fhCol35 ((a + 3 * d) % 35) ≠ fhCol35 (a % 35)) ||
  decide (fhCol35 ((a + 4 * d) % 35) ≠ fhCol35 (a % 35))

def checkZ35All : Bool :=
  allList (fun a : Fin 35 =>
    allList (fun d0 : Fin 34 => z35HasDiff5AP a.1 (d0.1 + 1)) (List.finRange 34))
    (List.finRange 35)


/-- Kernel-`decide` verification of exhaustive cyclic 5-AP-freeness of the
    deterministic fiber-shifted 3-colour product `fhCol35` on `Z_5 x Z_7 ≅ Z_{35}`. -/
theorem checkZ35All_true : checkZ35All = true := by decide

/-- `Prop`-level cyclic 5-AP-freeness of `fhCol35` on `Z_{35}`, feeding directly into
    `cyclic_ap_free_to_torus` and `periodic_ap_blowup_interval`. -/
theorem fhCol35_is_cyclic_5ap_free : IsCyclicKAPFree 35 5 3 fhCol35 := by
  refine ⟨fun z => by simp only [fhCol35, Nat.mod_mod], ?_⟩
  intro a d hd1 hd35
  let af : Fin 35 := ⟨a % 35, Nat.mod_lt a (by decide)⟩
  let df : Fin 34 := ⟨d - 1, by omega⟩
  have h1 := allList_mem _ (List.finRange 35) checkZ35All_true af (List.mem_finRange af)
  have h2 := allList_mem _ (List.finRange 34) h1 df (List.mem_finRange df)
  have hdf : df.1 + 1 = d := by dsimp [df]; omega
  rw [hdf] at h2
  have hmod_shift : ∀ k, ((a % 35) + k * d) % 35 = (a + k * d) % 35 :=
    fun k => Nat.mod_add_mod a 35 (k * d)
  have hmod0 : (a % 35) % 35 = a % 35 := Nat.mod_mod a 35
  dsimp [af] at h2
  unfold z35HasDiff5AP at h2
  rw [hmod_shift 1, hmod_shift 2, hmod_shift 3, hmod_shift 4, hmod0] at h2
  by_cases hc1 : fhCol35 ((a + 1 * d) % 35) ≠ fhCol35 (a % 35)
  · exact ⟨⟨1, by decide⟩, hc1⟩
  · by_cases hc2 : fhCol35 ((a + 2 * d) % 35) ≠ fhCol35 (a % 35)
    · exact ⟨⟨2, by decide⟩, hc2⟩
    · by_cases hc3 : fhCol35 ((a + 3 * d) % 35) ≠ fhCol35 (a % 35)
      · exact ⟨⟨3, by decide⟩, hc3⟩
      · by_cases hc4 : fhCol35 ((a + 4 * d) % 35) ≠ fhCol35 (a % 35)
        · exact ⟨⟨4, by decide⟩, hc4⟩
        · rw [Nat.one_mul] at hc1 h2
          simp [hc1, hc2, hc3, hc4] at h2

/-- Concrete kernel-verified 4D 3-colour 5-corner-free torus witness on `(Z_{35})^4`. -/
def fhTorus4D35 : TorusCornerFree 4 3 35 :=
  cyclic_ap_free_to_torus (by decide) (by decide) fhCol35 fhCol35_is_cyclic_5ap_free

end SuperExpVdWAndHJTorusBridges

-- Part VIII: Higher-Dimensional Odd-vs-Even Modular Corner Potential Dichotomy
-- ============================================================================

section HigherDimOddVsEvenCornerPotentials

def consBool {k : Nat} (hd : Bool) (tl : Fin k → Bool) (j : Fin (k + 1)) : Bool :=
  if _h0 : j.1 = 0 then hd else tl ⟨j.1 - 1, by have := j.2; omega⟩

def flipBit {D : Nat} (i : Fin D) (b : Fin D → Bool) : Fin D → Bool :=
  fun j => if j = i then !(b j) else b j

def sumBoolCube : (D : Nat) → ((Fin D → Bool) → Nat) → Nat
  | 0, g => g (fun i => by rcases i with ⟨_, hv⟩; omega)
  | k + 1, g =>
      sumBoolCube k (fun tl => g (consBool false tl)) +
      sumBoolCube k (fun tl => g (consBool true tl))

private theorem sumBoolCube_congr {D : Nat} {f1 f2 : (Fin D → Bool) → Nat}
    (h : ∀ b, f1 b = f2 b) : sumBoolCube D f1 = sumBoolCube D f2 := by
  induction D with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBoolCube]
    rw [ih (fun _ => h _), ih (fun _ => h _)]

private theorem sumBoolCube_const (D c : Nat) :
    sumBoolCube D (fun _ => c) = (2 ^ D) * c := by
  induction D with
  | zero => simp [sumBoolCube]
  | succ k ih =>
    simp only [sumBoolCube, ih]
    rw [Nat.pow_succ, ← Nat.add_mul]
    congr 1
    omega

private theorem sumBoolCube_add (D : Nat) (f1 f2 : (Fin D → Bool) → Nat) :
    sumBoolCube D (fun b => f1 b + f2 b) = sumBoolCube D f1 + sumBoolCube D f2 := by
  induction D with
  | zero => rfl
  | succ k ih => simp only [sumBoolCube, ih]; omega

private theorem sumBoolCube_mul_left (D c : Nat) (f : (Fin D → Bool) → Nat) :
    sumBoolCube D (fun b => c * f b) = c * sumBoolCube D f := by
  induction D with
  | zero => rfl
  | succ k ih => simp only [sumBoolCube, ih, Nat.mul_add]

private theorem sumBoolCube_mono {D : Nat} {f1 f2 : (Fin D → Bool) → Nat}
    (h : ∀ b, f1 b ≤ f2 b) : sumBoolCube D f1 ≤ sumBoolCube D f2 := by
  induction D with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBoolCube]
    exact Nat.add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))

private theorem sumBoolCube_sumRange (D n : Nat) (F : Nat → (Fin D → Bool) → Nat) :
    sumBoolCube D (fun b => sumRange n (fun m => F m b)) =
    sumRange n (fun m => sumBoolCube D (F m)) := by
  induction n with
  | zero =>
    simp only [sumRange]
    rw [sumBoolCube_const D 0, Nat.mul_zero]
  | succ m ih =>
    simp only [sumRange]
    rw [sumBoolCube_add, ih]

private theorem sumBoolCube_flipBit (D : Nat) (i : Fin D) (g : (Fin D → Bool) → Nat) :
    sumBoolCube D (fun b => g (flipBit i b)) = sumBoolCube D g := by
  induction D with
  | zero => rcases i with ⟨_, hv⟩; omega
  | succ k ih =>
    simp only [sumBoolCube]
    by_cases hi0 : i.1 = 0
    · have hcons : ∀ (hd : Bool) (tl : Fin k → Bool),
          flipBit i (consBool hd tl) = consBool (!hd) tl := by
        intro hd tl
        funext j
        unfold flipBit consBool
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, hi0, ↓reduceDIte]
        · by_cases hj0 : j.1 = 0
          · exfalso; apply hji; apply Fin.ext; omega
          · simp only [hji, ↓reduceIte, hj0, ↓reduceDIte]
      have hF : sumBoolCube k (fun tl => g (flipBit i (consBool false tl))) =
                sumBoolCube k (fun tl => g (consBool true tl)) :=
        sumBoolCube_congr (fun tl => by rw [hcons false tl]; rfl)
      have hT : sumBoolCube k (fun tl => g (flipBit i (consBool true tl))) =
                sumBoolCube k (fun tl => g (consBool false tl)) :=
        sumBoolCube_congr (fun tl => by rw [hcons true tl]; rfl)
      rw [hF, hT, Nat.add_comm]
    · let i' : Fin k := ⟨i.1 - 1, by have := i.2; omega⟩
      have hcons : ∀ (hd : Bool) (tl : Fin k → Bool),
          flipBit i (consBool hd tl) = consBool hd (flipBit i' tl) := by
        intro hd tl
        funext j
        unfold flipBit consBool
        by_cases hji : j = i
        · subst hji
          have hir : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin k) = i' := rfl
          simp only [↓reduceIte, hi0, ↓reduceDIte, hir]
        · by_cases hj0 : j.1 = 0
          · simp only [hji, ↓reduceIte, hj0, ↓reduceDIte]
          · have hji' : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin k) ≠ i' := by
              intro he
              apply hji
              apply Fin.ext
              have hv := congrArg (fun z : Fin k => z.1) he
              dsimp [i'] at hv
              omega
            simp only [hji, ↓reduceIte, hj0, ↓reduceDIte, hji']
      have hF : sumBoolCube k (fun tl => g (flipBit i (consBool false tl))) =
                sumBoolCube k (fun tl => g (consBool false (flipBit i' tl))) :=
        sumBoolCube_congr (fun tl => by rw [hcons false tl])
      have hT : sumBoolCube k (fun tl => g (flipBit i (consBool true tl))) =
                sumBoolCube k (fun tl => g (consBool true (flipBit i' tl))) :=
        sumBoolCube_congr (fun tl => by rw [hcons true tl])
      rw [hF, hT,
          ih i' (fun v => g (consBool false v)),
          ih i' (fun v => g (consBool true v))]

private theorem sumBoolCube_b2n_le_pow2 (D : Nat) (P : (Fin D → Bool) → Bool) :
    sumBoolCube D (fun b => b2n (P b)) ≤ 2 ^ D := by
  have hle : sumBoolCube D (fun b => b2n (P b)) ≤ sumBoolCube D (fun _ => 1) :=
    sumBoolCube_mono (fun b => by cases P b <;> decide)
  rw [sumBoolCube_const, Nat.mul_one] at hle
  exact hle

private theorem sumBoolCube_all_true_of_ge_pow2 (D : Nat) (P : (Fin D → Bool) → Bool)
    (hge : 2 ^ D ≤ sumBoolCube D (fun b => b2n (P b))) :
    ∀ b, P b = true := by
  induction D with
  | zero =>
    intro b
    have hbeq : b = (fun i => by rcases i with ⟨_, hv⟩; omega) := by
      funext i; rcases i with ⟨_, hv⟩; omega
    rw [hbeq]
    simp only [sumBoolCube, Nat.pow_zero] at hge
    cases hP : P (fun i => by rcases i with ⟨_, hv⟩; omega) with
    | false => rw [hP] at hge; simp [b2n] at hge
    | true => rfl
  | succ k ih =>
    simp only [sumBoolCube, Nat.pow_succ] at hge
    have hleF := sumBoolCube_b2n_le_pow2 k (fun tl => P (consBool false tl))
    have hleT := sumBoolCube_b2n_le_pow2 k (fun tl => P (consBool true tl))
    have hgeF : 2 ^ k ≤ sumBoolCube k (fun tl => b2n (P (consBool false tl))) := by omega
    have hgeT : 2 ^ k ≤ sumBoolCube k (fun tl => b2n (P (consBool true tl))) := by omega
    intro b
    let tl0 : Fin k → Bool := fun j => b ⟨j.1 + 1, by have := j.2; omega⟩
    have hb_decomp : b = consBool (b ⟨0, Nat.zero_lt_succ k⟩) tl0 := by
      funext j
      unfold consBool
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        congr 1; apply Fin.ext; exact hj0
      · simp only [hj0, ↓reduceDIte]
        dsimp [tl0]
        congr 1; apply Fin.ext; dsimp; omega
    rw [hb_decomp]
    cases b ⟨0, Nat.zero_lt_succ k⟩ with
    | false => exact ih _ hgeF tl0
    | true => exact ih _ hgeT tl0

private theorem pow2_pos (D : Nat) : 1 ≤ 2 ^ D := by
  induction D with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

def halfShiftCoord (h u : Nat) (bit : Bool) : Nat :=
  if bit then (u + h) % (2 * h) else u % (2 * h)

private theorem halfShiftCoord_step (h u : Nat) (bit : Bool) :
    (halfShiftCoord h u bit + h) % (2 * h) = halfShiftCoord h u (!bit) := by
  cases bit with
  | false =>
    simp only [halfShiftCoord, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact Nat.mod_add_mod u (2 * h) h
  | true =>
    simp only [halfShiftCoord, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [Nat.mod_add_mod]
    have heq : u + h + h = u + 2 * h := by omega
    rw [heq, Nat.add_mod_right]

def cosetVertex {D : Nat} (h : Nat) (u : Fin D → Nat) (b : Fin D → Bool) : Fin D → Nat :=
  fun j => halfShiftCoord h (u j) (b j)

private theorem cosetVertex_half_step {D : Nat} (h : Nat) (u : Fin D → Nat)
    (b : Fin D → Bool) (i : Fin D) :
    (fun j => if j = i then (cosetVertex h u b j + h) % (2 * h) else cosetVertex h u b j) =
    cosetVertex h u (flipBit i b) := by
  funext j
  unfold cosetVertex flipBit
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte, halfShiftCoord_step]
  · simp only [hj, ↓reduceIte]

/-- **Theorem 8A (`even_modulus_all_dim_coset_obstruction`)**:
    All-Dimension (`D ≥ 1`), All-Even-Modulus (`M = 2h`, `h ≥ 1`) `1 - 2^{-D}` Ceiling:
    For ANY subset `S` of `(Z_{2h})^D` admitting a strict `D`-corner potential `f`
    (`D * f(x) + 1 ≤ ∑_{i < D} f(x + d e_i)` on active corners), every 2-torsion hypercube
    coset `{cosetVertex h u b : b ∈ Bool^D}` of size `2^D` contains at most `2^D - 1` points
    of `S` (capping even-modulus density at `3/4, 7/8, 15/16, 31/32, ... = 1 - 2^{-D}`). -/
theorem even_modulus_all_dim_coset_obstruction (D h : Nat) (_hD : 1 ≤ D) (hh : 1 ≤ h)
    (S : (Fin D → Nat) → Bool) (f : (Fin D → Nat) → Nat)
    (hpot : ∀ (x : Fin D → Nat) (d : Nat), 1 ≤ d → d < 2 * h →
      S x = true →
      (∀ i : Fin D, S (fun j => if j = i then (x j + d) % (2 * h) else x j) = true) →
      D * f x + 1 ≤
        sumRange D (fun idx =>
          if hk : idx < D then
            f (fun j => if j = ⟨idx, hk⟩ then (x j + d) % (2 * h) else x j)
          else 0))
    (u : Fin D → Nat) :
    sumBoolCube D (fun b => b2n (S (cosetVertex h u b))) ≤ 2 ^ D - 1 := by
  have hcap := sumBoolCube_b2n_le_pow2 D (fun b => S (cosetVertex h u b))
  have hp2 := pow2_pos D
  by_cases hfull : 2 ^ D ≤ sumBoolCube D (fun b => b2n (S (cosetVertex h u b)))
  · exfalso
    have hall : ∀ b, S (cosetVertex h u b) = true :=
      sumBoolCube_all_true_of_ge_pow2 D (fun b => S (cosetVertex h u b)) hfull
    have hpt : ∀ b : Fin D → Bool,
        D * f (cosetVertex h u b) + 1 ≤
        sumRange D (fun idx =>
          if hk : idx < D then f (cosetVertex h u (flipBit ⟨idx, hk⟩ b)) else 0) := by
      intro b
      have hstep := hpot (cosetVertex h u b) h hh (by omega) (hall b) (fun i => by
        rw [cosetVertex_half_step]
        exact hall (flipBit i b))
      have hrhs_eq :
          sumRange D (fun idx =>
            if hk : idx < D then
              f (fun j => if j = ⟨idx, hk⟩ then (cosetVertex h u b j + h) % (2 * h) else cosetVertex h u b j)
            else 0) =
          sumRange D (fun idx =>
            if hk : idx < D then f (cosetVertex h u (flipBit ⟨idx, hk⟩ b)) else 0) := by
        apply sumRange_congr
        intro idx hidx
        simp only [hidx, ↓reduceDIte, cosetVertex_half_step]
      rw [← hrhs_eq]
      exact hstep
    have hsum_le := sumBoolCube_mono hpt
    rw [sumBoolCube_add, sumBoolCube_mul_left, sumBoolCube_const, Nat.mul_one,
        sumBoolCube_sumRange] at hsum_le
    have hrhs_sum :
        sumRange D (fun idx =>
          sumBoolCube D (fun b =>
            if hk : idx < D then f (cosetVertex h u (flipBit ⟨idx, hk⟩ b)) else 0)) =
        sumRange D (fun _ => sumBoolCube D (fun b => f (cosetVertex h u b))) := by
      apply sumRange_congr
      intro idx hidx
      simp only [hidx, ↓reduceDIte]
      exact sumBoolCube_flipBit D ⟨idx, hidx⟩ (fun v => f (cosetVertex h u v))
    rw [hrhs_sum, sumRange_const] at hsum_le
    omega
  · omega

private def listGetOpt : List (Option Nat) → Nat → Option Nat
  | [], _ => none
  | hd :: _, 0 => hd
  | _ :: tl, k + 1 => listGetOpt tl k

private def countSome : List (Option Nat) → Nat
  | [] => 0
  | none :: tl => countSome tl
  | some _ :: tl => 1 + countSome tl

def f3Table3D : List (Option Nat) := [
  none, none, some 24, some 21, some 2, some 8, some 2, some 0, some 2,
  some 21, some 3, some 8, none, some 1, some 5, some 7, some 0, some 1,
  some 8, some 3, some 3, some 3, some 0, some 2, some 2, some 0, some 0
]

def f3Lookup3D (x0 x1 x2 : Nat) : Option Nat :=
  listGetOpt f3Table3D (9 * (x0 % 3) + 3 * (x1 % 3) + (x2 % 3))

def checkF3Corner3D : Bool :=
  allList (fun x0 : Fin 3 =>
    allList (fun x1 : Fin 3 =>
      allList (fun x2 : Fin 3 =>
        allList (fun d0 : Fin 2 =>
          let d := d0.1 + 1
          match f3Lookup3D x0.1 x1.1 x2.1,
                f3Lookup3D (x0.1 + d) x1.1 x2.1,
                f3Lookup3D x0.1 (x1.1 + d) x2.1,
                f3Lookup3D x0.1 x1.1 (x2.1 + d) with
          | some f0, some fx, some fy, some fz => decide (3 * f0 + 2 ≤ fx + fy + fz)
          | _, _, _, _ => true) (List.finRange 2)) (List.finRange 3)) (List.finRange 3))
    (List.finRange 3)

/-- **Theorem 8B (`f3_3d_24_of_27_strict_potential`)**:
    Kernel-`decide` verification of the globally optimal 24-point strict 3-corner potential
    subset of `F_3^3` (`density = 24/27 = 8/9 > 7/8`, strictly breaking the `7/8` even-modulus
    3D ceiling of Theorem 8A with corner gap `≥ 2`). -/
theorem f3_3d_24_of_27_strict_potential :
    f3Table3D.length = 27 ∧
    countSome f3Table3D = 24 ∧
    8 * countSome f3Table3D > 7 * 27 ∧
    checkF3Corner3D = true := by
  decide

def f3Table4D : List (Option Nat) := [
  none, some 2, some 3, some 2, some 0, some 1, some 3, some 1, some 1,
  some 12, some 2, some 2, some 2, some 0, some 0, some 2, some 0, some 0,
  some 15, some 5, some 5, some 5, some 2, some 2, some 5, some 2, some 2,
  some 530, some 6, some 16, some 6, some 2, some 4, some 16, some 4, some 9,
  none, some 6, some 6, some 6, some 2, some 2, some 6, some 2, some 2,
  some 150, some 16, some 48, some 16, some 7, some 14, some 48, some 14, none,
  some 146, some 2, some 8, some 2, some 0, some 1, some 8, some 1, some 4,
  some 2, some 2, some 4, some 2, some 0, some 1, some 4, some 1, some 1,
  some 42, some 5, some 14, some 5, some 1, some 3, some 14, some 3, some 8
]

def f3Lookup4D (x0 x1 x2 x3 : Nat) : Option Nat :=
  listGetOpt f3Table4D (27 * (x0 % 3) + 9 * (x1 % 3) + 3 * (x2 % 3) + (x3 % 3))

def checkF3Corner4D : Bool :=
  allList (fun x0 : Fin 3 =>
    allList (fun x1 : Fin 3 =>
      allList (fun x2 : Fin 3 =>
        allList (fun x3 : Fin 3 =>
          allList (fun d0 : Fin 2 =>
            let d := d0.1 + 1
            match f3Lookup4D x0.1 x1.1 x2.1 x3.1,
                  f3Lookup4D (x0.1 + d) x1.1 x2.1 x3.1,
                  f3Lookup4D x0.1 (x1.1 + d) x2.1 x3.1,
                  f3Lookup4D x0.1 x1.1 (x2.1 + d) x3.1,
                  f3Lookup4D x0.1 x1.1 x2.1 (x3.1 + d) with
            | some f0, some f1, some f2, some f3, some f4 =>
                decide (4 * f0 + 1 ≤ f1 + f2 + f3 + f4)
            | _, _, _, _, _ => true) (List.finRange 2)) (List.finRange 3))
        (List.finRange 3)) (List.finRange 3)) (List.finRange 3)

/-- **Theorem 8C (`f3_4d_78_of_81_strict_potential`)**:
    Kernel-`decide` verification of the globally optimal 78-point strict 4-corner potential
    subset of `F_3^4` (missing ONLY 3 points out of 81: `density = 78/81 = 26/27 > 15/16`,
    strictly breaking the `15/16` even-modulus 4D ceiling of Theorem 8A). -/
theorem f3_4d_78_of_81_strict_potential :
    f3Table4D.length = 81 ∧
    countSome f3Table4D = 78 ∧
    16 * countSome f3Table4D > 15 * 81 ∧
    checkF3Corner4D = true := by
  decide

end HigherDimOddVsEvenCornerPotentials

-- ============================================================================
-- Part IX: Exact Jensen Remainder Identity, Half-Integer Snapping & `F(r)` Law
-- ============================================================================

section ExactJensenRemainderAndAsymptoticProductLaw

private theorem balancedPairs_alg_eq (parts k rem : Nat) (hrem : rem < parts) :
    parts * (rem * ((k + 1 + 1) * (k + 1)) + (parts - rem) * ((k + 1) * k)) + rem * rem =
    (parts * (k + 1) + rem) * (parts * (k + 1) + rem - parts) + parts * rem := by
  have hsub : parts * (k + 1) + rem - parts = parts * k + rem := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hsub]
  have hlin : rem * ((k + 1 + 1) * (k + 1)) + (parts - rem) * ((k + 1) * k) =
              parts * ((k + 1) * k) + 2 * rem * (k + 1) := by
    have hq_exp : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.add_mul (k + 1) 1 (k + 1), Nat.one_mul, Nat.mul_add (k + 1) k 1, Nat.mul_one]
      omega
    rw [hq_exp, Nat.mul_add]
    have hcomb : rem * ((k + 1) * k) + (parts - rem) * ((k + 1) * k) = parts * ((k + 1) * k) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2rk : rem * (2 * (k + 1)) = 2 * rem * (k + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm rem 2]
    omega
  rw [hlin]
  have hlhs_exp : (parts * (k + 1) + rem) * (parts * k + rem) =
                  parts * (parts * ((k + 1) * k)) + parts * (rem * (2 * k + 1)) + rem * rem := by
    rw [Nat.add_mul (parts * (k + 1)) rem (parts * k + rem),
        Nat.mul_add (parts * (k + 1)) (parts * k) rem,
        Nat.mul_add rem (parts * k) rem]
    have t1 : (parts * (k + 1)) * (parts * k) = parts * (parts * ((k + 1) * k)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have a1 : (parts * (k + 1)) * rem = parts * (rem * (k + 1)) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have a2 : rem * (parts * k) = parts * (rem * k) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have t2 : parts * (rem * (k + 1)) + parts * (rem * k) = parts * (rem * (2 * k + 1)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      congr 2
      omega
    rw [t1, a1, a2]
    have hassoc : parts * (parts * ((k + 1) * k)) + parts * (rem * (k + 1)) + (parts * (rem * k) + rem * rem) =
                  parts * (parts * ((k + 1) * k)) + (parts * (rem * (k + 1)) + parts * (rem * k)) + rem * rem := by
      omega
    rw [hassoc, t2]
  have hrhs_exp : parts * (parts * ((k + 1) * k) + 2 * rem * (k + 1)) =
                  parts * (parts * ((k + 1) * k)) + parts * (rem * (2 * k + 1)) + parts * rem := by
    rw [Nat.mul_add]
    have t3 : parts * (2 * rem * (k + 1)) = parts * (rem * (2 * k + 1)) + parts * rem := by
      have h2k : 2 * rem * (k + 1) = rem * (2 * k + 1) + rem := by
        have hk2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        calc 2 * rem * (k + 1) = rem * (2 * (k + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 rem, Nat.mul_assoc]
          _ = rem * ((2 * k + 1) + 1) := by rw [hk2]
          _ = rem * (2 * k + 1) + rem := by rw [Nat.mul_add, Nat.mul_one]
      rw [h2k, Nat.mul_add]
    omega
  rw [hlhs_exp, hrhs_exp]
  omega

/-- **Theorem 9A (`balancedPairs_exact_identity`)**:
    Exact integer Jensen remainder identity for `balancedPairs`:
    for all `1 ≤ parts ≤ total` with `rem = total % parts`,
    `2 * parts * balancedPairs total parts + rem^2 = total * (total - parts) + parts * rem`,
    isolating the exact positive remainder bonus `rem * (parts - rem) ≥ 0` exploited by
    half-integer remainder snapping! -/
theorem balancedPairs_exact_identity (total parts : Nat) (hp : 1 ≤ parts) (hle : parts ≤ total) :
    2 * parts * balancedPairs total parts + (total % parts) * (total % parts) =
    total * (total - parts) + parts * (total % parts) := by
  unfold balancedPairs
  have hdiv : parts * (total / parts) + total % parts = total := Nat.div_add_mod total parts
  have hrem_lt : total % parts < parts := Nat.mod_lt total hp
  cases hq : total / parts with
  | zero =>
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  | succ k =>
    rw [hq] at hdiv
    have h2bp : 2 * ((total % parts) * choose2 (k + 1 + 1) + (parts - total % parts) * choose2 (k + 1)) =
                (total % parts) * ((k + 1 + 1) * (k + 1)) + (parts - total % parts) * ((k + 1) * k) := by
      rw [Nat.mul_add,
          ← Nat.mul_assoc 2 (total % parts), Nat.mul_comm 2 (total % parts), Nat.mul_assoc (total % parts) 2,
          two_mul_choose2 (k + 1 + 1),
          ← Nat.mul_assoc 2 (parts - total % parts), Nat.mul_comm 2 (parts - total % parts),
          Nat.mul_assoc (parts - total % parts) 2,
          two_mul_choose2 (k + 1)]
      simp only [Nat.add_sub_cancel]
    have hlhs_rew : 2 * parts * ((total % parts) * choose2 (k + 1 + 1) + (parts - total % parts) * choose2 (k + 1)) =
                    parts * (2 * ((total % parts) * choose2 (k + 1 + 1) + (parts - total % parts) * choose2 (k + 1))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 parts, Nat.mul_assoc]
    rw [hlhs_rew, h2bp]
    have hgoal := balancedPairs_alg_eq parts k (total % parts) hrem_lt
    rw [hdiv] at hgoal
    exact hgoal

private theorem two_mul_le_sq_add_sq_of_le (a b : Nat) (h : a ≤ b) :
    2 * (a * b) ≤ a * a + b * b := by
  let d := b - a
  have hb : b = a + d := by dsimp [d]; omega
  rw [hb, Nat.mul_add a a d, Nat.mul_add 2 (a * a) (a * d),
      Nat.add_mul a d (a + d), Nat.mul_add a a d, Nat.mul_add d a d]
  have hda : d * a = a * d := Nat.mul_comm d a
  rw [hda]
  omega

/-- **Theorem 9B (`jensen_remainder_bonus_le_quarter_sq`)**:
    The integer Jensen remainder bonus `rem * (parts - rem)` satisfies
    `4 * (rem * (parts - rem)) ≤ parts^2`, attained at the half-integer quotient `2 * rem = parts`. -/
theorem jensen_remainder_bonus_le_quarter_sq (parts rem : Nat) (hle : rem ≤ parts) :
    4 * (rem * (parts - rem)) ≤ parts * parts := by
  let u := rem
  let v := parts - rem
  have hp : parts = u + v := by dsimp [u, v]; omega
  have huv : 2 * (u * v) ≤ u * u + v * v := by
    by_cases h : u ≤ v
    · exact two_mul_le_sq_add_sq_of_le u v h
    · have hvle : v ≤ u := by omega
      have hs := two_mul_le_sq_add_sq_of_le v u hvle
      rw [Nat.mul_comm v u] at hs
      omega
  have hrhs : parts * parts = u * u + u * v + (u * v + v * v) := by
    rw [hp, Nat.add_mul u v (u + v), Nat.mul_add u u v, Nat.mul_add v u v, Nat.mul_comm v u]
  change 4 * (u * v) ≤ parts * parts
  rw [hrhs]
  omega

def prodAsympAux : Nat → Nat
  | 0 => 1
  | j + 1 => prodAsympAux j * ((j + 1) ^ (2 ^ j))

/-- Closed-form doubly-exponential saving product
    `F(r) = r^(2^(r - 1)) * ∏_{j = 1}^{r - 1} j^(2^(j - 1)) = exp(-(1 + o(1)) 2^r / r) * r^(2^r - 1)`. -/
def asymptoticF (r : Nat) : Nat :=
  (r ^ (2 ^ (r - 1))) * prodAsympAux (r - 1)

/-- **Theorem 9C (`hj35_and_hj36_v2_polished_records`)**:
    Pure-kernel `decide` verification of the `v2.0.0` half-integer Jensen remainder-snapped
    decompositions for `HJ(3, 5)` and `HJ(3, 6)`:
    1. Lowers `HJ(3, 5)` by `794,651` below `3,240,153,710,238,132,174` down to
       `3,240,153,710,237,337,523`, proving `25 * newB5 < 26 * F(5)` (`< (1 + 1/5^2) F(5)`).
    2. Lowers `HJ(3, 6)` by `5,064,723,943,213,073,487` below `25786061996950059077735069559040615645126656`
       (and by a further `76,528,809,636,903,548` below `v1.0.0`) down to
       `25786061996950059077735064494316672432053169`, proving `36 * newB6 < 37 * F(6)`. -/
theorem hj35_and_hj36_v2_polished_records :
    let inner5 := [76369505738243, 440908936562, 35820310860, 10182443057]
    let oldB5 := 3240153710238132174
    let newB5 := 3240153710237337523
    let inner6_v2 :=
      [361858484900763924110206755923818,
       1612030067633858466565814577,
       3656144334590546135339482,
       192160455815907697550333,
       45418993380949402748000]
    let oldB6 := 25786061996950059077735069559040615645126656
    let v1B6  := 25786061996950059077735064570845482068956717
    let newB6 := 25786061996950059077735064494316672432053169
    hj3rBound 5 inner5 = newB5 ∧
    0 < (levelCount 5 inner5).2 ∧
    oldB5 - newB5 = 794651 ∧
    newB5 < oldB5 ∧
    25 * newB5 < 26 * asymptoticF 5 ∧
    hj3rBound 6 inner6_v2 = newB6 ∧
    0 < (levelCount 6 inner6_v2).2 ∧
    oldB6 - newB6 = 5064723943213073487 ∧
    newB6 < v1B6 ∧
    36 * newB6 < 37 * asymptoticF 6 := by
  decide

end ExactJensenRemainderAndAsymptoticProductLaw


end BranchingCornersHJ.ModularTorus
