/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.WalshIsingConservation

/-!
# Run-Count Excess & Weighted Shadow-Deficit Hierarchy

This module extends `VTlean.WalshIsingConservation` into an all-`n` hierarchy relating
`|C| - |VT_0(n)|` directly to:

1. **Uncovered Shadow Set (`uncoveredShadows C := univ \ C.biUnion dS`)**:
   `(uncoveredShadows C).card = shadowDeficit C` and
   `(∑ x ∈ C, |dS(x)|) + |(uncoveredShadows C)| = 2^(n - 1)`.
2. **Low-Run Excess (`lowRunExcess C := ∑_{x ∈ C} (r_avg - |dS(x)|)`, `r_avg = (n + 1)/2`)**:
   exact rational identity
   `|C| - |VT_0(n)| = (2 / (n + 1)) * (lowRunExcess C - lowRunExcess (VT_0(n)) - |Uncovered(C)|)`
   and quantized optimality equivalence `|C| ≤ |VT_0(n)|`.
3. **Run-Bucket Moment Hierarchy (`runBucket C r := {x ∈ C | |dS(x)| = r}`)**:
   exact `0`th moment (`|C|`), `1`st moment (`∑ |dS(x)|`), stratified `lowRunExcess`, and
   `2`nd central run-variance Cauchy–Schwarz bound
   `(lowRunExcess C)^2 ≤ |C| * ∑_{x ∈ C} (|dS(x)| - r_avg)^2`.
4. **Weighted Shadow-Deficit Hierarchy (`weightedShadowDeficit C u := ∑_{y ∈ Uncovered(C)} u y`)**:
   for arbitrary dual shadow potentials `u : List.Vector B (n - 1) → Rat` and specifically for the
   `VT_0(n)` parent-reciprocal potential `vt0ParentPotential`, proving the exact conservation ledger
   `|VT_0(n)| - |C| = weightedShadowDeficit C u_0 + ∑_{x ∈ C} (∑_{y ∈ dS(x)} u_0(y) - 1)`.
-/

open B List.Vector Finset BigOperators

variable {n : Nat}

/-- Explicit set of uncovered deletion shadows `2^(n - 1) \ ⋃_{x ∈ C} dS(x)`. -/
def uncoveredShadows (C : Finset (List.Vector B n)) : Finset (List.Vector B (n - 1)) :=
  Finset.univ \ C.biUnion dS

/-- Ambient average run count `r_avg(n) = (n + 1) / 2` over `{0, 1}^n`. -/
def avgRunLength (n : Nat) : Rat :=
  ((n + 1 : Nat) : Rat) / 2

/-- Per-codeword low-run excess `r_avg(n) - |dS(x)|`. -/
def wordLowRunExcess (x : List.Vector B n) : Rat :=
  avgRunLength n - ((dS x).card : Rat)

/-- Total low-run excess `∑_{x ∈ C} (r_avg(n) - |dS(x)|)` of a code `C`. -/
def lowRunExcess (C : Finset (List.Vector B n)) : Rat :=
  ∑ x ∈ C, wordLowRunExcess x

/-- Stratum of codewords in `C` with exact deletion-sphere size (run count) `r`. -/
def runBucket (C : Finset (List.Vector B n)) (r : Nat) : Finset (List.Vector B n) :=
  C.filter (fun x => (dS x).card = r)

/-- Number of codewords in `C` having exact run count `r`. -/
def runBucketCard (C : Finset (List.Vector B n)) (r : Nat) : Nat :=
  (runBucket C r).card

/-- Weighted uncovered-shadow deficit `∑_{y ∈ univ \ ⋃_{x ∈ C} dS(x)} u(y)`. -/
def weightedShadowDeficit (C : Finset (List.Vector B n))
    (u : List.Vector B (n - 1) → Rat) : Rat :=
  ∑ y ∈ uncoveredShadows C, u y

/-- Local dual-potential coverage surplus `(∑_{y ∈ dS(x)} u(y)) - 1` on codeword `x`. -/
def wordPotentialExcess (x : List.Vector B n)
    (u : List.Vector B (n - 1) → Rat) : Rat :=
  (∑ y ∈ dS x, u y) - 1

/-! ### Section 1: Uncovered Shadows & Exact Low-Run Excess Identity -/

/-- The cardinality of `uncoveredShadows C` equals `shadowDeficit C` unconditionally. -/
theorem card_uncoveredShadows_eq_shadowDeficit (C : Finset (List.Vector B n)) :
    (uncoveredShadows C).card = shadowDeficit C := by
  unfold uncoveredShadows shadowDeficit
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_vector_sub_one n]

/-- Covered sphere volume plus `|(uncoveredShadows C)|` partitions all `2^(n - 1)` shadows. -/
theorem run_sum_add_card_uncoveredShadows (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    (∑ x ∈ C, (dS x).card) + (uncoveredShadows C).card = 2 ^ (n - 1) := by
  rw [card_uncoveredShadows_eq_shadowDeficit C]
  exact run_sum_add_shadowDeficit_eq C hC

lemma two_mul_wordLowRunExcess (x : List.Vector B n) :
    2 * wordLowRunExcess x = (wordSpinExcess x : Rat) := by
  unfold wordLowRunExcess avgRunLength wordSpinExcess
  push_cast
  ring

/-- `lowRunExcess C` is exactly half of the Boolean Walsh–Ising spin alignment `codeIsingSpin C`. -/
theorem two_mul_lowRunExcess_eq_codeIsingSpin (C : Finset (List.Vector B n)) :
    2 * lowRunExcess C = (codeIsingSpin C : Rat) := by
  unfold lowRunExcess codeIsingSpin
  rw [Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact two_mul_wordLowRunExcess x

/-- Exact all-`n` rational relation between `|C|`, `lowRunExcess C`, and `|uncoveredShadows C|`:
`r_avg(n) * |C| + |uncoveredShadows C| = 2^(n - 1) + lowRunExcess C` for `0 < n`. -/
theorem avgRun_mul_card_add_uncovered_eq (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    avgRunLength n * (C.card : Rat) + ((uncoveredShadows C).card : Rat) =
      (2 ^ (n - 1) : Rat) + lowRunExcess C := by
  have h_ising_int := walsh_ising_deficit_identity C hn hC
  have h_ising_rat :
      (((n + 1 : Int) * (C.card : Int) + 2 * (shadowDeficit C : Int) : Int) : Rat) =
        (((2 ^ n : Int) + codeIsingSpin C : Int) : Rat) := by
    exact_mod_cast h_ising_int
  push_cast at h_ising_rat
  have h_spin := two_mul_lowRunExcess_eq_codeIsingSpin C
  have h_uncov : ((uncoveredShadows C).card : Rat) = (shadowDeficit C : Rat) := by
    exact_mod_cast card_uncoveredShadows_eq_shadowDeficit C
  have h_pow_nat : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have h_pow_rat : (2 ^ n : Rat) = 2 * (2 ^ (n - 1) : Rat) := by
    exact_mod_cast h_pow_nat
  unfold avgRunLength
  push_cast
  linarith

lemma uncoveredShadows_vtCode_eq_empty (a : Nat) (hn : 0 < n) :
    uncoveredShadows (Finset.VTCode n a) = ∅ := by
  rw [← Finset.card_eq_zero, card_uncoveredShadows_eq_shadowDeficit]
  exact shadowDeficit_vtCode_eq_zero a hn

/-- **All-`n` Run-Count Excess & Uncovered-Shadow Difference Formula**:
for `0 < n` and any SDECC `C`, `|C| - |VT_0(n)|` equals `(2 / (n + 1))` times
`lowRunExcess C - lowRunExcess (VT_0(n)) - |(uncoveredShadows C)|`. -/
theorem card_sub_vt0_eq_lowRunExcess_sub_uncovered (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) - ((Finset.VTCode n 0).card : Rat) =
      (2 / ((n + 1 : Nat) : Rat)) *
        (lowRunExcess C - lowRunExcess (Finset.VTCode n 0) -
          ((uncoveredShadows C).card : Rat)) := by
  have h_C := avgRun_mul_card_add_uncovered_eq C hn hC
  have h_vt := avgRun_mul_card_add_uncovered_eq (Finset.VTCode n 0) hn
    (vtCode_is_OptimalCodeCandidate n 0)
  rw [uncoveredShadows_vtCode_eq_empty 0 hn, Finset.card_empty, Nat.cast_zero, add_zero] at h_vt
  have h_nz : ((n + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold avgRunLength at h_C h_vt
  have h_diff :
      (((n + 1 : Nat) : Rat) / 2) * ((C.card : Rat) - ((Finset.VTCode n 0).card : Rat)) =
        lowRunExcess C - lowRunExcess (Finset.VTCode n 0) -
          ((uncoveredShadows C).card : Rat) := by
    linarith
  rw [← h_diff]
  field_simp [h_nz]

/-- Optimality equivalence in terms of `lowRunExcess` and `|(uncoveredShadows C)|`. -/
theorem card_le_vt0_iff_lowRunExcess_le_add_uncovered (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card ↔
      lowRunExcess C ≤
        lowRunExcess (Finset.VTCode n 0) + ((uncoveredShadows C).card : Rat) := by
  have h_eq := card_sub_vt0_eq_lowRunExcess_sub_uncovered C hn hC
  have h_pos : (0 : Rat) < 2 / ((n + 1 : Nat) : Rat) := by positivity
  constructor
  · intro h_le
    have h_rat : (C.card : Rat) - ((Finset.VTCode n 0).card : Rat) ≤ 0 := by
      have hc : (C.card : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := by exact_mod_cast h_le
      linarith
    rw [h_eq] at h_rat
    have h_inner :
        lowRunExcess C - lowRunExcess (Finset.VTCode n 0) -
          ((uncoveredShadows C).card : Rat) ≤ 0 := by
      nlinarith
    linarith
  · intro h_bound
    have h_nonpos :
        lowRunExcess C - lowRunExcess (Finset.VTCode n 0) -
          ((uncoveredShadows C).card : Rat) ≤ 0 := by
      linarith
    have h_diff_le : (C.card : Rat) - ((Finset.VTCode n 0).card : Rat) ≤ 0 := by
      rw [h_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h_pos) h_nonpos
    have h_card_rat : (C.card : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := by linarith
    exact_mod_cast h_card_rat

/-! ### Section 2: Run-Bucket Moment Hierarchy (0th, 1st & 2nd Central Moments) -/

lemma dS_card_lt_length_add_two (x : List.Vector B n) : (dS x).card < n + 2 := by
  cases n with
  | zero =>
    have h_sub : dS x ⊆ (Finset.univ : Finset (List.Vector B 0)) := Finset.subset_univ _
    have h_le := Finset.card_le_card h_sub
    have h_u : (Finset.univ : Finset (List.Vector B 0)).card = 1 := card_univ_vector_sub_one 1
    omega
  | succ m =>
    have h_cum : ∀ k ≤ m + 1, (cumulativeDels x k).card ≤ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ih =>
        rw [cumulativeDels_succ]
        have h_ins := Finset.card_insert_le (sDel x k') (cumulativeDels x k')
        have h_prev := ih (by omega)
        omega
    have h_eq : dS x = cumulativeDels x (m + 1) := rfl
    rw [h_eq]
    have h_le := h_cum (m + 1) (le_refl _)
    omega

/-- `0`th Run-Moment Identity: summing `runBucketCard C r` over `r < n + 2` recovers `|C|`. -/
theorem sum_runBucketCard_eq_card (C : Finset (List.Vector B n)) :
    (∑ r ∈ Finset.range (n + 2), runBucketCard C r) = C.card := by
  unfold runBucketCard runBucket
  have h_part :
      C = (Finset.range (n + 2)).biUnion (fun r => C.filter (fun x => (dS x).card = r)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨(dS x).card, dS_card_lt_length_add_two x, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have h_disj :
      (Finset.range (n + 2) : Set Nat).PairwiseDisjoint
        (fun r => C.filter (fun x => (dS x).card = r)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    omega
  conv_rhs => rw [h_part]
  exact (Finset.card_biUnion h_disj).symm

/-- `1`st Run-Moment Identity: `∑_{r < n + 2} r * |runBucket C r| = ∑_{x ∈ C} |dS(x)|`. -/
theorem weighted_sum_runBucketCard_eq_run_sum (C : Finset (List.Vector B n)) :
    (∑ r ∈ Finset.range (n + 2), r * runBucketCard C r) = ∑ x ∈ C, (dS x).card := by
  unfold runBucketCard runBucket
  have h_part :
      C = (Finset.range (n + 2)).biUnion (fun r => C.filter (fun x => (dS x).card = r)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨(dS x).card, dS_card_lt_length_add_two x, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have h_disj :
      (Finset.range (n + 2) : Set Nat).PairwiseDisjoint
        (fun r => C.filter (fun x => (dS x).card = r)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    omega
  conv_rhs => rw [h_part]
  rw [Finset.sum_biUnion h_disj]
  apply Finset.sum_congr rfl
  intro r _
  have h_each : ∀ x ∈ C.filter (fun x => (dS x).card = r), (dS x).card = r := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Stratified expansion of `lowRunExcess C` across run-length buckets `r = 0..n + 1`. -/
theorem lowRunExcess_eq_sum_runBuckets (C : Finset (List.Vector B n)) :
    lowRunExcess C =
      ∑ r ∈ Finset.range (n + 2),
        (avgRunLength n - (r : Rat)) * (runBucketCard C r : Rat) := by
  have h0 : (C.card : Rat) = ∑ r ∈ Finset.range (n + 2), (runBucketCard C r : Rat) := by
    exact_mod_cast (sum_runBucketCard_eq_card C).symm
  have h1 :
      (∑ x ∈ C, ((dS x).card : Rat)) =
        ∑ r ∈ Finset.range (n + 2), (r : Rat) * (runBucketCard C r : Rat) := by
    exact_mod_cast (weighted_sum_runBucketCard_eq_run_sum C).symm
  unfold lowRunExcess wordLowRunExcess
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (C.card : Rat), h0, h1,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- `2`nd Central Run-Moment Cauchy–Schwarz Bound: the squared low-run excess `(lowRunExcess C)^2`
is bounded above by `|C|` times the `2`nd central run-count moment around `avgRunLength n`. -/
theorem lowRunExcess_sq_le_card_mul_second_moment (C : Finset (List.Vector B n)) :
    (lowRunExcess C) ^ 2 ≤
      (C.card : Rat) * ∑ x ∈ C, (((dS x).card : Rat) - avgRunLength n) ^ 2 := by
  by_cases h_emp : C = ∅
  · subst h_emp
    simp [lowRunExcess]
  · have h_nonemp : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr h_emp
    have h_pos_nat : 0 < C.card := Finset.card_pos.mpr h_nonemp
    have h_pos : (0 : Rat) < (C.card : Rat) := by exact_mod_cast h_pos_nat
    have h_nz : (C.card : Rat) ≠ 0 := ne_of_gt h_pos
    let μ : Rat := lowRunExcess C / (C.card : Rat)
    have h_var_nonneg : (0 : Rat) ≤ ∑ x ∈ C, (wordLowRunExcess x - μ) ^ 2 := by
      apply Finset.sum_nonneg
      intro x _
      exact sq_nonneg _
    have h_expand :
        (∑ x ∈ C, (wordLowRunExcess x - μ) ^ 2) =
          (∑ x ∈ C, (wordLowRunExcess x) ^ 2) -
            2 * μ * lowRunExcess C + (C.card : Rat) * μ ^ 2 := by
      have h_sq : ∀ x ∈ C,
          (wordLowRunExcess x - μ) ^ 2 =
            (wordLowRunExcess x) ^ 2 - (2 * μ * wordLowRunExcess x) + μ ^ 2 := by
        intro x _
        ring
      rw [Finset.sum_congr rfl h_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h_sym_sq :
        (∑ x ∈ C, (wordLowRunExcess x) ^ 2) =
          ∑ x ∈ C, (((dS x).card : Rat) - avgRunLength n) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      unfold wordLowRunExcess
      ring
    rw [h_sym_sq] at h_expand
    have h_mul_var :
        0 ≤ (C.card : Rat) * (∑ x ∈ C, (wordLowRunExcess x - μ) ^ 2) :=
      mul_nonneg (le_of_lt h_pos) h_var_nonneg
    rw [h_expand] at h_mul_var
    have h_simp :
        (C.card : Rat) *
            ((∑ x ∈ C, (((dS x).card : Rat) - avgRunLength n) ^ 2) -
              2 * μ * lowRunExcess C + (C.card : Rat) * μ ^ 2) =
          (C.card : Rat) * (∑ x ∈ C, (((dS x).card : Rat) - avgRunLength n) ^ 2) -
            (lowRunExcess C) ^ 2 := by
      dsimp only [μ]
      field_simp [h_nz]
      ring
    linarith

/-! ### Section 3: Weighted Shadow-Deficit Hierarchy & `VT_0(n)` Parent-Reciprocal Ledger -/

/-- **Weighted Shadow-Deficit Master Identity**: for any SDECC `C` and any shadow potential
`u : List.Vector B (n - 1) → Rat`, code size plus weighted uncovered-shadow deficit plus local
potential excess equals total ambient potential `∑_y u(y)`. -/
theorem weighted_shadow_deficit_master_identity (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (u : List.Vector B (n - 1) → Rat) :
    (C.card : Rat) + weightedShadowDeficit C u +
        (∑ x ∈ C, wordPotentialExcess x u) =
      ∑ y : List.Vector B (n - 1), u y := by
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by
    intro x hx y hy hne
    exact hC x hx y hy hne
  have h_cov : (∑ y ∈ C.biUnion dS, u y) = ∑ x ∈ C, ∑ y ∈ dS x, u y :=
    Finset.sum_biUnion h_disj
  have h_part :
      (∑ y ∈ C.biUnion dS, u y) + weightedShadowDeficit C u =
        ∑ y : List.Vector B (n - 1), u y := by
    unfold weightedShadowDeficit uncoveredShadows
    exact Finset.sum_add_sum_compl (C.biUnion dS) u
  have h_exc :
      (∑ x ∈ C, wordPotentialExcess x u) =
        (∑ x ∈ C, ∑ y ∈ dS x, u y) - (C.card : Rat) := by
    unfold wordPotentialExcess
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

lemma weightedShadowDeficit_nonneg (C : Finset (List.Vector B n))
    (u : List.Vector B (n - 1) → Rat) (hu : ∀ y, 0 ≤ u y) :
    0 ≤ weightedShadowDeficit C u := by
  unfold weightedShadowDeficit
  exact Finset.sum_nonneg (fun y _ => hu y)

/-- Deficit-tightened LP dual upper bound: if `u ≥ 0` covers every `x ∈ C` (`1 ≤ ∑_{y ∈ dS x} u y`),
then `|C| + weightedShadowDeficit C u ≤ ∑_y u(y)`. -/
theorem card_add_weightedShadowDeficit_le (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (u : List.Vector B (n - 1) → Rat)
    (h_cover : ∀ x ∈ C, 1 ≤ ∑ y ∈ dS x, u y) :
    (C.card : Rat) + weightedShadowDeficit C u ≤ ∑ y : List.Vector B (n - 1), u y := by
  have h_master := weighted_shadow_deficit_master_identity C hC u
  have h_exc_nonneg : (0 : Rat) ≤ ∑ x ∈ C, wordPotentialExcess x u := by
    apply Finset.sum_nonneg
    intro x hx
    unfold wordPotentialExcess
    have hc := h_cover x hx
    linarith
  linarith

lemma vtCode_is_PerfectCodeCandidate (a : Nat) (hn : 0 < n) :
    is_PerfectCodeCandidate (Finset.VTCode n a) :=
  (perfect_iff_shadowDeficit_eq_zero (Finset.VTCode n a)
    (vtCode_is_OptimalCodeCandidate n a)).mpr (shadowDeficit_vtCode_eq_zero a hn)

/-- Canonical `VT_0(n)` parent-reciprocal shadow potential `u_0(y) = 1 / |dS(p_{VT_0}(y))|`. -/
noncomputable def vt0ParentPotential (hn : 0 < n) (y : List.Vector B (n - 1)) : Rat :=
  ((dS (perfectParent (Finset.VTCode n 0) (vtCode_is_PerfectCodeCandidate 0 hn) y)).card : Rat)⁻¹

lemma vt0ParentPotential_nonneg (hn : 0 < n) (y : List.Vector B (n - 1)) :
    0 ≤ vt0ParentPotential hn y := by
  unfold vt0ParentPotential
  positivity

lemma sum_vt0ParentPotential_eq_card_vt0 (hn : 0 < n) :
    (∑ y : List.Vector B (n - 1), vt0ParentPotential hn y) =
      ((Finset.VTCode n 0).card : Rat) :=
  (perfect_code_reciprocal_degree_identity (Finset.VTCode n 0)
    (vtCode_is_PerfectCodeCandidate 0 hn) hn).symm

/-- **`VT_0(n)` Parent-Reciprocal Divergence Ledger**: for `0 < n` and any SDECC `C`,
`|VT_0(n)| - |C|` splits into the non-negative uncovered `VT_0`-parent potential plus the sum over
`x ∈ C` of `(∑_{y ∈ dS(x)} 1 / |dS(p_{VT_0}(y))| - 1)`. -/
theorem vt0_sub_card_eq_parent_reciprocal_ledger (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    ((Finset.VTCode n 0).card : Rat) - (C.card : Rat) =
      weightedShadowDeficit C (vt0ParentPotential hn) +
        ∑ x ∈ C, wordPotentialExcess x (vt0ParentPotential hn) := by
  have h_master := weighted_shadow_deficit_master_identity C hC (vt0ParentPotential hn)
  rw [sum_vt0ParentPotential_eq_card_vt0 hn] at h_master
  linarith

/-- Sufficient parent-reciprocal divergence condition for `|C| ≤ |VT_0(n)|`: since
`weightedShadowDeficit C (vt0ParentPotential hn) ≥ 0`, having net reciprocal-potential divergence
strictly above `-1` (`-1 < ∑_{x ∈ C} wordPotentialExcess x u_0`) immediately implies
`C.card ≤ (Finset.VTCode n 0).card`. -/
theorem card_le_vt0_of_parent_reciprocal_divergence (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C)
    (h_div : (-1 : Rat) < ∑ x ∈ C, wordPotentialExcess x (vt0ParentPotential hn)) :
    C.card ≤ (Finset.VTCode n 0).card := by
  have h_ledger := vt0_sub_card_eq_parent_reciprocal_ledger C hn hC
  have h_def_nonneg : 0 ≤ weightedShadowDeficit C (vt0ParentPotential hn) :=
    weightedShadowDeficit_nonneg C (vt0ParentPotential hn) (vt0ParentPotential_nonneg hn)
  have h_diff_gt : (-1 : Rat) < ((Finset.VTCode n 0).card : Rat) - (C.card : Rat) := by
    linarith
  have h_lt_succ : (C.card : Rat) < ((Finset.VTCode n 0).card : Rat) + 1 := by linarith
  have h_nat_lt : C.card < (Finset.VTCode n 0).card + 1 := by exact_mod_cast h_lt_succ
  omega
