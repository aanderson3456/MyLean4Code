/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Cuculiere
import VTlean.KulkarniKiyavash

open B List.Vector Finset BigOperators

/-!
# Unconditional Asymptotic `(1 + ε)` Optimality of `VT_0(n)` (Levenshtein 1965, `Pillar 5`)

This module proves unconditionally—with zero `sorry` and zero open hypotheses—that
Varshamov–Tenengolts codes `VT_0(n)` are asymptotically optimal among all binary
single-deletion-correcting codes as `n → ∞`:

1. `levenshtein_two_pow_le_succ_mul_vt0`:
   `2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card` for all `n : Nat`, via exact VT coset
   partitioning of `{0,1}^n` and `Cuculiere.VTCode_zero_is_max`.
2. `levenshtein_run_truncation_bound`:
   `r * C.card ≤ 2 ^ (n - 1) + (r - 1) * (C.filter (fun x => (dS x).card < r)).card`
   for all `0 < r` and every `is_OptimalCodeCandidate C`.
3. `levenshtein_centered_run_second_moment` & `levenshtein_centered_run_fourth_moment`:
   Exact all-`n` central second moment `(n - 1) * 2^n` and fourth moment
   `(3(n - 1)^2 - 2(n - 1)) * 2^n` of `2 * |dS x| - (n + 1)` over `{0,1}^n`, giving
   both quadratic and quartic Chebyshev/Markov low-run tail bounds.
4. `levenshtein_vt0_asymptotically_optimal`:
   For every `ε : Rat` with `0 < ε`, there exists `N : Nat` such that for all `n ≥ N`
   and every `is_OptimalCodeCandidate C` in `List.Vector B n`,
   `(C.card : Rat) ≤ (1 + ε) * ((Finset.VTCode n 0).card : Rat)`.
-/

/-! ## Section 1: All-`n` VT Coset Partition Lower Bound on `|VT_0(n)|` -/

private lemma univ_vector_card_eq_two_pow (m : Nat) :
    (Finset.univ : Finset (List.Vector B m)).card = 2 ^ m := by
  rw [Finset.card_univ]
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin]

/-- The `n + 1` Varshamov–Tenengolts cosets `VT_0(n), …, VT_n(n)` partition `{0,1}^n`,
so their cardinalities sum to `2 ^ n`. -/
theorem levenshtein_vt_coset_sum_eq_two_pow (n : Nat) :
    (∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card) = 2 ^ n := by
  have h_disj : ((Finset.range (n + 1) : Finset Nat) : Set Nat).PairwiseDisjoint
      (fun a => Finset.VTCode n a) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_VTCode, _root_.mem_VTCode] at hx₁ hx₂
    rw [Nat.mod_eq_of_lt ha₁] at hx₁
    rw [Nat.mod_eq_of_lt ha₂] at hx₂
    exact hne (hx₁.symm.trans hx₂)
  have h_union : (Finset.range (n + 1)).biUnion (fun a => Finset.VTCode n a) =
      (Finset.univ : Finset (List.Vector B n)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_VTCode,
      _root_.mem_VTCode, Finset.mem_univ, iff_true]
    refine ⟨moment x % (n + 1), Nat.mod_lt _ (Nat.succ_pos n), ?_⟩
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos n))]
  rw [← Finset.card_biUnion h_disj, h_union, univ_vector_card_eq_two_pow]

/-- All-`n` VT₀ Partition Lower Bound: `(n + 1) * |VT_0(n)| ≥ 2 ^ n`. -/
theorem levenshtein_two_pow_le_succ_mul_vt0 (n : Nat) :
    2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card := by
  calc
    2 ^ n = ∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card :=
      (levenshtein_vt_coset_sum_eq_two_pow n).symm
    _ ≤ ∑ _a ∈ Finset.range (n + 1), (Finset.VTCode n 0).card := by
      apply Finset.sum_le_sum
      intro a _
      exact VTCode_zero_is_max n a
    _ = (n + 1) * (Finset.VTCode n 0).card := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## Section 2: All-`n`, All-`r` Levenshtein Run-Truncation Inequality -/

/-- Levenshtein's Run-Truncation Inequality: for any `0 < r` and any
single-deletion-correcting code `C ⊆ {0,1}^n`,
`r * |C| ≤ 2^(n - 1) + (r - 1) * |{x ∈ C : |dS x| < r}|`. -/
theorem levenshtein_run_truncation_bound {n r : Nat} (hr : 0 < r)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    r * C.card ≤
      2 ^ (n - 1) + (r - 1) * (C.filter (fun x => (dS x).card < r)).card := by
  let Clow := C.filter (fun x => (dS x).card < r)
  let Chigh := C.filter (fun x => ¬ (dS x).card < r)
  have h_disj_lh : Disjoint Clow Chigh := Finset.disjoint_filter_filter_not C C _
  have h_union_lh : Clow ∪ Chigh = C := Finset.filter_union_filter_not_eq _ C
  have h_card_split : C.card = Clow.card + Chigh.card := by
    rw [← h_union_lh, Finset.card_union_of_disjoint h_disj_lh]
  have h_vol : ∑ x ∈ C, (dS x).card ≤ 2 ^ (n - 1) := by
    have h_pd : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by
      intro x hx y hy hne
      exact hC x hx y hy hne
    rw [← Finset.card_biUnion h_pd]
    calc
      (C.biUnion dS).card ≤ (Finset.univ : Finset (List.Vector B (n - 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (n - 1) := univ_vector_card_eq_two_pow (n - 1)
  have h_vol_split : ∑ x ∈ C, (dS x).card =
      (∑ x ∈ Clow, (dS x).card) + (∑ x ∈ Chigh, (dS x).card) := by
    rw [← h_union_lh, Finset.sum_union h_disj_lh]
  have h_low_ge : Clow.card ≤ ∑ x ∈ Clow, (dS x).card := by
    calc
      Clow.card = ∑ _x ∈ Clow, 1 := by simp
      _ ≤ ∑ x ∈ Clow, (dS x).card := by
        apply Finset.sum_le_sum
        intro x _
        exact dS_card_pos x
  have h_high_ge : r * Chigh.card ≤ ∑ x ∈ Chigh, (dS x).card := by
    calc
      r * Chigh.card = ∑ _x ∈ Chigh, r := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ Chigh, (dS x).card := by
        apply Finset.sum_le_sum
        intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        omega
  have h_alg : r * (Clow.card + Chigh.card) =
      (r - 1) * Clow.card + Clow.card + r * Chigh.card := by
    have hr1 : r = (r - 1) + 1 := by omega
    have hr_low : r * Clow.card = (r - 1) * Clow.card + Clow.card := by
      nth_rewrite 1 [hr1]
      ring
    rw [Nat.mul_add, hr_low]
  change r * C.card ≤ 2 ^ (n - 1) + (r - 1) * Clow.card
  rw [h_card_split, h_alg]
  omega

/-- Ambient low-run relaxation of `levenshtein_run_truncation_bound`. -/
lemma levenshtein_run_truncation_univ_bound {n r : Nat} (hr : 0 < r)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    r * C.card ≤
      2 ^ (n - 1) +
        r * ((Finset.univ : Finset (List.Vector B n)).filter
          (fun x => (dS x).card < r)).card := by
  have h1 := levenshtein_run_truncation_bound hr C hC
  have h_sub : C.filter (fun x => (dS x).card < r) ⊆
      (Finset.univ : Finset (List.Vector B n)).filter (fun x => (dS x).card < r) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, hx.2⟩
  have h_card : (C.filter (fun x => (dS x).card < r)).card ≤
      ((Finset.univ : Finset (List.Vector B n)).filter (fun x => (dS x).card < r)).card :=
    Finset.card_le_card h_sub
  have h_mul : (r - 1) * (C.filter (fun x => (dS x).card < r)).card ≤
      r * ((Finset.univ : Finset (List.Vector B n)).filter
        (fun x => (dS x).card < r)).card :=
    Nat.mul_le_mul (Nat.sub_le r 1) h_card
  omega

/-! ## Section 3: Exact Central Second & Fourth Run Moments & Chebyshev Tail Bounds -/

/-- Centered integer run spin `2 * |dS x| - (n + 1)` on `List.Vector B n`. -/
def centeredRunSpin {n : Nat} (x : List.Vector B n) : Int :=
  2 * ((dS x).card : Int) - ((n + 1 : Nat) : Int)

private def vectorConsEquiv (k : Nat) :
    B × List.Vector B k ≃ List.Vector B (k + 1) where
  toFun := fun p => p.1 ::ᵥ p.2
  invFun := fun x => (x.head, x.tail)
  left_inv := fun ⟨a, y⟩ => by simp
  right_inv := fun x => List.Vector.cons_head_tail x

private lemma sum_vector_cons {k : Nat} (f : List.Vector B (k + 1) → Int) :
    (∑ x : List.Vector B (k + 1), f x) =
      ∑ y : List.Vector B k, (f (B.O ::ᵥ y) + f (B.I ::ᵥ y)) := by
  rw [← Equiv.sum_comp (vectorConsEquiv k) f]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  have hB : (Finset.univ : Finset B) = {B.O, B.I} := rfl
  rw [hB, Finset.sum_pair (by decide : B.O ≠ B.I)]
  rfl

private lemma centeredRunSpin_cons_pair {m : Nat} (y : List.Vector B (m + 1)) :
    (centeredRunSpin (B.O ::ᵥ y) = centeredRunSpin y - 1 ∧
      centeredRunSpin (B.I ::ᵥ y) = centeredRunSpin y + 1) ∨
    (centeredRunSpin (B.O ::ᵥ y) = centeredRunSpin y + 1 ∧
      centeredRunSpin (B.I ::ᵥ y) = centeredRunSpin y - 1) := by
  have hy_runs : (dS y).card = runsList y.val := dS_card_eq_runsList y
  have hO_runs : (dS (B.O ::ᵥ y)).card = runsList (B.O :: y.val) :=
    dS_card_eq_runsList (B.O ::ᵥ y)
  have hI_runs : (dS (B.I ::ᵥ y)).card = runsList (B.I :: y.val) :=
    dS_card_eq_runsList (B.I ::ᵥ y)
  rcases y with ⟨l, hl⟩
  rcases l with _ | ⟨b, xs⟩
  · simp at hl
  · unfold centeredRunSpin
    rw [hy_runs, hO_runs, hI_runs]
    cases b
    · left
      dsimp [runsList]
      constructor <;> omega
    · right
      dsimp [runsList]
      constructor <;> omega

/-- Exact Global Quadratic Central Run Moment (`0 sorry`):
`∑_{x ∈ {0,1}^{m+1}} (2 * |dS x| - (m + 2))^2 = m * 2^(m + 1)`. -/
theorem levenshtein_centered_run_second_moment (m : Nat) :
    (∑ x : List.Vector B (m + 1), (centeredRunSpin x) ^ 2) =
      (m : Int) * (2 : Int) ^ (m + 1) := by
  induction m with
  | zero =>
    have h0 : ∀ x : List.Vector B 1, centeredRunSpin x = 0 := by
      intro x
      have hr : (dS x).card = runsList x.val := dS_card_eq_runsList x
      rcases x with ⟨_ | ⟨b, _ | _⟩, hl⟩
      · simp at hl
      · unfold centeredRunSpin
        rw [hr]
        rfl
      · simp at hl
    simp [h0]
  | succ m ih =>
    rw [sum_vector_cons (fun x : List.Vector B (m + 2) => (centeredRunSpin x) ^ 2)]
    have h_step : ∀ y : List.Vector B (m + 1),
        (centeredRunSpin (B.O ::ᵥ y)) ^ 2 + (centeredRunSpin (B.I ::ᵥ y)) ^ 2 =
          2 * (centeredRunSpin y) ^ 2 + 2 := by
      intro y
      rcases centeredRunSpin_cons_pair y with ⟨hO, hI⟩ | ⟨hO, hI⟩ <;>
        (rw [hO, hI]; ring)
    have h_sum_rw :
        (∑ y : List.Vector B (m + 1),
          ((centeredRunSpin (B.O ::ᵥ y)) ^ 2 + (centeredRunSpin (B.I ::ᵥ y)) ^ 2)) =
        ∑ y : List.Vector B (m + 1), (2 * (centeredRunSpin y) ^ 2 + 2) := by
      apply Finset.sum_congr rfl
      intro y _
      exact h_step y
    rw [h_sum_rw, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [Finset.sum_const, univ_vector_card_eq_two_pow (m + 1), nsmul_eq_mul]
    push_cast
    ring

/-- Exact Global Quartic Central Run Moment (`0 sorry`):
`∑_{x ∈ {0,1}^{m+1}} (2 * |dS x| - (m + 2))^4 = (3 m^2 - 2 m) * 2^(m + 1)`. -/
theorem levenshtein_centered_run_fourth_moment (m : Nat) :
    (∑ x : List.Vector B (m + 1), (centeredRunSpin x) ^ 4) =
      (3 * (m : Int) ^ 2 - 2 * (m : Int)) * (2 : Int) ^ (m + 1) := by
  induction m with
  | zero =>
    have h0 : ∀ x : List.Vector B 1, centeredRunSpin x = 0 := by
      intro x
      have hr : (dS x).card = runsList x.val := dS_card_eq_runsList x
      rcases x with ⟨_ | ⟨b, _ | _⟩, hl⟩
      · simp at hl
      · unfold centeredRunSpin
        rw [hr]
        rfl
      · simp at hl
    simp [h0]
  | succ m ih =>
    rw [sum_vector_cons (fun x : List.Vector B (m + 2) => (centeredRunSpin x) ^ 4)]
    have h_step : ∀ y : List.Vector B (m + 1),
        (centeredRunSpin (B.O ::ᵥ y)) ^ 4 + (centeredRunSpin (B.I ::ᵥ y)) ^ 4 =
          2 * (centeredRunSpin y) ^ 4 + 12 * (centeredRunSpin y) ^ 2 + 2 := by
      intro y
      rcases centeredRunSpin_cons_pair y with ⟨hO, hI⟩ | ⟨hO, hI⟩ <;>
        (rw [hO, hI]; ring)
    have h_sum_rw :
        (∑ y : List.Vector B (m + 1),
          ((centeredRunSpin (B.O ::ᵥ y)) ^ 4 + (centeredRunSpin (B.I ::ᵥ y)) ^ 4)) =
        ∑ y : List.Vector B (m + 1),
          (2 * (centeredRunSpin y) ^ 4 + 12 * (centeredRunSpin y) ^ 2 + 2) := by
      apply Finset.sum_congr rfl
      intro y _
      exact h_step y
    rw [h_sum_rw, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih, levenshtein_centered_run_second_moment m]
    rw [Finset.sum_const, univ_vector_card_eq_two_pow (m + 1), nsmul_eq_mul]
    push_cast
    ring

/-- Quadratic Chebyshev/Markov Tail Bound on low-run binary vectors (`0 < n`,
`2 * r + δ ≤ n + 1`): `δ^2 * |{x | |dS x| < r}| ≤ (n - 1) * 2^n`. -/
theorem levenshtein_chebyshev_second_moment_tail {n r δ : Nat} (hn : 0 < n)
    (h_gap : 2 * r + δ ≤ n + 1) :
    δ ^ 2 *
        ((Finset.univ : Finset (List.Vector B n)).filter
          (fun x => (dS x).card < r)).card ≤
      (n - 1) * 2 ^ n := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  let Low := (Finset.univ : Finset (List.Vector B (m + 1))).filter
    (fun x => (dS x).card < r)
  suffices h_int : ((δ ^ 2 * Low.card : Nat) : Int) ≤ (((m) * 2 ^ (m + 1) : Nat) : Int) by
    exact_mod_cast h_int
  have h_pt : ∀ x ∈ Low, ((δ : Int) ^ 2) ≤ (centeredRunSpin x) ^ 2 := by
    intro x hx
    have hlt : (dS x).card < r := (Finset.mem_filter.mp hx).2
    have h_neg : (δ : Int) ≤ - centeredRunSpin x := by
      unfold centeredRunSpin
      omega
    have h_nonneg : (0 : Int) ≤ (δ : Int) := Nat.cast_nonneg δ
    nlinarith
  have h_sub_sum :
      ∑ x ∈ Low, (centeredRunSpin x) ^ 2 ≤
        ∑ x : List.Vector B (m + 1), (centeredRunSpin x) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Low)
    intro x _ _
    exact sq_nonneg (centeredRunSpin x)
  calc
    ((δ ^ 2 * Low.card : Nat) : Int) = ∑ _x ∈ Low, (δ : Int) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ∑ x ∈ Low, (centeredRunSpin x) ^ 2 := Finset.sum_le_sum h_pt
    _ ≤ ∑ x : List.Vector B (m + 1), (centeredRunSpin x) ^ 2 := h_sub_sum
    _ = (m : Int) * (2 : Int) ^ (m + 1) := levenshtein_centered_run_second_moment m
    _ = (((m) * 2 ^ (m + 1) : Nat) : Int) := by push_cast; ring

/-- Quartic Chebyshev/Markov Tail Bound on low-run binary vectors (`0 < n`,
`2 * r + δ ≤ n + 1`): `δ^4 * |{x | |dS x| < r}| ≤ 3 * (n + 1)^2 * 2^n`. -/
theorem levenshtein_chebyshev_fourth_moment_tail {n r δ : Nat} (hn : 0 < n)
    (h_gap : 2 * r + δ ≤ n + 1) :
    δ ^ 4 *
        ((Finset.univ : Finset (List.Vector B n)).filter
          (fun x => (dS x).card < r)).card ≤
      3 * (n + 1) ^ 2 * 2 ^ n := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  let Low := (Finset.univ : Finset (List.Vector B (m + 1))).filter
    (fun x => (dS x).card < r)
  suffices h_int :
      ((δ ^ 4 * Low.card : Nat) : Int) ≤ ((3 * (m + 2) ^ 2 * 2 ^ (m + 1) : Nat) : Int) by
    exact_mod_cast h_int
  have h_pt : ∀ x ∈ Low, ((δ : Int) ^ 4) ≤ (centeredRunSpin x) ^ 4 := by
    intro x hx
    have hlt : (dS x).card < r := (Finset.mem_filter.mp hx).2
    have h_neg : (δ : Int) ≤ - centeredRunSpin x := by
      unfold centeredRunSpin
      omega
    have h_nonneg : (0 : Int) ≤ (δ : Int) := Nat.cast_nonneg δ
    have h_sq : (δ : Int) ^ 2 ≤ (centeredRunSpin x) ^ 2 := by nlinarith
    have h_sq_nonneg : (0 : Int) ≤ (δ : Int) ^ 2 := sq_nonneg _
    have h4 : ((δ : Int) ^ 2) ^ 2 ≤ ((centeredRunSpin x) ^ 2) ^ 2 := by nlinarith
    linarith [show ((δ : Int) ^ 2) ^ 2 = (δ : Int) ^ 4 by ring,
      show ((centeredRunSpin x) ^ 2) ^ 2 = (centeredRunSpin x) ^ 4 by ring]
  have h_sub_sum :
      ∑ x ∈ Low, (centeredRunSpin x) ^ 4 ≤
        ∑ x : List.Vector B (m + 1), (centeredRunSpin x) ^ 4 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Low)
    intro x _ _
    have h4_eq : (centeredRunSpin x) ^ 4 = ((centeredRunSpin x) ^ 2) ^ 2 := by ring
    rw [h4_eq]
    exact sq_nonneg _
  have h_poly : 3 * (m : Int) ^ 2 - 2 * (m : Int) ≤ 3 * ((m + 2 : Nat) : Int) ^ 2 := by
    have hm0 : (0 : Int) ≤ (m : Int) := Nat.cast_nonneg m
    push_cast
    nlinarith
  have h_pow_nonneg : (0 : Int) ≤ (2 : Int) ^ (m + 1) := by positivity
  calc
    ((δ ^ 4 * Low.card : Nat) : Int) = ∑ _x ∈ Low, (δ : Int) ^ 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ∑ x ∈ Low, (centeredRunSpin x) ^ 4 := Finset.sum_le_sum h_pt
    _ ≤ ∑ x : List.Vector B (m + 1), (centeredRunSpin x) ^ 4 := h_sub_sum
    _ = (3 * (m : Int) ^ 2 - 2 * (m : Int)) * (2 : Int) ^ (m + 1) :=
      levenshtein_centered_run_fourth_moment m
    _ ≤ (3 * ((m + 2 : Nat) : Int) ^ 2) * (2 : Int) ^ (m + 1) :=
      mul_le_mul_of_nonneg_right h_poly h_pow_nonneg
    _ = ((3 * (m + 2) ^ 2 * 2 ^ (m + 1) : Nat) : Int) := by push_cast; ring

/-! ## Section 4: Unconditional Asymptotic `(1 + ε)` Optimality of `VT_0(n)` -/

/-- Rational envelope lemma combining run truncation, quartic Chebyshev tail, and
`2^n ≤ (n + 1) * |VT_0(n)|` for any `0 < n`, `0 < r`, `0 < δ` with `2 * r + δ ≤ n + 1`. -/
lemma levenshtein_rational_vt0_envelope {n r δ : Nat}
    (hn : 0 < n) (hr : 0 < r) (hδ : 0 < δ) (h_gap : 2 * r + δ ≤ n + 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (((n + 1 : Nat) : Rat) / (2 * (r : Rat)) +
        (3 * ((n + 1 : Nat) : Rat) ^ 3) / ((δ : Rat) ^ 4)) *
        ((Finset.VTCode n 0).card : Rat) := by
  let Low := (Finset.univ : Finset (List.Vector B n)).filter (fun x => (dS x).card < r)
  have hr_q : (0 : Rat) < (r : Rat) := by exact_mod_cast hr
  have hδ_q : (0 : Rat) < (δ : Rat) := by exact_mod_cast hδ
  have hδ4_q : (0 : Rat) < (δ : Rat) ^ 4 := pow_pos hδ_q 4
  have h2r_q : (0 : Rat) < 2 * (r : Rat) := by linarith
  have h_vt_nat : 2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card :=
    levenshtein_two_pow_le_succ_mul_vt0 n
  have h_vt_q : ((2 ^ n : Nat) : Rat) ≤
      ((n + 1 : Nat) : Rat) * ((Finset.VTCode n 0).card : Rat) := by
    exact_mod_cast h_vt_nat
  have h_pow_split : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
    simp [Nat.pow_succ, Nat.mul_comm]
  have h_half_q : ((2 ^ (n - 1) : Nat) : Rat) ≤
      (((n + 1 : Nat) : Rat) * ((Finset.VTCode n 0).card : Rat)) / 2 := by
    have h2 : 2 * ((2 ^ (n - 1) : Nat) : Rat) = ((2 ^ n : Nat) : Rat) := by
      exact_mod_cast h_pow_split
    linarith
  have h_trunc_q : (r : Rat) * (C.card : Rat) ≤
      ((2 ^ (n - 1) : Nat) : Rat) + (r : Rat) * (Low.card : Rat) := by
    exact_mod_cast levenshtein_run_truncation_univ_bound hr C hC
  have h_card_step1 : (C.card : Rat) ≤
      ((2 ^ (n - 1) : Nat) : Rat) / (r : Rat) + (Low.card : Rat) := by
    have h_div_add :
        ((2 ^ (n - 1) : Nat) : Rat) / (r : Rat) + (Low.card : Rat) =
          (((2 ^ (n - 1) : Nat) : Rat) + (r : Rat) * (Low.card : Rat)) / (r : Rat) := by
      have hr_ne : (r : Rat) ≠ 0 := ne_of_gt hr_q
      field_simp [hr_ne]
    rw [h_div_add, le_div_iff₀ hr_q]
    linarith
  have h_tail_q : (δ : Rat) ^ 4 * (Low.card : Rat) ≤
      3 * ((n + 1 : Nat) : Rat) ^ 2 * ((2 ^ n : Nat) : Rat) := by
    have ht := levenshtein_chebyshev_fourth_moment_tail hn h_gap
    have ht_q : ((δ ^ 4 * Low.card : Nat) : Rat) ≤
        ((3 * (n + 1) ^ 2 * 2 ^ n : Nat) : Rat) := by exact_mod_cast ht
    simpa [Nat.cast_mul, Nat.cast_pow] using ht_q
  have h_low_bound : (Low.card : Rat) ≤
      ((3 * ((n + 1 : Nat) : Rat) ^ 3) / ((δ : Rat) ^ 4)) *
        ((Finset.VTCode n 0).card : Rat) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ4_q]
    have h_nn : (0 : Rat) ≤ 3 * ((n + 1 : Nat) : Rat) ^ 2 := by positivity
    have h_mul_vt :
        3 * ((n + 1 : Nat) : Rat) ^ 2 * ((2 ^ n : Nat) : Rat) ≤
          3 * ((n + 1 : Nat) : Rat) ^ 2 *
            (((n + 1 : Nat) : Rat) * ((Finset.VTCode n 0).card : Rat)) :=
      mul_le_mul_of_nonneg_left h_vt_q h_nn
    linarith [show 3 * ((n + 1 : Nat) : Rat) ^ 2 *
        (((n + 1 : Nat) : Rat) * ((Finset.VTCode n 0).card : Rat)) =
      3 * ((n + 1 : Nat) : Rat) ^ 3 * ((Finset.VTCode n 0).card : Rat) by ring]
  have h_first_bound : ((2 ^ (n - 1) : Nat) : Rat) / (r : Rat) ≤
      (((n + 1 : Nat) : Rat) / (2 * (r : Rat))) * ((Finset.VTCode n 0).card : Rat) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr_q h2r_q]
    nlinarith
  linarith

/-- **Levenshtein's Asymptotic Optimality Theorem for `VT_0(n)` (`0 sorryAx`, unconditional):**
For every `ε : Rat` with `0 < ε`, there exists `N : Nat` such that for all block lengths
`n ≥ N` and every binary single-deletion-correcting code `C ⊆ {0,1}^n`,
`|C| ≤ (1 + ε) * |VT_0(n)|`. -/
theorem levenshtein_vt0_asymptotically_optimal :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ C : Finset (List.Vector B n), is_OptimalCodeCandidate C →
        (C.card : Rat) ≤ (1 + ε) * ((Finset.VTCode n 0).card : Rat) := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((8 : Rat) / ε)
  let k : Nat := k₀ + 2
  have hk_ge2 : 2 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have hk_eps : (8 : Rat) < ε * (k : Rat) := by
    have hk_gt : (8 : Rat) / ε < (k : Rat) := by
      calc
        (8 : Rat) / ε < (k₀ : Rat) := hk₀
        _ ≤ ((k₀ + 2 : Nat) : Rat) := by exact_mod_cast (by omega : k₀ ≤ k₀ + 2)
    linarith [(div_lt_iff₀ hε).mp hk_gt]
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((3 * ((k + 1 : Nat) : Rat) ^ 3) / ε)
  let N : Nat := (2 * k) * (q₀ + k + 1)
  refine ⟨N, ?_⟩
  intro n hn C hC
  have hn_pos : 0 < n := by
    have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
    omega
  let q : Nat := (n + 1) / (2 * k)
  have hq_ge : q₀ + k + 1 ≤ q := by
    have h_le : (2 * k) * (q₀ + k + 1) ≤ n + 1 := Nat.le_trans hn (Nat.le_succ n)
    have h_div : ((2 * k) * (q₀ + k + 1)) / (2 * k) ≤ (n + 1) / (2 * k) :=
      Nat.div_le_div_right h_le
    rwa [Nat.mul_div_right _ (by omega : 0 < 2 * k)] at h_div
  have hq_pos : 0 < q := by omega
  have hq_ge_k : k ≤ q := by omega
  let r : Nat := (k - 1) * q
  let δ : Nat := 2 * q
  have hr_pos : 0 < r := Nat.mul_pos hk1_pos hq_pos
  have hδ_pos : 0 < δ := Nat.mul_pos (by decide) hq_pos
  have h_gap : 2 * r + δ ≤ n + 1 := by
    have h_eq : 2 * r + δ = (2 * k) * q := by
      dsimp [r, δ]
      have hk_split : 2 * (k - 1) + 2 = 2 * k := by omega
      calc
        2 * ((k - 1) * q) + 2 * q = (2 * (k - 1) + 2) * q := by ring
        _ = (2 * k) * q := by rw [hk_split]
    rw [h_eq]
    exact Nat.mul_div_le (n + 1) (2 * k)
  have hn1_le : n + 1 ≤ 2 * (k + 1) * q := by
    have h_dm := Nat.div_add_mod (n + 1) (2 * k)
    have h_rem : (n + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have h_kq : 2 * k ≤ 2 * q := by omega
    have h1 : (2 * k) * q + 2 * q = 2 * (k + 1) * q := by ring
    change (2 * k) * q + (n + 1) % (2 * k) = n + 1 at h_dm
    omega
  have hn1_le_q : ((n + 1 : Nat) : Rat) ≤ 2 * ((k + 1 : Nat) : Rat) * (q : Rat) := by
    have h_cast : ((n + 1 : Nat) : Rat) ≤ ((2 * (k + 1) * q : Nat) : Rat) := by
      exact_mod_cast hn1_le
    simpa [Nat.cast_mul] using h_cast
  have hq_q : (0 : Rat) < (q : Rat) := by exact_mod_cast hq_pos
  have hr_q : (0 : Rat) < (r : Rat) := by exact_mod_cast hr_pos
  have h2r_q : (0 : Rat) < 2 * (r : Rat) := by linarith
  have hk1_q : (0 : Rat) < ((k - 1 : Nat) : Rat) := by exact_mod_cast hk1_pos
  -- Bound Term 1: (n + 1) / (2 * r) ≤ 1 + ε / 2
  have h_term1 : ((n + 1 : Nat) : Rat) / (2 * (r : Rat)) ≤ 1 + ε / 2 := by
    have hr_eq : 2 * (r : Rat) = 2 * ((k - 1 : Nat) : Rat) * (q : Rat) := by
      dsimp [r]
      push_cast
      ring
    have h_step_a : ((n + 1 : Nat) : Rat) / (2 * (r : Rat)) ≤
        ((k + 1 : Nat) : Rat) / ((k - 1 : Nat) : Rat) := by
      rw [hr_eq, div_le_div_iff₀ (by positivity) hk1_q]
      nlinarith
    have hk_sub_eq : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
      have hk1 : 1 ≤ k := by omega
      exact Nat.cast_sub hk1
    have hk_add_eq : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by push_cast; ring
    have h_step_b : ((k + 1 : Nat) : Rat) / ((k - 1 : Nat) : Rat) ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ hk1_q, hk_sub_eq, hk_add_eq]
      have hk2_q : (2 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_ge2
      -- Need: k + 1 ≤ (1 + ε / 2) * (k - 1), which follows from k ≥ 2 and 8 < ε * k
      nlinarith
    linarith
  -- Bound Term 2: 3 * (n + 1)^3 / δ^4 ≤ ε / 2
  have h_term2 : (3 * ((n + 1 : Nat) : Rat) ^ 3) / ((δ : Rat) ^ 4) ≤ ε / 2 := by
    have hδ_eq : ((δ : Rat) ^ 4) = 16 * (q : Rat) ^ 4 := by
      dsimp [δ]
      push_cast
      ring
    have h_cube : ((n + 1 : Nat) : Rat) ^ 3 ≤ (2 * ((k + 1 : Nat) : Rat) * (q : Rat)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn1_le_q 3
    have hq_gt_eps : (3 * ((k + 1 : Nat) : Rat) ^ 3) < ε * (q : Rat) := by
      have hq_gt0 : (3 * ((k + 1 : Nat) : Rat) ^ 3) / ε < (q : Rat) := by
        calc
          (3 * ((k + 1 : Nat) : Rat) ^ 3) / ε < (q₀ : Rat) := hq₀
          _ ≤ (q : Rat) := by exact_mod_cast (by omega : q₀ ≤ q)
      linarith [(div_lt_iff₀ hε).mp hq_gt0]
    rw [hδ_eq, div_le_iff₀ (by positivity)]
    have hq3_pos : (0 : Rat) < (q : Rat) ^ 3 := pow_pos hq_q 3
    have h_expand :
        3 * (2 * ((k + 1 : Nat) : Rat) * (q : Rat)) ^ 3 =
          (24 * ((k + 1 : Nat) : Rat) ^ 3) * (q : Rat) ^ 3 := by ring
    have h_rhs :
        (ε / 2) * (16 * (q : Rat) ^ 4) = (8 * (ε * (q : Rat))) * (q : Rat) ^ 3 := by ring
    have h_mid :
        (24 * ((k + 1 : Nat) : Rat) ^ 3) * (q : Rat) ^ 3 ≤
          (8 * (ε * (q : Rat))) * (q : Rat) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hq3_pos)
      linarith
    linarith
  have h_env := levenshtein_rational_vt0_envelope hn_pos hr_pos hδ_pos h_gap C hC
  have h_vt_nn : (0 : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := Nat.cast_nonneg _
  have h_coeff :
      ((n + 1 : Nat) : Rat) / (2 * (r : Rat)) +
        (3 * ((n + 1 : Nat) : Rat) ^ 3) / ((δ : Rat) ^ 4) ≤ 1 + ε := by
    linarith
  exact le_trans h_env (mul_le_mul_of_nonneg_right h_coeff h_vt_nn)
