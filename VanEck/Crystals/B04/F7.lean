/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B04 — Facet F7: `OnlyEvenFrom → [C2]` Strictly Positive Even Density & Prefix Refutations.
-/
import Crystals.B04.F3
import Crystals.B04.F4
import Crystals.B04.F5

open R05Sub05 Finset

/-- **Linear Lower Density vs. Vanishing Density**: cofinal `3 * N / 4 - z_0 ≤ C * f N`
contradicts vanishing density `∀ K, ∃ N_K, ∀ N ≥ N_K, K * f N ≤ N`. -/
lemma b04_f7_linear_density_contradicts_vanishing (f : ℕ → ℕ) (z_0 C : ℕ)
    (h_lb : ∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ C * f N)
    (h_van : ∀ K, ∃ N_K, ∀ N ≥ N_K, K * f N ≤ N) : False := by {
  rcases h_van (4 * C) with ⟨N_K, hNK⟩
  rcases h_lb (N_K + 4 * z_0 + 3) with ⟨N, hN_gt, hN_lb⟩
  have hNK_le : N_K ≤ N := le_trans
    (le_trans (Nat.le_add_right N_K (4 * z_0)) (Nat.le_add_right _ 3)) (Nat.le_of_lt hN_gt)
  have hdiv : 3 * N ≤ 4 * (3 * N / 4) + 3 := le_trans (le_of_eq (Nat.div_add_mod (3 * N) 4).symm)
    (Nat.add_le_add_left (Nat.lt_succ_iff.mp (Nat.mod_lt (3 * N) (Nat.succ_pos 3))) _)
  have h3N : 3 * N ≤ N + (4 * z_0 + 3) := calc
    3 * N ≤ 4 * (3 * N / 4) + 3 := hdiv
    _ ≤ 4 * (C * f N + z_0) + 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.sub_le_iff_le_add.mp hN_lb)) 3
    _ = 4 * C * f N + (4 * z_0 + 3) := by { ring }
    _ ≤ N + (4 * z_0 + 3) := Nat.add_le_add_right (hNK N hNK_le) _
  have h2N : 2 * N ≤ 4 * z_0 + 3 :=
    Nat.le_of_add_le_add_left (a := N) (le_trans (le_of_eq (by { ring })) h3N)
  exact Nat.lt_irrefl (4 * z_0 + 3) (calc
    4 * z_0 + 3 ≤ N_K + 4 * z_0 + 3 := Nat.add_le_add_right (Nat.le_add_left (4 * z_0) N_K) 3
    _ < N := hN_gt
    _ ≤ 2 * N := Nat.le_mul_of_pos_left N Nat.two_pos
    _ ≤ 4 * z_0 + 3 := h2N)
}

/-- **Zero Cannot Carry Positive Linear Density under `OnlyEvenFrom`**: combines `F4`'s vanishing
zero-density (`Z(N) = o(N)`) with `b04_f7_linear_density_contradicts_vanishing`. -/
lemma b04_f7_onlyEvenFrom_zero_not_pos_density (g : ℕ → ℕ) (M_0 A z_0 C : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A) (hMA : M_0 ≤ A)
    (h_lb : ∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤
      C * ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = 0)).card) : False := by {
  refine b04_f7_linear_density_contradicts_vanishing
    (fun N => ((range (N + 1)).filter (fun n => g n = 0)).card) z_0 C
    (fun N_0 => (h_lb N_0).imp (fun N ⟨hN, hle⟩ => ⟨hN, le_trans hle (Nat.mul_le_mul_left C
      (card_le_card (filter_subset_filter _ (fun n hn => mem_range.mpr (mem_Ico.mp hn).2))))⟩))
    (b04_f4_onlyEvenFrom_zero_density_vanishes g M_0 A h_rec h_ev hMA)
}

/-- **`OnlyEvenFrom → [C2]` Strictly Positive Even Density Law**: combining `F5`'s positive-density
bounded even value `v ≤ 4 * (B + 1)` with `F4`'s vanishing zero-density rules out `v = 0`, forcing
a strictly positive even value `0 < v` with positive density and infinite recurrence. -/
theorem b04_f7_onlyEvenFrom_forces_pos_even_pos_density (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∃ v, 0 < v ∧ v % 2 = 0 ∧ v ≤ 4 * (prefixMaxFn g z_0 + 1) ∧
      (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
      (∀ N_0, ∃ m > N_0, g m = v) := by {
  rcases b04_f5_onlyEvenFrom_pos_density_bounded_val g M_0 A z_0 h_rec h_ev hMA hAz hz0 with
    ⟨v, hv_le, hv_ev, hv_dens, hv_inf⟩
  exact ⟨v, Nat.pos_of_ne_zero (fun hv0 => b04_f7_onlyEvenFrom_zero_not_pos_density g M_0 A z_0
    (4 * (prefixMaxFn g z_0 + 1) + 1) h_rec h_ev hMA (hv0 ▸ hv_dens)),
    hv_ev, hv_le, hv_dens, hv_inf⟩
}

/-- **Unbounded `OnlyEvenFrom → [C2]` Hub**: drops the explicit zero anchor `z_0`, proving every
unbounded `OnlyEvenFrom g A` sequence has a zero `z_0 ≥ A` and a strictly positive even value
`0 < v ≤ 4 * (prefixMaxFn g z_0 + 1)` recurring with positive density and infinitely often. -/
theorem b04_f7_onlyEvenFrom_unbounded_implies_pos_even_inf (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (h_unb : ∀ B, ∃ j, B < g j) :
    ∃ z_0 ≥ A, g z_0 = 0 ∧ ∃ v, 0 < v ∧ v % 2 = 0 ∧ v ≤ 4 * (prefixMaxFn g z_0 + 1) ∧
      (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
      (∀ N_0, ∃ m > N_0, g m = v) := by {
  rcases b04_f5_unbounded_onlyEvenFrom_pos_density_val g M_0 A h_rec h_ev hMA h_unb with
    ⟨z_0, hAz, hz0, v, hv_le, hv_ev, hv_dens, hv_inf⟩
  exact ⟨z_0, hAz, hz0, v, Nat.pos_of_ne_zero (fun hv0 =>
    b04_f7_onlyEvenFrom_zero_not_pos_density g M_0 A z_0 (4 * (prefixMaxFn g z_0 + 1) + 1)
      h_rec h_ev hMA (hv0 ▸ hv_dens)), hv_ev, hv_le, hv_dens, hv_inf⟩
}

/-- **Unboundedness of `vanEckNthTerm`**: direct corollary of `vanEck_sharpened_limsup_ge_sqrt`. -/
lemma b04_f7_vanEck_unbounded (B : ℕ) : ∃ j, B < vanEckNthTerm j := by {
  rcases vanEck_sharpened_limsup_ge_sqrt (B * B + 3) with ⟨m, hm_ge, hm_le⟩
  refine ⟨m, lt_of_not_ge (fun hle => ?_)⟩
  have hsq : vanEckNthTerm m * vanEckNthTerm m + 2 < B * B + 3 :=
    Nat.lt_succ_of_le (Nat.add_le_add_right (Nat.mul_le_mul hle hle) 2)
  exact Nat.lt_irrefl m (lt_of_le_of_lt hm_le (lt_of_lt_of_le hsq hm_ge))
}

/-- **Small-Cut `OnlyEvenFrom` Refutations on `vanEckNthTerm`**: `A = 0` and `A = 1` are refuted
directly from `F4`'s `b04_f4_onlyEvenFrom_zero_prefixMax_false`, forcing `2 ≤ A`. -/
theorem b04_f7_vanEck_small_onlyEven_refutations :
    ¬ OnlyEvenFrom vanEckNthTerm 0 ∧ ¬ OnlyEvenFrom vanEckNthTerm 1 ∧
      ∀ A, OnlyEvenFrom vanEckNthTerm A → 2 ≤ A := by {
  have h0 : ¬ OnlyEvenFrom vanEckNthTerm 0 := fun h =>
    b04_f4_onlyEvenFrom_zero_prefixMax_false vanEckNthTerm 0 0 0
      (vanEckNthTerm_isVanEckFrom 0) h le_rfl le_rfl rfl rfl
  have h1 : ¬ OnlyEvenFrom vanEckNthTerm 1 := fun h =>
    b04_f4_onlyEvenFrom_zero_prefixMax_false vanEckNthTerm 0 1 1
      (vanEckNthTerm_isVanEckFrom 0) h (Nat.zero_le 1) le_rfl rfl rfl
  refine ⟨h0, h1, fun A hA => ?_⟩
  rcases A with _ | _ | k
  · exact False.elim (h0 hA)
  · exact False.elim (h1 hA)
  · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
}

/-- **`vanEckNthTerm` Parity Dichotomy & `OnlyEvenFrom` Structural Collapse**:
any `OnlyEvenFrom vanEckNthTerm A` forces `2 ≤ A`, `Z(N) = O(√N)` (quadratic and explicit `Nat.sqrt`
bounds via `F3`), arbitrarily long zero-free runs (via `F4`), and a strictly positive even value
`0 < v` recurring with positive density and infinitely often (`[C2]`). Unconditionally, either
`vanEckNthTerm` has infinitely many odd terms or such an `A ≥ 2` exists. -/
theorem b04_f7_vanEck_onlyEvenFrom_dichotomy :
    (∀ A, OnlyEvenFrom vanEckNthTerm A →
      2 ≤ A ∧
      (∃ C_0 C_1, ∀ N, ((range (N + 1)).filter (fun z => vanEckNthTerm z = 0)).card *
        ((range (N + 1)).filter (fun z => vanEckNthTerm z = 0)).card ≤ C_0 + C_1 * N) ∧
      (∀ L, ∃ a ≥ A, ∀ m ∈ Ico a (a + L), vanEckNthTerm m ≠ 0) ∧
      (∃ z_0 ≥ A, vanEckNthTerm z_0 = 0 ∧
        (∀ N, ((range (N + 1)).filter (fun z => vanEckNthTerm z = 0)).card ≤
          Nat.sqrt (2 * (∑ n ∈ range (z_0 + 1), vanEckNthTerm n) +
            2 * (2 * prefixMaxFn vanEckNthTerm z_0 + 1) * N) + (z_0 + 2)) ∧
        ∃ v, 0 < v ∧ v % 2 = 0 ∧ v ≤ 4 * (prefixMaxFn vanEckNthTerm z_0 + 1) ∧
          (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn vanEckNthTerm z_0 + 1) + 1) *
            ((Ico (z_0 + 1) (N + 1)).filter (fun n => vanEckNthTerm n = v)).card) ∧
          (∀ N_0, ∃ m > N_0, vanEckNthTerm m = v))) ∧
    ((∀ N, ∃ m ≥ N, vanEckNthTerm m % 2 = 1) ∨ ∃ A ≥ 2, OnlyEvenFrom vanEckNthTerm A) := by {
  refine ⟨fun A hA => ?_, ?_⟩
  · have hrec := vanEckNthTerm_isVanEckFrom 0
    have h0A := Nat.zero_le A
    rcases b04_f7_onlyEvenFrom_unbounded_implies_pos_even_inf vanEckNthTerm 0 A hrec hA h0A
      b04_f7_vanEck_unbounded with ⟨z_0, hAz, hz0, v, hv_pos, hv_ev, hv_le, hv_dens, hv_inf⟩
    exact ⟨b04_f7_vanEck_small_onlyEven_refutations.2.2 A hA,
      (b04_f3_onlyEvenFrom_all_zeros_sqrt_cor vanEckNthTerm 0 A hrec hA h0A).1,
      b04_f4_onlyEvenFrom_arb_long_zero_free_runs vanEckNthTerm 0 A hrec hA h0A,
      ⟨z_0, hAz, hz0,
        fun N => (b04_f3_onlyEvenFrom_zeros_sqrt_bound vanEckNthTerm 0 A z_0 N
          hrec hA h0A hAz hz0).2.1,
        v, hv_pos, hv_ev, hv_le, hv_dens, hv_inf⟩⟩
  · by_cases hex : ∃ A, OnlyEvenFrom vanEckNthTerm A
    · rcases hex with ⟨A, hA⟩
      exact Or.inr ⟨A, b04_f7_vanEck_small_onlyEven_refutations.2.2 A hA, hA⟩
    · refine Or.inl (fun N => by_contra (fun hno => hex ⟨N, fun m hm => ?_⟩))
      rcases Nat.mod_two_eq_zero_or_one (vanEckNthTerm m) with h0 | h1
      · exact h0
      · exact False.elim (hno ⟨m, hm, h1⟩)
}
