/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B04 — Facet F5: Markov `75%`-Bounded Concentration & Positive-Density Even Value.
-/
import Crystals.B04.F1
import Crystals.B04.F2

open R05Sub05

/-- **Finite Markov Bound**: on any finite set `s`, `C * #{n ∈ s | C ≤ g n} ≤ ∑ n ∈ s, g n`. -/
lemma b04_f5_finset_markov_exceed_card_le {α : Type*} (s : Finset α) (g : α → ℕ) (C : ℕ) :
    C * (s.filter (fun n => C ≤ g n)).card ≤ ∑ n ∈ s, g n := by {
  calc C * (s.filter (fun n => C ≤ g n)).card
      = (s.filter (fun n => C ≤ g n)).card * C := Nat.mul_comm _ _
    _ = ∑ _n ∈ s.filter (fun n => C ≤ g n), C := by { rw [Finset.sum_const, smul_eq_mul] }
    _ ≤ ∑ n ∈ s.filter (fun n => C ≤ g n), g n :=
        Finset.sum_le_sum (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ s, g n := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
}

/-- **Infinite Finset Pigeonhole**: if `∀ N, ∃ v ∈ T, P N v`, then some `v ∈ T` holds cofinally. -/
lemma b04_f5_finset_inf_pigeonhole (T : Finset ℕ) (P : ℕ → ℕ → Prop)
    (hP : ∀ N, ∃ v ∈ T, P N v) : ∃ v ∈ T, ∀ N_0, ∃ N > N_0, P N v := by {
  by_contra h
  push Not at h
  classical
  let bound : ℕ → ℕ := fun v => if hv : v ∈ T then Classical.choose (h v hv) else 0
  rcases hP (T.sup bound + 1) with ⟨v, hvT, hvP⟩
  have hbeq : bound v = Classical.choose (h v hvT) := dif_pos hvT
  exact Classical.choose_spec (h v hvT) (T.sup bound + 1)
    (hbeq ▸ Nat.lt_succ_of_le (Finset.le_sup (f := bound) hvT)) hvP
}

/-- **Markov `75%`-Bounded Concentration**: `≥ 75%` of `(z_0, N]` stays `≤ 4 * (B + 1)`. -/
theorem b04_f5_opp_parity_bounded_fraction (g : ℕ → ℕ) (M_0 A z_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    4 * (((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => n % 2 ≠ z_0 % 2)).filter
      (fun n => 4 * (prefixMaxFn g z_0 + 1) < g n)).card ≤ N ∧
    4 * N ≤ 4 * ((Finset.Ico (z_0 + 1) (N + 1)).filter
      (fun n => g n ≤ 4 * (prefixMaxFn g z_0 + 1))).card + N + 4 * z_0 := by {
  let B := prefixMaxFn g z_0
  let W := Finset.Ico (z_0 + 1) (N + 1)
  let S := W.filter (fun n => n % 2 ≠ z_0 % 2)
  let E := S.filter (fun n => 4 * (B + 1) < g n)
  have hB := b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev hMA hAz hz0
  have h_opp : 4 * E.card ≤ N := Nat.le_of_mul_le_mul_left (calc
    (B + 1) * (4 * E.card) = 4 * (B + 1) * E.card := by { ring }
    _ ≤ (4 * (B + 1) + 1) * E.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ ∑ n ∈ S, g n := b04_f5_finset_markov_exceed_card_le S g (4 * (B + 1) + 1)
    _ ≤ (B + 1) * N := b04_f2_opp_parity_window_sum_le g M_0 z_0 N (z_0 % 2) B h_rec
        (le_trans hMA hAz) (Nat.mod_lt z_0 Nat.two_pos) (fun m _ hm => hB m hm)) (Nat.succ_pos B)
  have h_sub : W.filter (fun n => ¬ g n ≤ 4 * (B + 1)) ⊆ E := fun n hn =>
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, fun hp =>
      (Finset.mem_filter.mp hn).2 (le_trans (hB n hp) (le_trans (Nat.le_succ B)
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos 3))))⟩,
      Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2⟩
  refine ⟨h_opp, calc
    4 * N ≤ 4 * (N - z_0 + z_0) := Nat.mul_le_mul_left 4 le_tsub_add
    _ = 4 * (W.filter (fun n => g n ≤ 4 * (B + 1))).card +
          4 * (W.filter (fun n => ¬ g n ≤ 4 * (B + 1))).card + 4 * z_0 := by {
        rw [← Nat.mul_add, Finset.card_filter_add_card_filter_not, Nat.card_Ico,
          Nat.add_sub_add_right, Nat.mul_add] }
    _ ≤ 4 * (W.filter (fun n => g n ≤ 4 * (B + 1))).card + N + 4 * z_0 :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (le_trans (Nat.mul_le_mul_left 4 (Finset.card_le_card h_sub)) h_opp) _) _⟩
}

/-- **Window Pigeonhole**: each `N` has even `v ≤ 4 * (B + 1)` hitting the `3N/4 - z_0` floor. -/
theorem b04_f5_window_pigeonhole_even_val (g : ℕ → ℕ) (M_0 A z_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∃ v ≤ 4 * (prefixMaxFn g z_0 + 1), v % 2 = 0 ∧
      3 * N ≤ 4 * (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card + 4 * z_0 ∧
      3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card := by {
  let M := 4 * (prefixMaxFn g z_0 + 1)
  let S := (Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n ≤ M)
  let T := (Finset.Icc 0 M).filter (fun v => v % 2 = 0)
  let f : ℕ → ℕ := fun v => ((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card
  have hmaps : ∀ n ∈ S, g n ∈ T := fun n hn => Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hn).2⟩,
      h_ev n (le_trans hAz (Nat.le_of_succ_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1))⟩
  rcases Finset.exists_max_image T f
    ⟨0, Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr (Nat.zero_le M), rfl⟩⟩ with ⟨v, hvT, hvmax⟩
  have hS_le : S.card ≤ (M + 1) * f v := calc
    S.card = ∑ u ∈ T, (S.filter (fun n => g n = u)).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _u ∈ T, f v := Finset.sum_le_sum (fun u hu => le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) (hvmax u hu))
    _ = T.card * f v := by { rw [Finset.sum_const, smul_eq_mul] }
    _ ≤ (M + 1) * f v := Nat.mul_le_mul_right _ (le_trans
        (Finset.card_le_card (Finset.filter_subset _ _)) (by { rw [Nat.card_Icc, Nat.sub_zero] }))
  have h3N : 3 * N ≤ 4 * (M + 1) * f v + 4 * z_0 := Nat.le_of_add_le_add_right (calc
    3 * N + N = 4 * N := by { ring }
    _ ≤ 4 * S.card + N + 4 * z_0 :=
        (b04_f5_opp_parity_bounded_fraction g M_0 A z_0 N h_rec h_ev hMA hAz hz0).2
    _ ≤ 4 * ((M + 1) * f v) + N + 4 * z_0 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hS_le) _) _
    _ = (4 * (M + 1) * f v + 4 * z_0) + N := by { ring })
  refine ⟨v, (Finset.mem_Icc.mp (Finset.mem_filter.mp hvT).1).2, (Finset.mem_filter.mp hvT).2,
    h3N, Nat.sub_le_iff_le_add.mpr (le_trans (Nat.div_le_div_right (le_trans h3N
      (le_of_eq (by { ring })))) (le_of_eq (Nat.mul_div_right _ (Nat.succ_pos 3))))⟩
}

/-- **Positive-Density Infinitely Recurring Bounded Even Value** under `OnlyEvenFrom g A`. -/
theorem b04_f5_onlyEvenFrom_pos_density_bounded_val (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∃ v ≤ 4 * (prefixMaxFn g z_0 + 1), v % 2 = 0 ∧
      (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
      (∀ N_0, ∃ m > N_0, g m = v) := by {
  let M := 4 * (prefixMaxFn g z_0 + 1)
  let f : ℕ → ℕ → ℕ := fun N v => ((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card
  rcases b04_f5_finset_inf_pigeonhole ((Finset.Icc 0 M).filter (fun v => v % 2 = 0))
    (fun N v => 3 * N / 4 - z_0 ≤ (M + 1) * f N v ∧ 3 * N ≤ 4 * (M + 1) * f N v + 4 * z_0)
    (fun N => (b04_f5_window_pigeonhole_even_val g M_0 A z_0 N h_rec h_ev hMA hAz hz0).imp
      (fun _ h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h.1⟩, h.2.1⟩,
        h.2.2.2, h.2.2.1⟩)) with ⟨v, hvT, hv_inf⟩
  refine ⟨v, (Finset.mem_Icc.mp (Finset.mem_filter.mp hvT).1).2, (Finset.mem_filter.mp hvT).2,
    fun N_0 => (hv_inf N_0).imp (fun _ h => ⟨h.1, h.2.1⟩), fun N_0 => ?_⟩
  by_contra hno
  push Not at hno
  rcases hv_inf (4 * (M + 1) * (N_0 + 1) + 4 * z_0) with ⟨N, hN_gt, _, h3N⟩
  have hcard : f N v ≤ N_0 + 1 := le_trans (Finset.card_le_card (fun n hn => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (not_lt.mp (fun hlt => hno n hlt (Finset.mem_filter.mp hn).2)))))
    (by { rw [Finset.card_range] })
  exact Nat.lt_irrefl N (calc
    N ≤ 3 * N := Nat.le_mul_of_pos_left N (Nat.succ_pos 2)
    _ ≤ 4 * (M + 1) * f N v + 4 * z_0 := h3N
    _ ≤ 4 * (M + 1) * (N_0 + 1) + 4 * z_0 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _
    _ < N := hN_gt)
}

/-- **Unbounded `OnlyEvenFrom` Hub**: existence of `z_0 ≥ A` and positive-density even `v`. -/
theorem b04_f5_unbounded_onlyEvenFrom_pos_density_val (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (h_unb : ∀ B, ∃ j, B < g j) :
    ∃ z_0 ≥ A, g z_0 = 0 ∧ ∃ v ≤ 4 * (prefixMaxFn g z_0 + 1), v % 2 = 0 ∧
      (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Finset.Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
      (∀ N_0, ∃ m > N_0, g m = v) := by {
  rcases b04_f1_onlyEvenFrom_unbounded_locked_subtrack g M_0 A h_rec h_ev hMA h_unb with
    ⟨z_0, hAz, hz0, _⟩
  exact ⟨z_0, hAz, hz0,
    b04_f5_onlyEvenFrom_pos_density_bounded_val g M_0 A z_0 h_rec h_ev hMA hAz hz0⟩
}
