/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Crystals.B01.F1
import Crystals.B01.F2

/-! # Crystal B01 / Facet F5: Positive Zero-Density Bridge & Birth-Rate Compression -/

/-- `{1..K}`-avoidance past `A ≥ M_0` compresses the distinct-value birth rate by `K + 1`. -/
theorem b01_f5_small_avoid_distinct_compression (g : ℕ → ℕ) (M_0 A K N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hMA : M_0 ≤ A)
    (h_avoid : ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j) :
    (K + 1) * ((Finset.Icc 0 N).image g).card ≤ (N - A) + (K + 1) * (A + M_0 + 3) := by {
  calc (K + 1) * ((Finset.Icc 0 N).image g).card
    _ ≤ (K + 1) * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) :=
        Nat.mul_le_mul_left (K + 1) (b01_f1_distinct_card_le g M_0 N h_rec)
    _ = (K + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card +
          (K + 1) * (M_0 + 1) := by { ring }
    _ ≤ ((N - A) + (K + 1) * (A + 2)) + (K + 1) * (M_0 + 1) :=
        Nat.add_le_add_right
          (b01_f2_small_avoid_zeros_upper_bound g M_0 A K N h_rec hMA h_avoid) _
    _ = (N - A) + (K + 1) * (A + M_0 + 3) := by { ring }
}

/-- If every `v ∈ [1, K]` occurs only finitely often, `g` avoids `{1..K}` past some `A ≥ M_0`. -/
lemma b01_f5_uniform_cutoff_of_finite_small_range (g : ℕ → ℕ) (M_0 K : ℕ)
    (h_fin : ∀ v ∈ Finset.Icc 1 K, ∃ L_v, ∀ m > L_v, g m ≠ v) :
    ∃ A ≥ M_0, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j := by {
  induction K with
  | zero =>
    exact ⟨M_0, le_rfl, fun _ _ _ h1 h0 => False.elim (Nat.not_succ_le_zero 0 (le_trans h1 h0))⟩
  | succ K ih =>
    have h_prev : ∀ v ∈ Finset.Icc 1 K, ∃ L_v, ∀ m > L_v, g m ≠ v := fun v hv =>
      h_fin v (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hv).2⟩)
    rcases ih h_prev with ⟨A_1, hA1_ge, hA1_av⟩
    rcases h_fin (K + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos K, le_rfl⟩) with ⟨L, hL⟩
    refine ⟨max A_1 L, le_trans hA1_ge (le_max_left A_1 L), fun m hm j h1 hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
    · exact hA1_av m (lt_of_le_of_lt (le_max_left A_1 L) hm) j h1 (Nat.le_of_lt_succ hj_lt)
    · exact hL m (lt_of_le_of_lt (le_max_right A_1 L) hm)
}

/-- A linear ceiling `(K + 1) * f ≤ (N - A) + B` forces `K * f < N` once `N > K * B`. -/
lemma b01_f5_linear_ceiling_imp_strict_lt (K A B N f : ℕ)
    (h_ceil : (K + 1) * f ≤ (N - A) + B) (hN : K * B < N) : K * f < N := by {
  refine lt_of_not_ge (fun h_ge => ?_)
  have h_le : K * N + N ≤ K * N + K * B :=
    calc K * N + N
      _ = (K + 1) * N := by { ring }
      _ ≤ (K + 1) * (K * f) := Nat.mul_le_mul_left (K + 1) h_ge
      _ = K * ((K + 1) * f) := by { ring }
      _ ≤ K * ((N - A) + B) := Nat.mul_le_mul_left K h_ceil
      _ ≤ K * (N + B) := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.sub_le N A) B)
      _ = K * N + K * B := Nat.mul_add K N B
  exact Nat.not_lt_of_ge (Nat.le_of_add_le_add_left h_le) hN
}

/-- Finitely many occurrences of each `v ∈ [1, K]` force a linear ceiling on zero counts. -/
theorem b01_f5_finite_small_range_imp_zero_density_le (g : ℕ → ℕ) (M_0 K : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_fin : ∀ v ∈ Finset.Icc 1 K, ∃ L_v, ∀ m > L_v, g m ≠ v) :
    ∃ A ≥ M_0, ∀ N, (K + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤
      (N - A) + (K + 1) * (A + 2) := by {
  rcases b01_f5_uniform_cutoff_of_finite_small_range g M_0 K h_fin with ⟨A, hMA, h_av⟩
  exact ⟨A, hMA, fun N => b01_f2_small_avoid_zeros_upper_bound g M_0 A K N h_rec hMA h_av⟩
}

/-- Finitely many occurrences of each `v ∈ [1, K]` force `K * #zeros([0, N]) < N` eventually. -/
theorem b01_f5_finite_small_range_eventually_lt (g : ℕ → ℕ) (M_0 K : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_fin : ∀ v ∈ Finset.Icc 1 K, ∃ L_v, ∀ m > L_v, g m ≠ v) :
    ∃ N_0, ∀ N > N_0, K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card < N := by {
  rcases b01_f5_finite_small_range_imp_zero_density_le g M_0 K h_rec h_fin with ⟨A, _, h_bound⟩
  exact ⟨K * ((K + 1) * (A + 2)), fun N hN =>
    b01_f5_linear_ceiling_imp_strict_lt K A ((K + 1) * (A + 2)) N
      ((Finset.Icc 0 N).filter (fun m => g m = 0)).card (h_bound N) hN⟩
}

/-- Positive upper zero-density `limsup Z(N)/N ≥ 1/c` forces some `v ∈ [1, c]` infinitely often. -/
theorem b01_f5_pos_zero_density_implies_inf_small_val (g : ℕ → ℕ) (M_0 c : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_dens : ∀ N_0, ∃ N > N_0,
      N ≤ c * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) :
    ∃ v, 1 ≤ v ∧ v ≤ c ∧ ∀ N_0, ∃ m > N_0, g m = v := by {
  by_contra h_none
  have h_fin : ∀ v ∈ Finset.Icc 1 c, ∃ L_v, ∀ m > L_v, g m ≠ v := fun v hv =>
    Classical.byContradiction fun h_inf =>
      h_none ⟨v, (Finset.mem_Icc.mp hv).1, (Finset.mem_Icc.mp hv).2, fun N_0 =>
        Classical.byContradiction fun h_no =>
          h_inf ⟨N_0, fun m hm hgv => h_no ⟨m, hm, hgv⟩⟩⟩
  rcases b01_f5_finite_small_range_eventually_lt g M_0 c h_rec h_fin with ⟨N_0, h_lt⟩
  rcases h_dens N_0 with ⟨N, hN, h_le⟩
  exact Nat.not_lt_of_ge h_le (h_lt N hN)
}

/-- Positive upper birth-rate `limsup |g([0, N])|/N ≥ 1/c` forces some `v ∈ [1, c]` infinitely
often. -/
theorem b01_f5_pos_birth_rate_implies_inf_small_val (g : ℕ → ℕ) (M_0 c : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_dens : ∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).image g).card) :
    ∃ v, 1 ≤ v ∧ v ≤ c ∧ ∀ N_0, ∃ m > N_0, g m = v := by {
  by_contra h_none
  have h_fin : ∀ v ∈ Finset.Icc 1 c, ∃ L_v, ∀ m > L_v, g m ≠ v := fun v hv =>
    Classical.byContradiction fun h_inf =>
      h_none ⟨v, (Finset.mem_Icc.mp hv).1, (Finset.mem_Icc.mp hv).2, fun N_0 =>
        Classical.byContradiction fun h_no =>
          h_inf ⟨N_0, fun m hm hgv => h_no ⟨m, hm, hgv⟩⟩⟩
  rcases b01_f5_uniform_cutoff_of_finite_small_range g M_0 c h_fin with ⟨A, hMA, h_av⟩
  rcases h_dens (c * ((c + 1) * (A + M_0 + 3))) with ⟨N, hN, h_le⟩
  exact Nat.not_lt_of_ge h_le (b01_f5_linear_ceiling_imp_strict_lt c A
    ((c + 1) * (A + M_0 + 3)) N ((Finset.Icc 0 N).image g).card
    (b01_f5_small_avoid_distinct_compression g M_0 A c N h_rec hMA h_av) hN)
}
