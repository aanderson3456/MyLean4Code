/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Crystals.B01.F3
import Crystals.B01.F4
import Crystals.B01.F5

/-! # Crystal B01 / Facet F7: `[C2]` Failure Anatomy — Vanishing Density & Drifting Multiplicity -/

/-- Failure of `[C2]` forces every `{1..K}` to disappear past some cutoff `A ≥ max M_0 N_0`. -/
theorem b01_f7_no_inf_pos_val_forces_all_small_avoided (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    ∀ K, ∃ A ≥ max M_0 N_0, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j := by {
  intro K
  refine b01_f5_uniform_cutoff_of_finite_small_range g (max M_0 N_0) K (fun v hv => ?_)
  exact Classical.byContradiction fun h_inf =>
    h_no_inf ⟨v, lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hv).1, fun L =>
      Classical.byContradiction fun h_no => h_inf ⟨L, fun m hm hgv => h_no ⟨m, hm, hgv⟩⟩⟩
}

/-- Failure of `[C2]` forces zero density `Z(N)/N` and birth rate `|g([0, N])|/N` to vanish. -/
theorem b01_f7_no_inf_pos_val_forces_vanishing_densities (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
      K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∧
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).image g).card ≤ N) := by {
  have h_dens : ∀ (f : ℕ → ℕ) (K : ℕ),
      (¬ ∃ N_K, ∀ N ≥ N_K, K * f N ≤ N) → ∀ N_0, ∃ N > N_0, N ≤ K * f N := by {
    intro f K h_neg N_0
    by_contra h_no
    exact h_neg ⟨N_0 + 1, fun N hN =>
      Nat.le_of_not_lt (fun hgt => h_no ⟨N, Nat.lt_of_succ_le hN, Nat.le_of_lt hgt⟩)⟩
  }
  constructor
  · intro K _
    by_contra h_neg
    rcases b01_f5_pos_zero_density_implies_inf_small_val g M_0 K h_rec
      (h_dens (fun N => ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) K h_neg) with
      ⟨v, hv1, _, hv_inf⟩
    exact h_no_inf ⟨v, lt_of_lt_of_le Nat.zero_lt_one hv1, hv_inf⟩
  · intro K _
    by_contra h_neg
    rcases b01_f5_pos_birth_rate_implies_inf_small_val g M_0 K h_rec
      (h_dens (fun N => ((Finset.Icc 0 N).image g).card) K h_neg) with ⟨v, hv1, _, hv_inf⟩
    exact h_no_inf ⟨v, lt_of_lt_of_le Nat.zero_lt_one hv1, hv_inf⟩
}

/-- Failure of `[C2]` forces unbounded positive tail multiplicity to drift above every `K`. -/
theorem b01_f7_no_inf_pos_val_forces_drifting_mult (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    ∀ K r N_0, ∃ v > K, ∃ N, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card := by {
  intro K r N_0
  rcases b01_f7_no_inf_pos_val_forces_all_small_avoided g M_0 N_0 h_no_inf K with ⟨A, hA_ge, h_av⟩
  rcases b01_f3_unbounded_pos_tail_mult g M_0 h_rec r A with ⟨v, hv_pos, N, h_card⟩
  have hv_gt : K < v := by {
    rcases Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le r) h_card) with ⟨m, hm⟩
    have hm_f := Finset.mem_filter.mp hm
    exact lt_of_not_ge (fun hle =>
      h_av m (Finset.mem_Ioc.mp hm_f.1).1 v (Nat.succ_le_of_lt hv_pos) hle hm_f.2)
  }
  have h_sub : (Finset.Ioc A N).filter (fun m => g m = v) ⊆
      (Finset.Ioc N_0 N).filter (fun m => g m = v) :=
    Finset.filter_subset_filter _ (fun m hm =>
      Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_trans (le_max_right M_0 N_0) hA_ge)
        (Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2⟩)
  exact ⟨v, hv_gt, N, lt_of_lt_of_le h_card (Finset.card_le_card h_sub)⟩
}

/-- Under `[C2]` failure, past `N_0` there is an explicit block `(p.1, p.2]` hitting some `v > K`
more than `r` times. -/
lemma b01_f7_drifting_window_step (g : ℕ → ℕ) (M_0 N_0 K r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    ∃ p : ℕ × ℕ, N_0 < p.1 ∧ p.1 < p.2 ∧
      ∃ v > K, r < ((Finset.Ioc p.1 p.2).filter (fun m => g m = v)).card := by {
  rcases b01_f7_no_inf_pos_val_forces_all_small_avoided g M_0 (N_0 + 1) h_no_inf
      (max K (r + 1)) with ⟨A, hA_ge, h_av⟩
  have hMA : M_0 ≤ A := le_trans (le_max_left M_0 (N_0 + 1)) hA_ge
  have hN0A : N_0 < A := Nat.lt_of_succ_le (le_trans (le_max_right M_0 (N_0 + 1)) hA_ge)
  have h_av_r : ∀ m > A, ∀ j, 1 ≤ j → j ≤ r + 1 → g m ≠ j :=
    fun m hm j h1 hj => h_av m hm j h1 (le_trans hj (le_max_right K (r + 1)))
  let B := (r + 2) * A + (r + 1) * (r + 2) * (A + M_0 + 3) + 1
  have hAB : A < B := Nat.lt_succ_of_le
    (le_trans (Nat.le_mul_of_pos_left A (Nat.succ_pos (r + 1))) (Nat.le_add_right _ _))
  rcases b01_f4_explicit_hit_threshold g M_0 A A r h_rec hMA h_av_r with ⟨v, hv_pos, h_card⟩
  have hv_gt : K < v := by {
    rcases Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le r) h_card) with ⟨m, hm⟩
    have hm_f := Finset.mem_filter.mp hm
    exact lt_of_not_ge (fun hle => h_av m (Finset.mem_Ioc.mp hm_f.1).1 v
      (Nat.succ_le_of_lt hv_pos) (le_trans hle (le_max_left K (r + 1))) hm_f.2)
  }
  exact ⟨(A, B), hN0A, hAB, v, hv_gt, h_card⟩
}

/-- Failure of `[C2]` yields infinitely many disjoint blocks `(a k, b k]` with drifting witnesses
`v > K + k` occurring `> r + k` times. -/
theorem b01_f7_no_inf_pos_val_forces_drifting_windows (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    ∀ K r N_0, ∃ (a b : ℕ → ℕ), N_0 < a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, ∃ v > K + k, r + k < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v)).card) := by {
  intro K r N_0
  let step (n k : ℕ) :=
    Classical.choose (b01_f7_drifting_window_step g M_0 n (K + k) (r + k) h_rec h_no_inf)
  have h_step (n k : ℕ) :=
    Classical.choose_spec (b01_f7_drifting_window_step g M_0 n (K + k) (r + k) h_rec h_no_inf)
  let blk : ℕ → ℕ × ℕ := Nat.rec (step N_0 0) (fun k prev => step prev.2 (k + 1))
  have h_chain : ∀ k, (blk k).1 < (blk k).2 ∧ (blk k).2 < (blk (k + 1)).1 := fun k =>
    ⟨Nat.casesOn k (h_step N_0 0).2.1 (fun j => (h_step (blk j).2 (j + 1)).2.1),
      (h_step (blk k).2 (k + 1)).1⟩
  exact ⟨fun k => (blk k).1, fun k => (blk k).2, (h_step N_0 0).1, h_chain,
    b01_f4_chain_disjoint_Ioc _ _ h_chain,
    fun k => Nat.casesOn k (h_step N_0 0).2.2 (fun j => (h_step (blk j).2 (j + 1)).2.2)⟩
}

/-- `[C2]` failure quad-anatomy on `IsVanEckFrom g M_0`: vanishing zero density, vanishing birth
rate, eventual small-range avoidance, and unbounded multiplicity drifting above every `K`. -/
theorem b01_f7_c2_failure_quad_anatomy (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
      K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∧
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).image g).card ≤ N) ∧
    (∀ K, ∃ A ≥ M_0, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j) ∧
    (∀ K r N_0, ∃ v > K, ∃ N, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card) := by {
  have h_dens := b01_f7_no_inf_pos_val_forces_vanishing_densities g M_0 h_rec h_no_inf
  refine ⟨h_dens.1, h_dens.2, fun K => ?_,
    b01_f7_no_inf_pos_val_forces_drifting_mult g M_0 h_rec h_no_inf⟩
  rcases b01_f7_no_inf_pos_val_forces_all_small_avoided g M_0 M_0 h_no_inf K with ⟨A, hA, h_av⟩
  exact ⟨A, le_trans (le_max_left M_0 M_0) hA, h_av⟩
}

/-- Specialization of `[C2]` failure quad-anatomy to `vanEckNthTerm`. -/
theorem b01_f7_vanEck_c2_failure_quad_anatomy
    (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, vanEckNthTerm m = v) :
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
      K * ((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card ≤ N) ∧
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
      K * ((Finset.Icc 0 N).image vanEckNthTerm).card ≤ N) ∧
    (∀ K, ∃ A, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → vanEckNthTerm m ≠ j) ∧
    (∀ K r N_0, ∃ v > K, ∃ N,
      r < ((Finset.Ioc N_0 N).filter (fun m => vanEckNthTerm m = v)).card) := by {
  rcases b01_f7_c2_failure_quad_anatomy vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0) h_no_inf
    with ⟨hZ, hD, hAv, hDr⟩
  refine ⟨hZ, hD, fun K => ?_, hDr⟩
  rcases hAv K with ⟨A, _, h_av⟩
  exact ⟨A, h_av⟩
}
