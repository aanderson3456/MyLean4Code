/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Crystals.B01.F6
import Crystals.B01.F7

/-! # Crystal B01 / Facet F8: Unbounded Positive Tail Multiplicity & Sharp `[C2]` Dichotomy Crown -/

/-- Under `[C2]` failure, any chained positive-witness blocks drift strictly above every `K`. -/
lemma b01_f8_chain_blocks_drift_of_c2_failure (g a b v : ℕ → ℕ)
    (h_no_inf : ¬ ∃ w > 0, ∀ L, ∃ m > L, g m = w) (h_chain : ∀ k, a k < b k ∧ b k < a (k + 1))
    (hv : ∀ k, v k > 0 ∧ 0 < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v k)).card) :
    ∀ K, ∃ k_0, ∀ k ≥ k_0, K < v k := by {
  have h_le : ∀ k, k ≤ a k := Nat.rec (Nat.zero_le (a 0))
    (fun k ih => Nat.succ_le_of_lt (lt_trans (lt_of_le_of_lt ih (h_chain k).1) (h_chain k).2))
  intro K
  rcases b01_f7_no_inf_pos_val_forces_all_small_avoided g 0 0 h_no_inf K with ⟨A, _, h_av⟩
  refine ⟨A, fun k hk => ?_⟩
  rcases Finset.card_pos.mp (hv k).2 with ⟨m, hm⟩
  exact lt_of_not_ge (fun hle => h_av m
    (lt_of_le_of_lt (le_trans hk (h_le k)) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1)
    (v k) (Nat.succ_le_of_lt (hv k).1) hle (Finset.mem_filter.mp hm).2)
}

/-- Under `[C2]` failure, `F6`+`F7` force `v > K` `> r` times on `(N_0, N]` for every `N > M`. -/
theorem b01_f8_uniform_drifting_mult_threshold (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no_inf : ¬ ∃ v > 0, ∀ L, ∃ m > L, g m = v) :
    ∀ K r N_0, ∃ M, ∀ N > M,
      ∃ v > K, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card := by {
  intro K r N_0
  rcases b01_f7_no_inf_pos_val_forces_all_small_avoided g M_0 N_0 h_no_inf K with ⟨A, hA_ge, h_av⟩
  rcases (b01_f7_no_inf_pos_val_forces_vanishing_densities g M_0 h_rec h_no_inf).1 (r + 2)
    (Nat.succ_le_succ (Nat.zero_le (r + 1))) with ⟨N_K, hNK⟩
  refine ⟨max N_K ((r + 2) * ((r + 1) * (M_0 + 1) + A)), fun N hN => ?_⟩
  rcases b01_f6_vanishing_zero_density_mult_threshold g M_0 A N_K r h_rec hNK N hN with ⟨v, hv, hc⟩
  rcases Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le r) hc) with ⟨m, hm⟩
  refine ⟨v, lt_of_not_ge (fun hle => h_av m (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1 v
    (Nat.succ_le_of_lt hv) hle (Finset.mem_filter.mp hm).2), lt_of_lt_of_le hc (Finset.card_le_card
    (Finset.filter_subset_filter _ (fun i hi => Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt (le_trans (le_max_right M_0 N_0) hA_ge) (Finset.mem_Ioc.mp hi).1,
        (Finset.mem_Ioc.mp hi).2⟩)))⟩
}

/-- Positive upper zero density or positive upper birth rate triggers `[C2]` on `IsVanEckFrom`. -/
theorem b01_f8_pos_density_c2_trigger (g : ℕ → ℕ) (M_0 c : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_pos : (∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) ∨
      (∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).image g).card)) :
    ∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v := by {
  by_contra h_no_inf
  have h_abs (f : ℕ → ℕ) (h_van : ∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * f N ≤ N)
      (h_lim : ∀ N_0, ∃ N > N_0, N ≤ c * f N) : False := by {
    rcases h_van (c + 1) (Nat.succ_le_succ (Nat.zero_le c)) with ⟨N_K, hNK⟩
    rcases h_lim N_K with ⟨N, hN_gt, hN_le⟩
    have h_step : c * f N + f N ≤ c * f N + 0 := (Nat.succ_mul c (f N)).symm.trans_le
      ((hNK N (le_of_lt hN_gt)).trans (hN_le.trans (Nat.add_zero _).symm.le))
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left h_step), Nat.mul_zero] at hN_le
    exact Nat.not_lt_zero N_K (lt_of_lt_of_le hN_gt hN_le)
  }
  have h_d := b01_f7_no_inf_pos_val_forces_vanishing_densities g M_0 h_rec h_no_inf
  exact h_pos.elim (h_abs _ h_d.1) (h_abs _ h_d.2)
}

/-- `F6`+`F7` synthesis: positive density with `1 ≤ v ≤ c`, or `Z/N → 0` + `F4` + `[C2]`/drift. -/
theorem b01_f8_pos_density_or_drifting_blocks (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    (∃ c ≥ 1, (∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) ∧
      ∃ v, 1 ≤ v ∧ v ≤ c ∧ ∀ N_0, ∃ m > N_0, g m = v) ∨
    ((∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∧
      (∀ N_0 r, ∃ M, ∀ N > M, ∃ v > 0, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card) ∧
      ((∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v) ∨
        ((¬ ∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v) ∧
        (∀ K r N_0, ∃ M, ∀ N > M, ∃ v > K,
          r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card) ∧
        (∀ K r N_0, ∃ (a b : ℕ → ℕ), N_0 < a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
          (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
          (∀ k, ∃ v > K + k,
            r + k < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v)).card))))) := by {
  rcases b01_f6_zero_density_quantitative_dichotomy g M_0 h_rec with ⟨h_van, h_thr⟩ | h_pos
  · exact Or.inr ⟨h_van, h_thr, (Classical.em _).imp_right (fun h_c2 =>
      ⟨h_c2, b01_f8_uniform_drifting_mult_threshold g M_0 h_rec h_c2,
        b01_f7_no_inf_pos_val_forces_drifting_windows g M_0 h_rec h_c2⟩)⟩
  · exact Or.inl h_pos
}

/-- Exact `[C2]` dichotomy: `[C2]`, or vanishing densities, `{1..K}` avoided, & blocks drift. -/
theorem b01_f8_c2_exact_dichotomy (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    (∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v) ∨
    ((∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∧
      (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).image g).card ≤ N) ∧
      (∀ K, ∃ A ≥ M_0, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j) ∧
      (∀ (a b v : ℕ → ℕ), (∀ k, a k < b k ∧ b k < a (k + 1)) →
        (∀ k, v k > 0 ∧ 0 < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v k)).card) →
        ∀ K, ∃ k_0, ∀ k ≥ k_0, K < v k)) := by {
  rcases b01_f8_pos_density_or_drifting_blocks g M_0 h_rec with
    ⟨_, _, _, v, hv1, _, hinf⟩ | ⟨hZ, _, h_c2 | ⟨h_no, _, _⟩⟩
  · exact Or.inl ⟨v, lt_of_lt_of_le Nat.zero_lt_one hv1, hinf⟩
  · exact Or.inl h_c2
  · rcases b01_f7_c2_failure_quad_anatomy g M_0 h_rec h_no with ⟨_, hD, hAv, _⟩
    exact Or.inr ⟨hZ, hD, hAv, fun a b v => b01_f8_chain_blocks_drift_of_c2_failure g a b v h_no⟩
}

/-- Apex Crown (`IsVanEckFrom`): escalating tail mult, exact `[C2]` dichotomy, density trigger. -/
theorem b01_f8_crown_unbounded_tail_mult_and_c2 (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    (∀ N_0, ∃ (a b v : ℕ → ℕ), N_0 ≤ a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, k < b k - a k) ∧
      (∀ k, v k > 0 ∧ k + 1 ≤ ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v k)).card)) ∧
    ((∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v) ∨
      ((∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∧
        (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).image g).card ≤ N) ∧
        (∀ K, ∃ A ≥ M_0, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j) ∧
        (∀ (a b v : ℕ → ℕ), (∀ k, a k < b k ∧ b k < a (k + 1)) →
          (∀ k, v k > 0 ∧ 0 < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v k)).card) →
          ∀ K, ∃ k_0, ∀ k ≥ k_0, K < v k))) ∧
    (∀ c, ((∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) ∨
        (∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).image g).card)) →
      ∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v) := by {
  exact ⟨fun N_0 => b01_f6_disjoint_escalating_blocks g M_0 N_0 h_rec,
    b01_f8_c2_exact_dichotomy g M_0 h_rec, fun c => b01_f8_pos_density_c2_trigger g M_0 c h_rec⟩
}

/-- Specialization of the Apex Crown to `vanEckNthTerm`, adding the explicit `1 ≤ v ≤ c` bound. -/
theorem b01_f8_vanEck_crown_unbounded_tail_mult_and_c2 :
    (∀ N_0, ∃ (a b v : ℕ → ℕ), N_0 ≤ a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, k < b k - a k) ∧ (∀ k, v k > 0 ∧
        k + 1 ≤ ((Finset.Ioc (a k) (b k)).filter (fun m => vanEckNthTerm m = v k)).card)) ∧
    ((∃ v > 0, ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v) ∨
      ((∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
          K * ((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card ≤ N) ∧
        (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).image vanEckNthTerm).card ≤ N) ∧
        (∀ K, ∃ A, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → vanEckNthTerm m ≠ j) ∧
        (∀ (a b v : ℕ → ℕ), (∀ k, a k < b k ∧ b k < a (k + 1)) →
          (∀ k, v k > 0 ∧
            0 < ((Finset.Ioc (a k) (b k)).filter (fun m => vanEckNthTerm m = v k)).card) →
          ∀ K, ∃ k_0, ∀ k ≥ k_0, K < v k))) ∧
    (∀ c, (∀ N_0, ∃ N > N_0,
        N ≤ c * ((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card) →
      ∃ v, 1 ≤ v ∧ v ≤ c ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v) ∧
    (∀ c, (∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).image vanEckNthTerm).card) →
      ∃ v > 0, ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v) := by {
  rcases b01_f8_crown_unbounded_tail_mult_and_c2 vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0)
    with ⟨h_blk, h_dic, h_trig⟩
  exact ⟨h_blk, h_dic.imp_right (fun ⟨hZ, hD, hAv, hDr⟩ =>
    ⟨hZ, hD, fun K => (hAv K).imp (fun _ h => h.2), hDr⟩),
    b01_f6_vanEck_zero_density_dichotomy.2.1, fun c h => h_trig c (Or.inr h)⟩
}
