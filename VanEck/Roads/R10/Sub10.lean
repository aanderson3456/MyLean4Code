/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.10: Grand 10-Road Master Synthesis (`Road01`–`Road10` unified flagship check).
-/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road01_ZeroCutCertificates
import Roads.Road02_SwapEchoDynamics
import Roads.Road03_NonlinearForestPotentials
import Roads.Road04_SpectralMirskyNewman
import Roads.Road05_ForbiddenSetsAndPalettes
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road07_ParityCascadeAndEvens
import Roads.Road08_DormancyAndGrowthJump
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R10Sub10

/-- Universal zero-cut obstructions across Roads 01 & 07 (`W = 2`, anchored cuts, `OnlyOdds`). -/
theorem universal_zero_cut_obstructions :
    (∀ f z_0, 3 ≤ z_0 → z_0 ≤ 7 → f 0 = 0 → f 1 = 0 → f z_0 = 0 →
      IsVanEckFrom f (z_0 - 2) → ∃ k, z_0 - 2 < k ∧ k ≤ 512 ∧ f k = 2) ∧
    (∀ f z_0, 13 ≤ z_0 → z_0 ≤ 16 → (∀ i ≤ 12, f i = vanEckNthTerm i) → f z_0 = 0 →
      IsVanEckFrom f z_0 → ∃ k, z_0 < k ∧ k ≤ z_0 + 356 ∧ f k = 2) ∧
    (∀ f z_0, 29 ≤ z_0 → z_0 ≤ 31 → (∀ i ≤ 28, f i = vanEckNthTerm i) → f z_0 = 0 →
      IsVanEckFrom f z_0 → ∃ k, z_0 < k ∧ k ≤ z_0 + 347 ∧ f k = 2) ∧
    (∀ f z_0, 3 ≤ z_0 → z_0 ≤ 12 → f 0 = 0 → f 1 = 0 → f z_0 = 0 → IsVanEckFrom f z_0 →
      ∃ k, z_0 < k ∧ k ≤ z_0 + 46 ∧ 0 < f k ∧ f k % 2 = 0) := by {
  refine ⟨fun f z_0 hge hle hf0 hf1 hz hr => ?_, anchored_k12_universal_obstruction,
    anchored_k28_z29_to_z31_universal_obstruction, fun f z_0 hge hle hf0 hf1 hz hr => ?_⟩
  · rcases no_twos_w2_zero_cut_refuted_le_seven z_0 hge hle with ⟨fuel, hbnd, hc⟩
    rcases trieRefuteW2Z0_sound f 9 z_0 fuel hge hbnd hf0 hf1 hz hr hc with ⟨k, h1, _, hk⟩
    exact ⟨k, h1, by { omega }, hk⟩
  · rcases only_odds_zero_cut_refuted_le_twelve z_0 hge hle with ⟨fuel, _, hc⟩
    rcases refuteZ0Fast_sound f z_0 fuel (by { omega }) hf0 hf1 hz hr hc with ⟨k, h1, _, hnz, hev⟩
    exact ⟨k, h1, by { omega }, Nat.pos_of_ne_zero hnz, hev⟩
}

/-- Unconditional `[D3]` `P ≤ 7` rigidity, all-`P` aperiodicity, zero gaps, growth, and palettes. -/
theorem vanEck_aperiodicity_and_unboundedness_laws :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 7 →
      (∀ t, f (k + t) = f (k + P + t)) → ∀ t, f (k + t) = 1) ∧
    (∀ k P, 1 ≤ P → ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) ∧
    (∀ B, ∃ z_1 z_2, vanEckNthTerm z_1 = 0 ∧ vanEckNthTerm z_2 = 0 ∧ z_1 < z_2 ∧
      (∀ k, z_1 < k → k < z_2 → vanEckNthTerm k ≠ 0) ∧ B < z_2 - z_1) ∧
    (∀ N, ∃ m ≥ N, m ≤ vanEckNthTerm m * vanEckNthTerm m + 2) ∧
    (∀ B K, ∃ m > K, B < vanEckNthTerm m) ∧ (∀ M N, 3 ≤ M → ∃ m > N, vanEckNthTerm m % M ≠ 0) ∧
    (∀ m, 66 ≤ m → vanEckNthTerm m ≤ 8 → vanEckNthTerm (m + 1) ≠ 0) ∧
    (∀ B, 2 ≤ B → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ PowersOfBaseSet B) := by {
  refine ⟨isVanEckFrom_periodic_le_seven_is_const_one, fun k P hP hper => ?_,
    vanEck_zero_gaps_unbounded, vanEck_sharpened_limsup_ge_sqrt, fun B K => ?_,
    vanEck_infinitely_often_not_dvd, Road09.vanEckNthTerm_post_small_births_le_eight,
    vanEck_not_eventually_powers_of_base⟩
  · rcases infinite_zeros_vanEck k with ⟨z, _, hz0⟩
    exact isVanEckFrom_no_periodic_tail_of_post_cut_zero vanEckNthTerm 0 z k P
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le z) hz0 (Nat.zero_le k) hP hper
  · rcases vanEck_sharpened_limsup_ge_sqrt (max (K + 1) ((B + 1) * (B + 1) + 3)) with ⟨m, hm, _⟩
    have h1 : K < m := lt_of_lt_of_le (Nat.lt_succ_self K) (le_trans (le_max_left _ _) hm)
    have h2 : (B + 1) * (B + 1) + 3 ≤ m := le_trans (le_max_right _ _) hm
    exact ⟨m, h1, by { nlinarith }⟩
}

/-- Exact `2`-counts, unconditional `W * (W + 2) / 4` prefix sum cap, and Parseval `2 * |seen|`. -/
theorem vanEck_spectral_parseval_and_counts :
    (((Finset.range 1000).filter (fun n => vanEckNthTerm n = 2)).card = 18 ∧
      ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 ∧
      vanEckNthTerm 9857 = 2 ∧
      ∀ a, a + 519 ≤ 10000 → ∃ k, a ≤ k ∧ k < a + 519 ∧ vanEckNthTerm k = 2) ∧
    (∀ W, 4 * (∑ n ∈ Finset.Icc 1 W, vanEckNthTerm n) ≤ W * (W + 2)) ∧
    (∀ A N (z : ℂ), ‖z‖ = 1 → ‖fromSpectralLHS vanEckNthTerm A N z‖ ≤
      2 * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ)) ∧
    (∀ A N M (ζ : ℂ), 1 ≤ M → N ≤ M → IsPrimitiveRoot ζ M →
      ∑ j ∈ Finset.range M, ‖fromSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2 ≤
        2 * (M : ℝ) * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ)) := by {
  refine ⟨⟨vanEck_twos_count_lt_1000, vanEck_twos_and_max_gap_lt_10000⟩, fun W => ?_,
    fun A N z hz => isVanEckFrom_spectral_norm_le_two_mul_seen vanEckNthTerm 0 A N
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) z hz,
    fun A N M ζ hM hNM hζ => isVanEckFrom_discrete_parseval_le_two_mul_seen vanEckNthTerm 0 A N M
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hM hNM hζ⟩
  have hZ_le : (posZeroIndices W).card ≤ W := (seenValues_card_eq_posZeroIndices_card W).symm ▸
    Finset.card_image_le.trans_eq (Finset.card_range W)
  have h4 : 4 * ((posZeroIndices W).card * (W - (posZeroIndices W).card)) ≤ W * (W + 2) := by {
    zify [hZ_le]
    nlinarith [sq_nonneg (2 * ((posZeroIndices W).card : ℤ) - (W : ℤ))]
  }
  exact le_trans (Nat.mul_le_mul_left 4 (sum_vanEck_le_zeros_mul_complement W)) h4
}

/-- Exact `[3, 4]` triple dichotomy at `i ≥ 1`: only `(4, 3, 4) → 2` or `(4, 3, 3) → 1` occur. -/
lemma vanEck_three_four_triple_dichotomy (i : ℕ) (hi : 1 ≤ i)
    (hb : ∀ d < 3, 3 ≤ vanEckNthTerm (i + d) ∧ vanEckNthTerm (i + d) ≤ 4) :
    (vanEckNthTerm i = 4 ∧ vanEckNthTerm (i + 1) = 3 ∧
      vanEckNthTerm (i + 2) = 4 ∧ vanEckNthTerm (i + 3) = 2) ∨
    (vanEckNthTerm i = 4 ∧ vanEckNthTerm (i + 1) = 3 ∧
      vanEckNthTerm (i + 2) = 3 ∧ vanEckNthTerm (i + 3) = 1) := by {
  have hb0 : 3 ≤ vanEckNthTerm i ∧ vanEckNthTerm i ≤ 4 := by { simpa using hb 0 (by { omega }) }
  by_cases h2 : vanEckNthTerm (i + 3) = 2
  · have heq := (vanEck_add_three_eq_two_iff i).mp h2
    have hns := isVanEckFrom_no_succ_pair vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
      hi (by { omega })
    have hc : vanEckNthTerm i ≠ vanEckNthTerm (i + 1) := fun h => absurd
      (isVanEckFrom_consec_eq_emits_one vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
        (Nat.zero_le _) h) (by { have hb2 := hb 2 (by { omega })
                                 omega })
    have hb1 := hb 1 (by { omega })
    exact Or.inl ⟨by { omega }, by { omega }, by { omega }, h2⟩
  · exact Or.inr (isVanEckFrom_three_four_triple_unique vanEckNthTerm 0 i
      (vanEckNthTerm_isVanEckFrom 0) hi h2 hb0 (hb 1 (by { omega })) (hb 2 (by { omega })))
}

/-- `[3, 4]` 4-window impossibility & `[3, 4]` / `{1, 3, 4}` window collision bridges (`Road02`). -/
theorem vanEck_three_four_window_collisions :
    (∀ i ≥ 1, ¬ ∀ d < 4, 3 ≤ vanEckNthTerm (i + d) ∧ vanEckNthTerm (i + d) ≤ 4) ∧
    ((∀ N, ∃ i > N, (∀ d < 3, 3 ≤ vanEckNthTerm (i + d) ∧ vanEckNthTerm (i + d) ≤ 4) ∧
      vanEckNthTerm (i + 1) ≠ vanEckNthTerm (i + 2)) → InfiniteTwos) ∧
    ((∀ N, ∃ i > N, ∀ d < 6, InOneThreeFour (vanEckNthTerm (i + d))) → InfiniteTwos) := by {
  refine ⟨fun i hi hb => ?_, fun h N => ?_, fun h N_0 => by_contra fun hnone => ?_⟩
  · have hb3 := hb 3 (by { omega })
    exact (vanEck_three_four_triple_dichotomy i hi (fun d hd => hb d (by { omega }))).elim
      (fun h2 => by { omega }) (fun h1 => by { omega })
  · rcases h N with ⟨i, hi_gt, hb, hne⟩
    rcases vanEck_three_four_triple_dichotomy i (by { omega }) hb with h2 | h1
    · exact ⟨i + 3, by { omega }, h2.2.2.2⟩
    · exact absurd (h1.2.1.trans h1.2.2.1.symm) hne
  · rcases h (N_0 + 13) with ⟨i, hi_gt, hw⟩
    have h0 : InOneThreeFour (vanEckNthTerm i) := by { simpa using hw 0 (by { omega }) }
    exact isVanEckFrom_no_six_in_one_three_four vanEckNthTerm N_0 i
      (vanEckNthTerm_isVanEckFrom N_0) (fun j hj h2 => hnone ⟨j, hj, h2⟩)
      vanEck_no_consecutive_ones (by { omega }) h0 (hw 1 (by { omega }))
      (hw 2 (by { omega })) (hw 3 (by { omega })) (hw 4 (by { omega })) (hw 5 (by { omega }))
}

/-- Kőnig `4 ≤ M_0` bound (`Road01`) and post-depletion `2`-free quadratic caps (`Road03`). -/
theorem post_cut_konig_and_depletion_quadratic_squeeze :
    (∀ g M_0, g 0 = 0 → (∀ j ≥ 1, g j ≠ 2) → (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      IsVanEckFrom g M_0 → 4 ≤ M_0) ∧
    (∀ g M_0 A W, IsPostAnchorTwoFree g M_0 A → fromPreAnchorIdx g A (A + W) = ∅ →
      3 * (fromZeroIdx g A (A + W)).card ≤ W + 2 ∧
        23 * W ≤ 12 * (∑ m ∈ Finset.Ico A (A + W), g (m + 1)) + 29 ∧
        8 * (∑ m ∈ Finset.Ico A (A + W), g (m + 1)) ≤ (W + 1) ^ 2 ∧
        4 * (∑ m ∈ Finset.Ico A (A + W), g (m + 1)) ≤ W * (W + 2)) := by {
  refine ⟨fun g M_0 hg0 hno2 hno11 hrec => by_contra fun hlt =>
    no_post_cut_two_free_tail_le_three g M_0 (by { omega }) hg0 hno2 hno11 hrec,
    fun g M_0 A W h hP0 => ?_⟩
  rcases postAnchor_zero_density_quadratic_trap (W := W) h hP0 with ⟨hZ3, hM1_lo, _, hquad⟩
  let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
  have h8z : (8 * (M_1 : ℤ)) ≤ ((W : ℤ) + 1) ^ 2 := by {
    nlinarith [sq_nonneg (4 * ((fromZeroIdx g A (A + W)).card : ℤ) - ((W : ℤ) + 1))]
  }
  have h8 : 8 * M_1 ≤ (W + 1) ^ 2 := by { exact_mod_cast h8z }
  have h4 : 4 * M_1 ≤ W * (W + 2) := by {
    rcases Nat.eq_zero_or_pos W with rfl | _
    · simp [M_1]
    · nlinarith
  }
  exact ⟨hZ3, hM1_lo, h8, h4⟩
}

/-- Complete `H = 5` & `H = 6` symbolic-automaton `2`-free window squeeze (`Road09`). -/
theorem horizon_H5_H6_two_free_window_squeeze (g : ℕ → ℕ) (M_0 A L : ℕ)
    (hrec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 12 ∧
      161 * L ≤ 11 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2) + 1031 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤ 4 * L + 34 ∧
      7 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 2 * L + 12 ∧
      4 * ((Finset.Ico A (A + L)).filter (fun n => g n = 1)).card ≤ L + 5 := by {
  rcases Road09.horizon_H5_moment_and_density_bounds g M_0 A L hrec hA hno2 hno11 hpost with
    ⟨hm1, hm2, h01, h0, _⟩
  have hsq : ∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1) =
      ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 :=
    Finset.sum_congr rfl (fun m _ => (pow_two (g (m + 1))).symm)
  rw [hsq] at hm2
  exact ⟨hm1, hm2, h01, h0, Road09.ones_quarter_window_density_bound g M_0 A L hrec hA
    (fun j hj1 hj2 => hno2 j (by { omega }) hj2) hno11⟩
}

/-- Subtrack-stutter & boundedness equivalences for `InfiniteTwos`, plus `DenseSmallNumbers`. -/
theorem subtrack_stutters_and_boundedness_equivalences :
    (InfiniteTwos ↔ ∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → ∃ M > 0, ∀ m, vanEckNthTerm m ≤ M) ∧
    (∀ M K, (∀ m > K, vanEckNthTerm m ≤ M) → InfiniteTwos) ∧
    (∀ B, 0 < B → DenseSmallNumbers B ((B + 1) ^ (B + 1) + (B + 1) + 5) → InfiniteTwos) ∧
    (InfiniteTwos ↔ ∀ N, ∃ k > N, vanEckNthTerm (2 * k) = vanEckNthTerm (2 * (k + 1)) ∨
      vanEckNthTerm (2 * k + 1) = vanEckNthTerm (2 * (k + 1) + 1)) ∧
    ((∀ N, ∃ k > N, vanEckNthTerm (2 * k) = vanEckNthTerm (2 * (k + 1))) → InfiniteTwos) ∧
    ((∀ N, ∃ k > N, vanEckNthTerm (2 * k + 1) = vanEckNthTerm (2 * (k + 1) + 1)) →
      InfiniteTwos) := by {
  refine ⟨⟨fun h N_0 hno2 => Exists.elim (h N_0) fun m hm => False.elim (hno2 m hm.1 hm.2),
    fun h N_0 => by_contra fun hnone => ?_⟩, fun M K hbdd _ => ?_, dense_collisions_force_twos,
    ⟨fun h N => ?_, fun h => infinite_alternating_pairs_implies_infinite_twos (fun N => ?_)⟩,
    infinite_even_track_stutters_implies_infinite_twos,
    infinite_odd_track_stutters_implies_infinite_twos⟩
  · rcases h N_0 (fun m hm h2 => hnone ⟨m, hm, h2⟩) with ⟨M, _, hM⟩
    rcases vanEck_aperiodicity_and_unboundedness_laws.2.2.2.2.1 M 0 with ⟨m, _, hm⟩
    exact absurd (hM m) (by { omega })
  · rcases vanEck_aperiodicity_and_unboundedness_laws.2.2.2.2.1 M K with ⟨m, hmK, hmM⟩
    exact False.elim (absurd (hbdd m hmK) (by { omega }))
  · rcases infiniteTwos_iff_infinite_step_two_repeats.mp h (2 * N + 2) with ⟨i, hi_gt, heq⟩
    refine ⟨i / 2, by { omega }, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · exact Or.inl ((congrArg vanEckNthTerm (by { omega } : 2 * (i / 2) = i)).trans
        (heq.trans (congrArg vanEckNthTerm (by { omega }))))
    · exact Or.inr ((congrArg vanEckNthTerm (by { omega } : 2 * (i / 2) + 1 = i)).trans
        (heq.trans (congrArg vanEckNthTerm (by { omega }))))
  · rcases h N with ⟨k, hk_gt, hev | hodd⟩
    · exact ⟨2 * k, by { omega }, hev.trans (congrArg vanEckNthTerm (by { omega }))⟩
    · exact ⟨2 * k + 1, by { omega }, hodd.trans (congrArg vanEckNthTerm (by { omega }))⟩
}

/-- Cross-road sufficient conditions for `InfiniteTwos` across Roads 04, 05, 06, 07, and 10. -/
theorem multi_road_infinite_twos_sufficient_conditions :
    (VanEckTailSurjective ↔ VanEckSurjective ∧ VanEckAllSeenRecur) ∧
    (VanEckNoDeadIndices ↔ VanEckAllSeenRecur) ∧ (VanEckAllSeenRecur → InfiniteTwos) ∧
    ((∀ C : ℝ, ∃ N : ℕ, ∃ z : ℂ,
      ‖z‖ = 1 ∧ 2 * ((posZeroIndices N).card : ℝ) + C < ‖deletedSpectralSum N z‖) → InfiniteTwos) ∧
    (∀ M N_0, 4 ≤ M → (∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) → InfiniteTwos) ∧
    ((∀ N_0, ∃ a ≥ max N_0 3 + 1, ∃ L, 2 * L <
      (3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 1)).card - L - 3) ^ 2) →
      InfiniteTwos) ∧
    (InfinitePosEvens → (∃ N_0, ∀ m > N_0, ¬ (4 ≤ vanEckNthTerm m ∧ vanEckNthTerm m % 2 = 0)) →
      InfiniteTwos) ∧
    ((∀ N, ∃ p q, N < p ∧ p < q ∧ q - p ≤ 2 ∧ vanEckNthTerm p = 1 ∧ vanEckNthTerm q = 1) →
      InfiniteTwos) := by {
  exact ⟨vanEckTailSurjective_iff_surjective_and_allSeenRecur, vanEckNoDeadIndices_iff_allSeenRecur,
    allSeenRecur_implies_infinite_twos, infinite_twos_of_unbounded_deleted_spectral_excess,
    modOneTwoSet_forces_infinite_twos, infinite_twos_of_small_density_exceeds_third,
    infiniteTwos_of_infinitePosEvens_and_no_even_ge_four,
    infinite_short_one_returns_implies_infinite_twos⟩
}

/-- **Grand 10-Road Master Synthesis Theorem (`vanEck_ten_roads_master_synthesis`)**. -/
theorem vanEck_ten_roads_master_synthesis :
    ((((Finset.range 1000).filter (fun n => vanEckNthTerm n = 2)).card = 18 ∧
        ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105) ∧
      (∀ f z_0, 3 ≤ z_0 → z_0 ≤ 7 → f 0 = 0 → f 1 = 0 → f z_0 = 0 → IsVanEckFrom f (z_0 - 2) →
        ∃ k, z_0 - 2 < k ∧ k ≤ 512 ∧ f k = 2) ∧
      (∀ f z_0, 3 ≤ z_0 → z_0 ≤ 12 → f 0 = 0 → f 1 = 0 → f z_0 = 0 → IsVanEckFrom f z_0 →
        ∃ k, z_0 < k ∧ k ≤ z_0 + 46 ∧ 0 < f k ∧ f k % 2 = 0) ∧
      (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 7 →
        (∀ t, f (k + t) = f (k + P + t)) → ∀ t, f (k + t) = 1) ∧
      (∀ k P, 1 ≤ P → ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) ∧
      (∀ B, ∃ z_1 z_2, vanEckNthTerm z_1 = 0 ∧ vanEckNthTerm z_2 = 0 ∧ z_1 < z_2 ∧
        (∀ k, z_1 < k → k < z_2 → vanEckNthTerm k ≠ 0) ∧ B < z_2 - z_1) ∧
      (∀ A N M (ζ : ℂ), 1 ≤ M → N ≤ M → IsPrimitiveRoot ζ M →
        ∑ j ∈ Finset.range M, ‖fromSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2 ≤
          2 * (M : ℝ) * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ))) ∧
    ((∀ g M_0, g 0 = 0 → (∀ j ≥ 1, g j ≠ 2) → (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
        IsVanEckFrom g M_0 → 4 ≤ M_0) ∧
      (∀ A L, 66 ≤ A → (∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) →
        3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) + 12 ∧
          161 * L ≤ 11 * (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1) ^ 2) + 1031 ∧
          11 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) ≤ 1)).card ≤
            4 * L + 34 ∧
          7 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤
            2 * L + 12) ∧
      (∀ g M_0 A W, IsPostAnchorTwoFree g M_0 A → fromPreAnchorIdx g A (A + W) = ∅ →
        4 * (∑ m ∈ Finset.Ico A (A + W), g (m + 1)) ≤ W * (W + 2))) ∧
    ((VanEckAllSeenRecur → InfiniteTwos) ∧ (∀ M K, (∀ m > K, vanEckNthTerm m ≤ M) → InfiniteTwos) ∧
      (∀ B, 0 < B → DenseSmallNumbers B ((B + 1) ^ (B + 1) + (B + 1) + 5) → InfiniteTwos) ∧
      (InfiniteTwos ↔ ∀ N, ∃ k > N, vanEckNthTerm (2 * k) = vanEckNthTerm (2 * (k + 1)) ∨
        vanEckNthTerm (2 * k + 1) = vanEckNthTerm (2 * (k + 1) + 1)) ∧
      ((∀ N, ∃ i > N, (∀ d < 3, 3 ≤ vanEckNthTerm (i + d) ∧ vanEckNthTerm (i + d) ≤ 4) ∧
        vanEckNthTerm (i + 1) ≠ vanEckNthTerm (i + 2)) → InfiniteTwos) ∧
      ((∀ N, ∃ i > N, ∀ d < 6, InOneThreeFour (vanEckNthTerm (i + d))) → InfiniteTwos)) := by {
  have p := And.intro vanEck_spectral_parseval_and_counts vanEck_aperiodicity_and_unboundedness_laws
  have q := And.intro post_cut_konig_and_depletion_quadratic_squeeze
    subtrack_stutters_and_boundedness_equivalences
  refine ⟨⟨⟨p.1.1.1, p.1.1.2.1⟩, universal_zero_cut_obstructions.1,
      universal_zero_cut_obstructions.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.1.2.2.2⟩,
    ⟨q.1.1, fun A L hA hno2 => ?_, fun g M_0 A W h hP0 => (q.1.2 g M_0 A W h hP0).2.2.2⟩,
    ⟨allSeenRecur_implies_infinite_twos, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
      vanEck_three_four_window_collisions.2.1, vanEck_three_four_window_collisions.2.2⟩⟩
  have hh5 := horizon_H5_H6_two_free_window_squeeze vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 (fun j _ _ => vanEck_no_consecutive_ones j)
    (fun t _ h => Road09.vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega })
      (Nat.le_trans h (by { omega })))
  exact ⟨hh5.1, hh5.2.1, hh5.2.2.1, hh5.2.2.2.1⟩
}

end R10Sub10
