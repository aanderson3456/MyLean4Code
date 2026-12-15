/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Branch 05, Facet F4: Sharp `2 / 19 < 3 / 26` Post-Depletion Zero-Chain Cap.
-/
import Crystals.B05.F1
import Crystals.B05.F2

/-- **Post-Depletion Frontier Inequality**: `2 M_1 + 2 S_zero + Z (Z - 1) ≤ 2 Z (W - 1)`. -/
lemma b05_f4_postDepletion_forest_ineq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A N = ∅) :
    2 * ∑ m ∈ Finset.Ico A N, g (m + 1) + 2 * ∑ m ∈ fromZeroIdx g A N, (m - A) +
        (fromZeroIdx g A N).card * ((fromZeroIdx g A N).card - 1) ≤
      2 * (fromZeroIdx g A N).card * (N - A - 1) := by {
  have hshift : ∀ S : Finset ℕ, S ⊆ Finset.Ico A N →
      ∑ x ∈ S, (x - A) + S.card * A = ∑ x ∈ S, x := fun S hS => by {
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (Finset.mem_Ico.mp (hS hx)).1
  }
  have h_sum := isVanEckFrom_sum_succ_eq g M_0 A N h_rec hA
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  rw [hP0, Finset.sum_empty, add_zero] at h_sum
  rw [hP0, Finset.card_empty, add_zero] at h_card
  have hZ_sh := hshift (fromZeroIdx g A N) (Finset.filter_subset _ _)
  have hL_sh := hshift (fromLastIdx g A N) (Finset.filter_subset _ _)
  rw [h_card] at hL_sh
  have h_eq : ∑ m ∈ Finset.Ico A N, g (m + 1) + ∑ m ∈ fromZeroIdx g A N, (m - A) =
      ∑ p ∈ fromLastIdx g A N, (p - A) :=
    Nat.add_right_cancel (by { rw [Nat.add_assoc, hZ_sh, h_sum, ← hL_sh] })
  have hL_hi := fromLastIdx_two_mul_sum_sub_le g A N
  rw [h_card, ← h_eq, Nat.mul_add, ← Nat.mul_assoc] at hL_hi
  exact hL_hi
}

/-- **Sharp `2 / 19 < 3 / 26` Post-Depletion Gap-Sum Cap on `IsVanEckFrom`**. -/
theorem b05_f4_postDepletion_two_over_19_cap (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + W + 4 → g j ≠ 2)
    (hpost : ∀ m, A ≤ m → m < A + W → g m ≤ 7 → g (m + 1) ≠ 0)
    (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    38 * ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ≤ 4 * W ^ 2 + 23 * W + 33 ∧
      19 * ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ≤ 2 * W ^ 2 + 12 * W + 17 := by {
  have h_win := b05_f4_postDepletion_forest_ineq g M_0 A (A + W) h_rec hA hP0
  rw [Nat.add_sub_cancel_left] at h_win
  exact b05_f2_two_over_19_envelope_sub_one _ W _ _ h_win
    (b05_f2_fromZeroIdx_fifteen_quarter_sum g M_0 A (A + W) h_rec hA hno2 hpost)
}

/-- **Exact Strict Improvement Over `R03Sub04`'s `3 / 26` Cap (`W ≥ 28`, `W ≥ 31`)**. -/
theorem b05_f4_strict_improvement_over_R03Sub04 (W : ℕ) :
    (28 ≤ W → 13 * (4 * W ^ 2 + 23 * W + 33) < 19 * (3 * (W + 1) * (W + 2))) ∧
      (31 ≤ W → 26 * (2 * W ^ 2 + 12 * W + 17) < 19 * (3 * (W + 1) * (W + 2))) ∧
      (∀ M_1, 28 ≤ W → 38 * M_1 ≤ 4 * W ^ 2 + 23 * W + 33 →
        26 * M_1 < 3 * (W + 1) * (W + 2)) ∧
      (∀ M_1, 31 ≤ W → 19 * M_1 ≤ 2 * W ^ 2 + 12 * W + 17 →
        26 * M_1 < 3 * (W + 1) * (W + 2)) := by {
  have h28 (hW : 28 ≤ W) : 13 * (4 * W ^ 2 + 23 * W + 33) < 19 * (3 * (W + 1) * (W + 2)) := by {
    rcases Nat.exists_eq_add_of_le hW with ⟨k, rfl⟩
    rw [(by { ring } : 19 * (3 * (28 + k + 1) * (28 + k + 2)) =
      13 * (4 * (28 + k) ^ 2 + 23 * (28 + k) + 33) + (5 * k ^ 2 + 152 * k + 21))]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (Nat.succ_pos 20))
  }
  have h31 (hW : 31 ≤ W) : 26 * (2 * W ^ 2 + 12 * W + 17) < 19 * (3 * (W + 1) * (W + 2)) := by {
    rcases Nat.exists_eq_add_of_le hW with ⟨k, rfl⟩
    rw [(by { ring } : 19 * (3 * (31 + k + 1) * (31 + k + 2)) =
      26 * (2 * (31 + k) ^ 2 + 12 * (31 + k) + 17) + (5 * k ^ 2 + 169 * k + 106))]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (Nat.succ_pos 105))
  }
  refine ⟨h28, h31, fun M_1 hW h38 => Nat.lt_of_mul_lt_mul_left (a := 19)
      (Nat.lt_of_le_of_lt ((by { ring } : 19 * (26 * M_1) = 13 * (38 * M_1)) ▸
        Nat.mul_le_mul_left 13 h38) (h28 hW)),
    fun M_1 hW h19 => Nat.lt_of_mul_lt_mul_left (a := 19)
      (Nat.lt_of_le_of_lt ((by { ring } : 19 * (26 * M_1) = 26 * (19 * M_1)) ▸
        Nat.mul_le_mul_left 26 h19) (h31 hW))⟩
}

/-- **Post-Depletion Diamond Sandwich (`F1` 6-Layer Tail Floor Meets `F2` `2 / 19` Cap)**. -/
theorem b05_f4_postDepletion_six_tail_and_R03_upgrade (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + W + 4 → g j ≠ 2)
    (hpost : ∀ m, A ≤ m → m < A + W → g m ≤ 7 → g (m + 1) ≠ 0)
    (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    11 * W ≤ 15 * ((Finset.Ico A (A + W)).filter (fun m => 1 ≤ g (m + 1))).card + 20 ∧
      38 * (((Finset.Ico A (A + W)).filter (fun m => 1 ≤ g (m + 1))).card +
          2 * ((Finset.Ico A (A + W)).filter (fun m => 3 ≤ g (m + 1))).card +
          ((Finset.Ico A (A + W)).filter (fun m => 4 ≤ g (m + 1))).card +
          ((Finset.Ico A (A + W)).filter (fun m => 5 ≤ g (m + 1))).card +
          ((Finset.Ico A (A + W)).filter (fun m => 6 ≤ g (m + 1))).card +
          ((Finset.Ico A (A + W)).filter (fun m => 7 ≤ g (m + 1))).card) ≤
        4 * W ^ 2 + 23 * W + 33 ∧
      (28 ≤ W → 26 * ∑ m ∈ Finset.Ico A (A + W), g (m + 1) < 3 * (W + 1) * (W + 2)) := by {
  have hZ := R09Sub02.post_birth_zeros_four_fifteenths_window_bound g M_0 A W h_rec hA
    (fun j hj1 hj2 => hno2 j hj1 (Nat.le_trans hj2 (Nat.add_le_add_left (Nat.le_add_right 1 3) _)))
    (fun t ht => hpost (A + t) (Nat.le_add_right A t) (Nat.add_lt_add_left ht A))
  have hL1 := b05_f1_compl_linear_lb (Nat.le_add_right 4 11) (b05_f1_ico_compl_card_add
    (fun m => 1 ≤ g (m + 1)) (fun m => g (m + 1) = 0) A W (fun _ _ => Nat.one_le_iff_ne_zero)) hZ
  have hcap := b05_f4_postDepletion_two_over_19_cap g M_0 A W h_rec hA hno2 hpost hP0
  have h6 := b05_f1_window_sum_ge_six_tail_cards g A W (fun m hm => hno2 (m + 1)
    (Nat.le_succ_of_le (Finset.mem_Ico.mp hm).1)
    (Nat.le_trans (Finset.mem_Ico.mp hm).2 (Nat.le_add_right (A + W) 4)))
  exact ⟨hL1, Nat.le_trans (Nat.mul_le_mul_left 38 h6) hcap.1,
    fun hW => (b05_f4_strict_improvement_over_R03Sub04 W).2.2.1 _ hW hcap.1⟩
}

/-- **Sharp `2 / 19` Post-Depletion Cap on `vanEckNthTerm` & `InfiniteTwos` Bridge**. -/
theorem b05_f4_vanEck_postDepletion_two_over_19 :
    (∀ A W, 66 ≤ A → (∀ j, A ≤ j → j ≤ A + W + 4 → vanEckNthTerm j ≠ 2) →
      fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ →
        38 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1) ≤ 4 * W ^ 2 + 23 * W + 33 ∧
        19 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1) ≤ 2 * W ^ 2 + 12 * W + 17) ∧
    (∀ A W, 66 ≤ A → fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ →
      4 * W ^ 2 + 23 * W + 33 < 38 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1) →
        ∃ j, A ≤ j ∧ j ≤ A + W + 4 ∧ vanEckNthTerm j = 2) ∧
    ((∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
        4 * W ^ 2 + 23 * W + 33 < 38 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1)) →
      InfiniteTwos) := by {
  have hcap := fun A W (hA : 66 ≤ A) hno2 hP0 => b05_f4_postDepletion_two_over_19_cap
    vanEckNthTerm 0 A W (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2
    (fun m hm _ hle => Road09.vanEckNthTerm_post_small_births_le_eight m
      (Nat.le_trans hA hm) (Nat.le_trans hle (Nat.le_succ 7))) hP0
  have hloc : ∀ A W, 66 ≤ A → fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ →
      4 * W ^ 2 + 23 * W + 33 < 38 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1) →
        ∃ j, A ≤ j ∧ j ≤ A + W + 4 ∧ vanEckNthTerm j = 2 := fun A W hA hP0 hgt =>
    Classical.byContradiction fun hno => Nat.not_le_of_gt hgt
      (hcap A W hA (fun j hj1 hj2 heq => hno ⟨j, hj1, hj2, heq⟩) hP0).1
  refine ⟨hcap, hloc, fun hinf N => ?_⟩
  rcases hinf (max N 66) with ⟨A, hA_gt, W, hP0, hgt⟩
  rcases hloc A W (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right N 66) hA_gt)) hP0 hgt with
    ⟨j, hj1, _, hj2⟩
  exact ⟨j, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_max_left N 66) hA_gt) hj1, hj2⟩
}

/-- **Direct `19`-Cap `InfiniteTwos` Trigger**: post-depletion `2 / 19` excess forces `2`s. -/
theorem b05_f4_infinite_twos_of_nineteen_cap_excess
    (hinf : ∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
      2 * W ^ 2 + 12 * W + 17 < 19 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1)) :
    InfiniteTwos := by {
  refine b05_f4_vanEck_postDepletion_two_over_19.2.2 fun N => ?_
  rcases hinf N with ⟨A, hA, W, hP0, hgt⟩
  refine ⟨A, hA, W, hP0, ?_⟩
  calc 4 * W ^ 2 + 23 * W + 33 < (4 * W ^ 2 + 23 * W + 33) + (W + 1) :=
      Nat.lt_add_of_pos_right (Nat.succ_pos W)
    _ = 2 * (2 * W ^ 2 + 12 * W + 17) := by { ring }
    _ < 2 * (19 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1)) :=
      Nat.mul_lt_mul_of_pos_left hgt Nat.zero_lt_two
    _ = 38 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1) := by { ring }
}
