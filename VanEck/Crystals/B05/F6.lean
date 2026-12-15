import Crystals.B05.F3
import Crystals.B05.F4
import Crystals.B05.F5
/-! # Branch 5, Facet F6: Unified Moment Hierarchy & `(11846/3795, 2/19)` Squeeze -/

/-- Eliminates `M_1` between the `11846 / 3795` lower bound and the `2 / 19` cap. -/
lemma b05_f6_squeeze_poly_elim {W M_1 : ℕ} (h_lb : 11846 * W ≤ 3795 * M_1 + 115500)
    (h_ub : 38 * M_1 ≤ 4 * W ^ 2 + 23 * W + 33) :
    450148 * W ≤ 15180 * W ^ 2 + 87285 * W + 4514235 ∧ 362863 * W ≤ 15180 * W ^ 2 + 4514235 := by {
  have hraw : 450148 * W ≤ 15180 * W ^ 2 + 87285 * W + 4514235 := calc
    _ = 38 * (11846 * W) := by { ring }
    _ ≤ 38 * (3795 * M_1 + 115500) := Nat.mul_le_mul_left 38 h_lb
    _ = 3795 * (38 * M_1) + 4389000 := by { ring }
    _ ≤ 3795 * (4 * W ^ 2 + 23 * W + 33) + 4389000 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3795 h_ub) 4389000
    _ = 15180 * W ^ 2 + 87285 * W + 4514235 := by { ring }
  exact ⟨hraw, Nat.le_of_add_le_add_right (b := 87285 * W)
    ((by { ring } : 362863 * W + 87285 * W = 450148 * W).symm ▸
      Nat.add_right_comm (15180 * W ^ 2) (87285 * W) 4514235 ▸ hraw)⟩
}

/-- Coupled post-depletion `(11846/3795, 15/4)` zero-count floor (`263 ≤ W → 4 ≤ Z`). -/
lemma b05_f6_postDepletion_coupled_zeros {W M_1 S_0 Z : ℕ}
    (h_lb : 11846 * W ≤ 3795 * M_1 + 115500)
    (h_win : 2 * M_1 + 2 * S_0 + Z * (Z - 1) ≤ 2 * Z * (W - 1))
    (h_zero : 15 * Z * (Z - 1) ≤ 8 * S_0 + 12 * Z) :
    94768 * W + 72105 * Z * (Z - 1) ≤ 30360 * Z * (W - 1) + 45540 * Z + 924000 ∧
      (263 ≤ W → 4 ≤ Z) := by {
  have hc : 94768 * W + 72105 * Z * (Z - 1) ≤ 30360 * Z * (W - 1) + 45540 * Z + 924000 := calc
    _ = 8 * (11846 * W) + 3795 * (15 * Z * (Z - 1)) + 15180 * (Z * (Z - 1)) := by { ring }
    _ ≤ 8 * (3795 * M_1 + 115500) + 3795 * (8 * S_0 + 12 * Z) + 15180 * (Z * (Z - 1)) :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 8 h_lb)
          (Nat.mul_le_mul_left 3795 h_zero)) _
    _ = 15180 * (2 * M_1 + 2 * S_0 + Z * (Z - 1)) + (45540 * Z + 924000) := by { ring }
    _ ≤ 15180 * (2 * Z * (W - 1)) + (45540 * Z + 924000) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 15180 h_win) _
    _ = 30360 * Z * (W - 1) + 45540 * Z + 924000 := by { ring }
  refine ⟨hc, fun hW => ?_⟩
  by_contra hlt
  have hZ3 : Z ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  rcases Nat.exists_eq_add_of_le hW with ⟨k, rfl⟩
  rw [Nat.add_comm 263 k, Nat.add_sub_assoc (Nat.succ_pos 262) k] at hc
  exact Nat.not_lt_of_ge (Nat.le_of_add_le_add_left (a := 91080 * k) (calc
    91080 * k + 24923984 ≤ (91080 * k + 24923984) + 3688 * k := Nat.le_add_right _ _
    _ = 94768 * (k + 263) := by { ring }
    _ ≤ 94768 * (k + 263) + 72105 * Z * (Z - 1) := Nat.le_add_right _ _
    _ ≤ 30360 * Z * (k + 262) + 45540 * Z + 924000 := hc
    _ ≤ 30360 * 3 * (k + 262) + 45540 * 3 + 924000 := Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30360 hZ3))
        (Nat.mul_le_mul_left 45540 hZ3)) _
    _ = 91080 * k + 24923580 := by { ring })) (Nat.lt_add_of_pos_right (Nat.succ_pos 403))
}

/-- **Unified 1st / 2nd / 4th Moment Hierarchy (`11846/3795`, `59282/3795`, `3703973/15180`)**. -/
theorem b05_f6_postCut_moment_hierarchy {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    let M_1 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1)
    let M_2 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2
    let M_4 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4
    (11846 * L ≤ 3795 * M_1 + 115500 ∧ 78 * L ≤ 25 * M_1 + 770 ∧ (259 ≤ L → 3 * L + 1 ≤ M_1)) ∧
      (59282 * L ≤ 3795 * M_2 + 1098690 ∧ 1562 * L ≤ 100 * M_2 + 28951 ∧
        781 * L ≤ 50 * M_2 + 14476) ∧
      (3703973 * L ≤ 15180 * M_4 + 136237560 ∧ 244 * L ≤ M_4 + 8975) := by {
  have h1b := b05_f3_postCut_mean_gap_gt_three_point_twelve hT a L ha hpost
  have h2b := b05_f5_postCut_sq_energy_1562 hT a L ha hpost
  exact ⟨⟨b05_f3_postCut_mean_gap_11846_over_3795 hT a L ha hpost, h1b.1, h1b.2⟩,
    ⟨b05_f5_postCut_sq_energy_59282_over_3795 hT a L ha hpost, h2b.1, h2b.2.1⟩,
    b05_f5_postCut_fourth_moment_ge_244 hT a L ha hpost⟩
}

/-- **Two-Sided `(11846/3795, 2/19)` Post-Depletion Squeeze, Poly Consistency & `263 ≤ W`**. -/
theorem b05_f6_postDepletion_two_sided_squeeze {g : ℕ → ℕ} {M_0 A_0 : ℕ}
    (hT : PostCutTwoFree g M_0 A_0) (A W : ℕ) (hA : A_0 ≤ A)
    (hpost : ∀ t < W, g (A + t) ≤ 7 → g (A + t + 1) ≠ 0)
    (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
    let Z := (fromZeroIdx g A (A + W)).card
    (11846 * W ≤ 3795 * M_1 + 115500 ∧ 38 * M_1 ≤ 4 * W ^ 2 + 23 * W + 33 ∧
        19 * M_1 ≤ 2 * W ^ 2 + 12 * W + 17) ∧
      (450148 * W ≤ 15180 * W ^ 2 + 87285 * W + 4514235 ∧ 362863 * W ≤ 15180 * W ^ 2 + 4514235) ∧
      (28 ≤ W → 26 * M_1 < 3 * (W + 1) * (W + 2)) ∧
      (94768 * W + 72105 * Z * (Z - 1) ≤ 30360 * Z * (W - 1) + 45540 * Z + 924000 ∧
        (263 ≤ W → 4 ≤ Z)) := by {
  have hA_M : M_0 ≤ A := Nat.le_trans (Nat.le_trans (Nat.le_add_right M_0 2) hT.cut_le) hA
  have hno2 : ∀ j, A ≤ j → j ≤ A + W + 4 → g j ≠ 2 := fun j hj _ => hT.no_two j (Nat.le_trans hA hj)
  have hpost' : ∀ m, A ≤ m → m < A + W → g m ≤ 7 → g (m + 1) ≠ 0 := fun m hm1 hm2 hle =>
    (Nat.add_sub_cancel' hm1) ▸ hpost (m - A) (Nat.sub_lt_left_of_lt_add hm1 hm2)
      ((Nat.add_sub_cancel' hm1).symm ▸ hle)
  have h_lb := (b05_f6_postCut_moment_hierarchy hT A W hA hpost).1.1
  have h_cap := b05_f4_postDepletion_two_over_19_cap g M_0 A W hT.rec_from hA_M hno2 hpost' hP0
  have h_win := Nat.add_sub_cancel_left A W ▸
    b05_f4_postDepletion_forest_ineq g M_0 A (A + W) hT.rec_from hA_M hP0
  have h_zero := b05_f2_fromZeroIdx_fifteen_quarter_sum g M_0 A (A + W) hT.rec_from hA_M hno2 hpost'
  exact ⟨⟨h_lb, h_cap.1, h_cap.2⟩, b05_f6_squeeze_poly_elim h_lb h_cap.1,
    fun hW => (b05_f4_strict_improvement_over_R03Sub04 W).2.2.1 _ hW h_cap.1,
    b05_f6_postDepletion_coupled_zeros h_lb h_win h_zero⟩
}

/-- **Direct `vanEckNthTerm` Unified Frontier Hub**: 1st/2nd/4th moments + `2 / 19` squeeze. -/
theorem b05_f6_vanEck_unified_frontier_bundle (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 65 + 1 ≤ a) :
    let M_1 := ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)
    let M_2 := ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2
    let M_4 := ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 4
    let Z := (fromZeroIdx vanEckNthTerm a (a + L)).card
    ((11846 * L ≤ 3795 * M_1 + 115500 ∧ 78 * L ≤ 25 * M_1 + 770 ∧ (259 ≤ L → 3 * L + 1 ≤ M_1)) ∧
        (59282 * L ≤ 3795 * M_2 + 1098690 ∧ 1562 * L ≤ 100 * M_2 + 28951 ∧
          781 * L ≤ 50 * M_2 + 14476) ∧
        (3703973 * L ≤ 15180 * M_4 + 136237560 ∧ 244 * L ≤ M_4 + 8975)) ∧
      (fromPreAnchorIdx vanEckNthTerm a (a + L) = ∅ →
        (38 * M_1 ≤ 4 * L ^ 2 + 23 * L + 33 ∧ 19 * M_1 ≤ 2 * L ^ 2 + 12 * L + 17) ∧
          (450148 * L ≤ 15180 * L ^ 2 + 87285 * L + 4514235 ∧
            362863 * L ≤ 15180 * L ^ 2 + 4514235) ∧
          (28 ≤ L → 26 * M_1 < 3 * (L + 1) * (L + 2)) ∧
          (94768 * L + 72105 * Z * (Z - 1) ≤ 30360 * Z * (L - 1) + 45540 * Z + 924000 ∧
            (263 ≤ L → 4 ≤ Z))) := by {
  have hT := vanEck_postCutTwoFree N_0 h_no_twos
  have haA := Nat.le_trans (Nat.succ_le_succ (max_le_max_left N_0 (Nat.le_add_right 3 62))) ha
  have ha66 := Nat.le_trans (Nat.succ_le_succ (le_max_right N_0 65)) ha
  have hpost : ∀ t < L, vanEckNthTerm (a + t) ≤ 7 → vanEckNthTerm (a + t + 1) ≠ 0 := fun t _ h =>
    Road09.vanEckNthTerm_post_small_births_le_eight _ (Nat.le_trans ha66 (Nat.le_add_right a t))
      (Nat.le_trans h (Nat.le_succ 7))
  exact ⟨b05_f6_postCut_moment_hierarchy hT a L haA hpost, fun hP0 =>
    let hsq := b05_f6_postDepletion_two_sided_squeeze hT a L haA hpost hP0
    ⟨⟨hsq.1.2.1, hsq.1.2.2⟩, hsq.2.1, hsq.2.2.1, hsq.2.2.2⟩⟩
}

/-- **Unified `F3 × F4 × F5` Spectral & Post-Depletion `InfiniteTwos` Triggers**. -/
theorem b05_f6_vanEck_infinite_twos_spectral_triggers :
    let S1 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)
    let S2 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2
    let S4 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 4
    ((∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, 3795 * S1 a L + 115500 < 11846 * L) → InfiniteTwos) ∧
    ((∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L ≥ 63989, 1000 * S1 a L ≤ 3121 * L) → InfiniteTwos) ∧
    ((∀ N, ∃ a > N, ∃ L, 3795 * S2 a L + 1098690 < 59282 * L) → InfiniteTwos) ∧
    ((∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, 15180 * S4 a L + 136237560 < 3703973 * L) → InfiniteTwos) ∧
    ((∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
      4 * W ^ 2 + 23 * W + 33 < 38 * S1 A W) → InfiniteTwos) ∧
    ((∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
      2 * W ^ 2 + 12 * W + 17 < 19 * S1 A W) → InfiniteTwos) := by {
  exact ⟨b05_f3_infinite_twos_of_mean_gap_lt_11846_over_3795,
    b05_f3_infinite_twos_of_mean_gap_lt_3121, b05_f5_vanEck_sq_energy_trigger.2.1,
    fun h N_0 => Classical.byContradiction fun hnone => by {
      rcases h N_0 with ⟨a, ha, L, hlt⟩
      exact Nat.not_lt_of_ge (b05_f6_vanEck_unified_frontier_bundle N_0 a L
        (fun m hm heq => hnone ⟨m, hm, heq⟩) ha).1.2.2.1 hlt },
    b05_f4_vanEck_postDepletion_two_over_19.2.2, b05_f4_infinite_twos_of_nineteen_cap_excess⟩
}
