/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Branch 05, Facet F3: Breaking the `3.0` Mean-Gap Barrier to `11846 / 3795 ≈ 3.121476`.
-/
import Crystals.B05.F1
import Crystals.B05.F2

/-- **Breaking the `3.0` Mean-Gap Barrier (`11846 / 3795 ≈ 3.121476`)** (`LCM = 15 * 11 * 23`). -/
theorem b05_f3_postCut_mean_gap_11846_over_3795 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    11846 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 115500 := by {
  have hsum := b05_f1_window_sum_ge_six_tail_cards g a L (fun m hm =>
    hT.no_two (m + 1) (Nat.le_succ_of_le (Nat.le_trans ha (Finset.mem_Ico.mp hm).1)))
  rcases b05_f1_postCut_six_tail_layer_floors hT a L ha hpost with ⟨h1, h3, h4, h5, h6, h7⟩
  let f (k : ℕ) := ((Finset.Ico a (a + L)).filter (fun m => k ≤ g (m + 1))).card
  have hcomb := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 253 h1) (Nat.mul_le_mul_left 2530 h3))
    (Nat.add_le_add (Nat.mul_le_mul_left 345 h4) (Nat.mul_le_mul_left 345 h5)))
    (Nat.add_le_add (Nat.mul_le_mul_left 165 h6) (Nat.mul_le_mul_left 253 h7))
  calc 11846 * L = 253 * (11 * L) + 2530 * (2 * L) + (345 * (4 * L) + 345 * (4 * L)) +
          (165 * (6 * L) + 253 * L) := by { ring }
    _ ≤ 253 * (15 * f 1 + 20) + 2530 * (3 * f 3 + 8) + (345 * (11 * f 4 + 29) +
          345 * (11 * f 5 + 48)) + (165 * (23 * f 6 + 102) + 253 * (15 * f 7 + 185)) := hcomb
    _ = 3795 * (f 1 + 2 * f 3 + f 4 + f 5 + f 6 + f 7) + 115500 := by { ring }
    _ ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 115500 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3795 hsum) 115500
}

/-- **Clean `3.12` (`78 / 25`) & Strict `> 3.0` (`3 * L + 1 ≤ ∑`, sharp at `259 ≤ L`)**. -/
theorem b05_f3_postCut_mean_gap_gt_three_point_twelve {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    78 * L ≤ 25 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 770 ∧
      (259 ≤ L → 3 * L + 1 ≤ ∑ m ∈ Finset.Ico a (a + L), g (m + 1)) := by {
  set S := ∑ m ∈ Finset.Ico a (a + L), g (m + 1)
  have h := b05_f3_postCut_mean_gap_11846_over_3795 hT a L ha hpost
  refine ⟨Nat.le_of_mul_le_mul_left (calc 759 * (78 * L) = 59202 * L := by { ring }
      _ ≤ 59230 * L := Nat.mul_le_mul_right L (Nat.le_add_right 59202 28)
      _ = 5 * (11846 * L) := by { ring }
      _ ≤ 5 * (3795 * S + 115500) := Nat.mul_le_mul_left 5 h
      _ = 18975 * S + 577500 := by { ring }
      _ ≤ 18975 * S + 584430 := Nat.add_le_add_left (Nat.le_add_right 577500 6930) _
      _ = 759 * (25 * S + 770) := by { ring }) (Nat.succ_pos 758),
    fun hL => Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right
      (calc 3795 * (3 * L + 1) + 115500 = 11385 * L + 119295 := by { ring }
        _ ≤ 11385 * L + 461 * 259 := Nat.add_le_add_left (Nat.le_add_right 119295 104) _
        _ ≤ 11385 * L + 461 * L := Nat.add_le_add_left (Nat.mul_le_mul_left 461 hL) _
        _ = 11846 * L := by { ring }
        _ ≤ 3795 * S + 115500 := h)) (Nat.succ_pos 3794)⟩
}

/-- Coupled `(11846/3795, 15/4)` zero-count floor: forces `4 ≤ Z` whenever `288 ≤ L`. -/
lemma b05_f3_four_zeros_of_coupled_bound {L Z : ℕ}
    (hc : 94768 * L + 72105 * Z * (Z - 1) ≤ 30360 * Z * L + 45540 * Z + 924000) (hL : 288 ≤ L) :
    4 ≤ Z := by {
  by_contra hlt
  have hZ3 : Z ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  exact Nat.not_lt_of_ge (Nat.le_of_add_le_add_left (a := 91080 * L) (calc
    91080 * L + 1062144 = 91080 * L + 3688 * 288 := by { ring }
    _ ≤ 91080 * L + 3688 * L := Nat.add_le_add_left (Nat.mul_le_mul_left 3688 hL) _
    _ ≤ 94768 * L + 72105 * Z * (Z - 1) :=
        (by { ring } : 91080 * L + 3688 * L = 94768 * L) ▸ Nat.le_add_right _ _
    _ ≤ 30360 * Z * L + 45540 * Z + 924000 := hc
    _ ≤ 30360 * 3 * L + 45540 * 3 + 924000 := Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 30360 hZ3))
        (Nat.mul_le_mul_left 45540 hZ3)) _
    _ = 91080 * L + 1060620 := by { ring })) (Nat.lt_add_of_pos_right (Nat.succ_pos 1523))
}

/-- **Mean-Gap vs. `(15/4)`-Zero-Chain & `2/19`-Envelope Bridge (`F1 + F2 → F3`, `4 ≤ Z`)**. -/
theorem b05_f3_postCut_mean_gap_and_envelope_bridge {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0)
    (h_win : 2 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) +
        2 * (∑ m ∈ fromZeroIdx g a (a + L), (m - a)) +
        (fromZeroIdx g a (a + L)).card * ((fromZeroIdx g a (a + L)).card - 1) ≤
      2 * (fromZeroIdx g a (a + L)).card * L) :
    let M_1 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1)
    let Z := (fromZeroIdx g a (a + L)).card
    (11846 * L ≤ 3795 * M_1 + 115500 ∧ 38 * M_1 ≤ 4 * L ^ 2 + 31 * L + 60) ∧
      94768 * L + 72105 * Z * (Z - 1) ≤ 30360 * Z * L + 45540 * Z + 924000 ∧
      (288 ≤ L → 4 ≤ Z) := by {
  set M_1 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1)
  set S_0 := ∑ m ∈ fromZeroIdx g a (a + L), (m - a)
  set Z := (fromZeroIdx g a (a + L)).card
  have h_zero := b05_f2_fromZeroIdx_fifteen_quarter_sum g M_0 a (a + L) hT.rec_from
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right M_0 2) hT.cut_le) ha)
    (fun j hj _ => hT.no_two j (Nat.le_trans ha hj)) (fun m hm1 hm2 hle =>
      (Nat.add_sub_cancel' hm1) ▸ hpost (m - a) (Nat.sub_lt_left_of_lt_add hm1 hm2)
        ((Nat.add_sub_cancel' hm1).symm ▸ hle))
  have h_lb := b05_f3_postCut_mean_gap_11846_over_3795 hT a L ha hpost
  have hc : 94768 * L + 72105 * Z * (Z - 1) ≤ 30360 * Z * L + 45540 * Z + 924000 := calc
    94768 * L + 72105 * Z * (Z - 1)
      = 8 * (11846 * L) + 3795 * (15 * Z * (Z - 1)) + 15180 * (Z * (Z - 1)) := by { ring }
    _ ≤ 8 * (3795 * M_1 + 115500) + 3795 * (8 * S_0 + 12 * Z) + 15180 * (Z * (Z - 1)) :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 8 h_lb)
          (Nat.mul_le_mul_left 3795 h_zero)) _
    _ = 15180 * (2 * M_1 + 2 * S_0 + Z * (Z - 1)) + (45540 * Z + 924000) := by { ring }
    _ ≤ 15180 * (2 * Z * L) + (45540 * Z + 924000) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 15180 h_win) _
    _ = 30360 * Z * L + 45540 * Z + 924000 := by { ring }
  exact ⟨⟨h_lb, (b05_f2_two_over_19_envelope M_1 L Z S_0 h_win h_zero).1⟩, hc,
    b05_f3_four_zeros_of_coupled_bound hc⟩
}

/-- **Direct `vanEckNthTerm` Specialization of the `11846 / 3795` Mean-Gap Barrier**. -/
theorem b05_f3_vanEck_no_twos_mean_gap_11846_over_3795 (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 65 + 1 ≤ a) :
    11846 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 115500 ∧
      78 * L ≤ 25 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 770 ∧
      (259 ≤ L → 3 * L + 1 ≤ ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) := by {
  have hT := vanEck_postCutTwoFree N_0 h_no_twos
  have haA := Nat.le_trans (Nat.succ_le_succ (max_le_max_left N_0 (Nat.le_add_right 3 62))) ha
  have ha66 : 66 ≤ a := Nat.le_trans (Nat.succ_le_succ (le_max_right N_0 65)) ha
  have hpost : ∀ t < L, vanEckNthTerm (a + t) ≤ 7 → vanEckNthTerm (a + t + 1) ≠ 0 :=
    fun t _ hle => Road09.vanEckNthTerm_post_small_births_le_eight (a + t)
      (Nat.le_trans ha66 (Nat.le_add_right a t)) (Nat.le_trans hle (Nat.le_succ 7))
  exact ⟨b05_f3_postCut_mean_gap_11846_over_3795 hT a L haA hpost,
    b05_f3_postCut_mean_gap_gt_three_point_twelve hT a L haA hpost⟩
}

/-- **Exact `11846 / 3795` Mean-Gap Contrapositive Trigger for `InfiniteTwos`**. -/
theorem b05_f3_infinite_twos_of_mean_gap_lt_11846_over_3795
    (h : ∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L,
      3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 115500 < 11846 * L) :
    InfiniteTwos := fun N_0 => by {
  by_contra hnone
  rcases h N_0 with ⟨a, ha, L, hlt⟩
  exact Nat.not_lt_of_ge (b05_f3_vanEck_no_twos_mean_gap_11846_over_3795 N_0 a L
    (fun m hm heq => hnone ⟨m, hm, heq⟩) ha).1 hlt
}

/-- **Slack-Free `3.121` Mean-Gap Trigger for `InfiniteTwos`** (`L ≥ 63989`). -/
theorem b05_f3_infinite_twos_of_mean_gap_lt_3121
    (h : ∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L ≥ 63989,
      1000 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) ≤ 3121 * L) :
    InfiniteTwos := b05_f3_infinite_twos_of_mean_gap_lt_11846_over_3795 (fun N_0 => by {
  rcases h N_0 with ⟨a, ha, L, hL, hS⟩
  set S := ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)
  refine ⟨a, ha, L, Nat.lt_of_mul_lt_mul_left (calc
    200 * (3795 * S + 115500) = 759 * (1000 * S) + 23100000 := by { ring }
    _ ≤ 759 * (3121 * L) + 23100000 := Nat.add_le_add_right (Nat.mul_le_mul_left 759 hS) _
    _ < 759 * (3121 * L) + 23100029 :=
        Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 28)) _
    _ = 2368839 * L + 361 * 63989 := by { ring }
    _ ≤ 2368839 * L + 361 * L := Nat.add_le_add_left (Nat.mul_le_mul_left 361 hL) _
    _ = 200 * (11846 * L) := by { ring })⟩
})
