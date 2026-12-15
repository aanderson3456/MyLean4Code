import Crystals.B05.F6
import Crystals.B05.F7
/-! # Branch 5, Apex Crown F8: Complete 4-Moment Spectral Floor & `2 / 19` Squeeze Crown -/

/-- **Young Quartic Lift (`7666213 / 20240 ≈ 378.77 > 244`)** via `F7`'s `326024 / 3795` cubic. -/
theorem b05_f8_postCut_quartic_lift_378 {g : ℕ → ℕ} {M_0 A : ℕ} (hT : PostCutTwoFree g M_0 A)
    (a L : ℕ) (ha : A ≤ a) (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    7666213 * L ≤ 20240 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4) + 291977280 ∧
      378 * L ≤ (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4) + 14426 ∧
      3703973 * 20240 < 15180 * 7666213 := by {
  have hpt : ∀ x : ℕ, 96 * x ^ 3 ≤ 16 * x ^ 4 + 2187
    | 0 => Nat.zero_le _ | 1 => Nat.le_add_right _ 2107 | 2 => Nat.le_add_right _ 1675
    | 3 => Nat.le_add_right _ 891 | 4 => Nat.le_add_right _ 139
    | n + 5 => Nat.le_trans (Nat.le_add_right _ (16 * n ^ 4 + 224 * n ^ 3 + 960 * n ^ 2 +
        800 * n + 187)) (Nat.le_of_eq (by { ring }))
  let M_3 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3
  let M_4 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4
  have hy : 96 * M_3 ≤ 16 * M_4 + 2187 * L := by {
    have h := Finset.sum_le_sum (s := Finset.Ico a (a + L)) (fun m _ => hpt (g (m + 1)))
    rwa [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul, Nat.mul_comm L 2187] at h }
  have hraw : 7666213 * L ≤ 20240 * M_4 + 291977280 := Nat.le_of_add_le_add_left (a := 2766555 * L)
    (calc 2766555 * L + 7666213 * L = 32 * (326024 * L) := by { ring }
      _ ≤ 32 * (3795 * M_3 + 9124290) :=
          Nat.mul_le_mul_left 32 (b05_f7_postCut_four_moment_floors hT a L ha hpost).2.2.1
      _ = 1265 * (96 * M_3) + 291977280 := by { ring }
      _ ≤ 1265 * (16 * M_4 + 2187 * L) + 291977280 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 1265 hy) 291977280
      _ = 2766555 * L + (20240 * M_4 + 291977280) := by { ring })
  exact ⟨hraw, Nat.le_trans (b05_f5_scale_linear_floor (q := 1) (c := 14426) (Nat.succ_pos 20239)
      (Nat.le_add_right (20240 * 378) 15493) (Nat.le_add_right (1 * 291977280) 4960) hraw)
      (Nat.add_le_add_right (Nat.le_of_eq (Nat.one_mul M_4)) 14426),
    (by { ring } : 15180 * 7666213 = 3703973 * 20240 + (41404699819 + 1)) ▸
      Nat.lt_add_of_pos_right (Nat.add_pos_right _ Nat.one_pos)⟩
}

/-- Complete 4-moment (`> 3.121, 15.62, 85.90, 244, 378.77`, total `> 483`) & `2/19` squeeze. -/
abbrev b05_f8_CompleteFrontier (g : ℕ → ℕ) (A W : ℕ) : Prop :=
  let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
  let M_2 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ^ 2
  let M_3 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ^ 3
  let M_4 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ^ 4
  let Z := (fromZeroIdx g A (A + W)).card
  ((11846 * W ≤ 3795 * M_1 + 115500 ∧ 78 * W ≤ 25 * M_1 + 770 ∧ (259 ≤ W → 3 * W + 1 ≤ M_1)) ∧
      (59282 * W ≤ 3795 * M_2 + 1098690 ∧ 1562 * W ≤ 100 * M_2 + 28951) ∧
      (326024 * W ≤ 3795 * M_3 + 9124290 ∧ 859 * W ≤ 10 * M_3 + 24043 ∧ 85 * W ≤ M_3 + 2405) ∧
      (3703973 * W ≤ 15180 * M_4 + 136237560 ∧ 244 * W ≤ M_4 + 8975 ∧
        7666213 * W ≤ 20240 * M_4 + 291977280 ∧ 378 * W ≤ M_4 + 14426) ∧
      (9784357 * W ≤ 20240 * (M_1 + M_2 + M_3 + M_4) + 347115840 ∧
        483 * W ≤ M_1 + M_2 + M_3 + M_4 + 17150)) ∧
    (fromPreAnchorIdx g A (A + W) = ∅ →
      (38 * M_1 ≤ 4 * W ^ 2 + 23 * W + 33 ∧ 19 * M_1 ≤ 2 * W ^ 2 + 12 * W + 17) ∧
        (450148 * W ≤ 15180 * W ^ 2 + 87285 * W + 4514235 ∧ 362863 * W ≤ 15180 * W ^ 2 + 4514235) ∧
        (28 ≤ W → 26 * M_1 < 3 * (W + 1) * (W + 2)) ∧
        (94768 * W + 72105 * Z * (Z - 1) ≤ 30360 * Z * (W - 1) + 45540 * Z + 924000 ∧
          (263 ≤ W → 4 ≤ Z)))

/-- **Complete 4-Moment Floor, Total Spectral Energy & `2 / 19` Squeeze (`F6 × F7 × F8`)**. -/
theorem b05_f8_postCut_complete_four_moment_and_squeeze {g : ℕ → ℕ} {M_0 A_0 : ℕ}
    (hT : PostCutTwoFree g M_0 A_0) (A W : ℕ) (hA : A_0 ≤ A)
    (hpost : ∀ t < W, g (A + t) ≤ 7 → g (A + t + 1) ≠ 0) : b05_f8_CompleteFrontier g A W := by {
  let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
  let M_2 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ^ 2
  let M_3 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ^ 3
  let M_4 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ^ 4
  have hF6 := b05_f6_postCut_moment_hierarchy hT A W hA hpost
  have hF7 := b05_f7_postCut_four_moment_floors hT A W hA hpost
  have h859 := b05_f7_postCut_cube_energy_859 hT A W hA hpost
  have h378 := b05_f8_postCut_quartic_lift_378 hT A W hA hpost
  have hE97 : 9784357 * W ≤ 20240 * (M_1 + M_2 + M_3 + M_4) + 347115840 :=
    Nat.le_of_mul_le_mul_left (calc
      3 * (9784357 * W) = 16 * (11846 * W) + 16 * (59282 * W) + 16 * (326024 * W) +
          3 * (7666213 * W) := by { ring }
      _ ≤ 16 * (3795 * M_1 + 115500) + 16 * (3795 * M_2 + 1098690) + 16 * (3795 * M_3 + 9124290) +
          3 * (20240 * M_4 + 291977280) := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left 16 hF7.1) (Nat.mul_le_mul_left 16 hF7.2.1))
          (Nat.mul_le_mul_left 16 hF7.2.2.1)) (Nat.mul_le_mul_left 3 h378.1)
      _ = 3 * (20240 * (M_1 + M_2 + M_3 + M_4) + 347115840) := by { ring }) (Nat.succ_pos 2)
  exact ⟨⟨hF6.1, ⟨hF7.2.1, hF6.2.1.2.1⟩, ⟨hF7.2.2.1, h859.1, h859.2.1⟩,
      ⟨hF7.2.2.2, hF6.2.2.2, h378.1, h378.2.1⟩, ⟨hE97, Nat.le_trans (b05_f5_scale_linear_floor
        (q := 1) (c := 17150) (Nat.succ_pos 20239) (Nat.le_add_right (20240 * 483) 8437)
        (Nat.le_add_right (1 * 347115840) 160) hE97)
        (Nat.add_le_add_right (Nat.le_of_eq (Nat.one_mul _)) 17150)⟩⟩,
    fun hP0 => let hsq := b05_f6_postDepletion_two_sided_squeeze hT A W hA hpost hP0
      ⟨⟨hsq.1.2.1, hsq.1.2.2⟩, hsq.2.1, hsq.2.2.1, hsq.2.2.2⟩⟩
}

/-- Direct `vanEckNthTerm` specialization of `b05_f8_CompleteFrontier` past `max N_0 65 + 1`. -/
theorem b05_f8_vanEck_complete_frontier (N_0 a L : ℕ) (hno2 : ∀ m > N_0, vanEckNthTerm m ≠ 2)
    (ha : max N_0 65 + 1 ≤ a) : b05_f8_CompleteFrontier vanEckNthTerm a L := by {
  exact b05_f8_postCut_complete_four_moment_and_squeeze (vanEck_postCutTwoFree N_0 hno2) a L
    (Nat.le_trans (Nat.succ_le_succ (max_le_max_left N_0 (Nat.le_add_right 3 62))) ha)
    (fun t _ hle => Road09.vanEckNthTerm_post_small_births_le_eight _ (Nat.le_trans
      (Nat.le_trans (Nat.succ_le_succ (le_max_right N_0 65)) ha) (Nat.le_add_right a t))
      (Nat.le_succ_of_le hle))
}

/-- Transparent 7-way `InfiniteTwos` spectral & post-depletion trigger disjunction on `vanEck`. -/
abbrev b05_f8_SevenSpectralTriggers : Prop :=
  let S1 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)
  let S2 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2
  let S3 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3
  let S4 := fun a L => ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 4
  ((∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, 3795 * S1 a L + 115500 < 11846 * L) ∨
    (∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L ≥ 63989, 1000 * S1 a L ≤ 3121 * L)) ∨
  (∀ N, ∃ a > N, ∃ L, 3795 * S2 a L + 1098690 < 59282 * L) ∨
  ((∀ N, ∃ a > N, ∃ L, 3795 * S3 a L + 9124290 < 326024 * L) ∨
    (∀ N, ∃ a > N, ∃ L, 10 * S3 a L + 24043 < 859 * L)) ∨
  ((∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, 15180 * S4 a L + 136237560 < 3703973 * L) ∨
    (∀ N, ∃ a > N, ∃ L, S4 a L + 8975 < 244 * L)) ∨
  ((∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, 20240 * S4 a L + 291977280 < 7666213 * L) ∨
    (∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, 20240 * (S1 a L + S2 a L + S3 a L + S4 a L) +
      347115840 < 9784357 * L)) ∨
  (∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
    4 * W ^ 2 + 23 * W + 33 < 38 * S1 A W) ∨
  (∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
    2 * W ^ 2 + 12 * W + 17 < 19 * S1 A W)

/-- **Unified 7-Way `InfiniteTwos` Spectral Trigger Crown (`F6 × F7 × F8`)**. -/
theorem b05_f8_vanEck_seven_trigger_infinite_twos (h : b05_f8_SevenSpectralTriggers) :
    InfiniteTwos := by {
  have hF6 := b05_f6_vanEck_infinite_twos_spectral_triggers
  have hct : ∀ lhs rhs : ℕ → ℕ → ℕ, (∀ a L, b05_f8_CompleteFrontier vanEckNthTerm a L →
      lhs a L ≤ rhs a L) → (∀ N_0, ∃ a ≥ max N_0 65 + 1, ∃ L, rhs a L < lhs a L) → InfiniteTwos :=
    fun _ _ hproj hlt N_0 => Classical.byContradiction fun hno => by {
      rcases hlt N_0 with ⟨a, ha, L, hlt'⟩
      exact Nat.not_lt_of_ge (hproj a L (b05_f8_vanEck_complete_frontier N_0 a L
        (fun m hm heq => hno ⟨m, hm, heq⟩) ha)) hlt' }
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact h1.elim hF6.1 hF6.2.1
  · exact hF6.2.2.1 h2
  · exact h3.elim b05_f7_vanEck_cube_energy_trigger.2.1 b05_f7_vanEck_cube_energy_trigger.2.2
  · exact h4.elim hF6.2.2.2.1 (fun h =>
      b05_f7_vanEck_five_trigger_infinite_twos (.inr (.inr (.inr (.inr h)))))
  · exact h5.elim (hct _ _ (fun _ _ hf => hf.1.2.2.2.1.2.2.1))
      (hct _ _ (fun _ _ hf => hf.1.2.2.2.2.1))
  · exact hF6.2.2.2.2.1 h6
  · exact hF6.2.2.2.2.2 h7
}

/-- **Branch 5 Apex Crown**: general `PostCutTwoFree`, `vanEckNthTerm`, & 7-way `InfiniteTwos`. -/
theorem b05_f8_crown_spectral_and_postDepletion_frontier :
    (∀ g M_0 A_0, PostCutTwoFree g M_0 A_0 → ∀ A W, A_0 ≤ A →
      (∀ t < W, g (A + t) ≤ 7 → g (A + t + 1) ≠ 0) → b05_f8_CompleteFrontier g A W) ∧
    (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 65 + 1 ≤ a →
      b05_f8_CompleteFrontier vanEckNthTerm a L) ∧
    (b05_f8_SevenSpectralTriggers → InfiniteTwos) := by {
  exact ⟨fun _ _ _ hT A W hA p => b05_f8_postCut_complete_four_moment_and_squeeze hT A W hA p,
    b05_f8_vanEck_complete_frontier, b05_f8_vanEck_seven_trigger_infinite_twos⟩
}
