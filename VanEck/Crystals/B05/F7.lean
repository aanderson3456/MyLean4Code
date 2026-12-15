import Crystals.B05.F3
import Crystals.B05.F4
import Crystals.B05.F5
/-! # Branch 5, Facet F7: 6-Layer Cubic Energy (`326024 / 3795 > 85.90`) & 5-Trigger Suite -/

/-- Six-layer pointwise cubic floor for every `x ≠ 2` (exact on `{0, 1, 3, 4, 5, 6, 7}`). -/
theorem b05_f7_six_layer_cube_pointwise_le (x : ℕ) (hx : x ≠ 2) :
    (if 1 ≤ x then 1 else 0) + 26 * (if 3 ≤ x then 1 else 0) + 37 * (if 4 ≤ x then 1 else 0) +
      61 * (if 5 ≤ x then 1 else 0) + 91 * (if 6 ≤ x then 1 else 0) +
      127 * (if 7 ≤ x then 1 else 0) ≤ x ^ 3 := by {
  rcases x with _ | _ | _ | _ | _ | _ | _ | n
  · exact Nat.le_refl 0
  · exact Nat.le_refl 1
  · exact absurd rfl hx
  · exact Nat.le_refl 27
  · exact Nat.le_refl 64
  · exact Nat.le_refl 125
  · exact Nat.le_refl 216
  · have h7 : 7 ≤ n + 7 := Nat.le_add_left 7 n
    have hle : ∀ k ≤ 7, k ≤ n + 7 := fun k hk => Nat.le_trans hk h7
    rw [if_pos (hle 1 (Nat.le_add_right 1 6)), if_pos (hle 3 (Nat.le_add_right 3 4)),
      if_pos (hle 4 (Nat.le_add_right 4 3)), if_pos (hle 5 (Nat.le_add_right 5 2)),
      if_pos (hle 6 (Nat.le_add_right 6 1)), if_pos h7]
    exact Nat.pow_le_pow_left h7 3
}

/-- Six-layer tail-cardinality floor for the cubic energy sum on any `2`-free window. -/
theorem b05_f7_window_cube_sum_ge_six_tail_cards (g : ℕ → ℕ) (a L : ℕ)
    (hno2 : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 2) :
    ((Finset.Ico a (a + L)).filter (fun m => 1 ≤ g (m + 1))).card +
      26 * ((Finset.Ico a (a + L)).filter (fun m => 3 ≤ g (m + 1))).card +
      37 * ((Finset.Ico a (a + L)).filter (fun m => 4 ≤ g (m + 1))).card +
      61 * ((Finset.Ico a (a + L)).filter (fun m => 5 ≤ g (m + 1))).card +
      91 * ((Finset.Ico a (a + L)).filter (fun m => 6 ≤ g (m + 1))).card +
      127 * ((Finset.Ico a (a + L)).filter (fun m => 7 ≤ g (m + 1))).card ≤
      ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3 := by {
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] using
    Finset.sum_le_sum (fun m hm => b05_f7_six_layer_cube_pointwise_le (g (m + 1)) (hno2 m hm))
}

/-- **World-Record 6-Layer Cubic Energy Floor (`326024 / 3795 ≈ 85.909 > 85.90`)**. -/
theorem b05_f7_postCut_cube_energy_326024_over_3795 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    326024 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3) + 9124290 := by {
  rcases b05_f1_postCut_six_tail_layer_floors hT a L ha hpost with ⟨h1, h3, h4, h5, h6, h7⟩
  let c : ℕ → ℕ := fun k => ((Finset.Ico a (a + L)).filter (fun m => k ≤ g (m + 1))).card
  calc 326024 * L = 253 * (11 * L) + 32890 * (2 * L) + 12765 * (4 * L) + 21045 * (4 * L) +
          15015 * (6 * L) + 32131 * L := by { ring }
    _ ≤ 253 * (15 * c 1 + 20) + 32890 * (3 * c 3 + 8) + 12765 * (11 * c 4 + 29) +
          21045 * (11 * c 5 + 48) + 15015 * (23 * c 6 + 102) + 32131 * (15 * c 7 + 185) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left 253 h1) (Nat.mul_le_mul_left 32890 h3))
          (Nat.mul_le_mul_left 12765 h4)) (Nat.mul_le_mul_left 21045 h5))
          (Nat.mul_le_mul_left 15015 h6)) (Nat.mul_le_mul_left 32131 h7)
    _ = 3795 * (c 1 + 26 * c 3 + 37 * c 4 + 61 * c 5 + 91 * c 6 + 127 * c 7) + 9124290 := by {
        ring }
    _ ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3) + 9124290 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3795
          (b05_f7_window_cube_sum_ge_six_tail_cards g a L (fun m hm => hT.no_two (m + 1)
            (Nat.le_succ_of_le (Nat.le_trans ha (Finset.mem_Ico.mp hm).1))))) 9124290
}

/-- Clean `85.9` (`859 / 10`) & integer `85` cubic floors via `b05_f5_scale_linear_floor`. -/
theorem b05_f7_postCut_cube_energy_859 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    859 * L ≤ 10 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3) + 24043 ∧
      85 * L ≤ (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3) + 2405 ∧
      859 * 3795 < 10 * 326024 := by {
  have h3 := b05_f7_postCut_cube_energy_326024_over_3795 hT a L ha hpost
  exact ⟨b05_f5_scale_linear_floor (Nat.succ_pos 3794) (Nat.le_add_right (3795 * 859) 335)
      (Nat.le_add_right (10 * 9124290) 285) h3, by {
        simpa only [Nat.one_mul] using b05_f5_scale_linear_floor (q := 1) (Nat.succ_pos 3794)
          (Nat.le_add_right (3795 * 85) 3449) (Nat.le_add_right (1 * 9124290) 2685) h3 },
    Nat.lt_add_of_pos_right (Nat.succ_pos 334)⟩
}

/-- **Unified 4-Moment Spectral Floors** (`E[g]`, `E[g^2]`, `E[g^3]`, `E[g^4]`). -/
theorem b05_f7_postCut_four_moment_floors {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    11846 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 115500 ∧
      59282 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2) + 1098690 ∧
      326024 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 3) + 9124290 ∧
      3703973 * L ≤ 15180 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4) + 136237560 := by {
  exact ⟨b05_f3_postCut_mean_gap_11846_over_3795 hT a L ha hpost,
    b05_f5_postCut_sq_energy_59282_over_3795 hT a L ha hpost,
    b05_f7_postCut_cube_energy_326024_over_3795 hT a L ha hpost,
    (b05_f5_postCut_fourth_moment_ge_244 hT a L ha hpost).1⟩
}

/-- **Unconditional `vanEckNthTerm` `326024 / 3795` & `85.9` Cubic Energy Triggers**. -/
theorem b05_f7_vanEck_cube_energy_trigger :
    (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → N_0 < a → 66 ≤ a →
      326024 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3) + 9124290 ∧
        859 * L ≤ 10 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3) + 24043 ∧
        85 * L ≤ (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3) + 2405) ∧
      ((∀ N, ∃ a > N, ∃ L, 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3) +
        9124290 < 326024 * L) → InfiniteTwos) ∧
      ((∀ N, ∃ a > N, ∃ L, 10 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3) +
        24043 < 859 * L) → InfiniteTwos) := by {
  have hmain := fun N_0 a L (hno2 : ∀ m > N_0, vanEckNthTerm m ≠ 2) (haN : N_0 < a)
      (ha66 : 66 ≤ a) => by {
    have ha : max N_0 3 + 1 ≤ a := (le_total N_0 3).elim
      (fun h => (Nat.max_eq_right h).symm ▸ Nat.le_trans (Nat.le_add_right 4 62) ha66)
      (fun h => (Nat.max_eq_left h).symm ▸ haN)
    let hT := vanEck_postCutTwoFree N_0 hno2
    let hp : ∀ t < L, vanEckNthTerm (a + t) ≤ 7 → vanEckNthTerm (a + t + 1) ≠ 0 := fun t _ hle =>
      Road09.vanEckNthTerm_post_small_births_le_eight (a + t)
        (Nat.le_trans ha66 (Nat.le_add_right a t)) (Nat.le_succ_of_le hle)
    have h859 := b05_f7_postCut_cube_energy_859 hT a L ha hp
    exact And.intro (b05_f7_postCut_cube_energy_326024_over_3795 hT a L ha hp)
      (And.intro h859.1 h859.2.1) }
  have htrig : ∀ lhs rhs : ℕ → ℕ → ℕ,
      (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → N_0 < a → 66 ≤ a → lhs a L ≤ rhs a L) →
      (∀ N, ∃ a > N, ∃ L, rhs a L < lhs a L) → InfiniteTwos := fun _ _ hle hinf N_0 => by {
    by_contra hno
    rcases hinf (max N_0 65) with ⟨a, ha, L, hlt⟩
    exact Nat.not_le_of_gt hlt (hle N_0 a L (fun m hm h2 => hno ⟨m, hm, h2⟩)
      (Nat.lt_of_le_of_lt (Nat.le_max_left N_0 65) ha)
      (Nat.le_trans (Nat.succ_le_succ (Nat.le_max_right N_0 65)) ha)) }
  exact ⟨hmain, htrig _ _ (fun N_0 a L h1 h2 h3 => (hmain N_0 a L h1 h2 h3).1),
    htrig _ _ (fun N_0 a L h1 h2 h3 => (hmain N_0 a L h1 h2 h3).2.1)⟩
}

/-- **Unified 5-Trigger `InfiniteTwos` Spectral Suite (`F3` + `F4` + `F5` + `F7`)**:
unites `E[g] < 11846/3795`, post-depletion `M_1 > (2/19) W^2 + O(W)`, `E[g^2] < 59282/3795`,
`E[g^3] < 326024/3795`, and `E[g^4] < 244` into one Layer-4 hub. -/
theorem b05_f7_vanEck_five_trigger_infinite_twos
    (h :
      (∀ N, ∃ a > N, ∃ L, 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) +
        115500 < 11846 * L) ∨
      (∀ N, ∃ A > N, ∃ W, fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅ ∧
        4 * W ^ 2 + 23 * W + 33 < 38 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1)) ∨
      (∀ N, ∃ a > N, ∃ L, 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2) +
        1098690 < 59282 * L) ∨
      (∀ N, ∃ a > N, ∃ L, 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 3) +
        9124290 < 326024 * L) ∨
      (∀ N, ∃ a > N, ∃ L, (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 4) +
        8975 < 244 * L)) :
    InfiniteTwos := by {
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact b05_f3_infinite_twos_of_mean_gap_lt_11846_over_3795 (fun N_0 => h1 (max N_0 65))
  · exact b05_f4_vanEck_postDepletion_two_over_19.2.2 h2
  · exact b05_f5_vanEck_sq_energy_trigger.2.1 h3
  · exact b05_f7_vanEck_cube_energy_trigger.2.1 h4
  · exact b05_f5_vanEck_sq_energy_trigger.2.2.2 h5
}
