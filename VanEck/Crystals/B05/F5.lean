import Crystals.B05.F1
import Crystals.B05.F2
/-! # Branch 5, Facet F5: 6-Layer Quadratic Energy (`59282 / 3795 > 15.62`) & `InfiniteTwos` -/

/-- Six-layer pointwise quadratic floor for every `x ≠ 2` (exact on `{0, 1, 3, 4, 5, 6, 7}`). -/
theorem b05_f5_six_layer_sq_pointwise_le (x : ℕ) (hx : x ≠ 2) :
    (if 1 ≤ x then 1 else 0) + 8 * (if 3 ≤ x then 1 else 0) + 7 * (if 4 ≤ x then 1 else 0) +
      9 * (if 5 ≤ x then 1 else 0) + 11 * (if 6 ≤ x then 1 else 0) +
      13 * (if 7 ≤ x then 1 else 0) ≤ x ^ 2 := by {
  rcases x with _ | _ | _ | _ | _ | _ | _ | n
  · exact Nat.le_refl 0
  · exact Nat.le_refl 1
  · exact absurd rfl hx
  · exact Nat.le_refl 9
  · exact Nat.le_refl 16
  · exact Nat.le_refl 25
  · exact Nat.le_refl 36
  · have h7 : 7 ≤ n + 7 := Nat.le_add_left 7 n
    have hle : ∀ k ≤ 7, k ≤ n + 7 := fun k hk => Nat.le_trans hk h7
    rw [if_pos (hle 1 (Nat.le_add_right 1 6)), if_pos (hle 3 (Nat.le_add_right 3 4)),
      if_pos (hle 4 (Nat.le_add_right 4 3)), if_pos (hle 5 (Nat.le_add_right 5 2)),
      if_pos (hle 6 (Nat.le_add_right 6 1)), if_pos h7]
    exact Nat.pow_le_pow_left h7 2
}

/-- Six-layer tail-cardinality floor for the quadratic energy sum on any `2`-free window. -/
theorem b05_f5_window_sq_sum_ge_six_tail_cards (g : ℕ → ℕ) (a L : ℕ)
    (hno2 : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 2) :
    ((Finset.Ico a (a + L)).filter (fun m => 1 ≤ g (m + 1))).card +
      8 * ((Finset.Ico a (a + L)).filter (fun m => 3 ≤ g (m + 1))).card +
      7 * ((Finset.Ico a (a + L)).filter (fun m => 4 ≤ g (m + 1))).card +
      9 * ((Finset.Ico a (a + L)).filter (fun m => 5 ≤ g (m + 1))).card +
      11 * ((Finset.Ico a (a + L)).filter (fun m => 6 ≤ g (m + 1))).card +
      13 * ((Finset.Ico a (a + L)).filter (fun m => 7 ≤ g (m + 1))).card ≤
      ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2 := by {
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] using
    Finset.sum_le_sum (fun m hm => b05_f5_six_layer_sq_pointwise_le (g (m + 1)) (hno2 m hm))
}

/-- Rational rescaling of `P * L ≤ Q * S + C` to `p * L ≤ q * S + c`. -/
lemma b05_f5_scale_linear_floor {P Q C p q c L S : ℕ} (hQ : 0 < Q) (h1 : Q * p ≤ q * P)
    (h2 : q * C ≤ Q * c) (h : P * L ≤ Q * S + C) : p * L ≤ q * S + c := by {
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans
    ((by { ring } : Q * (p * L) = Q * p * L).symm ▸ Nat.mul_le_mul_right L h1)
    (Nat.le_trans ((by { ring } : q * P * L = q * (P * L)) ▸ Nat.mul_le_mul_left q h)
      ((by { ring } : q * (Q * S + C) = Q * (q * S) + q * C) ▸
       (by { ring } : Q * (q * S + c) = Q * (q * S) + Q * c) ▸ Nat.add_le_add_left h2 _))) hQ
}

/-- **World-Record 6-Layer Quadratic Energy Floor (`59282 / 3795 ≈ 15.621 > 161 / 11`)**. -/
theorem b05_f5_postCut_sq_energy_59282_over_3795 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    59282 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2) + 1098690 := by {
  rcases b05_f1_postCut_six_tail_layer_floors hT a L ha hpost with ⟨h1, h3, h4, h5, h6, h7⟩
  let c : ℕ → ℕ := fun k => ((Finset.Ico a (a + L)).filter (fun m => k ≤ g (m + 1))).card
  calc 59282 * L = 253 * (11 * L) + 10120 * (2 * L) + 2415 * (4 * L) + 3105 * (4 * L) +
          1815 * (6 * L) + 3289 * L := by { ring }
    _ ≤ 253 * (15 * c 1 + 20) + 10120 * (3 * c 3 + 8) + 2415 * (11 * c 4 + 29) +
          3105 * (11 * c 5 + 48) + 1815 * (23 * c 6 + 102) + 3289 * (15 * c 7 + 185) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left 253 h1) (Nat.mul_le_mul_left 10120 h3))
          (Nat.mul_le_mul_left 2415 h4)) (Nat.mul_le_mul_left 3105 h5))
          (Nat.mul_le_mul_left 1815 h6)) (Nat.mul_le_mul_left 3289 h7)
    _ = 3795 * (c 1 + 8 * c 3 + 7 * c 4 + 9 * c 5 + 11 * c 6 + 13 * c 7) + 1098690 := by { ring }
    _ ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2) + 1098690 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3795 (b05_f5_window_sq_sum_ge_six_tail_cards g a L
          (fun m hm => hT.no_two (m + 1)
            (Nat.le_succ_of_le (Nat.le_trans ha (Finset.mem_Ico.mp hm).1))))) 1098690
}

/-- Clean `15.62` (`1562 / 100`, `781 / 50`) floors & strict dominance over `161 / 11`. -/
theorem b05_f5_postCut_sq_energy_1562 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    1562 * L ≤ 100 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2) + 28951 ∧
      781 * L ≤ 50 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2) + 14476 ∧
      161 * 3795 < 11 * 59282 := by {
  have h59 := b05_f5_postCut_sq_energy_59282_over_3795 hT a L ha hpost
  exact ⟨b05_f5_scale_linear_floor (Nat.succ_pos 3794) (Nat.le_add_right (3795 * 1562) 410)
      (Nat.le_add_right (100 * 1098690) 45) h59,
    b05_f5_scale_linear_floor (Nat.succ_pos 3794) (Nat.le_add_right (3795 * 781) 205)
      (Nat.le_add_right (50 * 1098690) 1920) h59, Nat.lt_add_of_pos_right (Nat.succ_pos 41106)⟩
}

/-- **AM-GM Fourth-Moment Lift (`3703973 / 15180 > 244`)** via `b05_f2_two_mul_le_sq_add_sq`. -/
theorem b05_f5_postCut_fourth_moment_ge_244 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    3703973 * L ≤ 15180 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4) + 136237560 ∧
      244 * L ≤ (∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4) + 8975 := by {
  let S2 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 2
  let S4 := ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ^ 4
  have ham : 124 * S2 ≤ 961 * L + 4 * S4 := by {
    have hsum := Finset.sum_le_sum (s := Finset.Ico a (a + L)) (fun m _ =>
      (by { ring } : 2 * 31 * (2 * g (m + 1) ^ 2) = 124 * g (m + 1) ^ 2) ▸
      (by { ring } : 31 ^ 2 + (2 * g (m + 1) ^ 2) ^ 2 = 961 + 4 * g (m + 1) ^ 4) ▸
        b05_f2_two_mul_le_sq_add_sq 31 (2 * g (m + 1) ^ 2))
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, smul_eq_mul, Nat.mul_comm L 961] at hsum
    exact hsum }
  have hraw : 3703973 * L ≤ 15180 * S4 + 136237560 := Nat.le_of_add_le_add_left (a := 3646995 * L)
    (calc 3646995 * L + 3703973 * L = 124 * (59282 * L) := by { ring }
      _ ≤ 124 * (3795 * S2 + 1098690) :=
          Nat.mul_le_mul_left 124 (b05_f5_postCut_sq_energy_59282_over_3795 hT a L ha hpost)
      _ = 3795 * (124 * S2) + 136237560 := by { ring }
      _ ≤ 3795 * (961 * L + 4 * S4) + 136237560 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 3795 ham) 136237560
      _ = 3646995 * L + (15180 * S4 + 136237560) := by { ring })
  exact ⟨hraw, by {
    simpa only [Nat.one_mul] using b05_f5_scale_linear_floor (q := 1) (Nat.succ_pos 15179)
      (Nat.le_add_right (15180 * 244) 53) (Nat.le_add_right (1 * 136237560) 2940) hraw }⟩
}

/-- **Unconditional `vanEckNthTerm` `59282 / 3795`, `15.62` & `244` `InfiniteTwos` Triggers**. -/
theorem b05_f5_vanEck_sq_energy_trigger :
    (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → N_0 < a → 66 ≤ a →
      59282 * L ≤ 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2) + 1098690 ∧
        1562 * L ≤ 100 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2) + 28951 ∧
        244 * L ≤ (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 4) + 8975) ∧
      ((∀ N, ∃ a > N, ∃ L, 3795 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2) +
        1098690 < 59282 * L) → InfiniteTwos) ∧
      ((∀ N, ∃ a > N, ∃ L, 100 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 2) +
        28951 < 1562 * L) → InfiniteTwos) ∧
      ((∀ N, ∃ a > N, ∃ L, (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ^ 4) +
        8975 < 244 * L) → InfiniteTwos) := by {
  have hmain := fun N_0 a L (hno2 : ∀ m > N_0, vanEckNthTerm m ≠ 2) (haN : N_0 < a)
      (ha66 : 66 ≤ a) => by {
    have ha : max N_0 3 + 1 ≤ a := (le_total N_0 3).elim
      (fun h => (Nat.max_eq_right h).symm ▸ Nat.le_trans (Nat.le_add_right 4 62) ha66)
      (fun h => (Nat.max_eq_left h).symm ▸ haN)
    let hT := vanEck_postCutTwoFree N_0 hno2
    let hp : ∀ t < L, vanEckNthTerm (a + t) ≤ 7 → vanEckNthTerm (a + t + 1) ≠ 0 := fun t _ hle =>
      Road09.vanEckNthTerm_post_small_births_le_eight (a + t)
        (Nat.le_trans ha66 (Nat.le_add_right a t)) (Nat.le_succ_of_le hle)
    exact And.intro (b05_f5_postCut_sq_energy_59282_over_3795 hT a L ha hp)
      (And.intro (b05_f5_postCut_sq_energy_1562 hT a L ha hp).1
        (b05_f5_postCut_fourth_moment_ge_244 hT a L ha hp).2) }
  have htrig : ∀ lhs rhs : ℕ → ℕ → ℕ,
      (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → N_0 < a → 66 ≤ a → lhs a L ≤ rhs a L) →
      (∀ N, ∃ a > N, ∃ L, rhs a L < lhs a L) → InfiniteTwos := fun _ _ hle hinf N_0 => by {
    by_contra hno
    rcases hinf (max N_0 65) with ⟨a, ha, L, hlt⟩
    exact Nat.not_le_of_gt hlt (hle N_0 a L (fun m hm h2 => hno ⟨m, hm, h2⟩)
      (Nat.lt_of_le_of_lt (Nat.le_max_left N_0 65) ha)
      (Nat.le_trans (Nat.succ_le_succ (Nat.le_max_right N_0 65)) ha)) }
  exact ⟨hmain, htrig _ _ (fun N_0 a L h1 h2 h3 => (hmain N_0 a L h1 h2 h3).1),
    htrig _ _ (fun N_0 a L h1 h2 h3 => (hmain N_0 a L h1 h2 h3).2.1),
    htrig _ _ (fun N_0 a L h1 h2 h3 => (hmain N_0 a L h1 h2 h3).2.2)⟩
}
