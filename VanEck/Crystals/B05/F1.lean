/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Branch 05, Facet F1: 6-Layer Pointwise Indicator Floor & Strict `≥ 7` Escape Lower Bound.
-/
import Roads.R09.Sub02
import Roads.R09.Sub03
import Roads.R09.Sub04
import Roads.R06.Sub08

/-- Six-layer pointwise indicator floor for every `x ≠ 2` (exact on `{0, 1, 3, 4, 5, 6, 7}`). -/
theorem b05_f1_six_layer_pointwise_le (x : ℕ) (hx : x ≠ 2) :
    (if 1 ≤ x then 1 else 0) + 2 * (if 3 ≤ x then 1 else 0) + (if 4 ≤ x then 1 else 0) +
      (if 5 ≤ x then 1 else 0) + (if 6 ≤ x then 1 else 0) + (if 7 ≤ x then 1 else 0) ≤ x := by {
  rcases x with _ | _ | _ | _ | _ | _ | _ | n
  · exact Nat.le_refl 0
  · exact Nat.le_refl 1
  · exact absurd rfl hx
  · exact Nat.le_refl 3
  · exact Nat.le_refl 4
  · exact Nat.le_refl 5
  · exact Nat.le_refl 6
  · have h7 : 7 ≤ n + 7 := Nat.le_add_left 7 n
    have hle : ∀ k, k ≤ 7 → k ≤ n + 7 := fun k hk => Nat.le_trans hk h7
    rw [if_pos (hle 1 (Nat.le_add_right 1 6)), if_pos (hle 3 (Nat.le_add_right 3 4)),
      if_pos (hle 4 (Nat.le_add_right 4 3)), if_pos (hle 5 (Nat.le_add_right 5 2)),
      if_pos (hle 6 (Nat.le_add_right 6 1)), if_pos h7]
    exact h7
}

/-- Six-layer tail-cardinality floor for the gap sum on any `2`-free window `[a, a + L)`. -/
theorem b05_f1_window_sum_ge_six_tail_cards (g : ℕ → ℕ) (a L : ℕ)
    (hno2 : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 2) :
    ((Finset.Ico a (a + L)).filter (fun m => 1 ≤ g (m + 1))).card +
      2 * ((Finset.Ico a (a + L)).filter (fun m => 3 ≤ g (m + 1))).card +
      ((Finset.Ico a (a + L)).filter (fun m => 4 ≤ g (m + 1))).card +
      ((Finset.Ico a (a + L)).filter (fun m => 5 ≤ g (m + 1))).card +
      ((Finset.Ico a (a + L)).filter (fun m => 6 ≤ g (m + 1))).card +
      ((Finset.Ico a (a + L)).filter (fun m => 7 ≤ g (m + 1))).card ≤
      ∑ m ∈ Finset.Ico a (a + L), g (m + 1) := by {
  have hsum := Finset.sum_le_sum (fun m hm => b05_f1_six_layer_pointwise_le (g (m + 1)) (hno2 m hm))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum
}

/-- Complementary predicate cardinality partition on `Finset.Ico a (a + L)`. -/
lemma b05_f1_ico_compl_card_add (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (a L : ℕ)
    (hcompl : ∀ m ∈ Finset.Ico a (a + L), P m ↔ ¬ Q m) :
    ((Finset.Ico a (a + L)).filter P).card + ((Finset.Ico a (a + L)).filter Q).card = L := by {
  rw [Finset.filter_congr hcompl, add_comm, Finset.card_filter_add_card_filter_not,
    Nat.card_Ico, Nat.add_sub_cancel_left]
}

/-- Complement inversion: `c + d = L` & `q * d ≤ p * L + C` ⇒ `(q - p) * L ≤ q * c + C`. -/
lemma b05_f1_compl_linear_lb {p q c d L C : ℕ} (hpq : p ≤ q)
    (hsum : c + d = L) (hub : q * d ≤ p * L + C) :
    (q - p) * L ≤ q * c + C := by {
  refine Nat.le_of_add_le_add_left (a := p * L) ?_
  calc
    p * L + (q - p) * L = (p + (q - p)) * L := (Nat.add_mul p (q - p) L).symm
    _ = q * (c + d) := by { rw [Nat.add_sub_cancel' hpq, hsum] }
    _ = q * d + q * c := by { ring }
    _ ≤ (p * L + C) + q * c := Nat.add_le_add_right hub (q * c)
    _ = p * L + (q * c + C) := by { ring }
}

/-- Splitting `H = 6` escapes `{g(m + 1) = 0 ∨ 6 < g(m + 1)}` into `= 0` and `≥ 7` counts. -/
lemma b05_f1_escape_card_le_zero_add_ge_seven (g : ℕ → ℕ) (s : Finset ℕ) :
    (s.filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card ≤
      (s.filter (fun m => g (m + 1) = 0)).card + (s.filter (fun m => 7 ≤ g (m + 1))).card := by {
  refine Nat.le_trans (Finset.card_le_card fun m hm => ?_) (Finset.card_union_le _ _)
  rcases Finset.mem_filter.mp hm with ⟨hms, h0 | h6⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hms, h0⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hms, h6⟩)
}

/-- **Horizon `H = 6` + `H = 7` Strict `≥ 7` Escape Lower Bound (`L ≤ 15 * #{g ≥ 7} + 185`)**:
subtracts `R09Sub02`'s `4 / 15` zero cap from `5 ×` `R09Sub04`'s `1 / 3` escape lower bound. -/
theorem b05_f1_strict_ge_seven_fifteenths (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a)
    (hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, a ≤ j → j < a + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    L ≤ 15 * ((Finset.Ico a (a + L)).filter (fun m => 7 ≤ g (m + 1))).card + 185 := by {
  have hH6 := (R09Sub04.horizon_H6_escape_jump_over_H5 g M_0 a L h_rec ha
    (fun m hm => hno2 (m + 1) (Nat.le_succ_of_le (Finset.mem_Ico.mp hm).1)
      (Nat.le_succ_of_le (Finset.mem_Ico.mp hm).2))
    (fun m hm => hno11 m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2)).1
  have hZ := R09Sub02.post_birth_zeros_four_fifteenths_window_bound g M_0 a L h_rec ha hno2 hpost
  have hsplit := b05_f1_escape_card_le_zero_add_ge_seven g (Finset.Ico a (a + L))
  set cE := ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card
  set c0 := ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0)).card
  set c7 := ((Finset.Ico a (a + L)).filter (fun m => 7 ≤ g (m + 1))).card
  refine Nat.le_of_add_le_add_left (a := 4 * L) ?_
  calc
    4 * L + L = 5 * L := by { ring }
    _ ≤ 5 * (3 * cE + 33) := Nat.mul_le_mul_left 5 hH6
    _ = 15 * cE + 165 := by { ring }
    _ ≤ 15 * (c0 + c7) + 165 := Nat.add_le_add_right (Nat.mul_le_mul_left 15 hsplit) 165
    _ = 15 * c0 + (15 * c7 + 165) := by { ring }
    _ ≤ (4 * L + 20) + (15 * c7 + 165) := Nat.add_le_add_right hZ (15 * c7 + 165)
    _ = 4 * L + (15 * c7 + 185) := by { ring }
}

/-- **Simultaneous 6-Layer Tail-Cardinality Lower Bounds on Post-Birth `PostCutTwoFree` Windows**:
packages the `11/15`, `2/3`, `4/11`, `4/11`, `6/23`, and `1/15` tail floors for `g(m + 1)`. -/
theorem b05_f1_postCut_six_tail_layer_floors {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    11 * L ≤ 15 * ((Finset.Ico a (a + L)).filter (fun m => 1 ≤ g (m + 1))).card + 20 ∧
      2 * L ≤ 3 * ((Finset.Ico a (a + L)).filter (fun m => 3 ≤ g (m + 1))).card + 8 ∧
      4 * L ≤ 11 * ((Finset.Ico a (a + L)).filter (fun m => 4 ≤ g (m + 1))).card + 29 ∧
      4 * L ≤ 11 * ((Finset.Ico a (a + L)).filter (fun m => 5 ≤ g (m + 1))).card + 48 ∧
      6 * L ≤ 23 * ((Finset.Ico a (a + L)).filter (fun m => 6 ≤ g (m + 1))).card + 102 ∧
      L ≤ 15 * ((Finset.Ico a (a + L)).filter (fun m => 7 ≤ g (m + 1))).card + 185 := by {
  have haM : M_0 ≤ a := Nat.le_trans (Nat.le_trans (Nat.le_add_right M_0 2) hT.cut_le) ha
  have hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → g j ≠ 2 := fun j hj _ => hT.no_two j (Nat.le_trans ha hj)
  have hno11 : ∀ j, a ≤ j → j < a + L → ¬ (g j = 1 ∧ g (j + 1) = 1) := fun j hj _ =>
    hT.no_one_stutter j (Nat.le_trans (Nat.sub_le A 1) (Nat.le_trans ha hj))
  have hZ := R09Sub02.post_birth_zeros_four_fifteenths_window_bound g M_0 a L hT.rec_from haM
    hno2 hpost
  have hL1 := b05_f1_compl_linear_lb (Nat.le_add_right 4 11) (b05_f1_ico_compl_card_add
    (fun m => 1 ≤ g (m + 1)) (fun m => g (m + 1) = 0) a L (fun _ _ => Nat.one_le_iff_ne_zero)) hZ
  have h01 : 3 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤ 1 * L + 8 := by {
    rw [ico_succ_filter_card_eq_icc_card (fun n => g n ≤ 1) a (a + L) (Nat.le_add_right a L),
      Nat.add_sub_cancel_left, Nat.one_mul]
    exact (R09Sub03.postCut_small_linear_and_queue_bound hT a L ha).2.1
  }
  have hL3 := b05_f1_compl_linear_lb (Nat.le_add_right 1 2) (b05_f1_ico_compl_card_add
    (fun m => 3 ≤ g (m + 1)) (fun m => g (m + 1) ≤ 1) a L (fun m hm =>
      ⟨fun h3 h1 => Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_of_succ_le h3) h1), fun hn1 =>
        Nat.lt_of_le_of_ne (Nat.lt_of_not_le hn1)
          (hT.no_two (m + 1) (Nat.le_succ_of_le (Nat.le_trans ha (Finset.mem_Ico.mp hm).1))).symm⟩))
    h01
  have h03 := R06Sub08.postCut_postBirth_le_three_eleven_bound g M_0 a L hT.rec_from haM hno2 hno11
    (fun t ht hle => hpost t ht (Nat.le_trans hle (Nat.le_add_right 3 4)))
  have hL4 := b05_f1_compl_linear_lb (Nat.le_add_right 7 4)
    (R06Sub08.ico_gt_three_add_icc_le_three g a L) h03
  have hH5 := Road09.horizon_strict_gtH_escape_hierarchy g M_0 a L hT.rec_from haM hno2 hno11
    (fun t ht hle => hpost t ht (Nat.le_trans hle (Nat.le_add_right 5 2)))
  exact ⟨hL1, hL3, hL4, hH5.2.2.1, hH5.2.2.2,
    b05_f1_strict_ge_seven_fifteenths g M_0 a L hT.rec_from haM hno2 hno11 hpost⟩
}
