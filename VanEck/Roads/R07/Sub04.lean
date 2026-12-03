/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 07.04: Step-6 Same-Parity Repeat Classification in `{2, 4}`-Free Tails (`g i = g(i + 6)`).
-/
import Roads.Road07_ParityCascadeAndEvens

namespace R07Sub04

/-- Even-offset matches inside `g i = g (i + 6)` fail in `{2, 4}`-free tails: `g (i + 2) = g i`
emits `g (i + 3) = 2`, `g (i + 4) = g (i + 6)` emits `g (i + 7) = 2`, and `g i = g (i + 4)` with
no odd shield emits `g (i + 5) = 2` or `g (i + 5) = 4`. -/
lemma isVanEckFrom_step_six_even_offset_obstruction (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hi : M_0 ≤ i) :
    (g (i + 2) = g i ↔ g (i + 3) = 2) ∧ (g (i + 4) = g (i + 6) ↔ g (i + 7) = 2) ∧
      (g i = g (i + 4) → g (i + 1) ≠ g i → g (i + 3) ≠ g i →
        (g (i + 2) = g i ∧ g (i + 3) = 2 ∧ g (i + 5) = 2) ∨
          (g (i + 2) ≠ g i ∧ g (i + 5) = 4)) := by {
  have h02 := parity_add_three_eq_two_iff g M_0 i h_rec h_no11 hi
  have h46 : g (i + 7) = 2 ↔ g (i + 4) = g (i + 6) :=
    parity_add_three_eq_two_iff g M_0 (i + 4) h_rec h_no11 (by { omega })
  refine ⟨⟨fun h => h02.mpr h.symm, fun h => (h02.mp h).symm⟩, h46.symm, fun heq4 h1 h3 => ?_⟩
  by_cases h2 : g (i + 2) = g i
  · have h24 : g (i + 5) = 2 ↔ g (i + 2) = g (i + 4) :=
      parity_add_three_eq_two_iff g M_0 (i + 2) h_rec h_no11 (by { omega })
    exact Or.inl ⟨h2, h02.mpr h2.symm, h24.mpr (h2.trans heq4)⟩
  · have hg5 : g (i + 5) = (i + 4) - i := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 4) h_rec
      (by { omega }) (by { omega }) heq4 (fun k _ _ => by {
        rcases (by { omega } : k = i + 1 ∨ k = i + 2 ∨ k = i + 3) with rfl | rfl | rfl
        · exact heq4 ▸ h1
        · exact heq4 ▸ h2
        · exact heq4 ▸ h3 })
    exact Or.inr ⟨h2, by { omega }⟩
}

/-- Unconditionally for `IsVanEckFrom g M_0` (`M_0 ≤ i`), `g i = 5 ∧ g (i + 6) = 5` forces
`g (i + 5) = 5`, clears `(i, i + 5)` of `5`, and emits `g (i + 7) = 1`. -/
lemma isVanEckFrom_five_step_six_forced (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i) (hi0 : g i = 5) (hi6 : g (i + 6) = 5) :
    g (i + 5) = 5 ∧ (∀ k, i < k → k < i + 5 → g k ≠ 5) ∧ g (i + 7) = 1 := by {
  have hi6' : g (i + 5 + 1) = 5 := hi6
  have hl := isVanEckFrom_pos_link g M_0 (i + 5) h_rec (by { omega }) (by { omega })
  rw [hi6', Nat.add_sub_cancel] at hl
  have h5 : g (i + 5) = 5 := hl.2.1.symm.trans hi0
  exact ⟨h5, fun k hk1 hk2 hk5 => hl.2.2 k hk1 hk2 (hk5.trans h5.symm),
    isVanEckFrom_stutter_forces_one g M_0 (i + 5) h_rec (by { omega }) (h5.trans hi6.symm)⟩
}

/-- Automatic clearance inside `g i = g (i + 6)` in a `{2, 4}`-free tail: even offsets clear,
odd shields `i + 1, i + 3, i + 5` are mutually exclusive, and `g (i + 5) = g i ↔ g i = 5`. -/
lemma isVanEckFrom_step_six_auto_clear (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hi : max M_0 N_0 ≤ i) (heq6 : g i = g (i + 6)) :
    g i ≠ 2 ∧ g i ≠ 4 ∧ g (i + 2) ≠ g i ∧ g (i + 4) ≠ g i ∧ g (i + 1) ≠ g (i + 3) ∧
      g (i + 3) ≠ g (i + 5) ∧ ¬ (g (i + 1) = g i ∧ g (i + 5) = g i) ∧
      (g (i + 5) = g i ↔ g i = 5) := by {
  have h_no2 : ∀ j > N_0, g j ≠ 2 := fun j hj => (h_no24 j hj).1
  have h2_ne := Ne.symm (isVanEckFrom_no_step_two_repeat g M_0 N_0 i h_rec h_no11 h_no2 hi)
  have h4_ne : g (i + 4) ≠ g i := fun h4 => isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 4)
    h_rec h_no11 h_no2 (by { omega }) (h4.trans heq6)
  have h13_ne := isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 1) h_rec h_no11 h_no2 (by { omega })
  have h35_ne := isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 3) h_rec h_no11 h_no2 (by { omega })
  have h_not15 : ¬ (g (i + 1) = g i ∧ g (i + 5) = g i) := fun ⟨h1, h5⟩ =>
    (h_no24 (i + 6) (by { omega })).2 ((isVanEckFrom_add_five_eq_four_iff g M_0 N_0 (i + 1)
      h_rec h_no11 h_no2 (by { omega })).1.mpr
      ⟨h1.trans h5.symm, fun h => h2_ne (h.trans h1), fun h => h4_ne (h.trans h1)⟩)
  refine ⟨fun h => (h_no24 (i + 6) (by { omega })).1 (heq6.symm.trans h),
    fun h => (h_no24 (i + 6) (by { omega })).2 (heq6.symm.trans h), h2_ne, h4_ne, h13_ne,
    h35_ne, h_not15, ⟨fun h5 => ?_, fun hi5 => (isVanEckFrom_five_step_six_forced g M_0 i h_rec
      (by { omega }) hi5 (heq6.symm.trans hi5)).1.trans hi5.symm⟩⟩
  have hg6 : g (i + 6) = (i + 5) - i := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 5) h_rec
    (by { omega }) (by { omega }) h5.symm (fun k _ _ => by {
      rcases (by { omega } : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4) with
        rfl | rfl | rfl | rfl
      · exact fun h1 => h_not15 ⟨h1.trans h5, h5⟩
      · exact fun h2 => h2_ne (h2.trans h5)
      · exact h35_ne
      · exact fun h4 => h4_ne (h4.trans h5) })
  omega
}

/-- Forced echoes at the `i + 1` shield (`g (i + 1) = g i`): emits `g (i + 2) = 1, g (i + 7) = 5`,
clears `(i + 1, i + 6)`, forbids `g i ∈ {1, 2, 4, 5}`, and forces `[3, 3, 1, Y, Y, 1, 3, 5]`. -/
lemma isVanEckFrom_step_six_shield_one_echo (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hi : max M_0 N_0 ≤ i)
    (heq6 : g i = g (i + 6)) (h1 : g (i + 1) = g i) :
    g (i + 2) = 1 ∧ (∀ k, i + 1 < k → k < i + 6 → g k ≠ g i) ∧ g i ≠ 1 ∧ g i ≠ 2 ∧
      g i ≠ 4 ∧ g i ≠ 5 ∧ g (i + 7) = 5 ∧ (g i = 3 → g (i + 3) = g (i + 4) ∧ g (i + 5) = 1) := by {
  rcases isVanEckFrom_step_six_auto_clear g M_0 N_0 i h_rec h_no11 h_no24 hi heq6 with
    ⟨h_ne2, h_ne4, h2_ne, h4_ne, h13_ne, _, h_not15, h5_iff⟩
  have h2_one := isVanEckFrom_stutter_forces_one g M_0 i h_rec (by { omega }) h1.symm
  have h_clr : ∀ k, i + 1 < k → k < i + 6 → g k ≠ g i := fun k _ _ => by {
    rcases (by { omega } : k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5) with
      rfl | rfl | rfl | rfl
    · exact h2_ne
    · exact fun h3 => h13_ne (h1.trans h3.symm)
    · exact h4_ne
    · exact fun h5 => h_not15 ⟨h1, h5⟩ }
  have hg7 : g (i + 7) = (i + 6) - (i + 1) := isVanEckFrom_eq_gap_of_consec g M_0 (i + 1) (i + 6)
    h_rec (by { omega }) (by { omega }) (h1.trans heq6)
    (fun k hk1 hk2 hk => h_clr k hk1 hk2 (hk.trans heq6.symm))
  refine ⟨h2_one, h_clr, fun hi1 => h_no11 i ⟨hi1, h1.trans hi1⟩, h_ne2, h_ne4,
    fun hi5 => h_clr (i + 5) (by { omega }) (by { omega }) (h5_iff.mpr hi5),
    by { omega }, fun hi3 => ?_⟩
  have hg6_3 : g (i + 5 + 1) = 3 := heq6.symm.trans hi3
  have hl5 := isVanEckFrom_pos_link g M_0 (i + 5) h_rec (by { omega }) (by { omega })
  rw [(by { omega } : i + 5 - g (i + 5 + 1) = i + 2)] at hl5
  have h5_one : g (i + 4 + 1) = 1 := hl5.2.1.symm.trans h2_one
  have hl4 := isVanEckFrom_pos_link g M_0 (i + 4) h_rec (by { omega }) (by { omega })
  rw [(by { omega } : i + 4 - g (i + 4 + 1) = i + 3)] at hl4
  exact ⟨hl4.2.1, h5_one⟩
}

/-- Forced echoes at the midpoint `i + 3` shield (`g (i + 3) = g i`): forces `g i = 0 ∨ 6 ≤ g i`
and the 4-term cascade `g (i + 4) = 3, g (i + 7) = 3, g (i + 8) = 3, g (i + 9) = 1`. -/
lemma isVanEckFrom_step_six_shield_three_echo (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hi : max M_0 N_0 ≤ i)
    (heq6 : g i = g (i + 6)) (h3 : g (i + 3) = g i) :
    g (i + 1) ≠ g i ∧ g (i + 2) ≠ g i ∧ g (i + 3) = g i ∧ g (i + 4) = 3 ∧ g (i + 5) ≠ g i ∧
      (g i = 0 ∨ 6 ≤ g i) ∧ g (i + 7) = 3 ∧ g (i + 8) = 3 ∧ g (i + 9) = 1 := by {
  have h_no2 : ∀ j > N_0, g j ≠ 2 := fun j hj => (h_no24 j hj).1
  rcases isVanEckFrom_step_six_auto_clear g M_0 N_0 i h_rec h_no11 h_no24 hi heq6 with
    ⟨h_ne2, h_ne4, h2_ne, h4_ne, h13_ne, h35_ne, _, h5_iff⟩
  have h1_ne : g (i + 1) ≠ g i := fun h1 => h13_ne (h1.trans h3.symm)
  have h5_ne : g (i + 5) ≠ g i := fun h5 => h35_ne (h3.trans h5.symm)
  have hg4 : g (i + 4) = (i + 3) - i := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 3) h_rec
    (by { omega }) (by { omega }) h3.symm (fun k _ _ => by {
      rcases (by { omega } : k = i + 1 ∨ k = i + 2) with rfl | rfl
      · exact fun h => h1_ne (h.trans h3)
      · exact fun h => h2_ne (h.trans h3) })
  have hg7 : g (i + 7) = (i + 6) - (i + 3) := isVanEckFrom_eq_gap_of_consec g M_0 (i + 3) (i + 6)
    h_rec (by { omega }) (by { omega }) (h3.trans heq6) (fun k _ _ => by {
      rcases (by { omega } : k = i + 4 ∨ k = i + 5) with rfl | rfl
      · exact fun h => h4_ne (h.trans heq6.symm)
      · exact fun h => h5_ne (h.trans heq6.symm) })
  have hi_ne1 : g i ≠ 1 := fun hi1 => isVanEckFrom_no_triple_step_three_ones g M_0 N_0 i
    h_rec h_no11 h_no2 hi ⟨hi1, h3.trans hi1, heq6.symm.trans hi1⟩
  have hi_ne5 : g i ≠ 5 := fun hi5 => h5_ne (h5_iff.mpr hi5)
  have h5_ne3 : g (i + 5) ≠ 3 := fun h53 => isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 5)
    h_rec h_no11 h_no2 (by { omega }) (h53.trans (by { omega } : g (i + 7) = 3).symm)
  have hg8 : g (i + 7 + 1) = (i + 7) - (i + 4) := isVanEckFrom_eq_gap_of_consec g M_0
    (i + 4) (i + 7) h_rec (by { omega }) (by { omega }) (by { omega }) (fun k _ _ => by {
      rcases (by { omega } : k = i + 5 ∨ k = i + 6) with rfl | rfl
      · omega
      · omega })
  have hg8' : g (i + 8) = 3 := by {
    change g (i + 7 + 1) = 3
    omega }
  exact ⟨h1_ne, h2_ne, h3, by { omega }, h5_ne, by { omega }, by { omega }, hg8',
    isVanEckFrom_stutter_forces_one g M_0 (i + 7) h_rec (by { omega }) (by { omega })⟩
}

/-- **Reduced `6`-Emission Criterion (`{2, 4}`-Free Tail)**: `g (i + 7) = 6` needs no checks at
`i + 2, i + 4` (nor at `i + 5` when `g i ≠ 5`), and forces `g (i + 8) = 1` when `g i = 6`. -/
theorem isVanEckFrom_add_seven_eq_six_iff (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hi : max M_0 N_0 ≤ i) :
    (g (i + 7) = 6 ↔ g i = g (i + 6) ∧ g (i + 1) ≠ g i ∧ g (i + 3) ≠ g i ∧ g (i + 5) ≠ g i) ∧
      (g i ≠ 5 → (g (i + 7) = 6 ↔ g i = g (i + 6) ∧ g (i + 1) ≠ g i ∧ g (i + 3) ≠ g i)) ∧
      (g (i + 7) = 6 → g i = 6 → g (i + 8) = 1) := by {
  let P := g i = g (i + 6) ∧ g (i + 1) ≠ g i ∧ g (i + 3) ≠ g i ∧ g (i + 5) ≠ g i
  have h_main : g (i + 7) = 6 ↔ P := by {
    refine ⟨fun h6 => ?_, fun ⟨heq6, h1, h3, h5⟩ => ?_⟩
    · have h6' : g (i + 6 + 1) = 6 := h6
      have hl := isVanEckFrom_pos_link g M_0 (i + 6) h_rec (by { omega }) (by { omega })
      rw [h6', Nat.add_sub_cancel] at hl
      exact ⟨hl.2.1, fun h => hl.2.2 (i + 1) (by { omega }) (by { omega }) (h.trans hl.2.1),
        fun h => hl.2.2 (i + 3) (by { omega }) (by { omega }) (h.trans hl.2.1),
        fun h => hl.2.2 (i + 5) (by { omega }) (by { omega }) (h.trans hl.2.1)⟩
    · have hcl := isVanEckFrom_step_six_auto_clear g M_0 N_0 i h_rec h_no11 h_no24 hi heq6
      have hg7 : g (i + 7) = (i + 6) - i := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 6) h_rec
        (by { omega }) (by { omega }) heq6 (fun k _ _ => by {
          rcases (by { omega } : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5) with
            rfl | rfl | rfl | rfl | rfl
          · exact heq6 ▸ h1
          · exact heq6 ▸ hcl.2.2.1
          · exact heq6 ▸ h3
          · exact heq6 ▸ hcl.2.2.2.1
          · exact heq6 ▸ h5 })
      omega }
  refine ⟨h_main, fun hne5 => h_main.trans ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h =>
    ⟨h.1, h.2.1, h.2.2, fun h5 => hne5 ((isVanEckFrom_step_six_auto_clear g M_0 N_0 i
      h_rec h_no11 h_no24 hi h.1).2.2.2.2.2.2.2.mp h5)⟩⟩,
    fun h7 hi6 => isVanEckFrom_stutter_forces_one g M_0 (i + 6) h_rec (by { omega })
      (((h_main.mp h7).1.symm.trans hi6).trans h7.symm)⟩
}

/-- **Exact Step-6 Same-Parity Repeat Quadrichotomy (`{2, 4}`-Free Tail)**: splits `g i = g (i + 6)`
into direct `g (i + 7) = 6` or a unique odd shield at `i + 1`, `i + 3`, or `i + 5`. -/
theorem isVanEckFrom_step_six_quadrichotomy (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hi : max M_0 N_0 ≤ i) (heq6 : g i = g (i + 6)) :
    ((∀ k, i < k → k < i + 6 → g k ≠ g i) ∧ g i ≠ 2 ∧ g i ≠ 4 ∧ g i ≠ 5 ∧ g (i + 7) = 6) ∨
      (g (i + 1) = g i ∧ g (i + 2) = 1 ∧ (∀ k, i + 1 < k → k < i + 6 → g k ≠ g i) ∧
        g i ≠ 1 ∧ g i ≠ 2 ∧ g i ≠ 4 ∧ g i ≠ 5 ∧ g (i + 7) = 5) ∨
      (g (i + 1) ≠ g i ∧ g (i + 2) ≠ g i ∧ g (i + 3) = g i ∧ g (i + 4) = 3 ∧ g (i + 5) ≠ g i ∧
        (g i = 0 ∨ 6 ≤ g i) ∧ g (i + 7) = 3 ∧ g (i + 8) = 3 ∧ g (i + 9) = 1) ∨
      (g i = 5 ∧ (∀ k, i < k → k < i + 5 → g k ≠ 5) ∧ g (i + 5) = 5 ∧ g (i + 7) = 1) := by {
  have hcl := isVanEckFrom_step_six_auto_clear g M_0 N_0 i h_rec h_no11 h_no24 hi heq6
  by_cases h1 : g (i + 1) = g i
  · rcases isVanEckFrom_step_six_shield_one_echo g M_0 N_0 i h_rec h_no11 h_no24 hi heq6 h1 with
      ⟨h2, hc, hn1, hn2, hn4, hn5, h7, _⟩
    exact Or.inr (Or.inl ⟨h1, h2, hc, hn1, hn2, hn4, hn5, h7⟩)
  · by_cases h3 : g (i + 3) = g i
    · exact Or.inr (Or.inr (Or.inl
        (isVanEckFrom_step_six_shield_three_echo g M_0 N_0 i h_rec h_no11 h_no24 hi heq6 h3)))
    · by_cases h5 : g (i + 5) = g i
      · have hi5 : g i = 5 := hcl.2.2.2.2.2.2.2.mp h5
        have hf := isVanEckFrom_five_step_six_forced g M_0 i h_rec (by { omega })
          hi5 (heq6.symm.trans hi5)
        exact Or.inr (Or.inr (Or.inr ⟨hi5, hf.2.1, hf.1, hf.2.2⟩))
      · have h6 : g (i + 6 + 1) = 6 := (isVanEckFrom_add_seven_eq_six_iff g M_0 N_0 i
          h_rec h_no11 h_no24 hi).1.mpr ⟨heq6, h1, h3, h5⟩
        have hl := isVanEckFrom_pos_link g M_0 (i + 6) h_rec (by { omega }) (by { omega })
        rw [h6, Nat.add_sub_cancel] at hl
        exact Or.inl ⟨fun k hk1 hk2 hk => hl.2.2 k hk1 hk2 (hk.trans heq6),
          hcl.1, hcl.2.1, fun hi5 => h5 (hcl.2.2.2.2.2.2.2.mpr hi5), h6⟩
}

/-- Even in a `2`-free tail, `g i = 1 ∧ g (i + 6) = 1` clears `(i, i + 6)` and forces
`g (i + 7) = 6`. Under `OnlyOddsAndZerosFrom`, same-parity `1`s satisfy `8 ≤ q - p`. -/
theorem isVanEckFrom_one_step_six_and_onlyOdds_dist_ge_eight (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    (∀ i, (∀ j > N_0, g j ≠ 2) → max M_0 N_0 ≤ i → g i = 1 → g (i + 6) = 1 →
        (∀ k, i < k → k < i + 6 → g k ≠ 1) ∧ g (i + 7) = 6) ∧
      (OnlyOddsAndZerosFrom g N_0 → ∀ p q, max M_0 N_0 ≤ p → p < q → p % 2 = q % 2 →
        g p = 1 → g q = 1 → 8 ≤ q - p) := by {
  have h_one6 (i : ℕ) (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i)
      (ho0 : g i = 1) (ho6 : g (i + 6) = 1) :
      (∀ k, i < k → k < i + 6 → g k ≠ 1) ∧ g (i + 7) = 6 := by {
    have h_clr : ∀ k, i < k → k < i + 6 → g k ≠ 1 := fun k _ _ hk1' => by {
      rcases (by { omega } : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5) with
        rfl | rfl | rfl | rfl | rfl
      · exact h_no11 i ⟨ho0, hk1'⟩
      · exact isVanEckFrom_no_step_two_repeat g M_0 N_0 i h_rec h_no11 h_no2 hi
          (ho0.trans hk1'.symm)
      · exact isVanEckFrom_no_triple_step_three_ones g M_0 N_0 i h_rec h_no11 h_no2 hi
          ⟨ho0, hk1', ho6⟩
      · exact isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 4) h_rec h_no11 h_no2
          (by { omega }) (hk1'.trans ho6.symm)
      · exact h_no11 (i + 5) ⟨hk1', ho6⟩ }
    have hg7 : g (i + 7) = (i + 6) - i := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 6) h_rec
      (by { omega }) (by { omega }) (ho0.trans ho6.symm)
      (fun k hk1 hk2 hk => h_clr k hk1 hk2 (hk.trans ho6))
    exact ⟨h_clr, by { omega }⟩ }
  refine ⟨h_one6, fun h_odds p q hp hlt hpar ho1 ho2 => ?_⟩
  have h_no2 : ∀ j > N_0, g j ≠ 2 := fun j hj => by {
    have := h_odds j hj
    omega }
  have hge4 := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 N_0 p q
    h_rec h_no11 h_no2 hp hlt hpar (ho1.trans ho2.symm)
  by_contra hlt8
  rcases (by { omega } : q = p + 4 ∨ q = p + 6) with rfl | rfl
  · have h4 := isVanEckFrom_one_step_four_forces_four g M_0 N_0 p h_rec h_no11 h_no2 hp ho1 ho2
    have := h_odds (p + 5) (by { omega })
    omega
  · have h6 := (h_one6 p h_no2 hp ho1 ho2).2
    have := h_odds (p + 7) (by { omega })
    omega
}

/-- **Step-6 Zero Repeat Dichotomy** (`g 0 = 0`, `max M_0 (max N_0 1) ≤ i`): in a `{2, 4}`-free
tail, `g i = 0 ∧ g (i + 6) = 0` emits `g (i + 7) = 6` or hits `g (i + 3) = 0` (`OnlyOdds` case). -/
theorem isVanEckFrom_zero_step_six_dichotomy (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hi : max M_0 (max N_0 1) ≤ i)
    (hz0 : g i = 0) (hz6 : g (i + 6) = 0) :
    (((∀ k, i < k → k < i + 6 → g k ≠ 0) ∧ g (i + 7) = 6) ∨
        (g (i + 3) = 0 ∧ g (i + 4) = 3 ∧ g (i + 7) = 3 ∧ g (i + 8) = 3 ∧ g (i + 9) = 1)) ∧
      (OnlyOddsAndZerosFrom g N_0 →
        g (i + 3) = 0 ∧ g (i + 4) = 3 ∧ g (i + 7) = 3 ∧ g (i + 8) = 3 ∧ g (i + 9) = 1) := by {
  rcases isVanEckFrom_step_six_quadrichotomy g M_0 N_0 i h_rec h_no11 h_no24
    (by { omega }) (hz0.trans hz6.symm) with hc6 | hc5 | hc3 | hc1
  · refine ⟨Or.inl ⟨fun k hk1 hk2 hk0 => hc6.1 k hk1 hk2 (hk0.trans hz0.symm), hc6.2.2.2.2⟩,
      fun h_odds => ?_⟩
    have := h_odds (i + 7) (by { omega })
    omega
  · exact False.elim (((isVanEckFrom_zero_iff_first_occ g M_0 i h_rec (by { omega })).mp
      (hc5.1.trans hz0)) 0 (by { omega }) (hg0.trans hz0.symm))
  · rcases hc3 with ⟨_, _, h3, h4, _, _, h7, h8, h9⟩
    exact ⟨Or.inr ⟨h3.trans hz0, h4, h7, h8, h9⟩, fun _ => ⟨h3.trans hz0, h4, h7, h8, h9⟩⟩
  · omega
}

/-- **Even-Cascade Dichotomy at Cap `6`**: if `InfinitePosEvens` holds, `4` occurs finitely often,
and positive evens are eventually `≤ 6`, then `InfiniteTwos` holds or unshielded `6`s recur. -/
theorem infinitePosEvens_no_fours_bounded_six_implies_twos_or_infinite_sixes
    (h_ev : InfinitePosEvens) (h_no4 : ∃ N_4, ∀ m > N_4, vanEckNthTerm m ≠ 4)
    (h_le6 : ∃ N_6, ∀ m > N_6, vanEckNthTerm m % 2 = 0 → vanEckNthTerm m ≤ 6) :
    InfiniteTwos ∨ ∀ N, ∃ i > N, vanEckNthTerm (i + 7) = 6 ∧
      vanEckNthTerm i = vanEckNthTerm (i + 6) ∧ vanEckNthTerm i ≠ 2 ∧ vanEckNthTerm i ≠ 4 ∧
      vanEckNthTerm i ≠ 5 ∧ ∀ k, i < k → k < i + 6 → vanEckNthTerm k ≠ vanEckNthTerm i := by {
  rcases h_no4 with ⟨N_4, h4_bnd⟩
  rcases h_le6 with ⟨N_6, h6_bnd⟩
  by_contra h_not
  unfold InfiniteTwos at h_not
  push Not at h_not
  rcases h_not with ⟨⟨N_2, h_no2⟩, N, hN_none⟩
  have h_no24 : ∀ j > max N_2 N_4, vanEckNthTerm j ≠ 2 ∧ vanEckNthTerm j ≠ 4 :=
    fun j hj => ⟨h_no2 j (by { omega }), h4_bnd j (by { omega })⟩
  rcases h_ev (max (max (max N_2 N_4 + 7) N_6) (N + 7)) with ⟨m, hm_gt, hm_pos, hm_even⟩
  have hm_bnds := And.intro (h_no24 m (by { omega })) (h6_bnd m (by { omega }) hm_even)
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 7 := ⟨m - 7, by { omega }⟩
  have hm_eq6 : vanEckNthTerm (i + 7) = 6 := by { omega }
  have heq6 := ((isVanEckFrom_add_seven_eq_six_iff vanEckNthTerm 0 (max N_2 N_4) i
    (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones h_no24 (by { omega })).1.mp hm_eq6).1
  rcases isVanEckFrom_step_six_quadrichotomy vanEckNthTerm 0 (max N_2 N_4) i
    (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones h_no24 (by { omega }) heq6 with
    hc6 | hc5 | hc3 | hc1
  · rcases hN_none i (by { omega }) hm_eq6 heq6 hc6.2.1 hc6.2.2.1 hc6.2.2.2.1 with ⟨k, h1, h2, h⟩
    exact hc6.1 k h1 h2 h
  · omega
  · omega
  · omega
}

end R07Sub04
