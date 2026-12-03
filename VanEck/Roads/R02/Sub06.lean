/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.06: Sharp Window Density & Return Spacing of `3`s in `2`-Free Tails
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub06

/-- Exact sharp upper bound on `#3s` in any post-cut window `[a + 1, a + L]` of a `2`-free
`IsVanEckFrom` sequence (tight on every `0 ≤ L ≤ 31` and asymptotically `3/10`). -/
def threeWindowCap (L : ℕ) : ℕ :=
  if L = 0 then 0
  else if L % 10 ≤ 1 then 3 * (L / 10) + 1
  else if L % 10 ≤ 4 then 3 * (L / 10) + 2
  else 3 * (L / 10) + 3

/-- Count of occurrences of `3` in the post-cut window `[a + 1, a + L]`. -/
def threeWin (g : ℕ → ℕ) (a L : ℕ) : ℕ :=
  ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 3)).card

/-- Backward step-`3` echo of `3`: whenever `g (m + 4) = 3` (`M_0 ≤ m + 3`), `g m = g (m + 3)`. -/
lemma isVanEckFrom_three_forces_back_eq (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ m + 3) (h3 : g (m + 4) = 3) : g m = g (m + 3) := by {
  have hl := isVanEckFrom_pos_link g M_0 (m + 3) h_rec hm (by {
    change 0 < g (m + 4)
    omega
  })
  have hsub : m + 3 - g (m + 4) = m := by { omega }
  change g (m + 4) ≤ m + 3 ∧ g (m + 3 - g (m + 4)) = g (m + 3) ∧ _ at hl
  rw [hsub] at hl
  exact hl.2.1
}

/-- Step-`2` `3`-exclusion: `g r = 3` and `g (r + 2) = 3` cannot co-occur in a `2`-free tail. -/
lemma isVanEckFrom_three_dist_ne_two (g : ℕ → ℕ) (M_0 r : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hr : M_0 ≤ r + 1) (h_no2 : g (r + 3) ≠ 2) (h3 : g r = 3) : g (r + 2) ≠ 3 := by {
  intro h32
  exact no_step_two_repeat_from g M_0 r h_rec h_no2 (by { omega }) hr (h3.trans h32.symm)
}

/-- Four-Step `(3, 3)` Clearance Theorem (sharpening `isVanEckFrom_three_stutter_clears_three_steps`
from `3` steps to `4`): `g i = 3 ∧ g (i + 1) = 3` clears `i + 2, i + 3, i + 4, i + 5` of `3`. -/
theorem isVanEckFrom_three_stutter_clears_four_steps (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1) (h30 : g i = 3) (h31 : g (i + 1) = 3)
    (h_no2 : g (i + 4) ≠ 2) :
    g (i + 2) = 1 ∧ g (i + 3) ≠ 3 ∧ g (i + 4) ≠ 3 ∧ g (i + 5) ≠ 3 := by {
  have hc := isVanEckFrom_three_stutter_clears_three_steps g M_0 i h_rec hi h30 h31 h_no2
  refine ⟨hc.1, hc.2.1, hc.2.2, fun h35 => ?_⟩
  have heq : g (i + 1) = g (i + 4) :=
    isVanEckFrom_three_forces_back_eq g M_0 (i + 1) h_rec (by { omega }) h35
  exact hc.2.2 (heq.symm.trans h31)
}

/-- Backward Predecessor Law of `(3, 3)`: any post-cut stutter `g j = 3 ∧ g (j + 1) = 3` forces
its immediately preceding `3` to sit at exact distance `3` (`j - 3`). -/
theorem isVanEckFrom_three_stutter_forces_prev_three (g : ℕ → ℕ) (M_0 j : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hj : M_0 ≤ j) (h30 : g j = 3) (h31 : g (j + 1) = 3) :
    3 ≤ j ∧ g (j - 3) = 3 ∧ ∀ k, j - 3 < k → k < j → g k ≠ 3 := by {
  have hl := isVanEckFrom_pos_link g M_0 j h_rec hj (by { omega })
  rw [h31, h30] at hl
  exact hl
}

/-- Exact Bidirectional Stutter-Trigger Law: for consecutive occurrences `r_1 < r_2` of `3`
(`M_0 ≤ r_2`), `g (r_2 + 1) = 3` holds if and only if `r_2 - r_1 = 3`. -/
theorem isVanEckFrom_consec_three_next_three_iff (g : ℕ → ℕ) (M_0 r_1 r_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr2 : M_0 ≤ r_2) (hlt : r_1 < r_2)
    (h1 : g r_1 = 3) (h2 : g r_2 = 3) (hno : ∀ k, r_1 < k → k < r_2 → g k ≠ 3) :
    g (r_2 + 1) = 3 ↔ r_2 - r_1 = 3 := by {
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 r_1 r_2 h_rec hr2 hlt (h1.trans h2.symm)
    (fun k hk1 hk2 => by {
      rw [h2]
      exact hno k hk1 hk2
    })
  rw [hgap]
}

/-- Unconditional Gap-`4` Exclusion for `3`s: whenever `g r = 3` and `g (r + 4) = 3`
(`M_0 ≤ r + 3`, even without `2`-freeness), `g (r + 3) = 3` is forced. -/
theorem isVanEckFrom_no_consec_three_gap_four (g : ℕ → ℕ) (M_0 r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr : M_0 ≤ r + 3) (h0 : g r = 3) (h4 : g (r + 4) = 3) :
    g (r + 3) = 3 := by {
  exact (isVanEckFrom_three_forces_back_eq g M_0 r h_rec hr h4).symm.trans h0
}

/-- Forbidden `(5, 5)` Return-Spacing Theorem: consecutive `3`s at `(r, r + 5, r + 10)` force
`(g (r + 9), g (r + 10), g (r + 11)) = (5, 3, 5)` and emit `g (r + 12) = 2`. -/
theorem isVanEckFrom_no_consec_three_five_five (g : ℕ → ℕ) (M_0 r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr : M_0 ≤ r + 5) (h_no2 : g (r + 12) ≠ 2)
    (h0 : g r = 3) (h5 : g (r + 5) = 3) (h10 : g (r + 10) = 3)
    (hno1 : ∀ k, r < k → k < r + 5 → g k ≠ 3)
    (hno2 : ∀ k, r + 5 < k → k < r + 10 → g k ≠ 3) : False := by {
  have hg6 : g (r + 6) = r + 5 - r := isVanEckFrom_eq_gap_of_consec g M_0 r (r + 5) h_rec hr
    (by { omega }) (h0.trans h5.symm) (fun k hk1 hk2 => by {
      rw [h5]
      exact hno1 k hk1 hk2
    })
  have hg11 : g (r + 11) = r + 10 - (r + 5) := isVanEckFrom_eq_gap_of_consec g M_0 (r + 5)
    (r + 10) h_rec (by { omega }) (by { omega }) (h5.trans h10.symm) (fun k hk1 hk2 => by {
      rw [h10]
      exact hno2 k hk1 hk2
    })
  have heq9 : g (r + 6) = g (r + 9) :=
    isVanEckFrom_three_forces_back_eq g M_0 (r + 6) h_rec (by { omega }) h10
  have hrep : g (r + 9) ≠ g (r + 11) :=
    no_step_two_repeat_from g M_0 (r + 9) h_rec h_no2 (by { omega }) (by { omega })
  exact hrep (by { omega })
}

/-- Forbidden `(1, 5, 3)` Return-Spacing Theorem: `g i = 3 ∧ g (i + 1) = 3 ∧ g (i + 6) = 3`
cannot be followed by `g (i + 9) = 3` (forces `g (i + 7) = 5` and `g (i + 8) = 1 → 3 = 5`). -/
theorem isVanEckFrom_no_three_stutter_five_three (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1) (h_no2 : g (i + 4) ≠ 2)
    (h0 : g i = 3) (h1 : g (i + 1) = 3) (h6 : g (i + 6) = 3) (h9 : g (i + 9) = 3) : False := by {
  have hc := isVanEckFrom_three_stutter_clears_four_steps g M_0 i h_rec hi h0 h1 h_no2
  have hg7 : g (i + 7) = i + 6 - (i + 1) := isVanEckFrom_eq_gap_of_consec g M_0 (i + 1) (i + 6)
    h_rec (by { omega }) (by { omega }) (h1.trans h6.symm) (fun k hk1 hk2 => by {
      rw [h6]
      rcases (by { omega } : k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5) with
        rfl | rfl | rfl | rfl
      · omega
      · exact hc.2.1
      · exact hc.2.2.1
      · exact hc.2.2.2
    })
  have heq5 : g (i + 2) = g (i + 5) :=
    isVanEckFrom_three_forces_back_eq g M_0 (i + 2) h_rec (by { omega }) h6
  have heq8 : g (i + 5) = g (i + 8) :=
    isVanEckFrom_three_forces_back_eq g M_0 (i + 5) h_rec (by { omega }) h9
  have hcon : g (i + 6) = g (i + 7) := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 6) h_rec
    (by { omega })).mp (heq8.symm.trans (heq5.symm.trans hc.1))
  omega
}

/-- `3`-Cycle Gap-`6` Lock Theorem (analogue of `isVanEckFrom_one_gap_three_forces_prev_two_eq`):
if a `(3, 3)` stutter at `(i, i + 1)` returns at `i + d + 1` and `(i + d + 4, i + d + 5)` with an
unshielded `1`-link `(i + 2, i + d + 6)`, and the next cycle has gap `6` (`i + d + 11, i + d + 14`),
then `d = 6` is uniquely forced. -/
theorem isVanEckFrom_three_cycle_six_locks_prev_six (g : ℕ → ℕ) (M_0 i d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1) (hd : 5 ≤ d)
    (h1 : g (i + 1) = 3) (h2 : g (i + 2) = 1) (hd1 : g (i + d + 1) = 3)
    (hno_d : ∀ k, i + 1 < k → k < i + d + 1 → g k ≠ 3)
    (h5d : g (i + d + 5) = 3) (h6d : g (i + d + 6) = 1)
    (hno_1 : ∀ k, i + 2 < k → k < i + d + 6 → g k ≠ 1)
    (h11d : g (i + d + 11) = 3) (hno_6 : ∀ k, i + d + 5 < k → k < i + d + 11 → g k ≠ 3)
    (h14d : g (i + d + 14) = 3) : d = 6 := by {
  have hg7d : g (i + d + 7) = i + d + 6 - (i + 2) := isVanEckFrom_eq_gap_of_consec g M_0 (i + 2)
    (i + d + 6) h_rec (by { omega }) (by { omega }) (h2.trans h6d.symm)
    (fun k hk1 hk2 => h6d ▸ hno_1 k hk1 hk2)
  have hg12d : g (i + d + 12) = i + d + 11 - (i + d + 5) := isVanEckFrom_eq_gap_of_consec g M_0
    (i + d + 5) (i + d + 11) h_rec (by { omega }) (by { omega }) (h5d.trans h11d.symm)
    (fun k hk1 hk2 => h11d ▸ hno_6 k hk1 hk2)
  have heq10 : g (i + d + 7) = g (i + d + 10) :=
    isVanEckFrom_three_forces_back_eq g M_0 (i + d + 7) h_rec (by { omega }) h11d
  have heq13 : g (i + d + 10) = g (i + d + 13) :=
    isVanEckFrom_three_forces_back_eq g M_0 (i + d + 10) h_rec (by { omega }) h14d
  have hg13 : g (i + d + 13) = d + 4 := by { omega }
  have hl12 := isVanEckFrom_pos_link g M_0 (i + d + 12) h_rec (by { omega })
    (hg13 ▸ by { omega })
  have hs8 : i + d + 12 - g (i + d + 12 + 1) = i + 8 := by {
    change i + d + 12 - g (i + d + 13) = i + 8
    omega
  }
  rw [hs8] at hl12
  have hg8 : g (i + 8) = 6 := hl12.2.1.trans (by { omega })
  have hl7 := isVanEckFrom_pos_link g M_0 (i + 7) h_rec (by { omega }) (hg8 ▸ by { omega })
  have hsub7 : i + 7 - g (i + 7 + 1) = i + 1 := by {
    change i + 7 - g (i + 8) = i + 1
    omega
  }
  rw [hsub7] at hl7
  have hg7 : g (i + 7) = 3 := hl7.2.1.symm.trans h1
  rcases lt_trichotomy d 6 with hlt6 | rfl | hgt6
  · have hd5 : d = 5 := by { omega }
    subst hd5
    have hg7' : g (i + 7) = i + 6 - (i + 1) := isVanEckFrom_eq_gap_of_consec g M_0 (i + 1)
      (i + 6) h_rec (by { omega }) (by { omega }) (h1.trans hd1.symm)
      (fun k hk1 hk2 => hd1 ▸ hno_d k hk1 hk2)
    omega
  · rfl
  · exact False.elim (hno_d (i + 7) (by { omega }) (by { omega }) hg7)
}

/-- Post-`(1, 5)` Five-Step Clearance: `g i = 3 ∧ g (i + 1) = 3 ∧ g (i + 6) = 3` clears
all five indices `i + 7, i + 8, i + 9, i + 10, i + 11` of `3`. -/
lemma isVanEckFrom_stutter_five_clears_five_more (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (hi : M_0 ≤ i + 1)
    (h0 : g i = 3) (h1 : g (i + 1) = 3) (h6 : g (i + 6) = 3) :
    ∀ k, i + 6 < k → k ≤ i + 11 → g k ≠ 3 := by {
  have hc := isVanEckFrom_three_stutter_clears_four_steps g M_0 i h_rec hi h0 h1
    (h_no2 (i + 4) (by { omega }))
  have hno16 : ∀ k, i + 1 < k → k < i + 6 → g k ≠ 3 := fun k hk1 hk2 => by {
    rcases (by { omega } : k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5) with
      rfl | rfl | rfl | rfl
    · omega
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  }
  have hn7 : g (i + 7) ≠ 3 := fun e7 => by {
    have hd := (isVanEckFrom_consec_three_next_three_iff g M_0 (i + 1) (i + 6) h_rec
      (by { omega }) (by { omega }) h1 h6 hno16).mp e7
    omega
  }
  have hn8 : g (i + 8) ≠ 3 := isVanEckFrom_three_dist_ne_two g M_0 (i + 6) h_rec
    (by { omega }) (h_no2 (i + 9) (by { omega })) h6
  have hn9 : g (i + 9) ≠ 3 := fun e9 => isVanEckFrom_no_three_stutter_five_three g M_0 i h_rec hi
    (h_no2 (i + 4) (by { omega })) h0 h1 h6 e9
  have hn10 : g (i + 10) ≠ 3 := fun e10 =>
    hn9 (isVanEckFrom_no_consec_three_gap_four g M_0 (i + 6) h_rec (by { omega }) h6 e10)
  intro k hk1 hk2
  rcases (by { omega } : k = i + 7 ∨ k = i + 8 ∨ k = i + 9 ∨ k = i + 10 ∨ k = i + 11) with
    rfl | rfl | rfl | rfl | rfl
  · exact hn7
  · exact hn8
  · exact hn9
  · exact hn10
  · exact fun e11 => isVanEckFrom_no_consec_three_five_five g M_0 (i + 1) h_rec (by { omega })
      (h_no2 (i + 13) (by { omega })) h1 h6 e11 hno16 (fun m hm1 hm2 => by {
        rcases (by { omega } : m = i + 7 ∨ m = i + 8 ∨ m = i + 9 ∨ m = i + 10) with
          rfl | rfl | rfl | rfl
        · exact hn7
        · exact hn8
        · exact hn9
        · exact hn10
      })
}

/-- Case-free disjunctive specification of `threeWindowCap` for fast `omega` reasoning. -/
lemma threeWindowCap_spec (m : ℕ) :
    (m = 0 ∧ threeWindowCap m = 0) ∨
    (1 ≤ m ∧ m % 10 ≤ 1 ∧ threeWindowCap m = 3 * (m / 10) + 1) ∨
    (2 ≤ m % 10 ∧ m % 10 ≤ 4 ∧ threeWindowCap m = 3 * (m / 10) + 2) ∨
    (5 ≤ m % 10 ∧ threeWindowCap m = 3 * (m / 10) + 3) := by {
  unfold threeWindowCap
  by_cases h0 : m = 0
  · rw [if_pos h0]
    exact Or.inl ⟨h0, rfl⟩
  · rw [if_neg h0]
    by_cases h1 : m % 10 ≤ 1
    · rw [if_pos h1]
      exact Or.inr (Or.inl ⟨by { omega }, h1, rfl⟩)
    · rw [if_neg h1]
      by_cases h4 : m % 10 ≤ 4
      · rw [if_pos h4]
        exact Or.inr (Or.inr (Or.inl ⟨by { omega }, h4, rfl⟩))
      · rw [if_neg h4]
        exact Or.inr (Or.inr (Or.inr ⟨by { omega }, rfl⟩))
}

/-- Step and block-peeling arithmetic laws for `threeWindowCap`. -/
lemma threeWindowCap_bounds (L : ℕ) :
    (1 ≤ L → 1 ≤ threeWindowCap L) ∧ (2 ≤ L → 2 ≤ threeWindowCap L) ∧
    (5 ≤ L → 3 ≤ threeWindowCap L) ∧ (10 ≤ L → 4 ≤ threeWindowCap L) ∧
    (1 ≤ L → threeWindowCap (L - 1) ≤ threeWindowCap L) ∧
    (5 ≤ L → 1 + threeWindowCap (L - 5) ≤ threeWindowCap L) ∧
    (10 ≤ L → 3 + threeWindowCap (L - 10) ≤ threeWindowCap L) ∧
    (15 ≤ L → 4 + threeWindowCap (L - 15) ≤ threeWindowCap L) ∧
    10 * threeWindowCap L ≤ 3 * L + 15 := by {
  have s0 := threeWindowCap_spec L
  have s1 := threeWindowCap_spec (L - 1)
  have s5 := threeWindowCap_spec (L - 5)
  have s10 := threeWindowCap_spec (L - 10)
  have s15 := threeWindowCap_spec (L - 15)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
}

/-- One-step increment bounds for `threeWin`. -/
lemma threeWin_step (g : ℕ → ℕ) (a : ℕ) :
    threeWin g a 0 = 0 ∧
    (∀ m m', m' = m + 1 → threeWin g a m' ≤ threeWin g a m + 1) ∧
    (∀ m m', m' = m + 1 → g (a + m') ≠ 3 → threeWin g a m' ≤ threeWin g a m) := by {
  refine ⟨by { simp [threeWin] }, ?_, ?_⟩
  · intro m m' hm'
    subst hm'
    unfold threeWin
    have hsub : (Finset.Icc (a + 1) (a + (m + 1))).filter (fun n => g n = 3) ⊆
        insert (a + (m + 1)) ((Finset.Icc (a + 1) (a + m)).filter (fun n => g n = 3)) :=
      fun n hn => by {
        have hf := Finset.mem_filter.mp hn
        have hi := Finset.mem_Icc.mp hf.1
        by_cases heq : n = a + (m + 1)
        · rw [heq]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, by { omega }⟩, hf.2⟩))
      }
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · intro m m' hm' hg
    subst hm'
    refine Finset.card_le_card (fun n hn => ?_)
    have hf := Finset.mem_filter.mp hn
    have hi := Finset.mem_Icc.mp hf.1
    have hne : n ≠ a + (m + 1) := fun he => hg (he ▸ hf.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, by { omega }⟩, hf.2⟩
}

/-- Range-clearance, monotonicity, and interval-splitting laws for `threeWin`. -/
lemma threeWin_range (g : ℕ → ℕ) (a : ℕ) :
    (∀ M L, M ≤ L → (∀ n, a + M < n → n ≤ a + L → g n ≠ 3) → threeWin g a L ≤ threeWin g a M) ∧
    (∀ M L, M ≤ L → threeWin g a M ≤ threeWin g a L) ∧
    (∀ K L, K ≤ L → threeWin g a L ≤ threeWin g a K + threeWin g (a + K) (L - K)) := by {
  refine ⟨?_, ?_, ?_⟩
  · intro M L hML hcl
    refine Finset.card_le_card (fun n hn => ?_)
    have hf := Finset.mem_filter.mp hn
    have hi := Finset.mem_Icc.mp hf.1
    have hle : n ≤ a + M := by {
      by_contra hgt
      exact hcl n (by { omega }) hi.2 hf.2
    }
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, hle⟩, hf.2⟩
  · intro M L hML
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by { omega })))
  · intro K L hKL
    have hsub : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 3) ⊆
        (Finset.Icc (a + 1) (a + K)).filter (fun n => g n = 3) ∪
          (Finset.Icc (a + K + 1) (a + K + (L - K))).filter (fun n => g n = 3) := fun x hx => by {
      have hf := Finset.mem_filter.mp hx
      have hi := Finset.mem_Icc.mp hf.1
      by_cases hxK : x ≤ a + K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, hxK⟩, hf.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hf.2⟩)
    }
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
}

/-- Helper: after two cleared predecessors `a + 5` and `a + 6`, `threeWin g a 7 ≤ 2` upgrades to
`threeWin g a 10 ≤ 3`. -/
lemma threeWin_tail_eight_to_ten (g : ℕ → ℕ) (M_0 a : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a) (hc5 : g (a + 5) ≠ 3) (hc6 : g (a + 6) ≠ 3)
    (hw7 : threeWin g a 7 ≤ 2) : threeWin g a 10 ≤ 3 := by {
  have hst := threeWin_step g a
  have h89 : ¬ (g (a + 8) = 3 ∧ g (a + 9) = 3) := fun ⟨e8, e9⟩ =>
    hc5 (isVanEckFrom_three_stutter_forces_prev_three g M_0 (a + 8) h_rec (by { omega }) e8 e9).2.1
  have h910 : ¬ (g (a + 9) = 3 ∧ g (a + 10) = 3) := fun ⟨e9, e10⟩ =>
    hc6 (isVanEckFrom_three_stutter_forces_prev_three g M_0 (a + 9) h_rec (by { omega }) e9 e10).2.1
  have h810 : ¬ (g (a + 8) = 3 ∧ g (a + 10) = 3) := fun ⟨e8, e10⟩ =>
    isVanEckFrom_three_dist_ne_two g M_0 (a + 8) h_rec (by { omega })
      (h_no2 (a + 11) (by { omega })) e8 e10
  by_cases hg8 : g (a + 8) = 3
  · have s8 := hst.2.1 7 8 rfl
    have s9 := hst.2.2 8 9 rfl (fun e9 => h89 ⟨hg8, e9⟩)
    have s10 := hst.2.2 9 10 rfl (fun e10 => h810 ⟨hg8, e10⟩)
    omega
  · have s8 := hst.2.2 7 8 rfl hg8
    by_cases hg9 : g (a + 9) = 3
    · have s9 := hst.2.1 8 9 rfl
      have s10 := hst.2.2 9 10 rfl (fun e10 => h910 ⟨hg9, e10⟩)
      omega
    · have s9 := hst.2.2 8 9 rfl hg9
      have s10 := hst.2.1 9 10 rfl
      omega
}

/-- Initial `(3, 3)` stutter bound at `L = 1`, `L = 6` (`≤ 2`), and `L = 10` (`≤ 3`). -/
lemma threeWin_initial_stutter_ten (g : ℕ → ℕ) (M_0 a : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a) (h1 : g (a + 1) = 3) (h2 : g (a + 2) = 3) :
    threeWin g a 1 ≤ 1 ∧ threeWin g a 6 ≤ 2 ∧ threeWin g a 10 ≤ 3 := by {
  have hc : g (a + 3) = 1 ∧ g (a + 4) ≠ 3 ∧ g (a + 5) ≠ 3 ∧ g (a + 6) ≠ 3 :=
    isVanEckFrom_three_stutter_clears_four_steps g M_0 (a + 1) h_rec (by { omega }) h1 h2
      (h_no2 (a + 5) (by { omega }))
  have hst := threeWin_step g a
  have hr := threeWin_range g a
  have hw1 : threeWin g a 1 ≤ 1 := by {
    have s := hst.2.1 0 1 rfl
    rw [hst.1] at s
    exact s
  }
  have hw6 : threeWin g a 6 ≤ 2 := le_trans (hr.1 2 6 (by { omega }) (fun n hn1 hn2 => by {
    rcases (by { omega } : n = a + 3 ∨ n = a + 4 ∨ n = a + 5 ∨ n = a + 6) with rfl | rfl | rfl | rfl
    · omega
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  })) (le_trans (hst.2.1 1 2 rfl) (by { omega }))
  refine ⟨hw1, hw6, ?_⟩
  by_cases hg7 : g (a + 7) = 3
  · have hc5 := isVanEckFrom_stutter_five_clears_five_more g M_0 (a + 1) h_rec h_no2
      (by { omega }) h1 h2 hg7
    exact le_trans (hr.1 7 10 (by { omega }) (fun n hn1 hn2 => hc5 n (by { omega }) (by { omega })))
      (le_trans (hst.2.1 6 7 rfl) (by { omega }))
  · exact threeWin_tail_eight_to_ten g M_0 a h_rec h_no2 ha hc.2.2.1 hc.2.2.2
      (le_trans (hst.2.2 6 7 rfl hg7) hw6)
}

/-- Prefix bounds when `(g (a + 1), g (a + 2), g (a + 4)) = (3, ≠ 3, 3)`. -/
lemma threeWin_gap_three_prefix (g : ℕ → ℕ) (M_0 a : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a)
    (h1 : g (a + 1) = 3) (h2 : g (a + 2) ≠ 3) (hg4 : g (a + 4) = 3) :
    threeWin g a 1 ≤ 1 ∧ threeWin g a 4 ≤ 2 ∧ threeWin g a 9 ≤ 3 ∧
    (g (a + 10) = 3 → threeWin g a 15 ≤ 4) ∧ (g (a + 10) ≠ 3 → threeWin g a 10 ≤ 3) := by {
  have hst := threeWin_step g a
  have hr := threeWin_range g a
  have hn3 : g (a + 3) ≠ 3 := isVanEckFrom_three_dist_ne_two g M_0 (a + 1) h_rec (by { omega })
    (h_no2 (a + 4) (by { omega })) h1
  have hg5 : g (a + 5) = 3 := (isVanEckFrom_consec_three_next_three_iff g M_0 (a + 1) (a + 4)
    h_rec (by { omega }) (by { omega }) h1 hg4 (fun k hk1 hk2 => by {
      rcases (by { omega } : k = a + 2 ∨ k = a + 3) with rfl | rfl
      · exact h2
      · exact hn3
    })).mpr (by { omega })
  have hc4 : g (a + 6) = 1 ∧ g (a + 7) ≠ 3 ∧ g (a + 8) ≠ 3 ∧ g (a + 9) ≠ 3 :=
    isVanEckFrom_three_stutter_clears_four_steps g M_0 (a + 4) h_rec (by { omega }) hg4 hg5
      (h_no2 (a + 8) (by { omega }))
  have hw1 : threeWin g a 1 ≤ 1 := by {
    have s := hst.2.1 0 1 rfl
    rw [hst.1] at s
    exact s
  }
  have hw3 : threeWin g a 3 ≤ 1 := le_trans (hst.2.2 2 3 rfl hn3)
    (le_trans (hst.2.2 1 2 rfl h2) hw1)
  have hw4 : threeWin g a 4 ≤ 2 := le_trans (hst.2.1 3 4 rfl) (by { omega })
  have hw5 : threeWin g a 5 ≤ 3 := le_trans (hst.2.1 4 5 rfl) (by { omega })
  have hw9 : threeWin g a 9 ≤ 3 := le_trans (hr.1 5 9 (by { omega }) (fun n hn1 hn2 => by {
    rcases (by { omega } : n = a + 6 ∨ n = a + 7 ∨ n = a + 8 ∨ n = a + 9) with rfl | rfl | rfl | rfl
    · omega
    · exact hc4.2.1
    · exact hc4.2.2.1
    · exact hc4.2.2.2
  })) hw5
  refine ⟨hw1, hw4, hw9, fun hg10 => ?_, fun hg10 => le_trans (hst.2.2 9 10 rfl hg10) hw9⟩
  have hc10 := isVanEckFrom_stutter_five_clears_five_more g M_0 (a + 4) h_rec h_no2
    (by { omega }) hg4 hg5 hg10
  exact le_trans (hr.1 10 15 (by { omega }) (fun n hn1 hn2 => hc10 n (by { omega }) (by { omega })))
    (le_trans (hst.2.1 9 10 rfl) (by { omega }))
}

/-- Inductive step when `(g (a + 1), g (a + 2), g (a + 4)) = (3, ≠ 3, ≠ 3)`. -/
lemma threeWin_long_gap_step (g : ℕ → ℕ) (M_0 a L : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a) (hL1 : 1 ≤ L)
    (h1 : g (a + 1) = 3) (h2 : g (a + 2) ≠ 3) (hg4 : g (a + 4) ≠ 3)
    (ih : ∀ m < L, ∀ b, M_0 ≤ b → threeWin g b m ≤ threeWindowCap m) :
    threeWin g a L ≤ threeWindowCap L := by {
  have hst := threeWin_step g a
  have hr := threeWin_range g a
  have hb := threeWindowCap_bounds L
  have hn3 : g (a + 3) ≠ 3 := isVanEckFrom_three_dist_ne_two g M_0 (a + 1) h_rec (by { omega })
    (h_no2 (a + 4) (by { omega })) h1
  have hn5 : g (a + 5) ≠ 3 := fun e5 =>
    hg4 (isVanEckFrom_no_consec_three_gap_four g M_0 (a + 1) h_rec (by { omega }) h1 e5)
  have hw1 : threeWin g a 1 ≤ 1 := by {
    have s := hst.2.1 0 1 rfl
    rw [hst.1] at s
    exact s
  }
  have hw5 : threeWin g a 5 ≤ 1 := le_trans (hr.1 1 5 (by { omega }) (fun n hn1 hn2 => by {
    rcases (by { omega } : n = a + 2 ∨ n = a + 3 ∨ n = a + 4 ∨ n = a + 5) with rfl | rfl | rfl | rfl
    · exact h2
    · exact hn3
    · exact hg4
    · exact hn5
  })) hw1
  by_cases hL5 : L ≤ 5
  · have hm := hr.2.1 L 5 hL5
    omega
  · have hsp := hr.2.2 5 L (by { omega })
    have hih := ih (L - 5) (by { omega }) (a + 5) (by { omega })
    omega
}

/-- Inductive step when `g (a + 1) = 3` and `g (a + 2) ≠ 3`. -/
lemma threeWin_nonstutter_step (g : ℕ → ℕ) (M_0 a L : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a) (hL1 : 1 ≤ L)
    (h1 : g (a + 1) = 3) (h2 : g (a + 2) ≠ 3)
    (ih : ∀ m < L, ∀ b, M_0 ≤ b → threeWin g b m ≤ threeWindowCap m) :
    threeWin g a L ≤ threeWindowCap L := by {
  by_cases hg4 : g (a + 4) = 3
  · have hr := threeWin_range g a
    have hb := threeWindowCap_bounds L
    have hp := threeWin_gap_three_prefix g M_0 a h_rec h_no2 ha h1 h2 hg4
    by_cases hL9 : L ≤ 9
    · by_cases hLe1 : L = 1
      · subst hLe1
        omega
      · by_cases hLe4 : L ≤ 4
        · have hm := hr.2.1 L 4 hLe4
          omega
        · have hm := hr.2.1 L 9 hL9
          omega
    · by_cases hg10 : g (a + 10) = 3
      · have hw15 := hp.2.2.2.1 hg10
        by_cases hL15 : L ≤ 15
        · have hm := hr.2.1 L 15 hL15
          omega
        · have hsp := hr.2.2 15 L (by { omega })
          have hih := ih (L - 15) (by { omega }) (a + 15) (by { omega })
          omega
      · have hw10 := hp.2.2.2.2 hg10
        have hsp := hr.2.2 10 L (by { omega })
        have hih := ih (L - 10) (by { omega }) (a + 10) (by { omega })
        omega
  · exact threeWin_long_gap_step g M_0 a L h_rec h_no2 ha hL1 h1 h2 hg4 ih
}

/-- Sharp Window `3`-Count Theorem: for every post-cut window `[a + 1, a + L]` (`M_0 ≤ a`) of a
`2`-free `IsVanEckFrom` sequence, `#3s ≤ threeWindowCap L`. -/
theorem isVanEckFrom_threes_sharp_window_cap (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 3)).card ≤ threeWindowCap L := by {
  change threeWin g a L ≤ threeWindowCap L
  induction L using Nat.strong_induction_on generalizing a with
  | h L ih =>
    have hst := threeWin_step g a
    have hr := threeWin_range g a
    have hb := threeWindowCap_bounds L
    by_cases hL0 : L = 0
    · subst hL0
      simp [threeWin, threeWindowCap]
    · by_cases h1 : g (a + 1) = 3
      · by_cases h2 : g (a + 2) = 3
        · have hten := threeWin_initial_stutter_ten g M_0 a h_rec h_no2 ha h1 h2
          by_cases hL10 : L ≤ 10
          · by_cases hLe1 : L = 1
            · subst hLe1
              omega
            · by_cases hLe4 : L ≤ 4
              · have hm := hr.2.1 L 6 (by { omega })
                omega
              · have hm := hr.2.1 L 10 hL10
                omega
          · have hsp := hr.2.2 10 L (by { omega })
            have hih := ih (L - 10) (by { omega }) (a + 10) (by { omega })
            omega
        · exact threeWin_nonstutter_step g M_0 a L h_rec h_no2 ha (by { omega }) h1 h2
            (fun m hm b hMb => ih m hm b hMb)
      · have hsp := hr.2.2 1 L (by { omega })
        have hw1 : threeWin g a 1 ≤ 0 := by {
          have s := hst.2.2 0 1 rfl h1
          rw [hst.1] at s
          exact s
        }
        have hih := ih (L - 1) (by { omega }) (a + 1) (by { omega })
        omega
}

/-- Sharp `3/10` Linear Window `3`-Density Theorem: for every `a ≥ M_0` and `L : ℕ`,
`10 * #{n ∈ [a + 1, a + L] : g n = 3} ≤ 3 * L + 15` (tight with equality at `L = 5, 15, 25`). -/
theorem isVanEckFrom_threes_three_tenths_window_bound (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 ≤ a) :
    10 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 3)).card ≤ 3 * L + 15 := by {
  have hc := isVanEckFrom_threes_sharp_window_cap g M_0 a L h_rec h_no2 ha
  have hb := (threeWindowCap_bounds L).2.2.2.2.2.2.2.2
  omega
}

/-- Specialization of the sharp `3`-density bounds directly to `vanEckNthTerm` in any `2`-free
tail (`∀ m > N_0, vanEckNthTerm m ≠ 2`, `N_0 ≤ a`). -/
theorem no_twos_threes_sharp_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : N_0 ≤ a) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 3)).card ≤
      threeWindowCap L ∧
    10 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 3)).card ≤
      3 * L + 15 := by {
  exact ⟨isVanEckFrom_threes_sharp_window_cap vanEckNthTerm N_0 a L
      (vanEckNthTerm_isVanEckFrom N_0) h_no_twos ha,
    isVanEckFrom_threes_three_tenths_window_bound vanEckNthTerm N_0 a L
      (vanEckNthTerm_isVanEckFrom N_0) h_no_twos ha⟩
}

end R02Sub06
