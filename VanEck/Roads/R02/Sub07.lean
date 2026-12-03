/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.07: Sharp Window Density & Return Spacing of `4`s in `2`-Free Tails.
Proves consecutive `4`-return laws (step-2 ban, step-5 shielding, step-3 `3`-emission, `(4, 4)`
9-value exclusion & clearance, `(1, 3, 4, 1, 3)` resonance `→ 2`), sharp spans `S(3..7) =
4, 8, 9, 13, 16`, and `8 * #{n ∈ [a + 1, a + L] : g n = 4} ≤ 3 * L + 10` (tight at `L = 2, 10`).
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub07

/-- Step-2 `4`-ban & Step-5 `4`-shielding (`g q = 4 ∧ g (q + 5) = 4 → g (q + 4) = 4`). -/
theorem isVanEckFrom_four_dist_ne_two_and_five_shield (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    (∀ q_1 q_2, (∀ j > M_0, g j ≠ 2) → M_0 ≤ q_1 → q_1 < q_2 →
      g q_1 = 4 → g q_2 = 4 → q_2 - q_1 ≠ 2) ∧
    (∀ q, M_0 ≤ q + 4 → g q = 4 → g (q + 5) = 4 → g (q + 4) = 4) := by {
  constructor
  · intro q_1 q_2 h_no2 _ hlt h1 h2 hd2
    have hq2 : q_2 = q_1 + 2 := by { omega }
    rw [hq2] at h2
    exact no_step_two_repeat_from g M_0 q_1 h_rec (h_no2 (q_1 + 3) (by { omega }))
      (by { omega }) (by { omega }) (h1.trans h2.symm)
  · intro q hq h0 h5
    have hs : q + 4 + 1 = q + 5 := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (q + 4) h_rec hq
      (Eq.mp (congrArg (0 < g ·) hs.symm) (by { omega } : 0 < g (q + 5)))
    rw [hs] at hl
    exact (hl.2.1.symm.trans (congrArg g (by { omega } : q + 4 - g (q + 5) = q))).trans h0
}

/-- Consecutive `4`s `q_1 < q_2` (`M_0 ≤ q_1`) satisfy `g (q_2 + 1) = 4 ↔ q_2 - q_1 = 4`
and never have gap `5` (`q_2 - q_1 ≠ 5`). -/
theorem isVanEckFrom_consec_four_gap_laws (g : ℕ → ℕ) (M_0 q_1 q_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hq1 : M_0 ≤ q_1) (hlt : q_1 < q_2)
    (h1 : g q_1 = 4) (h2 : g q_2 = 4) (hno : ∀ k, q_1 < k → k < q_2 → g k ≠ 4) :
    (g (q_2 + 1) = 4 ↔ q_2 - q_1 = 4) ∧ q_2 - q_1 ≠ 5 := by {
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 q_1 q_2 h_rec (by { omega }) hlt
    (h1.trans h2.symm) (fun k hk1 hk2 => h2 ▸ hno k hk1 hk2)
  refine ⟨by { omega }, fun hd5 => ?_⟩
  have hq2 : q_2 = q_1 + 5 := by { omega }
  rw [hq2] at h2
  exact hno (q_1 + 4) (by { omega }) (by { omega })
    ((isVanEckFrom_four_dist_ne_two_and_five_shield g M_0 h_rec).2 q_1 (by { omega }) h1 h2)
}

/-- Post-Anchor `(4, 4)` Nine-Value Exclusion: `g i = 4 ∧ g (i + 1) = 4` (`M_0 + 10 ≤ i`,
`g (i + 3) ≠ 2`, `∃ r < i + 2, g r = 1`) forces `g (i + 2) = 1` and
`g (i + 3) ∉ {0, 1, 2, 4, 5, 6, 7, 9, 11}`. -/
theorem isVanEckFrom_four_stutter_nine_forbidden (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 10 ≤ i) (h40 : g i = 4) (h41 : g (i + 1) = 4)
    (h_no2 : g (i + 3) ≠ 2) (h_seen1 : ∃ r < i + 2, g r = 1) :
    g (i + 2) = 1 ∧ (g (i + 3) = 3 ∨ g (i + 3) = 8 ∨ g (i + 3) = 10 ∨ 12 ≤ g (i + 3)) := by {
  have hm := isVanEckFrom_stutter_next_forbidden_master g M_0 i h_rec
    (by { omega }) (by { omega }) (h40.trans h41.symm)
  rcases h_seen1 with ⟨r, hr_lt, hr1⟩
  have hpos : 0 < g (i + 2 + 1) := (isVanEckFrom_pos_iff_seen g M_0 (i + 2) h_rec
    (by { omega })).mpr ⟨r, hr_lt, hr1.trans hm.1.symm⟩
  have hi3 : i + 2 + 1 = i + 3 := by { omega }
  rw [hi3] at hpos
  exact ⟨hm.1, by { omega }⟩
}

/-- Unconditional Step-3 `4`-Return (`(4, X, Y, 4)`): `g i = 4 ∧ g (i + 3) = 4` (`M_0 + 6 ≤ i`)
clears `4` from `{i + 1, i + 2}` and emits `g (i + 4) = 3`. -/
theorem isVanEckFrom_four_step_three_emits_three (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 6 ≤ i) (h0 : g i = 4) (h3 : g (i + 3) = 4) :
    g (i + 1) ≠ 4 ∧ g (i + 2) ≠ 4 ∧ g (i + 4) = 3 := by {
  have hne1 : g (i + 1) ≠ 4 := fun he1 =>
    absurd h3 (h0 ▸ isVanEckFrom_stutter_step3_ne_self g M_0 i h_rec
      (by { omega }) (by { omega }) (h0.trans he1.symm))
  have hne2 : g (i + 2) ≠ 4 := fun he2 => absurd
    ((isVanEckFrom_add_three_eq_two_iff g M_0 i h_rec (by { omega }) (by { omega })).mpr
      (h0.trans he2.symm)) (by { omega })
  have hg4 := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 3) h_rec (by { omega }) (by { omega })
    (h0.trans h3.symm) (fun k hk1 hk2 => by {
      rw [h3]
      rcases (by { omega } : k = i + 1 ∨ k = i + 2) with rfl | rfl
      · exact hne1
      · exact hne2
    })
  exact ⟨hne1, hne2, Eq.trans (congrArg g (by { omega } : i + 4 = i + 3 + 1))
    (hg4.trans (by { omega }))⟩
}

/-- Unconditional `(4, 4)` Clearance & Predecessor Law: `g i = 4 ∧ g (i + 1) = 4` (`M_0 + 6 ≤ i`)
forces `g (i - 4) = 4` (`(i - 4, i)` `4`-free), clears `4` at `{i + 2, i + 3, i + 5, i + 6}`,
and forces `g (i + 5) = 3 ∧ g (i + 7) ≠ 4` if `g (i + 4) = 4`. -/
theorem isVanEckFrom_four_stutter_clearance (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 6 ≤ i) (h40 : g i = 4) (h41 : g (i + 1) = 4) :
    g (i - 4) = 4 ∧ (∀ k, i - 4 < k → k < i → g k ≠ 4) ∧
      g (i + 2) = 1 ∧ g (i + 3) ≠ 4 ∧ g (i + 5) ≠ 4 ∧ g (i + 6) ≠ 4 ∧
      (g (i + 4) = 4 → g (i + 5) = 3 ∧ g (i + 7) ≠ 4) := by {
  have hl0 := isVanEckFrom_pos_link g M_0 i h_rec (by { omega }) (by { omega })
  rw [h41, h40] at hl0
  have hz2 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) (h40.trans h41.symm)
  have hne3 := isVanEckFrom_stutter_step3_ne_self g M_0 i h_rec
    (by { omega }) (by { omega }) (h40.trans h41.symm)
  have hbr : g (i + 4) = 4 → g (i + 5) = 3 ∧ g (i + 7) ≠ 4 := fun h44 => by {
    have he3 := isVanEckFrom_four_step_three_emits_three g M_0 (i + 1) h_rec (by { omega }) h41
      (Eq.trans (congrArg g (by { omega })) h44)
    have hg5 : g (i + 5) = 3 := Eq.trans (congrArg g (by { omega })) he3.2.2
    refine ⟨hg5, fun h47 => ?_⟩
    have hs7 : i + 6 + 1 = i + 7 := by { omega }
    have hl6 := isVanEckFrom_pos_link g M_0 (i + 6) h_rec (by { omega })
      (Eq.mp (congrArg (0 < g ·) hs7.symm) (by { omega } : 0 < g (i + 7)))
    rw [hs7] at hl6
    have hg6 : g (i + 6) = 1 := hl6.2.1.symm.trans
      ((congrArg g (by { omega } : i + 6 - g (i + 7) = i + 2)).trans hz2)
    have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 4) h_rec (by { omega })).mp
      (Eq.trans (congrArg g (by { omega } : i + 4 + 2 = i + 6)) hg6)
    have hs5 : i + 4 + 1 = i + 5 := by { omega }
    rw [hs5] at hcon
    omega
  }
  have hsh := (isVanEckFrom_four_dist_ne_two_and_five_shield g M_0 h_rec).2
  have hne5 : g (i + 5) ≠ 4 := fun h45 =>
    absurd (hbr (hsh i (by { omega }) h40 h45)).1 (by { omega })
  have hne6 : g (i + 6) ≠ 4 := fun h46 =>
    hne5 (Eq.trans (congrArg g (by { omega })) (hsh (i + 1) (by { omega }) h41
      (Eq.trans (congrArg g (by { omega })) h46)))
  exact ⟨hl0.2.1, hl0.2.2, hz2, by { omega }, hne5, hne6, hbr⟩
}

/-- Sharp 3-`4` Span (`S(3) = 4`) & Unique Equality Characterization (`q_2 = q_1 + 1`). -/
theorem isVanEckFrom_three_fours_span_ge_four (g : ℕ → ℕ) (M_0 q_1 q_2 q_3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (hq1 : M_0 + 6 ≤ q_1)
    (hlt12 : q_1 < q_2) (hlt23 : q_2 < q_3)
    (h1 : g q_1 = 4) (h2 : g q_2 = 4) (h3 : g q_3 = 4) :
    4 ≤ q_3 - q_1 ∧ (q_3 - q_1 = 4 → q_2 = q_1 + 1) := by {
  have hd := (isVanEckFrom_four_dist_ne_two_and_five_shield g M_0 h_rec).1
  have hd1 := hd q_1 q_2 h_no2 (by { omega }) hlt12 h1 h2
  have hd2 := hd q_2 q_3 h_no2 (by { omega }) hlt23 h2 h3
  have hno11 : ¬ (q_2 = q_1 + 1 ∧ q_3 = q_1 + 2) := fun ⟨e1, e2⟩ =>
    absurd (e2 ▸ h3) (by {
      have hz := isVanEckFrom_consec_eq_emits_one g M_0 q_1 h_rec (by { omega })
        (h1.trans (e1 ▸ h2).symm)
      omega
    })
  refine ⟨by { omega }, fun _ => ?_⟩
  by_contra hne
  have hq3 : q_3 = q_2 + 1 := by { omega }
  rw [hq3] at h3
  exact (isVanEckFrom_four_stutter_clearance g M_0 q_2 h_rec (by { omega }) h2 h3).2.1
    q_1 (by { omega }) (by { omega }) h1
}

/-- Sharp 4-`4` Span (`S(4) = 8`): any four `4`s `q_1 < q_2 < q_3 < q_4` (`M_0 + 6 ≤ q_1`)
satisfy `8 ≤ q_4 - q_1`. -/
theorem isVanEckFrom_four_fours_span_ge_eight (g : ℕ → ℕ) (M_0 q_1 q_2 q_3 q_4 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (hq1 : M_0 + 6 ≤ q_1)
    (hlt12 : q_1 < q_2) (hlt23 : q_2 < q_3) (hlt34 : q_3 < q_4)
    (h1 : g q_1 = 4) (h2 : g q_2 = 4) (h3 : g q_3 = 4) (h4 : g q_4 = 4) :
    8 ≤ q_4 - q_1 := by {
  have hs13 := isVanEckFrom_three_fours_span_ge_four g M_0 q_1 q_2 q_3 h_rec h_no2
    hq1 hlt12 hlt23 h1 h2 h3
  have hd := (isVanEckFrom_four_dist_ne_two_and_five_shield g M_0 h_rec).1
  have hd1 := hd q_1 q_2 h_no2 (by { omega }) hlt12 h1 h2
  have hd3 := hd q_3 q_4 h_no2 (by { omega }) hlt34 h3 h4
  by_contra hlt8
  by_cases hq4 : q_4 = q_3 + 1
  · rw [hq4] at h4
    have hc3 := isVanEckFrom_four_stutter_clearance g M_0 q_3 h_rec (by { omega }) h3 h4
    have hq2_le : q_2 ≤ q_3 - 4 := by {
      by_contra hgt
      exact hc3.2.1 q_2 (by { omega }) hlt23 h2
    }
    have hq2_eq : q_2 = q_1 + 1 := by { omega }
    rw [hq2_eq] at h2
    have hc1 := isVanEckFrom_four_stutter_clearance g M_0 q_1 h_rec hq1 h1 h2
    rcases (by { omega } : q_3 = q_1 + 5 ∨ q_3 = q_1 + 6) with rfl | rfl
    · exact hc1.2.2.2.2.1 h3
    · exact hc1.2.2.2.2.2.1 h3
  · have hq2_eq : q_2 = q_1 + 1 := hs13.2 (by { omega })
    have hq3_eq : q_3 = q_1 + 4 := by { omega }
    have hq4_eq : q_4 = q_1 + 7 := by { omega }
    rw [hq2_eq] at h2
    rw [hq3_eq] at h3
    rw [hq4_eq] at h4
    exact ((isVanEckFrom_four_stutter_clearance g M_0 q_1 h_rec hq1 h1 h2).2.2.2.2.2.2 h3).2 h4
}

/-- Helper: six `4`s at `(i, i + 1, i + 4, i + 8, i + 9, i + 12)` (`M_0 + 6 ≤ i`) force
`g (i + 5) = 3`, `g (i + 7) = 8`, `g (i + 10) = 1`, and `g (i + 11) = 8`. -/
lemma periodic_four_block_forces_eight (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 6 ≤ i) (h0 : g i = 4) (h1 : g (i + 1) = 4) (h4 : g (i + 4) = 4)
    (h8 : g (i + 8) = 4) (h9 : g (i + 9) = 4) (h12 : g (i + 12) = 4) :
    g (i + 5) = 3 ∧ g (i + 7) = 8 ∧ g (i + 10) = 1 ∧ g (i + 11) = 8 := by {
  have hc0 := isVanEckFrom_four_stutter_clearance g M_0 i h_rec hi h0 h1
  have hg5 : g (i + 5) = 3 := (hc0.2.2.2.2.2.2 h4).1
  have hne6 : g (i + 6) ≠ 1 := fun e1 => by {
    have hc := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 4) h_rec (by { omega })).mp
      (Eq.trans (congrArg g (by { omega } : i + 4 + 2 = i + 6)) e1)
    have hs5 : i + 4 + 1 = i + 5 := by { omega }
    rw [hs5] at hc
    omega
  }
  have hs8 : i + 7 + 1 = i + 8 := by { omega }
  have hl7 := isVanEckFrom_pos_link g M_0 (i + 7) h_rec (by { omega })
    (Eq.mp (congrArg (0 < g ·) hs8.symm) (by { omega } : 0 < g (i + 8)))
  rw [hs8] at hl7
  have hg7_eq : g (i + 7) = g (i + 3) :=
    hl7.2.1.symm.trans (congrArg g (by { omega } : i + 7 - g (i + 8) = i + 3))
  have hg10 : g (i + 10) = 1 := Eq.trans (congrArg g (by { omega } : i + 10 = i + 8 + 2))
    (isVanEckFrom_consec_eq_emits_one g M_0 (i + 8) h_rec (by { omega })
      (h8.trans ((congrArg g (by { omega } : i + 8 + 1 = i + 9)).trans h9).symm))
  have hne3 : g (i + 3) ≠ 1 := isVanEckFrom_stutter_step3_ne_one g M_0 i h_rec
    (by { omega }) (by { omega }) (h0.trans h1.symm)
  have hc11 := isVanEckFrom_eq_gap_of_consec g M_0 (i + 2) (i + 10) h_rec
    (by { omega }) (by { omega }) (hc0.2.2.1.trans hg10.symm) (fun k hk1 hk2 hk_eq => by {
      have hk : g k = 1 := hk_eq.trans hg10
      have n3 : k ≠ i + 3 := fun e => hne3 ((congrArg g e).symm.trans hk)
      have n4 : k ≠ i + 4 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have n5 : k ≠ i + 5 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have n6 : k ≠ i + 6 := fun e => hne6 ((congrArg g e).symm.trans hk)
      have n7 : k ≠ i + 7 := fun e => hne3 (hg7_eq.symm.trans ((congrArg g e).symm.trans hk))
      have n8 : k ≠ i + 8 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have hk9 : k = i + 9 := by { omega }
      rw [hk9] at hk
      omega
    })
  have hg11 : g (i + 11) = 8 := Eq.trans (congrArg g (by { omega } : i + 11 = i + 10 + 1))
    (hc11.trans (by { omega }))
  have hs12 : i + 11 + 1 = i + 12 := by { omega }
  have hl11 := isVanEckFrom_pos_link g M_0 (i + 11) h_rec (by { omega })
    (Eq.mp (congrArg (0 < g ·) hs12.symm) (by { omega } : 0 < g (i + 12)))
  rw [hs12] at hl11
  exact ⟨hg5, (congrArg g (by { omega } : i + 7 = i + 11 - g (i + 12))).trans
    (hl11.2.1.trans hg11), hg10, hg11⟩
}

/-- Unconditional `(1, 3, 4, 1, 3)` Resonance: six `4`s at `(i, i+1, i+4, i+8, i+9, i+12)`
(`M_0 + 8 ≤ i`) force `(3, 8, 3)` at `(i + 13, i + 14, i + 15)` and emit `g (i + 16) = 2`! -/
theorem isVanEckFrom_periodic_four_cycle_emits_two (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 8 ≤ i)
    (h0 : g i = 4) (h1 : g (i + 1) = 4) (h4 : g (i + 4) = 4)
    (h8 : g (i + 8) = 4) (h9 : g (i + 9) = 4) (h12 : g (i + 12) = 4) :
    g (i + 16) = 2 := by {
  rcases periodic_four_block_forces_eight g M_0 i h_rec (by { omega }) h0 h1 h4 h8 h9 h12 with
    ⟨hg5, hg7, hg10, hg11⟩
  have hg13 : g (i + 13) = 3 := Eq.trans (congrArg g (by { omega } : i + 13 = i + 9 + 4))
    (isVanEckFrom_four_step_three_emits_three g M_0 (i + 9) h_rec (by { omega }) h9
      (Eq.trans (congrArg g (by { omega } : i + 9 + 3 = i + 12)) h12)).2.2
  have hs7 : i + 6 + 1 = i + 7 := by { omega }
  have hl6 := isVanEckFrom_pos_link g M_0 (i + 6) h_rec (by { omega })
    (Eq.mp (congrArg (0 < g ·) hs7.symm) (by { omega } : 0 < g (i + 7)))
  rw [hs7, hg7] at hl6
  have hne6 : g (i + 6) ≠ 3 := fun e3 =>
    hl6.2.2 (i + 5) (by { omega }) (by { omega }) (hg5.trans e3.symm)
  have hc14 := isVanEckFrom_eq_gap_of_consec g M_0 (i + 5) (i + 13) h_rec
    (by { omega }) (by { omega }) (hg5.trans hg13.symm) (fun k hk1 hk2 hk_eq => by {
      have hk : g k = 3 := hk_eq.trans hg13
      have n6 : k ≠ i + 6 := fun e => hne6 ((congrArg g e).symm.trans hk)
      have n7 : k ≠ i + 7 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have n8 : k ≠ i + 8 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have n9 : k ≠ i + 9 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have n10 : k ≠ i + 10 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have n11 : k ≠ i + 11 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have hk12 : k = i + 12 := by { omega }
      rw [hk12] at hk
      omega
    })
  have hg14 : g (i + 14) = 8 := Eq.trans (congrArg g (by { omega } : i + 14 = i + 13 + 1))
    (hc14.trans (by { omega }))
  have hc15 := isVanEckFrom_eq_gap_of_consec g M_0 (i + 11) (i + 14) h_rec
    (by { omega }) (by { omega }) (hg11.trans hg14.symm) (fun k hk1 hk2 hk_eq => by {
      have hk : g k = 8 := hk_eq.trans hg14
      have n12 : k ≠ i + 12 := fun e => absurd ((congrArg g e).symm.trans hk) (by { omega })
      have hk13 : k = i + 13 := by { omega }
      rw [hk13] at hk
      omega
    })
  have hg15 : g (i + 15) = 3 := Eq.trans (congrArg g (by { omega } : i + 15 = i + 14 + 1))
    (hc15.trans (by { omega }))
  exact Eq.trans (congrArg g (by { omega } : i + 16 = i + 13 + 3))
    (isVanEckFrom_eq_two_of_step_two_ne g M_0 (i + 13) h_rec (by { omega })
      (hg13.trans (hg15.symm.trans (congrArg g (by { omega } : i + 15 = i + 13 + 2))))
      (Eq.mp (congrArg (· ≠ g (i + 13)) (congrArg g (by { omega } : i + 14 = i + 13 + 1)))
        (by { omega } : g (i + 14) ≠ g (i + 13))))
}

/-- Sharp Higher-Span Theorem (`S(5) = 9`, `S(6) = 13`, `S(7) = 16`). -/
theorem isVanEckFrom_five_six_seven_fours_spans (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) :
    (∀ q_1 q_2 q_3 q_4 q_5, M_0 + 6 ≤ q_1 → q_1 < q_2 → q_2 < q_3 → q_3 < q_4 → q_4 < q_5 →
      g q_1 = 4 → g q_2 = 4 → g q_3 = 4 → g q_4 = 4 → g q_5 = 4 → 9 ≤ q_5 - q_1) ∧
    (∀ q_1 q_2 q_3 q_4 q_5 q_6, M_0 + 8 ≤ q_1 → q_1 < q_2 → q_2 < q_3 → q_3 < q_4 →
      q_4 < q_5 → q_5 < q_6 → g q_1 = 4 → g q_2 = 4 → g q_3 = 4 → g q_4 = 4 →
      g q_5 = 4 → g q_6 = 4 → 13 ≤ q_6 - q_1) ∧
    (∀ q_1 q_2 q_3 q_4 q_5 q_6 q_7, M_0 + 6 ≤ q_1 → q_1 < q_2 → q_2 < q_3 → q_3 < q_4 →
      q_4 < q_5 → q_5 < q_6 → q_6 < q_7 → g q_1 = 4 → g q_2 = 4 → g q_3 = 4 →
      g q_4 = 4 → g q_5 = 4 → g q_6 = 4 → g q_7 = 4 → 16 ≤ q_7 - q_1) := by {
  refine ⟨fun q_1 q_2 q_3 q_4 q_5 hq1 h12 h23 h34 _ g1 g2 g3 g4 _ => ?_,
    fun q_1 q_2 q_3 q_4 q_5 q_6 hq1 h12 h23 h34 h45 h56 g1 g2 g3 g4 g5 g6 => ?_,
    fun q_1 q_2 q_3 q_4 q_5 q_6 q_7 hq1 h12 h23 h34 h45 h56 h67 g1 g2 g3 g4 g5 g6 g7 => ?_⟩
  · have hs := isVanEckFrom_four_fours_span_ge_eight g M_0 q_1 q_2 q_3 q_4 h_rec h_no2
      hq1 h12 h23 h34 g1 g2 g3 g4
    omega
  · have hs14 := isVanEckFrom_four_fours_span_ge_eight g M_0 q_1 q_2 q_3 q_4 h_rec h_no2
      (by { omega }) h12 h23 h34 g1 g2 g3 g4
    have hs46 := isVanEckFrom_three_fours_span_ge_four g M_0 q_4 q_5 q_6 h_rec h_no2
      (by { omega }) h45 h56 g4 g5 g6
    have hs13 := isVanEckFrom_three_fours_span_ge_four g M_0 q_1 q_2 q_3 h_rec h_no2
      (by { omega }) h12 h23 g1 g2 g3
    by_contra hlt13
    have hq4 : q_4 = q_1 + 8 := by { omega }
    have hq6 : q_6 = q_1 + 12 := by { omega }
    have hq5 : q_5 = q_4 + 1 := hs46.2 (by { omega })
    rw [hq5] at g5
    have hc4 := isVanEckFrom_four_stutter_clearance g M_0 q_4 h_rec (by { omega }) g4 g5
    have hq3 : q_3 = q_1 + 4 := by {
      by_contra hne
      exact hc4.2.1 q_3 (by { omega }) h34 g3
    }
    have hq2 : q_2 = q_1 + 1 := hs13.2 (by { omega })
    have hq5' : q_4 + 1 = q_1 + 9 := by { omega }
    rw [hq2] at g2
    rw [hq3] at g3
    rw [hq4] at g4
    rw [hq5'] at g5
    rw [hq6] at g6
    exact h_no2 (q_1 + 16) (by { omega })
      (isVanEckFrom_periodic_four_cycle_emits_two g M_0 q_1 h_rec hq1 g1 g2 g3 g4 g5 g6)
  · have hs14 := isVanEckFrom_four_fours_span_ge_eight g M_0 q_1 q_2 q_3 q_4 h_rec h_no2
      hq1 h12 h23 h34 g1 g2 g3 g4
    have hs47 := isVanEckFrom_four_fours_span_ge_eight g M_0 q_4 q_5 q_6 q_7 h_rec h_no2
      (by { omega }) h45 h56 h67 g4 g5 g6 g7
    omega
}

/-- Helper: sharp cardinality caps on `[a + 1, a + L]` for `L ≤ 1, 4, 8`. -/
lemma fours_card_le_short_windows (g : ℕ → ℕ) (M_0 a L : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 + 5 ≤ a) :
    (L ≤ 1 → ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card ≤ 1) ∧
    (L ≤ 4 → ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card ≤ 2) ∧
    (L ≤ 8 → ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card ≤ 3) := by {
  refine ⟨fun hL1 => ?_, fun hL4 => ?_, fun hL8 => ?_⟩
  · by_contra hgt
    rcases exists_strict_two_of_card_ge_two _ (by { omega } :
      2 ≤ ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card) with
      ⟨q1, hq1, q2, hq2, hlt⟩
    have hi1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1
    have hi2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1
    omega
  · by_contra hgt
    rcases exists_strict_three_of_card_ge_three _ (by { omega } :
      3 ≤ ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card) with
      ⟨q1, hq1, q2, hq2, q3, hq3, h12, h23⟩
    have hi1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1
    have hi3 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq3).1
    have hd := (isVanEckFrom_three_fours_span_ge_four g M_0 q1 q2 q3 h_rec h_no2 (by { omega })
      h12 h23 (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2
      (Finset.mem_filter.mp hq3).2).1
    omega
  · by_contra hgt
    rcases exists_strict_four_of_card_ge_four _ (by { omega } :
      4 ≤ ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card) with
      ⟨q1, hq1, q2, hq2, q3, hq3, q4, hq4, h12, h23, h34⟩
    have hi1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1
    have hi4 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq4).1
    have hd := isVanEckFrom_four_fours_span_ge_eight g M_0 q1 q2 q3 q4 h_rec h_no2 (by { omega })
      h12 h23 h34 (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2
      (Finset.mem_filter.mp hq3).2 (Finset.mem_filter.mp hq4).2
    omega
}

/-- Sharp `3/8` Window `4`-Density Theorem (`IsVanEckFrom` & `vanEckNthTerm`): for every
`a ≥ M_0 + 5` and `L : ℕ`, `8 * #{n ∈ [a + 1, a + L] : g n = 4} ≤ 3 * L + 10` (tight at
`L = 2` with `2` fours and `L = 10` with `5` fours)! -/
theorem isVanEckFrom_fours_three_eighths_window_bound (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (ha : M_0 + 5 ≤ a) :
    8 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)).card ≤ 3 * L + 10 := by {
  induction L using Nat.strong_induction_on with
  | h L ih =>
    have hsh := fours_card_le_short_windows g M_0 a L h_rec h_no2 ha
    by_cases hL0 : L = 0
    · subst hL0
      have hemp : Finset.Icc (a + 1) (a + 0) = ∅ := by { simp }
      rw [hemp]
      simp
    · by_cases hL1 : L ≤ 1
      · have hc := hsh.1 hL1
        omega
      · by_cases hL4 : L ≤ 4
        · have hc := hsh.2.1 hL4
          omega
        · by_cases hL8 : L ≤ 8
          · have hc := hsh.2.2 hL8
            omega
          · let L' := L - 8
            let S := (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 4)
            let S0 := (Finset.Icc (a + 1) (a + L')).filter (fun n => g n = 4)
            let T := (Finset.Icc (a + L' + 1) (a + L' + 8)).filter (fun n => g n = 4)
            have hsub : S ⊆ S0 ∪ T := fun x hx => by {
              have hxf := Finset.mem_filter.mp hx
              have hxi := Finset.mem_Icc.mp hxf.1
              by_cases hxL : x ≤ a + L'
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxi.1, hxL⟩, hxf.2⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxf.2⟩)
            }
            have hcu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le S0 T)
            have h0 := ih L' (by { omega })
            have hT := (fours_card_le_short_windows g M_0 (a + L') 8 h_rec h_no2
              (by { omega })).2.2 (le_rfl)
            change 8 * S.card ≤ 3 * L + 10
            change 8 * S0.card ≤ 3 * L' + 10 at h0
            change T.card ≤ 3 at hT
            omega
}

/-- Specialization of the `3/8` window `4`-density bound to `vanEckNthTerm` (`N_0 + 5 ≤ a`). -/
theorem no_twos_fours_three_eighths_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : N_0 + 5 ≤ a) :
    8 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 4)).card ≤
      3 * L + 10 := by {
  exact isVanEckFrom_fours_three_eighths_window_bound vanEckNthTerm N_0 a L
    (vanEckNthTerm_isVanEckFrom N_0) h_no_twos ha
}

end R02Sub07
