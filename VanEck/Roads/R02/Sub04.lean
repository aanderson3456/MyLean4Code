/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.04: Exact `{0, 1, 3, 4}` Horizon Cap (`Max Length = 7`) & Unique Survivor Witness
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub04

/-- Membership in the four-element small horizon palette `{0, 1, 3, 4}`. -/
def InZeroOneThreeFour (x : ℕ) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4

/-- Post-anchor pair exclusions for `0` and `1`: once `0` appeared before `m - 1` and `1` before `m`
(`M_0 + 1 ≤ m`), `(0, 0)`, `(1, 0)`, and `(0, 1)` are impossible at `(m, m + 1)`. -/
lemma isVanEckFrom_zero_one_pair_exclusions (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 1 ≤ m)
    (h_seen0 : ∃ r_0 < m - 1, g r_0 = 0) (h_seen1 : ∃ r_1 < m, g r_1 = 1) :
    (g m = 0 → g (m + 1) ≠ 0) ∧ (g m = 1 → g (m + 1) ≠ 0) ∧ (g m = 0 → g (m + 1) ≠ 1) := by {
  rcases h_seen0 with ⟨r_0, hr0_lt, hr0_eq⟩
  rcases h_seen1 with ⟨r_1, hr1_lt, hr1_eq⟩
  refine ⟨fun hm0 _ => ?_, fun hm1 _ => ?_, fun hm0 h1 => ?_⟩
  · have hpos := (isVanEckFrom_pos_iff_seen g M_0 m h_rec (by { omega })).mpr
      ⟨r_0, by { omega }, hr0_eq.trans hm0.symm⟩
    omega
  · have hpos := (isVanEckFrom_pos_iff_seen g M_0 m h_rec (by { omega })).mpr
      ⟨r_1, hr1_lt, hr1_eq.trans hm1.symm⟩
    omega
  · have hs2 : m - 1 + 2 = m + 1 := by { omega }
    have hs1 : m - 1 + 1 = m := by { omega }
    have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m - 1) h_rec (by { omega })).mp
      (hs2.symm ▸ h1)
    rw [hs1] at hcon
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 (m - 1) h_rec (by { omega })).mpr
      ⟨r_0, hr0_lt, hr0_eq.trans (hcon.trans hm0).symm⟩
    rw [hs1] at hpos
    omega
}

/-- Interior-zero sandwich theorem: any quadruple `[m, m + 3]` in `{0, 1, 3, 4}` with
`g (m + 1) = 0` (`M_0 + 2 ≤ m`) forces `g m = 3` and `g (m + 2) = 4`. -/
lemma isVanEckFrom_zero_quad_forces_three_zero_four (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 2 ≤ m)
    (h_seen0 : ∃ r_0 < m - 1, g r_0 = 0) (h_seen1 : ∃ r_1 < m, g r_1 = 1)
    (h_no2_3 : g (m + 3) ≠ 2) (h_no2_4 : g (m + 4) ≠ 2)
    (hw : ∀ k, m ≤ k → k ≤ m + 3 → InZeroOneThreeFour (g k))
    (hz : g (m + 1) = 0) :
    g m = 3 ∧ g (m + 2) = 4 := by {
  rcases h_seen0 with ⟨r_0, hr0_lt, hr0_eq⟩
  rcases h_seen1 with ⟨r_1, hr1_lt, hr1_eq⟩
  have hex0 := isVanEckFrom_zero_one_pair_exclusions g M_0 m h_rec (by { omega })
    ⟨r_0, hr0_lt, hr0_eq⟩ ⟨r_1, hr1_lt, hr1_eq⟩
  have hex1 := isVanEckFrom_zero_one_pair_exclusions g M_0 (m + 1) h_rec (by { omega })
    ⟨r_0, by { omega }, hr0_eq⟩ ⟨r_1, by { omega }, hr1_eq⟩
  have h2_ne0 : g (m + 2) ≠ 0 := hex1.1 hz
  have h2_ne1 : g (m + 2) ≠ 1 := hex1.2.2 hz
  have hm0 := hw m le_rfl (by { omega })
  have hm2 := hw (m + 2) (by { omega }) (by { omega })
  have hm3 := hw (m + 3) (by { omega }) le_rfl
  unfold InZeroOneThreeFour at hm0 hm2 hm3
  have hrep0 := no_step_two_repeat_from g M_0 m h_rec h_no2_3 (by { omega }) (by { omega })
  rcases (by { omega } : g m = 3 ∨ g m = 4) with h3 | h4
  · exact ⟨h3, by { omega }⟩
  · exfalso
    have h2 : g (m + 2) = 3 := by { omega }
    have hne0 : g (m + 3) ≠ 0 := fun e0 =>
      no_step_two_repeat_from g M_0 (m + 1) h_rec h_no2_4 (by { omega }) (by { omega })
        (hz.trans e0.symm)
    have hne1 : g (m + 3) ≠ 1 := fun e1 => by {
      have hc : g (m + 1) = g (m + 2) :=
        (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m + 1) h_rec (by { omega })).mp e1
      omega
    }
    have hne4 : g (m + 3) ≠ g (m + 2) + 1 :=
      isVanEckFrom_no_succ_pair g M_0 (m + 2) h_rec (by { omega }) (by { omega })
    have h3_pos : 0 < g (m + 3) := by { omega }
    have hl : g (m + 2 - g (m + 3)) = g (m + 2) :=
      (isVanEckFrom_pos_link g M_0 (m + 2) h_rec (by { omega }) h3_pos).2.1
    have hsub : m + 2 - g (m + 3) = m - 1 := by { omega }
    have hs0 : m - 1 + 1 = m := by { omega }
    rw [hsub, h2] at hl
    have hsucc := isVanEckFrom_no_succ_pair g M_0 (m - 1) h_rec (by { omega }) (by { omega })
    rw [hs0, hl] at hsucc
    exact hsucc h4
}

/-- Backward lock before `(3, 0, 4)`: if `(g (m + 2), g (m + 3), g (m + 4)) = (3, 0, 4)` and
`g (m + 1) ∈ {0, 1, 3, 4}`, then `g (m + 1) = 4` and `g m ∉ {0, 1, 3, 4}`. -/
lemma isVanEckFrom_before_three_zero_four (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 2 ≤ m) (h_seen0 : ∃ r_0 < m - 2, g r_0 = 0)
    (h3 : g (m + 2) = 3) (hz : g (m + 3) = 0) (h4 : g (m + 4) = 4)
    (hm1 : InZeroOneThreeFour (g (m + 1))) :
    g (m + 1) = 4 ∧ ¬ InZeroOneThreeFour (g m) := by {
  rcases h_seen0 with ⟨r_0, hr0_lt, hr0_eq⟩
  have hfirst := (isVanEckFrom_zero_iff_first_occ g M_0 (m + 2) h_rec (by { omega })).mp hz
  rw [h3] at hfirst
  have h4_pos : 0 < g (m + 4) := by { omega }
  have hl0 := isVanEckFrom_pos_link g M_0 (m + 3) h_rec (by { omega }) h4_pos
  have hsub : m + 3 - g ((m + 3) + 1) = m - 1 := by {
    change m + 3 - g (m + 4) = m - 1
    omega
  }
  rw [hsub, hz] at hl0
  have hm1_ne0 : g (m + 1) ≠ 0 := hl0.2.2 (m + 1) (by { omega }) (by { omega })
  have hm1_ne3 : g (m + 1) ≠ 3 := hfirst (m + 1) (by { omega })
  have hs_0 : m - 1 + 1 = m := by { omega }
  have hm1_ne1 : g (m + 1) ≠ 1 := fun e1 => by {
    have hc := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m - 1) h_rec (by { omega })).mp
      (((by { omega } : m - 1 + 2 = m + 1).symm) ▸ e1)
    rw [hs_0] at hc
    exact hl0.2.2 m (by { omega }) (by { omega }) (hc.symm.trans hl0.2.1)
  }
  unfold InZeroOneThreeFour at hm1
  have hm1_eq4 : g (m + 1) = 4 := by { omega }
  refine ⟨hm1_eq4, fun hm0 => ?_⟩
  have hm0_ne0 : g m ≠ 0 := hl0.2.2 m (by { omega }) (by { omega })
  have hm0_ne3 : g m ≠ 3 := hfirst m (by { omega })
  have hm0_ne1 : g m ≠ 1 := fun e1 => by {
    have hs1 : m - 2 + 1 = m - 1 := by { omega }
    have hc := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m - 2) h_rec (by { omega })).mp
      (((by { omega } : m - 2 + 2 = m).symm) ▸ e1)
    rw [hs1] at hc
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 (m - 2) h_rec (by { omega })).mpr
      ⟨r_0, hr0_lt, hr0_eq.trans (hc.trans hl0.2.1).symm⟩
    rw [hs1] at hpos
    omega
  }
  have hm0_ne4 : g m ≠ 4 := fun e4 => by {
    have hc : g (m + 2) = 1 := isVanEckFrom_consec_eq_emits_one g M_0 m h_rec (by { omega })
      (e4.trans hm1_eq4.symm)
    omega
  }
  unfold InZeroOneThreeFour at hm0
  omega
}

/-- Forward stutter lock after `(3, 0, 4)`: if `(g m, g (m + 1), g (m + 2)) = (3, 0, 4)` and
`[m + 3, m + 5]` lies in `{0, 1, 3, 4}`, then `(g (m + 3), g (m + 4), g (m + 5)) = (3, 3, 1)`. -/
lemma isVanEckFrom_three_zero_four_forces_stutter (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 ≤ m) (h_seen1 : ∃ r_1 < m + 4, g r_1 = 1)
    (h_no2_4 : g (m + 4) ≠ 2) (h_no2_6 : g (m + 6) ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h3 : g m = 3) (hz : g (m + 1) = 0) (h4 : g (m + 2) = 4)
    (hw : ∀ k, m + 3 ≤ k → k ≤ m + 5 → InZeroOneThreeFour (g k)) :
    g (m + 3) = 3 ∧ g (m + 4) = 3 ∧ g (m + 5) = 1 := by {
  rcases h_seen1 with ⟨r_1, hr1_lt, hr1_eq⟩
  have hp3 := hw (m + 3) le_rfl (by { omega })
  have hp4 := hw (m + 4) (by { omega }) (by { omega })
  have hp5 := hw (m + 5) (by { omega }) le_rfl
  unfold InZeroOneThreeFour at hp3 hp4 hp5
  have hp3_ne0 : g (m + 3) ≠ 0 := fun e0 =>
    no_step_two_repeat_from g M_0 (m + 1) h_rec h_no2_4 (by { omega }) (by { omega })
      (hz.trans e0.symm)
  have hp3_ne1 : g (m + 3) ≠ 1 := fun e1 => by {
    have hc : g (m + 1) = g (m + 2) :=
      (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m + 1) h_rec (by { omega })).mp e1
    omega
  }
  have hp3_ne4 : g (m + 3) ≠ 4 := fun e4 => by {
    have hc1 : g (m + 4) = 1 := isVanEckFrom_consec_eq_emits_one g M_0 (m + 2) h_rec
      (by { omega }) (h4.trans e4.symm)
    have hpos5 : 0 < g (m + 5) := (isVanEckFrom_pos_iff_seen g M_0 (m + 4) h_rec
      (by { omega })).mpr ⟨r_1, hr1_lt, hr1_eq.trans hc1.symm⟩
    have h11 : ¬ (g (m + 4) = 1 ∧ g (m + 5) = 1) := h_no11 (m + 4)
    have hne4 : g (m + 5) ≠ 4 := fun e5 =>
      no_step_two_repeat_from g M_0 (m + 3) h_rec h_no2_6 (by { omega }) (by { omega })
        (e4.trans e5.symm)
    have hl : g (m + 4 - g (m + 5)) = g (m + 4) :=
      (isVanEckFrom_pos_link g M_0 (m + 4) h_rec (by { omega }) hpos5).2.1
    have hsub : m + 4 - g (m + 5) = m + 1 := by { omega }
    rw [hsub, hc1] at hl
    omega
  }
  have hp3_eq3 : g (m + 3) = 3 := by { omega }
  have hpos4 : 0 < g (m + 4) := (isVanEckFrom_pos_iff_seen g M_0 (m + 3) h_rec
    (by { omega })).mpr ⟨m, by { omega }, h3.trans hp3_eq3.symm⟩
  have hp4_ne1 : g (m + 4) ≠ 1 := fun e1 => by {
    have hc : g (m + 2) = g (m + 3) :=
      (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m + 2) h_rec (by { omega })).mp e1
    omega
  }
  have hp4_ne4 : g (m + 4) ≠ g (m + 3) + 1 :=
    isVanEckFrom_no_succ_pair g M_0 (m + 3) h_rec (by { omega }) (by { omega })
  have hp4_eq3 : g (m + 4) = 3 := by { omega }
  exact ⟨hp3_eq3, hp4_eq3, isVanEckFrom_consec_eq_emits_one g M_0 (m + 3) h_rec
    (by { omega }) (hp3_eq3.trans hp4_eq3.symm)⟩
}

/-- Terminal barrier after `(3, 0, 4, 3, 3, 1)`: the 7th term `g (m + 6)` cannot belong to
`{0, 1, 3, 4}` once `1` has appeared before `m + 5` and `(1, 1)` is forbidden. -/
lemma isVanEckFrom_three_zero_four_no_seventh (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 ≤ m) (h_seen1 : ∃ r_1 < m + 5, g r_1 = 1)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hz : g (m + 1) = 0) (h4 : g (m + 2) = 4) (h1 : g (m + 5) = 1) :
    ¬ InZeroOneThreeFour (g (m + 6)) := by {
  intro hp6
  rcases h_seen1 with ⟨r_1, hr1_lt, hr1_eq⟩
  have hpos6 : 0 < g (m + 6) := (isVanEckFrom_pos_iff_seen g M_0 (m + 5) h_rec
    (by { omega })).mpr ⟨r_1, hr1_lt, hr1_eq.trans h1.symm⟩
  have hl : g (m + 5 - g (m + 6)) = g (m + 5) :=
    (isVanEckFrom_pos_link g M_0 (m + 5) h_rec (by { omega }) hpos6).2.1
  have h11 : ¬ (g (m + 5) = 1 ∧ g (m + 6) = 1) := h_no11 (m + 5)
  unfold InZeroOneThreeFour at hp6
  rcases (by { omega } : g (m + 6) = 3 ∨ g (m + 6) = 4) with e3 | e4
  · have hsub : m + 5 - g (m + 6) = m + 2 := by { omega }
    rw [hsub, h1] at hl
    omega
  · have hsub : m + 5 - g (m + 6) = m + 1 := by { omega }
    rw [hsub, h1] at hl
    omega
}

/-- Helper refuting any `{0, 1, 3, 4}` septuple `[i, i + 6]` with no `0` in `[i + 1, i + 4]` via
Road 02's `{1, 3, 4}` quintuple and sextuple theorems. -/
lemma isVanEckFrom_no_sept_without_interior_zero (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0) (h_seen1 : ∃ r_1 < i, g r_1 = 1)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hi : M_0 + 13 ≤ i) (hw : ∀ k, i ≤ k → k ≤ i + 6 → InZeroOneThreeFour (g k))
    (hnz : ∀ k, i + 1 ≤ k → k ≤ i + 4 → g k ≠ 0) : False := by {
  rcases h_seen1 with ⟨r_1, hr1_lt, hr1_eq⟩
  have hnz5 : g (i + 5) ≠ 0 := fun hz5 => by {
    have hex5 := isVanEckFrom_zero_one_pair_exclusions g M_0 (i + 5) h_rec (by { omega })
      ⟨0, by { omega }, hg0⟩ ⟨r_1, by { omega }, hr1_eq⟩
    have h6_ne0 : g (i + 6) ≠ 0 := hex5.1 hz5
    have h6_ne1 : g (i + 6) ≠ 1 := hex5.2.2 hz5
    have h6 := hw (i + 6) (by { omega }) le_rfl
    unfold InZeroOneThreeFour at h6
    have h6_pos : 0 < g (i + 6) := by { omega }
    have hl : g (i + 5 - g (i + 6)) = g (i + 5) :=
      (isVanEckFrom_pos_link g M_0 (i + 5) h_rec (by { omega }) h6_pos).2.1
    rcases (by { omega } : i + 5 - g (i + 6) = i + 2 ∨ i + 5 - g (i + 6) = i + 1) with hp | hp
    · rw [hp, hz5] at hl
      exact hnz (i + 2) (by { omega }) (by { omega }) hl
    · rw [hp, hz5] at hl
      exact hnz (i + 1) le_rfl (by { omega }) hl
  }
  have honly : ∀ k, i + 1 ≤ k → k ≤ i + 5 → InOneThreeFour (g k) := fun k hk1 hk2 => by {
    have hne0 : g k ≠ 0 := by {
      by_cases hk4 : k ≤ i + 4
      · exact hnz k hk1 hk4
      · exact ((by { omega } : k = i + 5) ▸ hnz5)
    }
    exact (hw k (by { omega }) (by { omega })).resolve_left hne0
  }
  have hq := isVanEckFrom_one_three_four_quint_unique g M_0 (i + 1) h_rec h_no2 h_no11
    (by { omega }) (honly (i + 1) le_rfl (by { omega }))
    (honly (i + 2) (by { omega }) (by { omega })) (honly (i + 3) (by { omega }) (by { omega }))
    (honly (i + 4) (by { omega }) (by { omega })) (honly (i + 5) (by { omega }) le_rfl)
  have hex0 := isVanEckFrom_zero_one_pair_exclusions g M_0 i h_rec (by { omega })
    ⟨0, by { omega }, hg0⟩ ⟨r_1, hr1_lt, hr1_eq⟩
  exact isVanEckFrom_no_six_in_one_three_four g M_0 i h_rec h_no2 h_no11 hi
    ((hw i le_rfl (by { omega })).resolve_left (fun hz0 => hex0.2.2 hz0 hq.1))
    (honly (i + 1) le_rfl (by { omega })) (honly (i + 2) (by { omega }) (by { omega }))
    (honly (i + 3) (by { omega }) (by { omega })) (honly (i + 4) (by { omega }) (by { omega }))
    (honly (i + 5) (by { omega }) le_rfl)
}

/-- Unique Length-7 `{0, 1, 3, 4}` Survivor Theorem: ANY 7 consecutive post-anchor terms in
`{0, 1, 3, 4}` (`M_0 + 13 ≤ i`, `g 0 = 0`, `∃ r_1 < i, g r_1 = 1`) in a `2`-free, `(1, 1)`-free
`IsVanEckFrom` tail equal `(4, 3, 0, 4, 3, 3, 1)` and force `g (i + 7) ∉ {0, 1, 3, 4}`. -/
theorem isVanEckFrom_zero_one_three_four_sept_unique (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0) (h_seen1 : ∃ r_1 < i, g r_1 = 1)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hi : M_0 + 13 ≤ i)
    (hw : ∀ k, i ≤ k → k ≤ i + 6 → InZeroOneThreeFour (g k)) :
    g i = 4 ∧ g (i + 1) = 3 ∧ g (i + 2) = 0 ∧ g (i + 3) = 4 ∧
      g (i + 4) = 3 ∧ g (i + 5) = 3 ∧ g (i + 6) = 1 ∧ ¬ InZeroOneThreeFour (g (i + 7)) := by {
  rcases h_seen1 with ⟨r_1, hr1_lt, hr1_eq⟩
  have hnz1 : g (i + 1) ≠ 0 := fun hz1 => by {
    have hq := isVanEckFrom_zero_quad_forces_three_zero_four g M_0 i h_rec (by { omega })
      ⟨0, by { omega }, hg0⟩ ⟨r_1, hr1_lt, hr1_eq⟩ (h_no2 _ (by { omega }))
      (h_no2 _ (by { omega })) (fun k h1 h2 => hw k h1 (by { omega })) hz1
    have hst := isVanEckFrom_three_zero_four_forces_stutter g M_0 i h_rec (by { omega })
      ⟨r_1, by { omega }, hr1_eq⟩ (h_no2 _ (by { omega })) (h_no2 _ (by { omega })) h_no11
      hq.1 hz1 hq.2 (fun k h1 h2 => hw k (by { omega }) (by { omega }))
    exact isVanEckFrom_three_zero_four_no_seventh g M_0 i h_rec (by { omega })
      ⟨r_1, by { omega }, hr1_eq⟩ h_no11 hz1 hq.2 hst.2.2 (hw (i + 6) (by { omega }) le_rfl)
  }
  have hnz34 : ∀ d ≤ 1, g (i + d + 3) ≠ 0 := fun d _ hz => by {
    have hq := isVanEckFrom_zero_quad_forces_three_zero_four g M_0 (i + d + 2) h_rec (by { omega })
      ⟨0, by { omega }, hg0⟩ ⟨r_1, by { omega }, hr1_eq⟩ (h_no2 _ (by { omega }))
      (h_no2 _ (by { omega })) (fun k h1 h2 => hw k (by { omega }) (by { omega })) hz
    exact (isVanEckFrom_before_three_zero_four g M_0 (i + d) h_rec (by { omega })
      ⟨0, by { omega }, hg0⟩ hq.1 hz hq.2 (hw (i + d + 1) (by { omega }) (by { omega }))).2
      (hw (i + d) (by { omega }) (by { omega }))
  }
  have hz2 : g (i + 2) = 0 := by_contra fun hnz2 =>
    isVanEckFrom_no_sept_without_interior_zero g M_0 i h_rec hg0 ⟨r_1, hr1_lt, hr1_eq⟩ h_no2 h_no11
      hi hw (fun k hk1 hk2 => by {
        by_cases hk2' : k ≤ i + 2
        · exact ((by { omega } : k = i + 1 ∨ k = i + 2).elim (· ▸ hnz1) (· ▸ hnz2))
        · exact ((by { omega } : i + (k - (i + 3)) + 3 = k) ▸ hnz34 (k - (i + 3)) (by { omega }))
      })
  have hq2 := isVanEckFrom_zero_quad_forces_three_zero_four g M_0 (i + 1) h_rec (by { omega })
    ⟨0, by { omega }, hg0⟩ ⟨r_1, by { omega }, hr1_eq⟩ (h_no2 _ (by { omega }))
    (h_no2 _ (by { omega })) (fun k h1 h2 => hw k (by { omega }) (by { omega })) hz2
  have hs0 : i - 1 + 1 = i := by { omega }
  have hbef2 := isVanEckFrom_before_three_zero_four g M_0 (i - 1) h_rec (by { omega })
    ⟨0, by { omega }, hg0⟩ ((by { omega } : i - 1 + 2 = i + 1) ▸ hq2.1)
    ((by { omega } : i - 1 + 3 = i + 2) ▸ hz2) ((by { omega } : i - 1 + 4 = i + 3) ▸ hq2.2)
    (hs0 ▸ hw i le_rfl (by { omega }))
  have hst2 := isVanEckFrom_three_zero_four_forces_stutter g M_0 (i + 1) h_rec (by { omega })
    ⟨r_1, by { omega }, hr1_eq⟩ (h_no2 _ (by { omega })) (h_no2 _ (by { omega })) h_no11
    hq2.1 hz2 hq2.2 (fun k h1 h2 => hw k (by { omega }) (by { omega }))
  exact ⟨hs0 ▸ hbef2.1, hq2.1, hz2, hq2.2, hst2.1, hst2.2.1, hst2.2.2,
    isVanEckFrom_three_zero_four_no_seventh g M_0 (i + 1) h_rec (by { omega })
      ⟨r_1, by { omega }, hr1_eq⟩ h_no11 hz2 hq2.2 hst2.2.2⟩
}

/-- Exact `{0, 1, 3, 4}` Horizon Cap (`Max Length = 7`): NO `8` consecutive terms of a post-anchor
`2`-free, `(1, 1)`-free `IsVanEckFrom` sequence (`M_0 + 13 ≤ i`) can lie in `{0, 1, 3, 4}`. -/
theorem isVanEckFrom_no_eight_in_zero_one_three_four (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0) (h_seen1 : ∃ r_1 < i, g r_1 = 1)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hi : M_0 + 13 ≤ i)
    (h0 : InZeroOneThreeFour (g i)) (h1 : InZeroOneThreeFour (g (i + 1)))
    (h2 : InZeroOneThreeFour (g (i + 2))) (h3 : InZeroOneThreeFour (g (i + 3)))
    (h4 : InZeroOneThreeFour (g (i + 4))) (h5 : InZeroOneThreeFour (g (i + 5)))
    (h6 : InZeroOneThreeFour (g (i + 6))) (h7 : InZeroOneThreeFour (g (i + 7))) : False := by {
  have hw : ∀ k, i ≤ k → k ≤ i + 6 → InZeroOneThreeFour (g k) := fun k hk1 hk2 => by {
    have hc : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5 ∨ k = i + 6 :=
      by { omega }
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  }
  exact (isVanEckFrom_zero_one_three_four_sept_unique g M_0 i h_rec hg0 h_seen1 h_no2 h_no11
    hi hw).2.2.2.2.2.2.2 h7
}

/-- Stepwise Van Eck generator extending an arbitrary seed `seed : ℕ → ℕ` from `M_0`. -/
def vanEckStepFrom (seed : ℕ → ℕ) (M_0 : ℕ) : ℕ → ℕ → ℕ
  | 0, k => seed k
  | t + 1, k =>
    if k = M_0 + t + 1 then
      match lastOccBeforeFn (vanEckStepFrom seed M_0 t) (M_0 + t)
        (vanEckStepFrom seed M_0 t (M_0 + t)) with
      | none => 0
      | some p => M_0 + t - p
    else vanEckStepFrom seed M_0 t k

/-- Stability of `vanEckStepFrom` on already-determined prefix indices `k ≤ M_0 + t`. -/
lemma vanEckStepFrom_stable (seed : ℕ → ℕ) (M_0 t d k : ℕ) (hk : k ≤ M_0 + t) :
    vanEckStepFrom seed M_0 (t + d) k = vanEckStepFrom seed M_0 t k := by {
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : t + (d + 1) = (t + d) + 1 := by { omega }
    rw [hstep]
    simp only [vanEckStepFrom]
    rw [if_neg (by { omega })]
    exact ih
}

/-- Pointwise congruence of `lastOccBeforeFn` below `m`, proving `IsVanEckFrom` for any seed. -/
lemma vanEckStepFrom_isVanEckFrom (seed : ℕ → ℕ) (M_0 : ℕ) :
    IsVanEckFrom (fun k => vanEckStepFrom seed M_0 (k - M_0) k) M_0 := by {
  have hcongr : ∀ (f_1 f_2 : ℕ → ℕ) (m v : ℕ), (∀ k < m, f_1 k = f_2 k) →
      lastOccBeforeFn f_1 m v = lastOccBeforeFn f_2 m v := by {
    intro f_1 f_2 m v
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro h
      simp only [lastOccBeforeFn, h m (Nat.lt_succ_self m),
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
  }
  intro m hm
  let g := fun k => vanEckStepFrom seed M_0 (k - M_0) k
  have hag : ∀ k ≤ m, vanEckStepFrom seed M_0 (m - M_0) k = g k := fun k hk => by {
    have hsplit : m - M_0 = (k - M_0) + ((m - M_0) - (k - M_0)) := by { omega }
    rw [hsplit]
    exact vanEckStepFrom_stable seed M_0 (k - M_0) ((m - M_0) - (k - M_0)) k (by { omega })
  }
  have hm_eq : M_0 + (m - M_0) = m := by { omega }
  have hnext : g (m + 1) = vanEckStepFrom seed M_0 ((m - M_0) + 1) (m + 1) := by {
    change vanEckStepFrom seed M_0 (m + 1 - M_0) (m + 1) = _
    have hs : m + 1 - M_0 = (m - M_0) + 1 := by { omega }
    rw [hs]
  }
  change g (m + 1) = match lastOccBeforeFn g m (g m) with | none => 0 | some p => m - p
  rw [hnext]
  simp only [vanEckStepFrom, hm_eq, ite_true]
  rw [hag m le_rfl, hcongr _ g m (g m) (fun k hk => hag k (Nat.le_of_lt hk))]
}

/-- Precomputed 41-term Van Eck prefix `[0, 1, 0, 14, 11, 15, 16, 17, 5, 6, 10, 8, 9, 0, ...]`. -/
def survivorPrefix : List ℕ :=
  [0, 1, 0, 14, 11, 15, 16, 17, 5, 6, 10, 8, 9, 0, 11, 10, 5, 8, 6, 9, 7,
   0, 8, 5, 7, 4, 0, 5, 4, 3, 0, 4, 3, 3, 1, 33, 0, 6, 19, 0, 3]

/-- Infinite `IsVanEckFrom _ 13` witness with `O(1)` lookup on `[0, 40]` and symbolic tail. -/
def survivorSeq (k : ℕ) : ℕ :=
  vanEckStepFrom (fun n => survivorPrefix.getD n 0) 40 (k - 40) k

/-- Sharpness Witness Theorem (`Max Length = 7`): `survivorSeq` obeys `IsVanEckFrom survivorSeq 13`,
`13 + 13 ≤ 28`, `survivorSeq 0 = 0`, `survivorSeq 1 = 1`, global `(1, 1)`-freeness, `2`-freeness
across `[0, 40]`, and achieves the unique length-7 `{0, 1, 3, 4}` survivor `(4, 3, 0, 4, 3, 3, 1)`
at indices `28..34`. -/
theorem survivorSeq_exhibits_unique_sept :
    IsVanEckFrom survivorSeq 13 ∧ 13 + 13 ≤ 28 ∧ survivorSeq 0 = 0 ∧ survivorSeq 1 = 1 ∧
      (∀ j ≤ 40, survivorSeq j ≠ 2) ∧
      (∀ j, ¬ (survivorSeq j = 1 ∧ survivorSeq (j + 1) = 1)) ∧
      survivorSeq 28 = 4 ∧ survivorSeq 29 = 3 ∧ survivorSeq 30 = 0 ∧ survivorSeq 31 = 4 ∧
      survivorSeq 32 = 3 ∧ survivorSeq 33 = 3 ∧ survivorSeq 34 = 1 := by {
  have hrec40 : IsVanEckFrom survivorSeq 40 := vanEckStepFrom_isVanEckFrom _ 40
  have hrec_pre : ∀ m ≤ 39, 13 ≤ m → survivorSeq (m + 1) =
      match lastOccBeforeFn survivorSeq m (survivorSeq m) with
      | none => 0
      | some p => m - p := by { decide }
  have hrec : IsVanEckFrom survivorSeq 13 := fun m hm => by {
    by_cases hm39 : m ≤ 39
    · exact hrec_pre m hm39 hm
    · exact hrec40 m (by { omega })
  }
  have hpref11 : ∀ j ≤ 13, ¬ (survivorSeq j = 1 ∧ survivorSeq (j + 1) = 1) := by { decide }
  have hno11 : ∀ j, ¬ (survivorSeq j = 1 ∧ survivorSeq (j + 1) = 1) := by {
    intro j
    induction j with
    | zero => exact hpref11 0 (by { decide })
    | succ j ih =>
      by_cases hj : j + 1 ≤ 13
      · exact hpref11 (j + 1) hj
      · rintro ⟨h1, h2⟩
        have hc := (isVanEckFrom_eq_one_iff_consec_eq survivorSeq 13 j hrec (by { omega })).mp h2
        exact ih ⟨hc.trans h1, h1⟩
  }
  exact ⟨hrec, by { decide }, rfl, rfl, by { decide }, hno11,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
}

end R02Sub04
