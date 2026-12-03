/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.10: Generalized `k`-Step Repeat Swap-Echoes (`g i = g (i + k)`) & Shielded Echo Bounds.
Proves generalized `k`-step resonances & swap-echoes (`k ≥ 1`), the unshielded vs shielded
`k`-repeat dichotomy & dual-shield sum bound, `[1, K]`-free window injectivity, and `k = 2, 3, 4`
repeat obstructions & bridges to `InfiniteTwos` (0 `sorry`, standard axioms only).
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub10

/-- Generalized `k`-step resonance (`1 ≤ k`): the most recent occurrence `p` of `g (i + k - 1)`
before `i + k - 1` lies at distance `i + k - 1 - p = g i` (`IsResonanceFrom` when `k = 2`). -/
def IsStepResonanceFrom (g : ℕ → ℕ) (k i : ℕ) : Prop :=
  1 ≤ k ∧ ∃ p < i + k - 1, g p = g (i + k - 1) ∧
    (∀ r, p < r → r < i + k - 1 → g r ≠ g (i + k - 1)) ∧
    i + k - 1 - p = g i

/-- Exact `k`-step resonance characterization (`1 ≤ k`, `M_0 ≤ i + k - 1`):
`IsStepResonanceFrom g k i ↔ (g i = g (i + k) ∧ 0 < g i)`. -/
theorem isStepResonanceFrom_iff_repeat_pos (g : ℕ → ℕ) (M_0 k i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k) (hi : M_0 ≤ i + k - 1) :
    IsStepResonanceFrom g k i ↔ (g i = g (i + k) ∧ 0 < g i) := by {
  have hs : i + k - 1 + 1 = i + k := by { omega }
  constructor
  · rintro ⟨_, p, hp_lt, hp_eq, hp_no, hp_gap⟩
    have hn := isVanEckFrom_eq_gap_of_consec g M_0 p (i + k - 1) h_rec hi hp_lt hp_eq hp_no
    rw [hs] at hn
    exact ⟨hp_gap.symm.trans hn.symm, by { omega }⟩
  · rintro ⟨heq, hX⟩
    have hl := isVanEckFrom_pos_link g M_0 (i + k - 1) h_rec hi (by {
      rw [hs, ← heq]
      exact hX
    })
    rw [hs, ← heq] at hl
    exact ⟨hk, i + k - 1 - g i, by { omega }, hl.2.1, hl.2.2, by { omega }⟩
}

/-- Generalized `k`-step repeat swap-echo (`1 ≤ k`, generalizing `isVanEckFrom_step_two_repeat_swap`
from `k = 2`): `g i = g (i + k) > 0` and `g (i + 1) > 0` (`M_0 ≤ i`) force both
`g (i - g (i + 1)) = g i` and the swapped anchor `g (i + k - 1 - g i) = g (i + k - 1)` with no
intermediate occurrences. -/
theorem isVanEckFrom_step_k_repeat_swap (g : ℕ → ℕ) (M_0 k i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k) (hi : M_0 ≤ i)
    (heq : g i = g (i + k)) (hX : 0 < g i) (hY : 0 < g (i + 1)) :
    g (i + 1) ≤ i ∧ g (i - g (i + 1)) = g i ∧
      (∀ r, i - g (i + 1) < r → r < i → g r ≠ g i) ∧
      g i ≤ i + k - 1 ∧ g (i + k - 1 - g i) = g (i + k - 1) ∧
      (∀ r, i + k - 1 - g i < r → r < i + k - 1 → g r ≠ g (i + k - 1)) := by {
  have hl0 := isVanEckFrom_pos_link g M_0 i h_rec hi hY
  have hs : i + k - 1 + 1 = i + k := by { omega }
  have hlk := isVanEckFrom_pos_link g M_0 (i + k - 1) h_rec (by { omega }) (by {
    rw [hs, ← heq]
    exact hX
  })
  rw [hs, ← heq] at hlk
  exact ⟨hl0.1, hl0.2.1, hl0.2.2, hlk.1, hlk.2.1, hlk.2.2⟩
}

/-- Exact unshielded `k`-repeat characterization (`1 ≤ k`, `M_0 ≤ i + k`):
`g (i + k + 1) = k` iff `g i = g (i + k)` with no intermediate occurrence in `(i, i + k)`. -/
theorem isVanEckFrom_eq_k_iff_unshielded_repeat (g : ℕ → ℕ) (M_0 k i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k) (hi : M_0 ≤ i + k) :
    g (i + k + 1) = k ↔ (g i = g (i + k) ∧ ∀ j, i < j → j < i + k → g j ≠ g i) := by {
  constructor
  · intro hgk
    have hl := isVanEckFrom_pos_link g M_0 (i + k) h_rec hi (by { omega })
    have hsub : i + k - g (i + k + 1) = i := by { omega }
    rw [hsub] at hl
    refine ⟨hl.2.1, fun j hj1 hj2 => ?_⟩
    rw [hl.2.1]
    exact hl.2.2 j hj1 hj2
  · rintro ⟨heq, hno⟩
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 i (i + k) h_rec hi (by { omega }) heq
      (fun j hj1 hj2 => by {
        rw [← heq]
        exact hno j hj1 hj2
      })
    omega
}

/-- Exact `k`-repeat dichotomy (`1 ≤ k`, `M_0 ≤ i`, `g i = g (i + k)`): `1 ≤ g (i + k + 1) ≤ k`,
swapped anchors hold at `i + k - 1` and `i + 1`, and `(i, i + k)` is either unshielded
(`g (i + k + 1) = k`) or shielded (`g (i + k + 1) < k`, shield at `i + k - g (i + k + 1)`). -/
theorem isVanEckFrom_step_k_repeat_dichotomy (g : ℕ → ℕ) (M_0 k i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k) (hi : M_0 ≤ i) (heq : g i = g (i + k)) :
    1 ≤ g (i + k + 1) ∧ g (i + k + 1) ≤ k ∧
      (0 < g i → g (i + k - 1 - g i) = g (i + k - 1)) ∧
      (0 < g (i + 2) → g (i + 1 - g (i + 2)) = g (i + 1)) ∧
      (((∀ j, i < j → j < i + k → g j ≠ g i) ∧ g (i + k + 1) = k) ∨
        ((∃ j, i < j ∧ j < i + k ∧ g j = g i) ∧ g (i + k + 1) < k ∧
          g (i + k - g (i + k + 1)) = g i ∧
          ∀ r, i + k - g (i + k + 1) < r → r < i + k → g r ≠ g i)) := by {
  have hpos : 0 < g (i + k + 1) := (isVanEckFrom_pos_iff_seen g M_0 (i + k) h_rec
    (by { omega })).mpr ⟨i, by { omega }, heq⟩
  have hl := isVanEckFrom_pos_link g M_0 (i + k) h_rec (by { omega }) hpos
  have hle_k : g (i + k + 1) ≤ k := by {
    by_contra hgt
    exact hl.2.2 i (by { omega }) (by { omega }) heq
  }
  have hsw1 : 0 < g i → g (i + k - 1 - g i) = g (i + k - 1) := fun hX => by {
    have hs : i + k - 1 + 1 = i + k := by { omega }
    have hlk := isVanEckFrom_pos_link g M_0 (i + k - 1) h_rec (by { omega }) (by {
      rw [hs, ← heq]
      exact hX
    })
    rw [hs, ← heq] at hlk
    exact hlk.2.1
  }
  have hsw2 : 0 < g (i + 2) → g (i + 1 - g (i + 2)) = g (i + 1) := fun hZ =>
    (isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) hZ).2.1
  refine ⟨hpos, hle_k, hsw1, hsw2, ?_⟩
  by_cases heq_k : g (i + k + 1) = k
  · exact Or.inl ⟨((isVanEckFrom_eq_k_iff_unshielded_repeat g M_0 k i h_rec hk
      (by { omega })).mp heq_k).2, heq_k⟩
  · refine Or.inr ⟨⟨i + k - g (i + k + 1), by { omega }, by { omega },
      hl.2.1.trans heq.symm⟩, by { omega }, hl.2.1.trans heq.symm, fun r hr1 hr2 => ?_⟩
    rw [heq]
    exact hl.2.2 r hr1 hr2
}

/-- Shielded `k`-repeat dual-gap bound (`1 ≤ k`, `M_0 ≤ i`, `g i = g (i + k)`): when `(i, i + k)`
is shielded, the earliest shield `j_1` and latest shield `j_2` satisfy `i < j_1 ≤ j_2 < i + k`,
`g (j_1 + 1) = j_1 - i`, `g (i + k + 1) = i + k - j_2`, and `g (j_1 + 1) + g (i + k + 1) ≤ k`. -/
theorem isVanEckFrom_shielded_repeat_dual_gap_le (g : ℕ → ℕ) (M_0 k i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k) (hi : M_0 ≤ i) (heq : g i = g (i + k))
    (h_sh : ∃ j, i < j ∧ j < i + k ∧ g j = g i) :
    ∃ j_1 j_2, i < j_1 ∧ j_1 ≤ j_2 ∧ j_2 < i + k ∧ g j_1 = g i ∧ g j_2 = g i ∧
      g (j_1 + 1) = j_1 - i ∧ g (i + k + 1) = i + k - j_2 ∧
      1 ≤ g (j_1 + 1) ∧ 1 ≤ g (i + k + 1) ∧ g (j_1 + 1) + g (i + k + 1) ≤ k := by {
  have hdic := isVanEckFrom_step_k_repeat_dichotomy g M_0 k i h_rec hk hi heq
  rcases hdic.2.2.2.2 with ⟨hno, _⟩ | ⟨_, _, hj2_eq, _⟩
  · rcases h_sh with ⟨j, hj1, hj2, hjeq⟩
    exact False.elim (hno j hj1 hj2 hjeq)
  · let j_1 := Nat.find h_sh
    have hj1_sp := Nat.find_spec h_sh
    let j_2 := i + k - g (i + k + 1)
    have hj2_in : i < j_2 ∧ j_2 < i + k ∧ g j_2 = g i := ⟨by { omega }, by { omega }, hj2_eq⟩
    have hj1_le : j_1 ≤ j_2 := Nat.find_min' h_sh hj2_in
    have hj1_gap := isVanEckFrom_eq_gap_of_consec g M_0 i j_1 h_rec (by { omega }) hj1_sp.1
      hj1_sp.2.2.symm (fun r hr1 hr2 hr_eq =>
        Nat.find_min h_sh hr2 ⟨hr1, by { omega }, hr_eq.trans hj1_sp.2.2⟩)
    exact ⟨j_1, j_2, hj1_sp.1, hj1_le, hj2_in.2.1, hj1_sp.2.2, hj2_eq,
      hj1_gap, by { omega }, by { omega }, hdic.1, by { omega }⟩
}

/-- `[1, K]`-free window injectivity obstruction (`M_0 ≤ a`): if every index in
`[a + 2, a + K + 1]` carries `0` or a gap strictly greater than `K`, then `g` is strictly
injective across the entire window `[a, a + K]`. -/
theorem isVanEckFrom_small_gap_free_window_inj (g : ℕ → ℕ) (M_0 a K p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a)
    (h_free : ∀ m ∈ Finset.Icc (a + 2) (a + K + 1), g m = 0 ∨ K < g m)
    (hp : p ∈ Finset.Icc a (a + K)) (hq : q ∈ Finset.Icc a (a + K)) (hlt : p < q) :
    g p ≠ g q := by {
  intro heq
  have hpi := Finset.mem_Icc.mp hp
  have hqi := Finset.mem_Icc.mp hq
  let k := q - p
  have hqk : p + k = q := by { omega }
  have heq' : g p = g (p + k) := by {
    rw [hqk]
    exact heq
  }
  have hdic := isVanEckFrom_step_k_repeat_dichotomy g M_0 k p h_rec
    (by { omega }) (by { omega }) heq'
  have hm : p + k + 1 ∈ Finset.Icc (a + 2) (a + K + 1) :=
    Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩
  rcases h_free (p + k + 1) hm with hz | hgt
  · omega
  · omega
}

/-- In a `2`-free, `(1, 1)`-free tail (`M_0 ≤ i + 1`), every `3`-step repeat `g i = g (i + 3)` is
automatically unshielded, so `g (i + 4) = 3 ↔ g i = g (i + 3)` (hence `g (i + 4) ≠ 3` forbids
`g i = g (i + 3)`). -/
theorem isVanEckFrom_step_three_eq_iff_of_two_free (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1)
    (h_no2_3 : g (i + 3) ≠ 2) (h_no2_4 : g (i + 4) ≠ 2)
    (h_no11_0 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (h_no11_1 : ¬ (g (i + 1) = 1 ∧ g (i + 2) = 1)) :
    g (i + 4) = 3 ↔ g i = g (i + 3) := by {
  rw [isVanEckFrom_eq_k_iff_unshielded_repeat g M_0 3 i h_rec (by { omega }) (by { omega })]
  constructor
  · exact fun h => h.1
  · intro heq
    refine ⟨heq, fun j hj1 hj2 hj_eq => ?_⟩
    have hcases : j = i + 1 ∨ j = i + 2 := by { omega }
    rcases hcases with rfl | rfl
    · exact no_step_two_repeat_from g M_0 (i + 1) h_rec h_no2_4 h_no11_1
        (by { omega }) (hj_eq.trans heq)
    · exact no_step_two_repeat_from g M_0 i h_rec h_no2_3 h_no11_0 hi hj_eq.symm
}

/-- Exact `4`-step repeat trichotomy in a `2`-free, `(1, 1)`-free tail (`M_0 ≤ i + 1`):
whenever `g i = g (i + 4)`, midpoint shield `i + 2` is impossible and `(i, i + 4)` is either
unshielded (`g (i + 5) = 4`), left-shielded at `i + 1` (`g (i + 2) = 1 ∧ g (i + 5) = 3`), or
right-shielded at `i + 3` (`g i = g (i + 3) = g (i + 4) = 3 ∧ g (i + 5) = 1`). -/
theorem isVanEckFrom_step_four_trichotomy_of_two_free (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1)
    (h_no2 : ∀ m > M_0, g m ≠ 2) (h_no11 : ∀ m, ¬ (g m = 1 ∧ g (m + 1) = 1))
    (heq : g i = g (i + 4)) :
    g (i + 2) ≠ g i ∧
      ((g (i + 1) ≠ g i ∧ g (i + 3) ≠ g i ∧ g (i + 5) = 4) ∨
        (g (i + 1) = g i ∧ g (i + 2) = 1 ∧ g (i + 3) ≠ g i ∧ g (i + 5) = 3) ∨
        (g i = 3 ∧ g (i + 1) ≠ 3 ∧ g (i + 3) = 3 ∧ g (i + 4) = 3 ∧ g (i + 5) = 1)) := by {
  have hne2 : g (i + 2) ≠ g i := fun h2 =>
    no_step_two_repeat_from g M_0 i h_rec (h_no2 (i + 3) (by { omega })) (h_no11 i) hi h2.symm
  refine ⟨hne2, ?_⟩
  by_cases h1 : g (i + 1) = g i
  · have hg2 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi h1.symm
    have hne3 : g (i + 3) ≠ g i := fun h3 =>
      no_step_two_repeat_from g M_0 (i + 1) h_rec (h_no2 (i + 4) (by { omega }))
        (h_no11 (i + 1)) (by { omega }) (h1.trans h3.symm)
    have hg5 := (isVanEckFrom_step_three_eq_iff_of_two_free g M_0 (i + 1) h_rec (by { omega })
      (h_no2 (i + 4) (by { omega })) (h_no2 (i + 5) (by { omega }))
      (h_no11 (i + 1)) (h_no11 (i + 2))).mpr (h1.trans heq)
    exact Or.inr (Or.inl ⟨h1, hg2, hne3, hg5⟩)
  · by_cases h3 : g (i + 3) = g i
    · have hg4 := (isVanEckFrom_step_three_eq_iff_of_two_free g M_0 i h_rec hi
        (h_no2 (i + 3) (by { omega })) (h_no2 (i + 4) (by { omega }))
        (h_no11 i) (h_no11 (i + 1))).mpr h3.symm
      have hgi : g i = 3 := heq.trans hg4
      have hg3 : g (i + 3) = 3 := h3.trans hgi
      have hg5 := isVanEckFrom_consec_eq_emits_one g M_0 (i + 3) h_rec
        (by { omega }) (hg3.trans hg4.symm)
      exact Or.inr (Or.inr ⟨hgi, by { omega }, hg3, hg4, hg5⟩)
    · have hg5 := (isVanEckFrom_eq_k_iff_unshielded_repeat g M_0 4 i h_rec
        (by { omega }) (by { omega })).mpr ⟨heq, fun j hj1 hj2 => by {
          have hc : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by { omega }
          rcases hc with rfl | rfl | rfl
          · exact h1
          · exact hne2
          · exact h3
        }⟩
      exact Or.inl ⟨h1, h3, hg5⟩
}

/-- Sharp `k = 4` Local Periodicity Obstruction: in any `2`-free, `(1, 1)`-free `IsVanEckFrom`
tail (`M_0 + 2 ≤ i`), three consecutive `4`-step repeats cannot occur! -/
theorem isVanEckFrom_no_three_consec_step_four_repeats (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 2 ≤ i)
    (h_no2 : ∀ m > M_0, g m ≠ 2) (h_no11 : ∀ m, ¬ (g m = 1 ∧ g (m + 1) = 1)) :
    ¬ (g i = g (i + 4) ∧ g (i + 1) = g (i + 5) ∧ g (i + 2) = g (i + 6)) := by {
  rintro ⟨h04, h15, h26⟩
  rcases (isVanEckFrom_step_four_trichotomy_of_two_free g M_0 i h_rec
    (by { omega }) h_no2 h_no11 h04).2 with
    ⟨_, _, hg5_4⟩ | ⟨h10, hg2_1, _, hg5_3⟩ | ⟨_, _, hg3_3, _, hg5_1⟩
  · rcases (isVanEckFrom_step_four_trichotomy_of_two_free g M_0 (i + 2) h_rec
      (by { omega }) h_no2 h_no11 h26).2 with
      ⟨_, _, hg7_4⟩ | ⟨h32, hg4_1, hne52, _⟩ | ⟨_, _, hg5_3, _, _⟩
    · exact no_step_two_repeat_from g M_0 (i + 5) h_rec (h_no2 (i + 8) (by { omega }))
        (h_no11 (i + 5)) (by { omega }) (hg5_4.trans hg7_4.symm)
    · have hdic := isVanEckFrom_step_k_repeat_dichotomy g M_0 4 (i + 1) h_rec
        (by { omega }) (by { omega }) h15
      have h16 : 1 ≤ g (i + 6) := hdic.1
      have h64 : g (i + 6) ≤ 4 := hdic.2.1
      have hne52' : g (i + 5) ≠ g (i + 2) := hne52
      have hg0_1 : g i = 1 := h04.trans hg4_1
      have hn2_3 := isVanEckFrom_one_skip_three_impossible g M_0 i h_rec hi hg0_1
      have hn2_2 := h_no2 (i + 2) (by { omega })
      have hn2_1 : g (i + 2) ≠ 1 := fun e1 => h_no11 (i + 2) ⟨e1, h32.trans e1⟩
      omega
    · have hg5_3' : g (i + 5) = 3 := hg5_3
      omega
  · have hg4_3 : g (i + 4) = 3 := h04.symm.trans (h10.symm.trans (h15.trans hg5_3))
    exact isVanEckFrom_one_skip_three_impossible g M_0 (i + 2) h_rec (by { omega }) hg2_1 hg4_3
  · exact isVanEckFrom_one_skip_three_impossible g M_0 (i + 1) h_rec (by { omega })
      (h15.trans hg5_1) hg3_3
}

/-- Unified `k = 2` and `k = 4` Repeat Bridge to `InfiniteTwos`: if every `IsPostCutRay g M_0`
exhibits either a post-cut `2`-step repeat, a `{3, 4}`-avoiding `4`-step repeat, or three
consecutive `4`-step repeats, then `InfiniteTwos` holds unconditionally! -/
theorem infiniteTwos_of_post_cut_step_two_or_four_repeat
    (h_rep : ∀ g M_0, IsPostCutRay g M_0 →
      (∃ i, M_0 ≤ i + 1 ∧ g i = g (i + 2)) ∨
      (∃ i, M_0 ≤ i + 1 ∧ g i = g (i + 4) ∧ g (i + 4) ≠ 3 ∧ g (i + 5) ≠ 3 ∧ g (i + 5) ≠ 4) ∨
      (∃ i, M_0 + 2 ≤ i ∧ g i = g (i + 4) ∧ g (i + 1) = g (i + 5) ∧ g (i + 2) = g (i + 6))) :
    InfiniteTwos := by {
  refine (infinite_twos_of_no_post_cut_two_free_tail ?_).2
  intro g M_0 hg0 hg_no2 hg_no11 hg_z hg_unb hg_rec
  have h_no2' : ∀ m > M_0, g m ≠ 2 := fun m hm => hg_no2 m (by { omega })
  rcases h_rep g M_0 ⟨hg0, hg_no11, hg_z, hg_unb, hg_rec⟩ with
    ⟨i, hi, h2⟩ | ⟨i, hi, h4, hn43, hn53, hn54⟩ | ⟨i, hi, h04, h15, h26⟩
  · exact no_step_two_repeat_from g M_0 i hg_rec (h_no2' (i + 3) (by { omega })) (hg_no11 i) hi h2
  · rcases (isVanEckFrom_step_four_trichotomy_of_two_free g M_0 i hg_rec hi h_no2' hg_no11 h4).2
      with ⟨_, _, hg5⟩ | ⟨_, _, _, hg5⟩ | ⟨_, _, _, hg4, _⟩
    · exact hn54 hg5
    · exact hn53 hg5
    · exact hn43 hg4
  · exact isVanEckFrom_no_three_consec_step_four_repeats g M_0 i hg_rec hi h_no2' hg_no11
      ⟨h04, h15, h26⟩
}

end R02Sub10
