/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 2: Iterated Swap-Echo & Crossed-Chord Graph Obstructions (`ResonanceAt` Avoidance)

Summary of main results proved in this file (0 `sorry`, standard axioms only):
1. Generalized Resonance & Swap-Echo Theory (`IsVanEckFrom g M_0`):
   * `isVanEckFrom_add_three_eq_two_iff`, `no_step_two_repeat_from`, `IsResonanceFrom`,
     `isResonanceFrom_iff_step_two_repeat_pos`, `isVanEckFrom_step_two_repeat_swap`.
   * `isVanEckFrom_forbidden_anchor_law` & `isVanEckFrom_mandatory_shield_of_echo`.
   * `isVanEckFrom_two_step_grandparent_echo`, `isVanEckFrom_two_step_backPtr_inj`, and
     `isVanEckFrom_four_term_chord_system`.
2. Complete 5-Chord Back-Pointer Collision Table & Parametric Forbidden Triples:
   * `isVanEckFrom_pos_shift_forbidden` (`g(m+k) ≠ g(m) + k`), killing `(X, X+1)` and `(X, Y, X+2)`.
   * `isVanEckFrom_no_grandparent_sum_offset` (`g(i+k) ≠ g(i)+g(i+1)+k`), killing `(X, Y, X+Y+2)`.
   * `isVanEckFrom_no_crossed_add_one_triple`, killing `(X, Y, X+1)` for all `X, Y > 0`.
   * `isVanEckFrom_no_sum_eq_first_add_one_triple`, killing `X + 1 = Y + Z` for `Y > 0, Z ≥ 2`.
   * `isVanEckFrom_positive_triple_obstruction_master`.
3. 3-Rung Stutter Echo Progression & `(X, X, 1, W)` Seven-Value Exclusion:
   * `isVanEckFrom_one_skip_three_impossible` (`(1, X, 3)` impossible for all `X`).
   * `isVanEckFrom_stutter_three_rung_echo` (`g(i-1-2X) = g(i-1-X) = g(i-1) ≠ X`).
   * `isVanEckFrom_stutter_next_forbidden_master` (`W ∉ {1, X, X+1, X+2, X+3, 2X+1, 2X+3}`)
     and `isVanEckFrom_three_stutter_gap_ge_eight` (`(3, 3, 1, W) → W ≥ 8 ∧ W ≠ 9`).
4. Dynamic Refutation of `track_pigeonhole_no_go` & Small-Palette Caps:
   * `isVanEckFrom_no_four_in_three_four`: no 4 consecutive terms in `{3, 4}` (max length 3).
   * `isVanEckFrom_three_stutter_clears_three_steps`.
5. Parallel-Chord Translation Resonance & The `3/11` `1`-Density Theorem:
   * `isVanEckFrom_parallel_chord_emits_two`: parallel distance-2 returns emit `(d, v, d) → 2`.
   * `isVanEckFrom_one_gap_three_forces_prev_two_eq` and `isVanEckFrom_four_ones_span_ge_eleven`
     (`q_4 - q_1 ≥ 11`, upgrading `1`-density from `2/7` to `3/11`).
6. Sharp Resonance & Chord-Interlock Bridges to `InfiniteTwos`:
   * `infiniteTwos_of_post_cut_resonance`, `infiniteTwos_of_post_cut_unshielded_echo`,
     and `infiniteTwos_of_post_cut_parallel_chord`.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

/-!
## Section 1: Generalized Resonance, Swap-Echo & Backward-Echo Equations for `IsVanEckFrom`
-/

/-- Adjacent equal post-cut terms `g i = g (i + 1)` emit `g (i + 2) = 1`. -/
lemma isVanEckFrom_consec_eq_emits_one (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 1) (heq : g i = g (i + 1)) : g (i + 2) = 1 := by {
  have h := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 1) h_rec hi (by { omega }) heq
    (fun _ hk1 hk2 => by { omega })
  have hi2 : i + 1 + 1 = i + 2 := by { omega }
  rw [hi2] at h
  omega
}

/-- Post-cut `g (i + 2) = 1` holds iff `g i = g (i + 1)`. -/
lemma isVanEckFrom_eq_one_iff_consec_eq (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 1) : g (i + 2) = 1 ↔ g i = g (i + 1) := by {
  constructor
  · intro h1
    have hi2 : i + 1 + 1 = i + 2 := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (i + 1) h_rec hi (by {
      rw [hi2]
      omega
    })
    rw [hi2] at hl
    have hsub : i + 1 - g (i + 2) = i := by { omega }
    rw [hsub] at hl
    exact hl.2.1
  · exact isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi
}

/-- Under `(1, 1)`-freeness, three consecutive equal post-cut terms are impossible. -/
lemma isVanEckFrom_no_triple_stutter (g : ℕ → ℕ) (M_0 i x : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no11 : ¬ (g (i + 1) = 1 ∧ g (i + 2) = 1)) (hi : M_0 ≤ i + 1) :
    ¬ (g i = x ∧ g (i + 1) = x ∧ g (i + 2) = x) := by {
  rintro ⟨h0, h1, h2⟩
  have heq : g i = g (i + 1) := h0.trans h1.symm
  have hone := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi heq
  have hx1 : x = 1 := h2.symm.trans hone
  exact h_no11 ⟨h1.trans hx1, hone⟩
}

/-- A step-2 repeat `g i = g (i + 2)` with distinct middle term emits `g (i + 3) = 2`. -/
lemma isVanEckFrom_eq_two_of_step_two_ne (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 2) (heq : g i = g (i + 2)) (hne : g (i + 1) ≠ g i) :
    g (i + 3) = 2 := by {
  have h := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 2) h_rec hi (by { omega }) heq
    (fun k hk1 hk2 => by {
      have hk : k = i + 1 := by { omega }
      rw [hk, ← heq]
      exact hne
    })
  have hi3 : i + 2 + 1 = i + 3 := by { omega }
  rw [hi3] at h
  omega
}

/-- Exact post-cut collision criterion: under `¬ (g i = 1 ∧ g (i + 1) = 1)`,
`g (i + 3) = 2 ↔ g i = g (i + 2)`. -/
theorem isVanEckFrom_add_three_eq_two_iff (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no11 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (hi : M_0 ≤ i + 1) :
    g (i + 3) = 2 ↔ g i = g (i + 2) := by {
  constructor
  · intro h2
    have hi3 : i + 2 + 1 = i + 3 := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (by {
      rw [hi3]
      omega
    })
    rw [hi3] at hl
    have hsub : i + 2 - g (i + 3) = i := by { omega }
    rw [hsub] at hl
    exact hl.2.1
  · intro heq
    have hne : g (i + 1) ≠ g i := by {
      intro hmid
      have hone := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi hmid.symm
      have hi1 : g i = 1 := heq.trans hone
      exact h_no11 ⟨hi1, hmid.trans hi1⟩
    }
    exact isVanEckFrom_eq_two_of_step_two_ne g M_0 i h_rec (by { omega }) heq hne
}

/-- In a `2`-free, `(1, 1)`-free post-cut tail, step-2 repeats `g i = g (i + 2)` are forbidden. -/
lemma no_step_two_repeat_from (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : g (i + 3) ≠ 2) (h_no11 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (hi : M_0 ≤ i + 1) :
    g i ≠ g (i + 2) := by {
  intro heq
  exact h_no2 ((isVanEckFrom_add_three_eq_two_iff g M_0 i h_rec h_no11 hi).mpr heq)
}

/-- `IsResonanceFrom g i`: the most recent occurrence of `g (i + 1)` before `i + 1` lies
exactly `g i` steps back. -/
def IsResonanceFrom (g : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ p < i + 1, g p = g (i + 1) ∧
    (∀ k, p < k → k < i + 1 → g k ≠ g (i + 1)) ∧
    i + 1 - p = g i

/-- `IsResonanceFrom` on `vanEckNthTerm` coincides definitionally with `ResonanceAt`. -/
lemma isResonanceFrom_vanEckNthTerm_iff (i : ℕ) :
    IsResonanceFrom vanEckNthTerm i ↔ ResonanceAt i := by {
  rfl
}

/-- A resonance at `i` (`M_0 ≤ i + 1`) produces a positive step-2 repeat `g i = g (i + 2)`. -/
lemma step_two_repeat_of_isResonanceFrom (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 1) (h : IsResonanceFrom g i) :
    g i = g (i + 2) ∧ 0 < g i := by {
  rcases h with ⟨p, hp_lt, hp_eq, hp_no, hp_gap⟩
  have hn := isVanEckFrom_eq_gap_of_consec g M_0 p (i + 1) h_rec hi hp_lt hp_eq hp_no
  have hi2 : i + 1 + 1 = i + 2 := by { omega }
  rw [hi2] at hn
  exact ⟨hp_gap.symm.trans hn.symm, by { omega }⟩
}

/-- Conversely, a positive step-2 repeat `g i = g (i + 2)` (`M_0 ≤ i + 1`) is a resonance. -/
lemma isResonanceFrom_of_step_two_repeat (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 1) (heq : g i = g (i + 2)) (hX : 0 < g i) :
    IsResonanceFrom g i := by {
  have hi2 : i + 1 + 1 = i + 2 := by { omega }
  have hl := isVanEckFrom_pos_link g M_0 (i + 1) h_rec hi (by {
    rw [hi2]
    omega
  })
  rw [hi2, ← heq] at hl
  refine ⟨i + 1 - g i, by { omega }, hl.2.1, hl.2.2, ?_⟩
  omega
}

/-- Exact equivalence: for `M_0 ≤ i + 1`, `IsResonanceFrom g i ↔ g i = g (i + 2) ∧ 0 < g i`. -/
theorem isResonanceFrom_iff_step_two_repeat_pos (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1) :
    IsResonanceFrom g i ↔ (g i = g (i + 2) ∧ 0 < g i) := by {
  constructor
  · exact step_two_repeat_of_isResonanceFrom g M_0 i h_rec hi
  · exact fun h => isResonanceFrom_of_step_two_repeat g M_0 i h_rec hi h.1 h.2
}

/-- Under `¬ (g i = 1 ∧ g (i + 1) = 1)`, `IsResonanceFrom g i` emits `g (i + 3) = 2`. -/
lemma isVanEckFrom_two_of_resonance (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no11 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (hi : M_0 ≤ i + 1) (h : IsResonanceFrom g i) :
    g (i + 3) = 2 := by {
  have hrep := (step_two_repeat_of_isResonanceFrom g M_0 i h_rec hi h).1
  exact (isVanEckFrom_add_three_eq_two_iff g M_0 i h_rec h_no11 hi).mpr hrep
}

/-- Swap-echo of a positive collision in `IsVanEckFrom`: `g i = g (i + 2) > 0` and
`g (i + 1) > 0` (`M_0 ≤ i`) force `g (i - g (i + 1)) = g i` and `g (i + 1 - g i) = g (i + 1)`. -/
theorem isVanEckFrom_step_two_repeat_swap (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i) (heq : g i = g (i + 2)) (hX : 0 < g i) (hY : 0 < g (i + 1)) :
    g (i - g (i + 1)) = g i ∧ g (i + 1 - g i) = g (i + 1) := by {
  have h1 := isVanEckFrom_pos_link g M_0 i h_rec hi hY
  rcases isResonanceFrom_of_step_two_repeat g M_0 i h_rec (by { omega }) heq hX with
    ⟨p, hp_lt, hp_eq, _, hp_gap⟩
  have hp : p = i + 1 - g i := by { omega }
  rw [← hp]
  exact ⟨h1.2.1, hp_eq⟩
}

/-- Forbidden-anchor law in a `2`-free, `(1, 1)`-free tail: the most recent occurrence `p` of
`g (i + 1)` before `i + 1` can never satisfy `i + 1 - p = g i`. -/
theorem isVanEckFrom_forbidden_anchor_law (g : ℕ → ℕ) (M_0 i p : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : g (i + 3) ≠ 2) (h_no11 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (hi : M_0 ≤ i + 1)
    (hp_lt : p < i + 1) (hp_eq : g p = g (i + 1))
    (hp_no : ∀ k, p < k → k < i + 1 → g k ≠ g (i + 1)) :
    i + 1 - p ≠ g i := by {
  intro hdist
  exact h_no2 (isVanEckFrom_two_of_resonance g M_0 i h_rec h_no11 hi
    ⟨p, hp_lt, hp_eq, hp_no, hdist⟩)
}

/-- Mandatory Intermediate Shielding Lemma: in a `2`-free, `(1, 1)`-free tail, whenever
`g j = g (j + X)` (`1 ≤ X`) and `g (j + X - 1) = X`, `g j` occurs strictly inside `(j, j + X)`. -/
theorem isVanEckFrom_mandatory_shield_of_echo (g : ℕ → ℕ) (M_0 j X : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 1 ≤ X) (hj : M_0 ≤ j + X)
    (h_no2 : g (j + X + 2) ≠ 2) (h_no11 : ¬ (g (j + X - 1) = 1 ∧ g (j + X) = 1))
    (h_val : g (j + X - 1) = X) (h_echo : g j = g (j + X)) :
    ∃ k, j < k ∧ k < j + X ∧ g k = g (j + X) := by {
  by_contra h_none
  push Not at h_none
  let i := j + X - 1
  have hi_add1 : i + 1 = j + X := by { omega }
  have hi_add3 : i + 3 = j + X + 2 := by { omega }
  have hres : IsResonanceFrom g i := by {
    refine ⟨j, by { omega }, ?_, ?_, ?_⟩
    · rw [hi_add1]
      exact h_echo
    · intro k hk1 hk2
      rw [hi_add1] at hk2 ⊢
      exact h_none k hk1 hk2
    · change j + X - 1 + 1 - j = g (j + X - 1)
      rw [h_val]
      omega
  }
  have h2 := isVanEckFrom_two_of_resonance g M_0 i h_rec (by {
    rw [hi_add1]
    exact h_no11
  }) (by { omega }) hres
  rw [hi_add3] at h2
  exact h_no2 h2
}

/-- Two-step grandparent backward echo: if `0 < g i`, `0 < g (i + 1)`, and `M_0 < i - g (i + 1)`,
then `p = i - g (i + 1)` carries `g p = g i` and `p - 1` links back by `g i` to `p - 1 - g i`. -/
lemma isVanEckFrom_two_step_grandparent_echo (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hX : 0 < g i) (hY : 0 < g (i + 1)) (hp : M_0 < i - g (i + 1)) :
    g (i + 1) ≤ i ∧ g (i - g (i + 1)) = g i ∧ g i ≤ i - g (i + 1) - 1 ∧
      g (i - g (i + 1) - 1 - g i) = g (i - g (i + 1) - 1) := by {
  have hl1 := isVanEckFrom_pos_link g M_0 i h_rec (by { omega }) hY
  let p := i - g (i + 1)
  have hp_eq : p - 1 + 1 = p := by { omega }
  have hp_pos : 0 < g (p - 1 + 1) := by {
    rw [hp_eq, hl1.2.1]
    exact hX
  }
  have hl2 := isVanEckFrom_pos_link g M_0 (p - 1) h_rec (by { omega }) hp_pos
  rw [hp_eq, hl1.2.1] at hl2
  exact ⟨hl1.1, hl1.2.1, hl2.1, hl2.2.1⟩
}

/-- Generalized 2-step grandparent back-pointer injectivity for `IsVanEckFrom`
(porting `vanEck_idx_sub_succ_sub_val_unique` in 14 lines). -/
theorem isVanEckFrom_two_step_backPtr_inj (g : ℕ → ℕ) (M_0 i j : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hiX : 0 < g i) (hiY : 0 < g (i + 1)) (hjX : 0 < g j) (hjY : 0 < g (j + 1))
    (hpi : M_0 < i - g (i + 1)) (hpj : M_0 < j - g (j + 1))
    (h_eq : i - g (i + 1) - 1 - g i = j - g (j + 1) - 1 - g j) : i = j := by {
  have hei := isVanEckFrom_two_step_grandparent_echo g M_0 i h_rec hiX hiY hpi
  have hej := isVanEckFrom_two_step_grandparent_echo g M_0 j h_rec hjX hjY hpj
  let pi := i - g (i + 1)
  let pj := j - g (j + 1)
  have hpi_s : pi - 1 + 1 = pi := by { omega }
  have hpj_s : pj - 1 + 1 = pj := by { omega }
  have hpi_pos : 0 < g (pi - 1 + 1) := by {
    rw [hpi_s, hei.2.1]
    exact hiX
  }
  have hpj_pos : 0 < g (pj - 1 + 1) := by {
    rw [hpj_s, hej.2.1]
    exact hjX
  }
  have hp_sub : (pi - 1) - g (pi - 1 + 1) = (pj - 1) - g (pj - 1 + 1) := by {
    rw [hpi_s, hpj_s, hei.2.1, hej.2.1]
    exact h_eq
  }
  have hp_eq := isVanEckFrom_backPtr_inj g M_0 (pi - 1) (pj - 1) h_rec
    (by { omega }) (by { omega }) hpi_pos hpj_pos hp_sub
  exact isVanEckFrom_backPtr_inj g M_0 i j h_rec
    (by { omega }) (by { omega }) hiY hjY (by { omega })
}

/-- Simultaneous 4-term `(X, Y, Z, W)` backward-echo & non-resonance system in a `2`-free tail. -/
theorem isVanEckFrom_four_term_chord_system (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i) (hY : 0 < g (i + 1)) (hZ : 0 < g (i + 2)) (hW : 0 < g (i + 3))
    (h_no2_1 : g (i + 3) ≠ 2) (h_no2_2 : g (i + 4) ≠ 2)
    (h_no11_0 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (h_no11_1 : ¬ (g (i + 1) = 1 ∧ g (i + 2) = 1)) :
    g (i - g (i + 1)) = g i ∧ g (i + 1 - g (i + 2)) = g (i + 1) ∧
      g (i + 2 - g (i + 3)) = g (i + 2) ∧
      i - g (i + 1) ≠ i + 1 - g (i + 2) ∧ i + 1 - g (i + 2) ≠ i + 2 - g (i + 3) ∧
      i - g (i + 1) ≠ i + 2 - g (i + 3) ∧ g i ≠ g (i + 2) ∧ g (i + 1) ≠ g (i + 3) := by {
  have hl0 := isVanEckFrom_pos_link g M_0 i h_rec hi hY
  have hl1 := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) hZ
  have hl2 := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) hW
  have hne01 : i - g (i + 1) ≠ i + 1 - g (i + 2) := fun he => by {
    have := isVanEckFrom_backPtr_inj g M_0 i (i + 1) h_rec hi (by { omega }) hY hZ he
    omega
  }
  have hne12 : i + 1 - g (i + 2) ≠ i + 2 - g (i + 3) := fun he => by {
    have := isVanEckFrom_backPtr_inj g M_0 (i + 1) (i + 2) h_rec
      (by { omega }) (by { omega }) hZ hW he
    omega
  }
  have hne02 : i - g (i + 1) ≠ i + 2 - g (i + 3) := fun he => by {
    have := isVanEckFrom_backPtr_inj g M_0 i (i + 2) h_rec hi (by { omega }) hY hW he
    omega
  }
  exact ⟨hl0.2.1, hl1.2.1, hl2.2.1, hne01, hne12, hne02,
    no_step_two_repeat_from g M_0 i h_rec h_no2_1 h_no11_0 (by { omega }),
    no_step_two_repeat_from g M_0 (i + 1) h_rec h_no2_2 h_no11_1 (by { omega })⟩
}

/-!
## Section 2: The 5-Chord Injectivity Table & Parametric Forbidden Positive Triples `(X, Y, Z)`
-/

/-- 1-Step Shift Obstruction: for every `k ≥ 1` and `m > M_0` with `0 < g m`,
`g (m + k) ≠ g m + k`. -/
theorem isVanEckFrom_pos_shift_forbidden (g : ℕ → ℕ) (M_0 m k : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 < m) (hk : 1 ≤ k) (h_pos : 0 < g m) :
    g (m + k) ≠ g m + k := by {
  intro heq
  have hm_eq : m - 1 + 1 = m := by { omega }
  have hmk_eq : m + k - 1 + 1 = m + k := by { omega }
  have h1 : 0 < g (m - 1 + 1) := by {
    rw [hm_eq]
    exact h_pos
  }
  have h2 : 0 < g (m + k - 1 + 1) := by {
    rw [hmk_eq, heq]
    omega
  }
  have hle := isVanEckFrom_succ_le g M_0 (m - 1) h_rec (by { omega })
  rw [hm_eq] at hle
  have hptr : (m - 1) - g (m - 1 + 1) = (m + k - 1) - g (m + k - 1 + 1) := by {
    rw [hm_eq, hmk_eq, heq]
    omega
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 (m - 1) (m + k - 1) h_rec
    (by { omega }) (by { omega }) h1 h2 hptr
  omega
}

/-- No adjacent `(X, X + 1)` pair (`0 < g m → g (m + 1) ≠ g m + 1`), killing `(3,4), (4,5), ...`. -/
lemma isVanEckFrom_no_succ_pair (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 < m) (h_pos : 0 < g m) : g (m + 1) ≠ g m + 1 := by {
  exact isVanEckFrom_pos_shift_forbidden g M_0 m 1 h_rec hm (by { omega }) h_pos
}

/-- No `(X, Y, X + 2)` triple (`0 < g i → g (i + 2) ≠ g i + 2`), even when `Y = 0` (`(3, 0, 5)`). -/
lemma isVanEckFrom_no_skip_add_two (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 < i) (h_pos : 0 < g i) : g (i + 2) ≠ g i + 2 := by {
  exact isVanEckFrom_pos_shift_forbidden g M_0 i 2 h_rec hi (by { omega }) h_pos
}

/-- Grandparent Shift Obstruction: for every `k ≥ 1`, if `0 < g i`, `0 < g (i + 1)`, and
`M_0 < i - g (i + 1)`, then `g (i + k) ≠ g i + g (i + 1) + k`. -/
theorem isVanEckFrom_no_grandparent_sum_offset (g : ℕ → ℕ) (M_0 i k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hp : M_0 < i - g (i + 1)) (hk : 1 ≤ k) :
    g (i + k) ≠ g i + g (i + 1) + k := by {
  intro heq
  have he := isVanEckFrom_two_step_grandparent_echo g M_0 i h_rec hX hY hp
  let m1 := i - g (i + 1) - 1
  let m2 := i + k - 1
  have hm1_s : m1 + 1 = i - g (i + 1) := by { omega }
  have hm2_s : m2 + 1 = i + k := by { omega }
  have h1 : 0 < g (m1 + 1) := by {
    rw [hm1_s, he.2.1]
    exact hX
  }
  have h2 : 0 < g (m2 + 1) := by {
    rw [hm2_s, heq]
    omega
  }
  have hptr : m1 - g (m1 + 1) = m2 - g (m2 + 1) := by {
    rw [hm1_s, hm2_s, he.2.1, heq]
    have hle : g i ≤ i - g (i + 1) - 1 := he.2.2.1
    omega
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 m1 m2 h_rec
    (by { omega }) (by { omega }) h1 h2 hptr
  omega
}

/-- No `(X, Y, X + Y + 2)` triple (including `(1, Y, Y + 3)` when `X = 1`). -/
lemma isVanEckFrom_no_sum_add_two_triple (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hX : 0 < g i) (hY : 0 < g (i + 1)) (hp : M_0 < i - g (i + 1)) :
    g (i + 2) ≠ g i + g (i + 1) + 2 := by {
  exact isVanEckFrom_no_grandparent_sum_offset g M_0 i 2 h_rec hX hY hp (by { omega })
}

/-- Crossed-Grandparent Obstruction: `(X, Y, X + 1)` is unconditionally impossible for ALL
`X > 0, Y > 0` (`M_0 + g (i + 1) < i`, `M_0 + g i < i`), even without `2`-freeness! -/
theorem isVanEckFrom_no_crossed_add_one_triple (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hp1 : M_0 + g (i + 1) < i) (hp2 : M_0 + g i < i) :
    g (i + 2) ≠ g i + 1 := by {
  intro hZ
  have hne_XY : g i ≠ g (i + 1) := by {
    intro heq_XY
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) heq_XY
    omega
  }
  have he1 := isVanEckFrom_two_step_grandparent_echo g M_0 i h_rec hX hY (by { omega })
  have hi2 : i + 1 + 1 = i + 2 := by { omega }
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by {
    rw [hi2]
    omega
  })
  rw [hi2] at hlZ
  have hsubZ : i + 1 - g (i + 2) = i - g i := by { omega }
  rw [hsubZ] at hlZ
  let m1 := i - g (i + 1) - 1
  let m2 := i - g i - 1
  have hm1_s : m1 + 1 = i - g (i + 1) := by { omega }
  have hm2_s : m2 + 1 = i - g i := by { omega }
  have h1 : 0 < g (m1 + 1) := by {
    rw [hm1_s, he1.2.1]
    exact hX
  }
  have h2 : 0 < g (m2 + 1) := by {
    rw [hm2_s, hlZ.2.1]
    exact hY
  }
  have hle2 : g (i + 1) ≤ m2 := by {
    have hle := isVanEckFrom_succ_le g M_0 m2 h_rec (by { omega })
    rw [hm2_s, hlZ.2.1] at hle
    exact hle
  }
  have hptr : m1 - g (m1 + 1) = m2 - g (m2 + 1) := by {
    rw [hm1_s, hm2_s, he1.2.1, hlZ.2.1]
    have hle1 : g i ≤ i - g (i + 1) - 1 := he1.2.2.1
    change i - g (i + 1) - 1 - g i = i - g i - 1 - g (i + 1)
    omega
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 m1 m2 h_rec
    (by { omega }) (by { omega }) h1 h2 hptr
  change i - g (i + 1) - 1 = i - g i - 1 at hinj
  omega
}

/-- 1-Step vs 2-Step Sum Obstruction: `g i + 1 ≠ g (i + 1) + g (i + 2)` whenever
`0 < g (i + 1)`, `2 ≤ g (i + 2)`, and `M_0 + g (i + 2) ≤ i` (killing `(5,3,3), (6,4,3)`). -/
theorem isVanEckFrom_no_sum_eq_first_add_one_triple (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hY : 0 < g (i + 1)) (hZ : 2 ≤ g (i + 2))
    (hp : M_0 + g (i + 2) ≤ i) :
    g i + 1 ≠ g (i + 1) + g (i + 2) := by {
  intro hsum
  have hX : 0 < g i := by { omega }
  have hi2 : i + 1 + 1 = i + 2 := by { omega }
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by {
    rw [hi2]
    omega
  })
  rw [hi2] at hlZ
  let m0 := i - 1
  let m2 := i - g (i + 2)
  have hm0_s : m0 + 1 = i := by { omega }
  have hm2_s : m2 + 1 = i + 1 - g (i + 2) := by { omega }
  have h0 : 0 < g (m0 + 1) := by {
    rw [hm0_s]
    exact hX
  }
  have h2 : 0 < g (m2 + 1) := by {
    rw [hm2_s, hlZ.2.1]
    exact hY
  }
  have hle0 := isVanEckFrom_succ_le g M_0 m0 h_rec (by { omega })
  have hle2 := isVanEckFrom_succ_le g M_0 m2 h_rec (by { omega })
  rw [hm0_s] at hle0
  rw [hm2_s, hlZ.2.1] at hle2
  have hptr : m0 - g (m0 + 1) = m2 - g (m2 + 1) := by {
    rw [hm0_s, hm2_s, hlZ.2.1]
    change i - 1 - g i = i - g (i + 2) - g (i + 1)
    omega
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 m0 m2 h_rec
    (by { omega }) (by { omega }) h0 h2 hptr
  change i - 1 = i - g (i + 2) at hinj
  omega
}

/-- Unified Master Obstruction Table for positive triples `(g i, g (i + 1), g (i + 2))` in a
`2`-free, `(1, 1)`-free `IsVanEckFrom` tail. -/
theorem isVanEckFrom_positive_triple_obstruction_master (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hp1 : M_0 + g (i + 1) < i) (hp2 : M_0 + g i < i) (hp3 : M_0 + g (i + 2) ≤ i)
    (h_no2 : g (i + 3) ≠ 2) (h_no11 : ¬ (g i = 1 ∧ g (i + 1) = 1)) :
    g (i + 2) ≠ g i ∧ (g i = g (i + 1) → g (i + 2) = 1) ∧
      g (i + 1) ≠ g i + 1 ∧ g (i + 2) ≠ g (i + 1) + 1 ∧
      g (i + 2) ≠ g i + 2 ∧ g (i + 2) ≠ g i + 1 ∧
      g (i + 2) ≠ g i + g (i + 1) + 2 ∧
      (2 ≤ g (i + 2) → g i + 1 ≠ g (i + 1) + g (i + 2)) := by {
  refine ⟨(no_step_two_repeat_from g M_0 i h_rec h_no2 h_no11 (by { omega })).symm, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega })
  · exact isVanEckFrom_no_succ_pair g M_0 i h_rec (by { omega }) hX
  · exact isVanEckFrom_no_succ_pair g M_0 (i + 1) h_rec (by { omega }) hY
  · exact isVanEckFrom_no_skip_add_two g M_0 i h_rec (by { omega }) hX
  · exact isVanEckFrom_no_crossed_add_one_triple g M_0 i h_rec hX hY hp1 hp2
  · exact isVanEckFrom_no_sum_add_two_triple g M_0 i h_rec hX hY (by { omega })
  · intro hZ2
    exact isVanEckFrom_no_sum_eq_first_add_one_triple g M_0 i h_rec hY hZ2 hp3
}

/-!
## Section 3: 3-Rung Stutter Echo Progression & `(X, X, 1, W)` / `(1, X, 3)` Obstructions
-/

/-- `(1, X, 3)` is unconditionally impossible for EVERY `X : ℕ` (`M_0 + 2 ≤ i`, no `2`-freeness
needed): `g i = 1` forces `g (i - 2) = g (i - 1)`, blocking gap `3` at `i + 2`. -/
theorem isVanEckFrom_one_skip_three_impossible (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 2 ≤ i) (h1 : g i = 1) :
    g (i + 2) ≠ 3 := by {
  intro h3
  have hi_sub : i - 2 + 2 = i := by { omega }
  have hprev : g (i - 2) = g (i - 1) := by {
    have h1' : g (i - 2 + 2) = 1 := by {
      rw [hi_sub]
      exact h1
    }
    have heq := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i - 2) h_rec (by { omega })).mp h1'
    have hs1 : i - 2 + 1 = i - 1 := by { omega }
    rw [hs1] at heq
    exact heq
  }
  have hi2 : i + 1 + 1 = i + 2 := by { omega }
  have hl := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by {
    rw [hi2]
    omega
  })
  rw [hi2] at hl
  have hsub3 : i + 1 - g (i + 2) = i - 2 := by { omega }
  rw [hsub3] at hl
  have hno := hl.2.2 (i - 1) (by { omega }) (by { omega })
  exact hno (hprev.symm.trans hl.2.1)
}

/-- First-rung stutter echo: if `2 ≤ g i` and `g i = g (i + 1)` (`M_0 + 1 + g i ≤ i`), then
`g (i - g i) = g i` (no `g i` in `(i - g i, i)`), `g (i - 1) ≠ g i`, and
`g (i - 1 - g i) = g (i - 1)` (no `g (i - 1)` in `(i - 1 - g i, i - 1)`). -/
lemma isVanEckFrom_stutter_first_echo (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 1 + g i ≤ i) (hX : 2 ≤ g i) (heq : g i = g (i + 1)) :
    g (i - g i) = g i ∧ (∀ k, i - g i < k → k < i → g k ≠ g i) ∧
      g (i - 1) ≠ g i ∧ g (i - 1 - g i) = g (i - 1) ∧
      (∀ k, i - 1 - g i < k → k < i - 1 → g k ≠ g (i - 1)) := by {
  have hlX := isVanEckFrom_pos_link g M_0 i h_rec (by { omega }) (by { omega })
  rw [← heq] at hlX
  have hne : g (i - 1) ≠ g i := hlX.2.2 (i - 1) (by { omega }) (by { omega })
  have hi1 : i - 1 + 1 = i := by { omega }
  have hlB := isVanEckFrom_pos_link g M_0 (i - 1) h_rec (by { omega }) (by {
    rw [hi1]
    omega
  })
  rw [hi1] at hlB
  exact ⟨hlX.2.1, hlX.2.2, hne, hlB.2.1, hlB.2.2⟩
}

/-- 3-Rung Stutter Arithmetic Progression Theorem: when `2 ≤ g i` and `g i = g (i + 1)`
(`M_0 + 1 + 2 * g i ≤ i`), `g (i - 1)` repeats back along `{i - 1 - 2*g i, i - 1 - g i, i - 1}`
as consecutive occurrences! -/
theorem isVanEckFrom_stutter_three_rung_echo (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 1 + 2 * g i ≤ i) (hX : 2 ≤ g i)
    (heq : g i = g (i + 1)) :
    g (i - g i) = g i ∧ g (i - 1) ≠ g i ∧
      g (i - 1 - g i) = g (i - 1) ∧ (∀ k, i - 1 - g i < k → k < i - 1 → g k ≠ g (i - 1)) ∧
      g (i - 1 - 2 * g i) = g (i - 1) ∧
      (∀ k, i - 1 - 2 * g i < k → k < i - 1 - g i → g k ≠ g (i - 1)) := by {
  have h1 := isVanEckFrom_stutter_first_echo g M_0 i h_rec (by { omega }) hX heq
  let m := i - 1 - g i
  have hm_s : m + 1 = i - g i := by { omega }
  have hl2 := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) (by {
    rw [hm_s, h1.1]
    omega
  })
  rw [hm_s, h1.1, h1.2.2.2.1] at hl2
  have hsub2 : m - g i = i - 1 - 2 * g i := by { omega }
  rw [hsub2] at hl2
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, hl2.2.1, hl2.2.2⟩
}

/-- Helper: extract previous `1`-link when `g i = g (i + 1)` and `g (i + 3) > 0`. -/
lemma isVanEckFrom_stutter_step3_one_link (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 1) (heq : g i = g (i + 1)) (hW : 0 < g (i + 3)) :
    g (i + 2) = 1 ∧ g (i + 3) ≤ i + 2 ∧ g (i + 2 - g (i + 3)) = 1 ∧
      ∀ k, i + 2 - g (i + 3) < k → k < i + 2 → g k ≠ 1 := by {
  have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi heq
  have hi3 : i + 2 + 1 = i + 3 := by { omega }
  have hl := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (by {
    rw [hi3]
    exact hW
  })
  rw [hi3, hz1] at hl
  exact ⟨hz1, hl.1, hl.2.1, hl.2.2⟩
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = 1`. -/
lemma isVanEckFrom_stutter_step3_ne_one (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i + 1) (hX : 2 ≤ g i) (heq : g i = g (i + 1)) :
    g (i + 3) ≠ 1 := by {
  intro hW
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec hi heq (by { omega })
  have hsub : i + 2 - g (i + 3) = i + 1 := by { omega }
  rw [hsub] at hl
  omega
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = X` (`(X, X, 1, X)` impossible). -/
lemma isVanEckFrom_stutter_step3_ne_self (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 2 + g i ≤ i) (hX : 2 ≤ g i) (heq : g i = g (i + 1)) :
    g (i + 3) ≠ g i := by {
  intro hW
  have hf := isVanEckFrom_stutter_first_echo g M_0 i h_rec (by { omega }) hX heq
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  let m := i - g i
  have hm2 : m + 2 = i + 2 - g (i + 3) := by { omega }
  have h1 : g (m + 2) = 1 := by {
    rw [hm2]
    exact hl.2.2.1
  }
  have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 m h_rec (by { omega })).mp h1
  have hm1 : m + 1 = i + 1 - g i := by { omega }
  rw [hm1] at hcon
  have hk_eq : g (i + 1 - g i) = g i := hcon.symm.trans hf.1
  exact hf.2.1 (i + 1 - g i) (by { omega }) (by { omega }) hk_eq
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = X + 1` (`(X, X, 1, X + 1)` impossible). -/
lemma isVanEckFrom_stutter_step3_ne_add_one (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 2 + g i ≤ i) (hX : 2 ≤ g i) (heq : g i = g (i + 1)) :
    g (i + 3) ≠ g i + 1 := by {
  intro hW
  have hf := isVanEckFrom_stutter_first_echo g M_0 i h_rec (by { omega }) hX heq
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  let m := i - 1 - g i
  have hm2 : m + 2 = i + 2 - g (i + 3) := by { omega }
  have h1 : g (m + 2) = 1 := by {
    rw [hm2]
    exact hl.2.2.1
  }
  have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 m h_rec (by { omega })).mp h1
  have hm1 : m + 1 = i - g i := by { omega }
  rw [hm1] at hcon
  exact hf.2.2.1 (hf.2.2.2.1.symm.trans (hcon.trans hf.1))
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = X + 2` (`(X, X, 1, X + 2)` impossible). -/
lemma isVanEckFrom_stutter_step3_ne_add_two (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 1 + g i ≤ i) (hX : 2 ≤ g i) (heq : g i = g (i + 1)) :
    g (i + 3) ≠ g i + 2 := by {
  intro hW
  have hf := isVanEckFrom_stutter_first_echo g M_0 i h_rec hi hX heq
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  have hsub : i + 2 - g (i + 3) = i - g i := by { omega }
  have h1 : g (i - g i) = 1 := by {
    rw [← hsub]
    exact hl.2.2.1
  }
  omega
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = X + 3` (`(X, X, 1, X + 3)` impossible). -/
lemma isVanEckFrom_stutter_step3_ne_add_three (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 1 + g i ≤ i) (hX : 2 ≤ g i)
    (heq : g i = g (i + 1)) :
    g (i + 3) ≠ g i + 3 := by {
  intro hW
  have hf := isVanEckFrom_stutter_first_echo g M_0 i h_rec hi hX heq
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  have hsub : i + 2 - g (i + 3) = i - 1 - g i := by { omega }
  have h1 : g (i - 1 - g i) = 1 := by {
    rw [← hsub]
    exact hl.2.2.1
  }
  have hno := hl.2.2.2 (i - 1) (by { omega }) (by { omega })
  exact hno (hf.2.2.2.1.symm.trans h1)
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = 2 * X + 1` via 3-rung echo! -/
lemma isVanEckFrom_stutter_step3_ne_two_mul_add_one (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 2 + 2 * g i ≤ i) (hX : 2 ≤ g i)
    (heq : g i = g (i + 1)) :
    g (i + 3) ≠ 2 * g i + 1 := by {
  intro hW
  have h3 := isVanEckFrom_stutter_three_rung_echo g M_0 i h_rec (by { omega }) hX heq
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  let m := i - 1 - 2 * g i
  have hm2 : m + 2 = i + 2 - g (i + 3) := by { omega }
  have h1 : g (m + 2) = 1 := by {
    rw [hm2]
    exact hl.2.2.1
  }
  have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 m h_rec (by { omega })).mp h1
  have hm1 : m + 1 = i - 2 * g i := by { omega }
  rw [hm1] at hcon
  have hk_eq : g (i - 2 * g i) = g (i - 1) := hcon.symm.trans h3.2.2.2.2.1
  exact h3.2.2.2.2.2 (i - 2 * g i) (by { omega }) (by { omega }) hk_eq
}

/-- Stutter `(X, X, 1)` (`X ≥ 2`) forbids `g (i + 3) = 2 * X + 3` via 3-rung echo! -/
lemma isVanEckFrom_stutter_step3_ne_two_mul_add_three (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 1 + 2 * g i ≤ i) (hX : 2 ≤ g i)
    (heq : g i = g (i + 1)) :
    g (i + 3) ≠ 2 * g i + 3 := by {
  intro hW
  have h3 := isVanEckFrom_stutter_three_rung_echo g M_0 i h_rec hi hX heq
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  have hsub : i + 2 - g (i + 3) = i - 1 - 2 * g i := by { omega }
  have h1 : g (i - 1 - 2 * g i) = 1 := by {
    rw [← hsub]
    exact hl.2.2.1
  }
  have hno := hl.2.2.2 (i - 1) (by { omega }) (by { omega })
  exact hno (h3.2.2.2.2.1.symm.trans h1)
}

/-- Seven-Value Stutter Exclusion Theorem: after `(X, X)` (`X ≥ 2`), `g (i + 2) = 1` and
`g (i + 3)` unconditionally avoids `{1, X, X + 1, X + 2, X + 3, 2 * X + 1, 2 * X + 3}`! -/
theorem isVanEckFrom_stutter_next_forbidden_master (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 2 + 2 * g i ≤ i) (hX : 2 ≤ g i)
    (heq : g i = g (i + 1)) :
    g (i + 2) = 1 ∧ g (i + 3) ≠ 1 ∧ g (i + 3) ≠ g i ∧ g (i + 3) ≠ g i + 1 ∧
      g (i + 3) ≠ g i + 2 ∧ g (i + 3) ≠ g i + 3 ∧
      g (i + 3) ≠ 2 * g i + 1 ∧ g (i + 3) ≠ 2 * g i + 3 := by {
  refine ⟨isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) heq,
    isVanEckFrom_stutter_step3_ne_one g M_0 i h_rec (by { omega }) hX heq,
    isVanEckFrom_stutter_step3_ne_self g M_0 i h_rec (by { omega }) hX heq,
    isVanEckFrom_stutter_step3_ne_add_one g M_0 i h_rec (by { omega }) hX heq,
    isVanEckFrom_stutter_step3_ne_add_two g M_0 i h_rec (by { omega }) hX heq,
    isVanEckFrom_stutter_step3_ne_add_three g M_0 i h_rec (by { omega }) hX heq,
    isVanEckFrom_stutter_step3_ne_two_mul_add_one g M_0 i h_rec hi hX heq,
    isVanEckFrom_stutter_step3_ne_two_mul_add_three g M_0 i h_rec (by { omega }) hX heq⟩
}

/-- `(3, 3)` Stutter Jump Theorem: in a `2`-free tail once `1` has appeared before `i + 2`,
`g i = 3 ∧ g (i + 1) = 3` (`M_0 + 8 ≤ i`) forces `g (i + 2) = 1`, `8 ≤ g (i + 3)`, and
`g (i + 3) ≠ 9`! -/
theorem isVanEckFrom_three_stutter_gap_ge_eight (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 8 ≤ i) (h30 : g i = 3) (h31 : g (i + 1) = 3)
    (h_no2 : g (i + 3) ≠ 2) (h_seen1 : ∃ r < i + 2, g r = 1) :
    g (i + 2) = 1 ∧ 8 ≤ g (i + 3) ∧ g (i + 3) ≠ 9 := by {
  have hm := isVanEckFrom_stutter_next_forbidden_master g M_0 i h_rec
    (by { omega }) (by { omega }) (h30.trans h31.symm)
  rcases h_seen1 with ⟨r, hr_lt, hr1⟩
  have hi3 : i + 2 + 1 = i + 3 := by { omega }
  have hpos : 0 < g (i + 2 + 1) := (isVanEckFrom_pos_iff_seen g M_0 (i + 2) h_rec
    (by { omega })).mpr ⟨r, hr_lt, hr1.trans hm.1.symm⟩
  rw [hi3] at hpos
  exact ⟨hm.1, by { omega }, by { omega }⟩
}

/-!
## Section 4: Dynamic Refutation of `track_pigeonhole_no_go` & Post-Stutter `3`-Clearance
-/

/-- Unique `{3, 4}` triple in a `2`-free tail: if `g i, g (i + 1), g (i + 2) ∈ {3, 4}`
(`M_0 < i`, `g (i + 3) ≠ 2`), then `(g i, g (i + 1), g (i + 2)) = (4, 3, 3)` and `g (i + 3) = 1`. -/
theorem isVanEckFrom_three_four_triple_unique (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 < i) (h_no2 : g (i + 3) ≠ 2)
    (hb0 : 3 ≤ g i ∧ g i ≤ 4) (hb1 : 3 ≤ g (i + 1) ∧ g (i + 1) ≤ 4)
    (hb2 : 3 ≤ g (i + 2) ∧ g (i + 2) ≤ 4) :
    g i = 4 ∧ g (i + 1) = 3 ∧ g (i + 2) = 3 ∧ g (i + 3) = 1 := by {
  have hsucc0 := isVanEckFrom_no_succ_pair g M_0 i h_rec hi (by { omega })
  have hsucc1 := isVanEckFrom_no_succ_pair g M_0 (i + 1) h_rec (by { omega }) (by { omega })
  have hrep := no_step_two_repeat_from g M_0 i h_rec h_no2 (by { omega }) (by { omega })
  have heq01 : g i ≠ g (i + 1) := by {
    intro he
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) he
    omega
  }
  have hv : g i = 4 ∧ g (i + 1) = 3 ∧ g (i + 2) = 3 := by { omega }
  have hz3 := isVanEckFrom_consec_eq_emits_one g M_0 (i + 1) h_rec (by { omega })
    (hv.2.1.trans hv.2.2.symm)
  have hi3 : i + 1 + 2 = i + 3 := by { omega }
  rw [hi3] at hz3
  exact ⟨hv.1, hv.2.1, hv.2.2, hz3⟩
}

/-- Dynamic Refutation of `CollisionLemma.track_pigeonhole_no_go`: while a pure non-Van-Eck
sequence in `{3, 4}` can avoid step-2 repeats forever, NO `2`-free `IsVanEckFrom` sequence can
stay in `{3, 4}` for even `4` consecutive terms! -/
theorem isVanEckFrom_no_four_in_three_four (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 < i) (h_no2 : g (i + 3) ≠ 2)
    (hb0 : 3 ≤ g i ∧ g i ≤ 4) (hb1 : 3 ≤ g (i + 1) ∧ g (i + 1) ≤ 4)
    (hb2 : 3 ≤ g (i + 2) ∧ g (i + 2) ≤ 4) (hb3 : 3 ≤ g (i + 3) ∧ g (i + 3) ≤ 4) : False := by {
  have hu := isVanEckFrom_three_four_triple_unique g M_0 i h_rec hi h_no2 hb0 hb1 hb2
  omega
}

/-- Post-stutter `3`-clearance: in a `2`-free tail, `g i = 3 ∧ g (i + 1) = 3` (`M_0 ≤ i + 1`,
`g (i + 4) ≠ 2`) clears `3` from the next THREE positions `i + 2, i + 3, i + 4`! -/
theorem isVanEckFrom_three_stutter_clears_three_steps (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1) (h30 : g i = 3) (h31 : g (i + 1) = 3)
    (h_no2 : g (i + 4) ≠ 2) :
    g (i + 2) = 1 ∧ g (i + 3) ≠ 3 ∧ g (i + 4) ≠ 3 := by {
  have hz2 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi (h30.trans h31.symm)
  have hne3 : g (i + 3) ≠ 3 := by {
    intro he3
    have hrep := no_step_two_repeat_from g M_0 (i + 1) h_rec (by {
      have hi4 : i + 1 + 3 = i + 4 := by { omega }
      rw [hi4]
      exact h_no2
    }) (by { omega }) (by { omega })
    have hi3 : i + 1 + 2 = i + 3 := by { omega }
    rw [hi3] at hrep
    exact hrep (h31.trans he3.symm)
  }
  have hne4 : g (i + 4) ≠ 3 := by {
    intro he4
    have hi4 : i + 3 + 1 = i + 4 := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (i + 3) h_rec (by { omega }) (by {
      rw [hi4]
      omega
    })
    rw [hi4] at hl
    have hsub : i + 3 - g (i + 4) = i := by { omega }
    rw [hsub] at hl
    exact hne3 (hl.2.1.symm.trans h30)
  }
  exact ⟨hz2, hne3, hne4⟩
}

/-!
## Section 5: Parallel-Chord Translation Resonance & The `3/11` `1`-Density Theorem
-/

/-- Parallel-Chord Translation Resonance Theorem: if `(g p, g (p + 2))` makes consecutive returns
in lockstep at `(p + d, p + d + 2)` (`1 ≤ d`, `¬ (d = 1 ∧ g (p + d + 2) = 1)`), then
`g (p + d + 1) = d`, `g (p + d + 3) = d`, and `g (p + d + 4) = 2`! -/
theorem isVanEckFrom_parallel_chord_emits_two (g : ℕ → ℕ) (M_0 p d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : M_0 ≤ p) (hd : 1 ≤ d)
    (hu_eq : g p = g (p + d)) (hu_no : ∀ k, p < k → k < p + d → g k ≠ g (p + d))
    (hv_eq : g (p + 2) = g (p + d + 2))
    (hv_no : ∀ k, p + 2 < k → k < p + d + 2 → g k ≠ g (p + d + 2))
    (h_no11 : ¬ (d = 1 ∧ g (p + d + 2) = 1)) :
    g (p + d + 1) = d ∧ g (p + d + 3) = d ∧ g (p + d + 4) = 2 := by {
  have hgap1 := isVanEckFrom_eq_gap_of_consec g M_0 p (p + d) h_rec
    (by { omega }) (by { omega }) hu_eq hu_no
  have hgap2 := isVanEckFrom_eq_gap_of_consec g M_0 (p + 2) (p + d + 2) h_rec
    (by { omega }) (by { omega }) hv_eq hv_no
  have hs3 : p + d + 2 + 1 = p + d + 3 := by { omega }
  rw [hs3] at hgap2
  have hd1 : g (p + d + 1) = d := by { omega }
  have hd2 : g (p + d + 3) = d := by { omega }
  have htwo := (isVanEckFrom_add_three_eq_two_iff g M_0 (p + d + 1) h_rec
    (by {
      rw [hd1]
      exact h_no11
    }) (by { omega })).mpr (by {
      have hs : p + d + 1 + 2 = p + d + 3 := by { omega }
      rw [hs, hd1, hd2]
    })
  have hs4 : p + d + 1 + 3 = p + d + 4 := by { omega }
  rw [hs4] at htwo
  exact ⟨hd1, hd2, htwo⟩
}

/-- Any two post-cut `1`s in a `2`-free, `(1, 1)`-free tail have distance `≥ 3`. -/
lemma isVanEckFrom_one_dist_ge_three (g : ℕ → ℕ) (M_0 q_1 q_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hq1 : M_0 ≤ q_1) (hlt : q_1 < q_2)
    (h1 : g q_1 = 1) (h2 : g q_2 = 1) :
    3 ≤ q_2 - q_1 := by {
  have hne1 : q_2 ≠ q_1 + 1 := by {
    intro he1
    rw [he1] at h2
    exact h_no11 q_1 ⟨h1, h2⟩
  }
  have hne2 : q_2 ≠ q_1 + 2 := by {
    intro he2
    rw [he2] at h2
    exact no_step_two_repeat_from g M_0 q_1 h_rec (h_no2 (q_1 + 3) (by { omega }))
      (h_no11 q_1) (by { omega }) (h1.trans h2.symm)
  }
  omega
}

/-- Two `1`s at exact distance `3` (`g q = 1 ∧ g (q + 3) = 1`) are automatically consecutive and
emit `g (q + 4) = 3`. -/
lemma isVanEckFrom_one_step_three_emits_three (g : ℕ → ℕ) (M_0 q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hq : M_0 ≤ q) (h1 : g q = 1) (h2 : g (q + 3) = 1) :
    g (q + 4) = 3 := by {
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 q (q + 3) h_rec (by { omega }) (by { omega })
    (h1.trans h2.symm) (fun k hk1 hk2 => by {
      have hcases : k = q + 1 ∨ k = q + 2 := by { omega }
      rcases hcases with rfl | rfl
      · intro hk_eq
        exact h_no11 q ⟨h1, hk_eq.trans h2⟩
      · intro hk_eq
        have hs : q + 2 + 1 = q + 3 := by { omega }
        exact h_no11 (q + 2) ⟨hk_eq.trans h2, by {
          rw [hs]
          exact h2
        }⟩
    })
  have hs4 : q + 3 + 1 = q + 4 := by { omega }
  rw [hs4] at hgap
  omega
}

/-- Any three post-cut `1`s `q_1 < q_2 < q_3` in a `2`-free, `(1, 1)`-free tail satisfy
`7 ≤ q_3 - q_1` (triple step-3 `1`s `(q, q + 3, q + 6)` force `(3, 3, 1, 3)` / `(3, _, 3) → 2`). -/
theorem isVanEckFrom_three_ones_span_ge_seven (g : ℕ → ℕ) (M_0 q_1 q_2 q_3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hq1 : M_0 ≤ q_1)
    (hlt12 : q_1 < q_2) (hlt23 : q_2 < q_3)
    (h1 : g q_1 = 1) (h2 : g q_2 = 1) (h3 : g q_3 = 1) :
    7 ≤ q_3 - q_1 := by {
  have hd1 := isVanEckFrom_one_dist_ge_three g M_0 q_1 q_2 h_rec h_no2 h_no11 hq1 hlt12 h1 h2
  have hd2 := isVanEckFrom_one_dist_ge_three g M_0 q_2 q_3 h_rec h_no2 h_no11
    (by { omega }) hlt23 h2 h3
  by_contra hlt7
  have hq2_eq : q_2 = q_1 + 3 := by { omega }
  have hq3_eq : q_3 = q_1 + 6 := by { omega }
  rw [hq2_eq] at h2
  rw [hq3_eq] at h3
  have hg4 := isVanEckFrom_one_step_three_emits_three g M_0 q_1 h_rec h_no11 hq1 h1 h2
  have hg7 : g (q_1 + 7) = 3 := by {
    have h := isVanEckFrom_one_step_three_emits_three g M_0 (q_1 + 3) h_rec h_no11
      (by { omega }) h2 (by {
        have hs6 : q_1 + 3 + 3 = q_1 + 6 := by { omega }
        rw [hs6]
        exact h3
      })
    have hs7 : q_1 + 3 + 4 = q_1 + 7 := by { omega }
    rw [hs7] at h
    exact h
  }
  have hg5 : g (q_1 + 5) = 3 := by {
    have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (q_1 + 4) h_rec (by { omega })).mp
      (by {
        have hs6 : q_1 + 4 + 2 = q_1 + 6 := by { omega }
        rw [hs6]
        exact h3
      })
    have hs5 : q_1 + 4 + 1 = q_1 + 5 := by { omega }
    rw [hs5] at hcon
    exact hcon.symm.trans hg4
  }
  have hrep := no_step_two_repeat_from g M_0 (q_1 + 5) h_rec
    (h_no2 (q_1 + 5 + 3) (by { omega })) (h_no11 (q_1 + 5)) (by { omega })
  have hs7 : q_1 + 5 + 2 = q_1 + 7 := by { omega }
  rw [hs7] at hrep
  exact hrep (hg5.trans hg7.symm)
}

/-- `1`-Gap Lock Theorem: for ANY four consecutive post-cut `1`s `q_1 < q_2 < q_3 < q_4`,
if `q_4 - q_3 = 3`, then `q_3 - q_2 = q_2 - q_1` and `4 ≤ q_2 - q_1`! -/
theorem isVanEckFrom_one_gap_three_forces_prev_two_eq (g : ℕ → ℕ) (M_0 q_1 q_2 q_3 q_4 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hq1 : M_0 ≤ q_1)
    (hlt12 : q_1 < q_2) (hlt23 : q_2 < q_3) (hlt34 : q_3 < q_4)
    (h1 : g q_1 = 1) (h2 : g q_2 = 1) (h3 : g q_3 = 1) (h4 : g q_4 = 1)
    (hno12 : ∀ k, q_1 < k → k < q_2 → g k ≠ 1)
    (hno23 : ∀ k, q_2 < k → k < q_3 → g k ≠ 1) (hd3 : q_4 - q_3 = 3) :
    q_3 - q_2 = q_2 - q_1 ∧ 4 ≤ q_2 - q_1 := by {
  have hg_q2 := isVanEckFrom_eq_gap_of_consec g M_0 q_1 q_2 h_rec (by { omega }) hlt12
    (h1.trans h2.symm) (fun k hk1 hk2 => by {
      rw [h2]
      exact hno12 k hk1 hk2
    })
  have hg_q3 := isVanEckFrom_eq_gap_of_consec g M_0 q_2 q_3 h_rec (by { omega }) hlt23
    (h2.trans h3.symm) (fun k hk1 hk2 => by {
      rw [h3]
      exact hno23 k hk1 hk2
    })
  have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (q_3 + 1) h_rec (by { omega })).mp
    (by {
      have hs : q_3 + 1 + 2 = q_4 := by { omega }
      rw [hs]
      exact h4
    })
  have hl := isVanEckFrom_pos_link g M_0 (q_3 + 1) h_rec (by { omega }) (by {
    rw [← hcon, hg_q3]
    omega
  })
  rw [← hcon, hg_q3] at hl
  have hsub : q_3 + 1 - (q_3 - q_2) = q_2 + 1 := by { omega }
  rw [hsub, hg_q2] at hl
  have hspan := isVanEckFrom_three_ones_span_ge_seven g M_0 q_2 q_3 q_4 h_rec h_no2 h_no11
    (by { omega }) hlt23 hlt34 h2 h3 h4
  exact ⟨hl.2.1.symm, by { omega }⟩
}

/-- The `3/11` Four-Ones Span Theorem: ANY four post-cut `1`s `q_1 < q_2 < q_3 < q_4` (not even
assumed consecutive!) in a `2`-free, `(1, 1)`-free tail satisfy `11 ≤ q_4 - q_1`! -/
theorem isVanEckFrom_four_ones_span_ge_eleven (g : ℕ → ℕ) (M_0 q_1 q_2 q_3 q_4 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hq1 : M_0 ≤ q_1)
    (hlt12 : q_1 < q_2) (hlt23 : q_2 < q_3) (hlt34 : q_3 < q_4)
    (h1 : g q_1 = 1) (h2 : g q_2 = 1) (h3 : g q_3 = 1) (h4 : g q_4 = 1) :
    11 ≤ q_4 - q_1 := by {
  have hd1 := isVanEckFrom_one_dist_ge_three g M_0 q_1 q_2 h_rec h_no2 h_no11 hq1 hlt12 h1 h2
  have hd3 := isVanEckFrom_one_dist_ge_three g M_0 q_3 q_4 h_rec h_no2 h_no11
    (by { omega }) hlt34 h3 h4
  have hs13 := isVanEckFrom_three_ones_span_ge_seven g M_0 q_1 q_2 q_3 h_rec h_no2 h_no11
    hq1 hlt12 hlt23 h1 h2 h3
  have hs24 := isVanEckFrom_three_ones_span_ge_seven g M_0 q_2 q_3 q_4 h_rec h_no2 h_no11
    (by { omega }) hlt23 hlt34 h2 h3 h4
  by_contra hlt11
  have hq2_eq : q_2 = q_1 + 3 := by { omega }
  have hq3_eq : q_3 = q_1 + 7 := by { omega }
  have hq4_eq : q_4 = q_1 + 10 := by { omega }
  have hno12 : ∀ k, q_1 < k → k < q_2 → g k ≠ 1 := fun k hk1 hk2 hk_eq => by {
    have hd := isVanEckFrom_one_dist_ge_three g M_0 q_1 k h_rec h_no2 h_no11 hq1 hk1 h1 hk_eq
    have hd' := isVanEckFrom_one_dist_ge_three g M_0 k q_2 h_rec h_no2 h_no11
      (by { omega }) hk2 hk_eq h2
    omega
  }
  have hno23 : ∀ k, q_2 < k → k < q_3 → g k ≠ 1 := fun k hk1 hk2 hk_eq => by {
    have hd := isVanEckFrom_one_dist_ge_three g M_0 q_2 k h_rec h_no2 h_no11
      (by { omega }) hk1 h2 hk_eq
    have hd' := isVanEckFrom_one_dist_ge_three g M_0 k q_3 h_rec h_no2 h_no11
      (by { omega }) hk2 hk_eq h3
    omega
  }
  have hlock := isVanEckFrom_one_gap_three_forces_prev_two_eq g M_0 q_1 q_2 q_3 q_4 h_rec
    h_no2 h_no11 hq1 hlt12 hlt23 hlt34 h1 h2 h3 h4 hno12 hno23 (by { omega })
  omega
}

/-- Extract two strictly ordered elements from any `Finset ℕ` of cardinality `≥ 2`. -/
lemma exists_strict_two_of_card_ge_two (S : Finset ℕ) (h : 2 ≤ S.card) :
    ∃ q_1 ∈ S, ∃ q_2 ∈ S, q_1 < q_2 := by {
  have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
  let m := S.min' hne
  have hm : m ∈ S := Finset.min'_mem S hne
  have hcard' : 1 ≤ (S.erase m).card := by {
    rw [Finset.card_erase_of_mem hm]
    omega
  }
  rcases Finset.card_pos.mp (by { omega } : 0 < (S.erase m).card) with ⟨x, hx⟩
  have hne_mx : x ≠ m := (Finset.mem_erase.mp hx).1
  have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
  have hle : m ≤ x := Finset.min'_le S x hxS
  exact ⟨m, hm, x, hxS, lt_of_le_of_ne hle hne_mx.symm⟩
}

/-- Extract three strictly ordered elements from any `Finset ℕ` of cardinality `≥ 3`. -/
lemma exists_strict_three_of_card_ge_three (S : Finset ℕ) (h : 3 ≤ S.card) :
    ∃ q_1 ∈ S, ∃ q_2 ∈ S, ∃ q_3 ∈ S, q_1 < q_2 ∧ q_2 < q_3 := by {
  have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
  let m := S.min' hne
  have hm : m ∈ S := Finset.min'_mem S hne
  have hcard' : 2 ≤ (S.erase m).card := by {
    rw [Finset.card_erase_of_mem hm]
    omega
  }
  rcases exists_strict_two_of_card_ge_two (S.erase m) hcard' with ⟨q2, hq2, q3, hq3, hlt23⟩
  have hne_m2 : q2 ≠ m := (Finset.mem_erase.mp hq2).1
  have hq2S : q2 ∈ S := (Finset.mem_erase.mp hq2).2
  have hq3S : q3 ∈ S := (Finset.mem_erase.mp hq3).2
  have hle : m ≤ q2 := Finset.min'_le S q2 hq2S
  exact ⟨m, hm, q2, hq2S, q3, hq3S, lt_of_le_of_ne hle hne_m2.symm, hlt23⟩
}

/-- Extract four strictly ordered elements from any `Finset ℕ` of cardinality `≥ 4`. -/
lemma exists_strict_four_of_card_ge_four (S : Finset ℕ) (h : 4 ≤ S.card) :
    ∃ q_1 ∈ S, ∃ q_2 ∈ S, ∃ q_3 ∈ S, ∃ q_4 ∈ S, q_1 < q_2 ∧ q_2 < q_3 ∧ q_3 < q_4 := by {
  have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
  let m := S.min' hne
  have hm : m ∈ S := Finset.min'_mem S hne
  have hcard' : 3 ≤ (S.erase m).card := by {
    rw [Finset.card_erase_of_mem hm]
    omega
  }
  rcases exists_strict_three_of_card_ge_three (S.erase m) hcard' with
    ⟨q2, hq2, q3, hq3, q4, hq4, hlt23, hlt34⟩
  have hne_m2 : q2 ≠ m := (Finset.mem_erase.mp hq2).1
  have hq2S : q2 ∈ S := (Finset.mem_erase.mp hq2).2
  have hq3S : q3 ∈ S := (Finset.mem_erase.mp hq3).2
  have hq4S : q4 ∈ S := (Finset.mem_erase.mp hq4).2
  have hle : m ≤ q2 := Finset.min'_le S q2 hq2S
  exact ⟨m, hm, q2, hq2S, q3, hq3S, q4, hq4S, lt_of_le_of_ne hle hne_m2.symm, hlt23, hlt34⟩
}

/-- Helper: in any post-cut window `[a + 1, a + L]` of length `L ≤ 3`, `#1s ≤ 1`. -/
lemma isVanEckFrom_ones_card_le_one_of_le_three (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (ha : M_0 ≤ a) (hL : L ≤ 3) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ 1 := by {
  by_contra hgt
  rcases exists_strict_two_of_card_ge_two _ (by { omega } :
    2 ≤ ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) with
    ⟨q1, hq1, q2, hq2, hlt⟩
  have hf1 := Finset.mem_filter.mp hq1
  have hf2 := Finset.mem_filter.mp hq2
  have hi1 := Finset.mem_Icc.mp hf1.1
  have hi2 := Finset.mem_Icc.mp hf2.1
  have hd := isVanEckFrom_one_dist_ge_three g M_0 q1 q2 h_rec h_no2 h_no11
    (by { omega }) hlt hf1.2 hf2.2
  omega
}

/-- Helper: in any post-cut window `[a + 1, a + L]` of length `L ≤ 7`, `#1s ≤ 2`. -/
lemma isVanEckFrom_ones_card_le_two_of_le_seven (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (ha : M_0 ≤ a) (hL : L ≤ 7) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ 2 := by {
  by_contra hgt
  rcases exists_strict_three_of_card_ge_three _ (by { omega } :
    3 ≤ ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) with
    ⟨q1, hq1, q2, hq2, q3, hq3, hlt12, hlt23⟩
  have hf1 := Finset.mem_filter.mp hq1
  have hf2 := Finset.mem_filter.mp hq2
  have hf3 := Finset.mem_filter.mp hq3
  have hi1 := Finset.mem_Icc.mp hf1.1
  have hi3 := Finset.mem_Icc.mp hf3.1
  have hd := isVanEckFrom_three_ones_span_ge_seven g M_0 q1 q2 q3 h_rec h_no2 h_no11
    (by { omega }) hlt12 hlt23 hf1.2 hf2.2 hf3.2
  omega
}

/-- Helper: in any post-cut window `[a + 1, a + L]` of length `L ≤ 11`, `#1s ≤ 3`. -/
lemma isVanEckFrom_ones_card_le_three_of_le_eleven (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (ha : M_0 ≤ a) (hL : L ≤ 11) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ 3 := by {
  by_contra hgt
  rcases exists_strict_four_of_card_ge_four _ (by { omega } :
    4 ≤ ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) with
    ⟨q1, hq1, q2, hq2, q3, hq3, q4, hq4, hlt12, hlt23, hlt34⟩
  have hf1 := Finset.mem_filter.mp hq1
  have hf2 := Finset.mem_filter.mp hq2
  have hf3 := Finset.mem_filter.mp hq3
  have hf4 := Finset.mem_filter.mp hq4
  have hi1 := Finset.mem_Icc.mp hf1.1
  have hi4 := Finset.mem_Icc.mp hf4.1
  have hd := isVanEckFrom_four_ones_span_ge_eleven g M_0 q1 q2 q3 q4 h_rec h_no2 h_no11
    (by { omega }) hlt12 hlt23 hlt34 hf1.2 hf2.2 hf3.2 hf4.2
  omega
}

/-- Sharp `3/11` Window `1`-Density Theorem: for every `a ≥ M_0` and `L : ℕ`,
`11 * #{n ∈ [a + 1, a + L] : g n = 1} ≤ 3 * L + 10` (tight at `L = 4, 15, 26, ...`)! -/
theorem isVanEckFrom_ones_three_elevenths_window_bound (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (ha : M_0 ≤ a) :
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ 3 * L + 10 := by {
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL0 : L = 0
    · subst hL0
      have hemp : Finset.Icc (a + 1) (a + 0) = ∅ := by { simp }
      rw [hemp]
      simp
    · by_cases hL3 : L ≤ 3
      · have hc := isVanEckFrom_ones_card_le_one_of_le_three g M_0 a L h_rec h_no2 h_no11 ha hL3
        omega
      · by_cases hL7 : L ≤ 7
        · have hc := isVanEckFrom_ones_card_le_two_of_le_seven g M_0 a L h_rec h_no2 h_no11 ha hL7
          omega
        · by_cases hL11 : L ≤ 11
          · have hc := isVanEckFrom_ones_card_le_three_of_le_eleven g M_0 a L h_rec
              h_no2 h_no11 ha hL11
            omega
          · let L' := L - 11
            let S := (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)
            let S0 := (Finset.Icc (a + 1) (a + L')).filter (fun n => g n = 1)
            let T := (Finset.Icc (a + L' + 1) (a + L' + 11)).filter (fun n => g n = 1)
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
            have hT := isVanEckFrom_ones_card_le_three_of_le_eleven g M_0 (a + L') 11
              h_rec h_no2 h_no11 (by { omega }) (le_rfl)
            change 11 * S.card ≤ 3 * L + 10
            change 11 * S0.card ≤ 3 * L' + 10 at h0
            change T.card ≤ 3 at hT
            omega
}

/-!
## Section 6: Global `vanEckNthTerm` Corollaries & Sharp Resonance Bridges to `InfiniteTwos`
-/

/-- Global Crossed-Grandparent Theorem for the Van Eck sequence: for ALL `i : ℕ`, if
`0 < vanEckNthTerm i` and `0 < vanEckNthTerm (i + 1)`, then
`vanEckNthTerm (i + 2) ≠ vanEckNthTerm i + 1` (zero index bounds needed!). -/
theorem vanEck_no_crossed_add_one_triple (i : ℕ) (hX : 0 < vanEckNthTerm i)
    (hY : 0 < vanEckNthTerm (i + 1)) :
    vanEckNthTerm (i + 2) ≠ vanEckNthTerm i + 1 := by {
  have hi2 : 2 ≤ i := by {
    by_contra hlt
    interval_cases i
    · change 0 < 0 at hX
      omega
    · change 0 < 0 at hX
      omega
  }
  have hlX := isVanEckFrom_pos_link vanEckNthTerm 0 (i - 1) (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le _) (by {
      have hs : i - 1 + 1 = i := by { omega }
      rw [hs]
      exact hX
    })
  have hs1 : i - 1 + 1 = i := by { omega }
  rw [hs1] at hlX
  have hlY := isVanEckFrom_pos_link vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le _) hY
  have hpY_pos : 0 < i - vanEckNthTerm (i + 1) := by {
    by_contra h0
    have hz : i - vanEckNthTerm (i + 1) = 0 := by { omega }
    rw [hz] at hlY
    have ha0 : vanEckNthTerm 0 = 0 := rfl
    rw [ha0] at hlY
    omega
  }
  exact isVanEckFrom_no_crossed_add_one_triple vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
    hX hY (by { omega }) (by { omega })
}

/-- Global 1-vs-2-Step Sum Theorem for the Van Eck sequence: for ALL `i : ℕ`, if
`0 < vanEckNthTerm (i + 1)` and `2 ≤ vanEckNthTerm (i + 2)`, then
`vanEckNthTerm i + 1 ≠ vanEckNthTerm (i + 1) + vanEckNthTerm (i + 2)`. -/
theorem vanEck_no_sum_eq_first_add_one_triple (i : ℕ) (hY : 0 < vanEckNthTerm (i + 1))
    (hZ : 2 ≤ vanEckNthTerm (i + 2)) :
    vanEckNthTerm i + 1 ≠ vanEckNthTerm (i + 1) + vanEckNthTerm (i + 2) := by {
  have hs2 : i + 1 + 1 = i + 2 := by { omega }
  have hlZ := isVanEckFrom_pos_link vanEckNthTerm 0 (i + 1) (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le _) (by {
      rw [hs2]
      omega
    })
  rw [hs2] at hlZ
  have hpZ_pos : 0 < i + 1 - vanEckNthTerm (i + 2) := by {
    by_contra h0
    have hz : i + 1 - vanEckNthTerm (i + 2) = 0 := by { omega }
    rw [hz] at hlZ
    have ha0 : vanEckNthTerm 0 = 0 := rfl
    rw [ha0] at hlZ
    omega
  }
  exact isVanEckFrom_no_sum_eq_first_add_one_triple vanEckNthTerm 0 i
    (vanEckNthTerm_isVanEckFrom 0) hY hZ (by { omega })
}

/-- Global `(1, X, 3)` Impossibility Theorem for the Van Eck sequence: for ALL `i : ℕ`,
`vanEckNthTerm i = 1 → vanEckNthTerm (i + 2) ≠ 3`. -/
theorem vanEck_one_skip_three_impossible (i : ℕ) (h1 : vanEckNthTerm i = 1) :
    vanEckNthTerm (i + 2) ≠ 3 := by {
  have hi2 : 2 ≤ i := by {
    by_contra hlt
    interval_cases i
    · change 0 = 1 at h1
      omega
    · change 0 = 1 at h1
      omega
  }
  exact isVanEckFrom_one_skip_three_impossible vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
    (by { omega }) h1
}

/-- Specialization of the `3/11` `1`-density bound directly to `vanEckNthTerm` in any `2`-free
tail (`∀ m > N_0, vanEckNthTerm m ≠ 2`, `N_0 ≤ a`). -/
theorem no_twos_ones_three_elevenths_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : N_0 ≤ a) :
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 1)).card ≤
      3 * L + 10 := by {
  exact isVanEckFrom_ones_three_elevenths_window_bound vanEckNthTerm N_0 a L
    (vanEckNthTerm_isVanEckFrom N_0) h_no_twos vanEck_no_consecutive_ones ha
}

/-- Bundle predicate for a post-cut unbounded `(1, 1)`-free infinite-zero `IsVanEckFrom` ray. -/
def IsPostCutRay (g : ℕ → ℕ) (M_0 : ℕ) : Prop :=
  g 0 = 0 ∧ (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧ (∀ K, ∃ z > K, g z = 0) ∧
    (∀ B, ∃ j, B < g j) ∧ IsVanEckFrom g M_0

/-- Sharp Resonance Bridge to `InfiniteTwos`: if every `IsPostCutRay g M_0` exhibits at least one
post-cut `IsResonanceFrom g i` (`M_0 ≤ i + 1`), then `InfiniteTwos` holds unconditionally! -/
theorem infiniteTwos_of_post_cut_resonance
    (h_res : ∀ g M_0, IsPostCutRay g M_0 → ∃ i, M_0 ≤ i + 1 ∧ IsResonanceFrom g i) :
    InfiniteTwos := by {
  refine (infinite_twos_of_no_post_cut_two_free_tail ?_).2
  intro g M_0 hg0 hg_no2 hg_no11 hg_z hg_unb hg_rec
  rcases h_res g M_0 ⟨hg0, hg_no11, hg_z, hg_unb, hg_rec⟩ with ⟨i, hi_M, hres⟩
  have h2 := isVanEckFrom_two_of_resonance g M_0 i hg_rec (hg_no11 i) hi_M hres
  exact hg_no2 (i + 3) (by { omega }) h2
}

/-- Sharp Unshielded-Echo Bridge to `InfiniteTwos`: if every `IsPostCutRay g M_0` eventually hits
an unshielded forward echo (`g (j + X - 1) = X`, `g j = g (j + X)`, no `g j` in `(j, j + X)`),
then `InfiniteTwos` holds unconditionally! -/
theorem infiniteTwos_of_post_cut_unshielded_echo
    (h_echo : ∀ g M_0, IsPostCutRay g M_0 →
      ∃ j X, 1 ≤ X ∧ M_0 ≤ j + X ∧ g (j + X - 1) = X ∧ g j = g (j + X) ∧
        ∀ k, j < k → k < j + X → g k ≠ g (j + X)) :
    InfiniteTwos := by {
  refine (infinite_twos_of_no_post_cut_two_free_tail ?_).2
  intro g M_0 hg0 hg_no2 hg_no11 hg_z hg_unb hg_rec
  rcases h_echo g M_0 ⟨hg0, hg_no11, hg_z, hg_unb, hg_rec⟩ with
    ⟨j, X, hX, hjM, hval, heq, hno⟩
  have h11 : ¬ (g (j + X - 1) = 1 ∧ g (j + X) = 1) := by {
    have hraw := hg_no11 (j + X - 1)
    have hs : j + X - 1 + 1 = j + X := by { omega }
    rw [hs] at hraw
    exact hraw
  }
  rcases isVanEckFrom_mandatory_shield_of_echo g M_0 j X hg_rec hX hjM
    (hg_no2 (j + X + 2) (by { omega })) h11 hval heq with ⟨k, hk1, hk2, hkeq⟩
  exact hno k hk1 hk2 hkeq
}

/-- Sharp Parallel-Chord Bridge to `InfiniteTwos`: if every `IsPostCutRay g M_0` exhibits a
parallel distance-2 consecutive return (`2 ≤ d`), then `InfiniteTwos` holds unconditionally! -/
theorem infiniteTwos_of_post_cut_parallel_chord
    (h_par : ∀ g M_0, IsPostCutRay g M_0 →
      ∃ p d, M_0 ≤ p ∧ 2 ≤ d ∧ g p = g (p + d) ∧
        (∀ k, p < k → k < p + d → g k ≠ g (p + d)) ∧
        g (p + 2) = g (p + d + 2) ∧
        (∀ k, p + 2 < k → k < p + d + 2 → g k ≠ g (p + d + 2))) :
    InfiniteTwos := by {
  refine (infinite_twos_of_no_post_cut_two_free_tail ?_).2
  intro g M_0 hg0 hg_no2 hg_no11 hg_z hg_unb hg_rec
  rcases h_par g M_0 ⟨hg0, hg_no11, hg_z, hg_unb, hg_rec⟩ with
    ⟨p, d, hpM, hd2, hu_eq, hu_no, hv_eq, hv_no⟩
  have htwo := isVanEckFrom_parallel_chord_emits_two g M_0 p d hg_rec hpM (by { omega })
    hu_eq hu_no hv_eq hv_no (by { omega })
  exact hg_no2 (p + d + 4) (by { omega }) htwo.2.2
}

/-!
## Section 7: Iterated Stutter Cascade `(X, X, 1, 3, U)` & `{1, 3, 4}` Max-Horizon Refutation
-/

/-- Skip-`1` Triple Exclusion `(X, 1, Z)`: when `2 ≤ g i` and `g (i + 1) = 1`
(`M_0 + 3 + 2 * g i ≤ i`), `g (i - 1) = g i` and `g (i + 2)` avoids all 7 stutter values! -/
theorem isVanEckFrom_skip_one_forbidden_master (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 3 + 2 * g i ≤ i) (hX : 2 ≤ g i)
    (h1 : g (i + 1) = 1) :
    g (i - 1) = g i ∧ g (i + 2) ≠ 1 ∧ g (i + 2) ≠ g i ∧ g (i + 2) ≠ g i + 1 ∧
      g (i + 2) ≠ g i + 2 ∧ g (i + 2) ≠ g i + 3 ∧
      g (i + 2) ≠ 2 * g i + 1 ∧ g (i + 2) ≠ 2 * g i + 3 := by {
  have hs2 : i - 1 + 2 = i + 1 := by { omega }
  have hs1 : i - 1 + 1 = i := by { omega }
  have hs3 : i - 1 + 3 = i + 2 := by { omega }
  have hprev : g (i - 1) = g i := by {
    have h1' : g (i - 1 + 2) = 1 := by {
      rw [hs2]
      exact h1
    }
    have heq := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i - 1) h_rec (by { omega })).mp h1'
    rw [hs1] at heq
    exact heq
  }
  have hm := isVanEckFrom_stutter_next_forbidden_master g M_0 (i - 1) h_rec
    (by { omega }) (by { omega }) (by {
      rw [hs1]
      exact hprev
    })
  rw [hs3, hprev] at hm
  exact ⟨hprev, hm.2⟩
}

/-- Helper: in `(X, X, 1, 3)` (`4 ≤ g i`), `g (i - 1) = 1` and `g (i - 3) = g (i - 2)`. -/
lemma isVanEckFrom_stutter_step3_eq_three_back (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 3 ≤ i) (heq : g i = g (i + 1))
    (hW : g (i + 3) = 3) :
    g (i + 2) = 1 ∧ g (i - 1) = 1 ∧ g (i - 3) = g (i - 2) := by {
  have hl := isVanEckFrom_stutter_step3_one_link g M_0 i h_rec (by { omega }) heq (by { omega })
  have hsub : i + 2 - g (i + 3) = i - 1 := by { omega }
  rw [hsub] at hl
  have hs2 : i - 3 + 2 = i - 1 := by { omega }
  have hs1 : i - 3 + 1 = i - 2 := by { omega }
  have hprev : g (i - 3) = g (i - 2) := by {
    have h1' : g (i - 3 + 2) = 1 := by {
      rw [hs2]
      exact hl.2.2.1
    }
    have hc := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i - 3) h_rec (by { omega })).mp h1'
    rw [hs1] at hc
    exact hc
  }
  exact ⟨hl.1, hl.2.2.1, hprev⟩
}

/-- Basic `(X, X, 1, 3)` step-4 exclusion (`4 ≤ g i`): `g (i + 4) ∉ {1, 2, 3, 4, 6}`. -/
lemma isVanEckFrom_stutter_three_step4_basic (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 3 ≤ i) (hX : 4 ≤ g i)
    (heq : g i = g (i + 1)) (hW : g (i + 3) = 3) :
    (g (i + 4) = 0 ∨ 5 ≤ g (i + 4)) ∧ g (i + 4) ≠ 6 := by {
  have hb := isVanEckFrom_stutter_step3_eq_three_back g M_0 i h_rec hi heq hW
  have hs4 : i + 3 + 1 = i + 4 := by { omega }
  constructor
  · by_contra hbad
    have hl := isVanEckFrom_pos_link g M_0 (i + 3) h_rec (by { omega }) (by {
      rw [hs4]
      omega
    })
    rw [hs4, hW] at hl
    have hcases : i + 3 - g (i + 4) = i - 1 ∨ i + 3 - g (i + 4) = i ∨
        i + 3 - g (i + 4) = i + 1 ∨ i + 3 - g (i + 4) = i + 2 := by { omega }
    rcases hcases with hp | hp | hp | hp
    · rw [hp, hb.2.1] at hl
      omega
    · rw [hp] at hl
      omega
    · rw [hp, ← heq] at hl
      omega
    · rw [hp, hb.1] at hl
      omega
  · intro h6
    have hl := isVanEckFrom_pos_link g M_0 (i + 3) h_rec (by { omega }) (by {
      rw [hs4]
      omega
    })
    rw [hs4, hW] at hl
    have hs : i + 3 - g (i + 4) = i - 3 := by { omega }
    rw [hs] at hl
    exact hl.2.2 (i - 2) (by { omega }) (by { omega }) (hb.2.2.symm.trans hl.2.1)
}

/-- Self-Similar Stutter Cascade `(X, X, 1, 3, U)`: when `4 ≤ g i`, `g i = g (i + 1)`, and
`g (i + 3) = 3` (`M_0 + 11 ≤ i`), `g (i + 4) ∉ {1, 2, 3, 4, 6}`, and if `g i ∈ {4, 5, 6, 7, 9}`
then `g (i + 4) = 0 ∨ 7 ≤ g (i + 4)`! -/
theorem isVanEckFrom_stutter_three_cascade (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 11 ≤ i) (hX : 4 ≤ g i)
    (heq : g i = g (i + 1)) (hW : g (i + 3) = 3) :
    (g (i + 4) = 0 ∨ 5 ≤ g (i + 4)) ∧ g (i + 4) ≠ 6 ∧
      (g i ≤ 7 ∨ g i = 9 → g (i + 4) = 0 ∨ 7 ≤ g (i + 4)) := by {
  have hb := isVanEckFrom_stutter_step3_eq_three_back g M_0 i h_rec (by { omega }) heq hW
  have hbas := isVanEckFrom_stutter_three_step4_basic g M_0 i h_rec (by { omega }) hX heq hW
  refine ⟨hbas.1, hbas.2, fun hsmall => ?_⟩
  have hne5 : g (i + 4) ≠ 5 := fun h5 => by {
    have hs4 : i + 3 + 1 = i + 4 := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (i + 3) h_rec (by { omega }) (by {
      rw [hs4]
      omega
    })
    rw [hs4, hW] at hl
    have hs : i + 3 - g (i + 4) = i - 2 := by { omega }
    rw [hs] at hl
    have hg3 : g (i - 3) = 3 := hb.2.2.trans hl.2.1
    have hs1 : i - 3 + 1 = i - 2 := by { omega }
    have hs3 : i - 3 + 3 = i := by { omega }
    have hm := isVanEckFrom_stutter_next_forbidden_master g M_0 (i - 3) h_rec
      (by { omega }) (by { omega }) (by {
        rw [hs1]
        exact hb.2.2
      })
    rw [hs3, hg3] at hm
    omega
  }
  omega
}

/-- Predicate for membership in the small palette `{1, 3, 4}`. -/
def InOneThreeFour (x : ℕ) : Prop :=
  x = 1 ∨ x = 3 ∨ x = 4

/-- Helper: in a `2`-free tail (`M_0 + 13 ≤ i`), `g i ∈ {3, 4}` and `g (i + 1) = 1` cannot be
followed by two terms `g (i + 2), g (i + 3) ∈ {1, 3, 4}`. -/
lemma isVanEckFrom_no_skip_one_in_one_three_four (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 13 ≤ i) (h0 : g i = 3 ∨ g i = 4)
    (h1 : g (i + 1) = 1) (h2 : InOneThreeFour (g (i + 2)))
    (h3 : InOneThreeFour (g (i + 3))) : False := by {
  have hsk := isVanEckFrom_skip_one_forbidden_master g M_0 i h_rec
    (by { omega }) (by { omega }) h1
  unfold InOneThreeFour at h2 h3
  rcases h0 with h03 | h04
  · omega
  · have hg2 : g (i + 2) = 3 := by { omega }
    have hs1 : i - 1 + 1 = i := by { omega }
    have hs3 : i - 1 + 3 = i + 2 := by { omega }
    have hs4 : i - 1 + 4 = i + 3 := by { omega }
    have hcas := isVanEckFrom_stutter_three_step4_basic g M_0 (i - 1) h_rec
      (by { omega }) (by { omega }) (by {
        rw [hs1]
        exact hsk.1
      }) (by {
        rw [hs3]
        exact hg2
      })
    rw [hs4] at hcas
    omega
}

/-- Helper: in any `{1, 3, 4}` quintuple (`M_0 + 13 ≤ i`), `g i = 1`, `g (i + 1) ≠ 1`,
and `g (i + 2) ≠ 1`. -/
lemma isVanEckFrom_one_three_four_quint_head (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hi : M_0 + 13 ≤ i)
    (h0 : InOneThreeFour (g i)) (h1 : InOneThreeFour (g (i + 1)))
    (h2 : InOneThreeFour (g (i + 2))) (h3 : InOneThreeFour (g (i + 3)))
    (h4 : InOneThreeFour (g (i + 4))) :
    g i = 1 ∧ g (i + 1) ≠ 1 ∧ g (i + 2) ≠ 1 := by {
  have hn1 : g (i + 1) ≠ 1 := fun e1 => by {
    have h0' : g i = 3 ∨ g i = 4 := by {
      unfold InOneThreeFour at h0
      have h11 := h_no11 i
      omega
    }
    exact isVanEckFrom_no_skip_one_in_one_three_four g M_0 i h_rec hi h0' e1 h2 h3
  }
  have hn2 : g (i + 2) ≠ 1 := fun e2 => by {
    have h1' : g (i + 1) = 3 ∨ g (i + 1) = 4 := by {
      unfold InOneThreeFour at h1
      omega
    }
    have hs2 : i + 1 + 2 = i + 3 := by { omega }
    have hs3 : i + 1 + 3 = i + 4 := by { omega }
    have h3' : InOneThreeFour (g (i + 1 + 2)) := by {
      rw [hs2]
      exact h3
    }
    have h4' : InOneThreeFour (g (i + 1 + 3)) := by {
      rw [hs3]
      exact h4
    }
    exact isVanEckFrom_no_skip_one_in_one_three_four g M_0 (i + 1) h_rec
      (by { omega }) h1' e2 h3' h4'
  }
  refine ⟨?_, hn1, hn2⟩
  by_contra hne0
  unfold InOneThreeFour at h0 h1 h2
  have hu := isVanEckFrom_three_four_triple_unique g M_0 i h_rec (by { omega })
    (h_no2 (i + 3) (by { omega })) (by { omega }) (by { omega }) (by { omega })
  have hsk := isVanEckFrom_skip_one_forbidden_master g M_0 (i + 2) h_rec
    (by { omega }) (by { omega }) (by {
      have hs : i + 2 + 1 = i + 3 := by { omega }
      rw [hs]
      exact hu.2.2.2
    })
  have hs4 : i + 2 + 2 = i + 4 := by { omega }
  rw [hs4, hu.2.2.1] at hsk
  unfold InOneThreeFour at h4
  omega
}

/-- Unique `{1, 3, 4}` Quintuple Theorem: ANY 5 consecutive post-cut terms in `{1, 3, 4}` in a
`2`-free, `(1, 1)`-free `IsVanEckFrom` tail (`M_0 + 13 ≤ i`) equal `(1, 4, 4, 1, 3)`! -/
theorem isVanEckFrom_one_three_four_quint_unique (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hi : M_0 + 13 ≤ i)
    (h0 : InOneThreeFour (g i)) (h1 : InOneThreeFour (g (i + 1)))
    (h2 : InOneThreeFour (g (i + 2))) (h3 : InOneThreeFour (g (i + 3)))
    (h4 : InOneThreeFour (g (i + 4))) :
    g i = 1 ∧ g (i + 1) = 4 ∧ g (i + 2) = 4 ∧ g (i + 3) = 1 ∧ g (i + 4) = 3 := by {
  rcases isVanEckFrom_one_three_four_quint_head g M_0 i h_rec h_no2 h_no11 hi h0 h1 h2 h3 h4 with
    ⟨he0, hn1, hn2⟩
  have hs2 : i + 1 + 1 = i + 2 := by { omega }
  have hs3 : i + 1 + 2 = i + 3 := by { omega }
  have hno13 := isVanEckFrom_one_skip_three_impossible g M_0 i h_rec (by { omega }) he0
  have he3 : g (i + 3) = 1 := by {
    by_contra hne3
    unfold InOneThreeFour at h1 h2 h3
    have hu := isVanEckFrom_three_four_triple_unique g M_0 (i + 1) h_rec (by { omega })
      (h_no2 (i + 1 + 3) (by { omega })) (by { omega })
      (by {
        rw [hs2]
        omega
      })
      (by {
        rw [hs3]
        omega
      })
    rw [hs2] at hu
    exact hno13 hu.2.1
  }
  have hprev := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 1) h_rec (by { omega })).mp
    (by {
      rw [hs3]
      exact he3
    })
  rw [hs2] at hprev
  unfold InOneThreeFour at h1 h2 h4
  have hsk := isVanEckFrom_skip_one_forbidden_master g M_0 (i + 2) h_rec
    (by { omega }) (by { omega })
    (by {
      have hs : i + 2 + 1 = i + 3 := by { omega }
      rw [hs]
      exact he3
    })
  have hs4 : i + 2 + 2 = i + 4 := by { omega }
  rw [hs4] at hsk
  exact ⟨he0, by { omega }, by { omega }, he3, by { omega }⟩
}

/-- Six-Step `{1, 3, 4}` Horizon Cap: NO `6` consecutive post-cut terms (`M_0 + 13 ≤ i`) can lie
in `{1, 3, 4}` in ANY `2`-free, `(1, 1)`-free `IsVanEckFrom` sequence! -/
theorem isVanEckFrom_no_six_in_one_three_four (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hi : M_0 + 13 ≤ i)
    (h0 : InOneThreeFour (g i)) (h1 : InOneThreeFour (g (i + 1)))
    (h2 : InOneThreeFour (g (i + 2))) (h3 : InOneThreeFour (g (i + 3)))
    (h4 : InOneThreeFour (g (i + 4))) (h5 : InOneThreeFour (g (i + 5))) : False := by {
  have hq := isVanEckFrom_one_three_four_quint_unique g M_0 i h_rec h_no2 h_no11 hi h0 h1 h2 h3 h4
  have hs1 : i + 1 + 1 = i + 2 := by { omega }
  have hs3 : i + 1 + 3 = i + 4 := by { omega }
  have hs4 : i + 1 + 4 = i + 5 := by { omega }
  have hcas := isVanEckFrom_stutter_three_step4_basic g M_0 (i + 1) h_rec
    (by { omega }) (by { omega })
    (by {
      rw [hs1]
      exact hq.2.1.trans hq.2.2.1.symm
    })
    (by {
      rw [hs3]
      exact hq.2.2.2.2
    })
  rw [hs4] at hcas
  unfold InOneThreeFour at h5
  omega
}
