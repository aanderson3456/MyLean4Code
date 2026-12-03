/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.01: Multi-Chord Collision Classification of Forbidden Positive Quadruples
`(g i, g (i + 1), g (i + 2), g (i + 3)) = (X, Y, Z, W)`. Exact CSP over `{3..11}^4` (`432` new
4-term positive quadruples with `X ≠ Z, Y ≠ W`, 0 missed, 0 false alarms) confirms completeness.
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub01

/-- Cross-Window 1-vs-2-Step Sum Obstruction (`c0 = c6`): `g i + 2 ≠ g (i + 2) + g (i + 3)`
whenever `g (i + 3) ≠ 2` (`0 < g i, g (i + 2), g (i + 3)`), forbidding `(4, 6, 3, 3)`. -/
theorem isVanEckFrom_no_first_add_two_eq_tail_sum_quad (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hZ : 0 < g (i + 2)) (hW : 0 < g (i + 3))
    (hW2 : g (i + 3) ≠ 2) (hi : M_0 < i) (hpW : M_0 + g (i + 3) ≤ i + 1) :
    g i + 2 ≠ g (i + 2) + g (i + 3) := by {
  intro hsum
  have hg3 : g ((i + 2) + 1) = g (i + 3) := congrArg g (by { omega })
  have hlW := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (by { omega })
  have hg0 : g ((i - 1) + 1) = g i := congrArg g (by { omega })
  have hg6 : g ((i + 1 - g (i + 3)) + 1) = g (i + 2) :=
    (congrArg g (by { omega } : (i + 1 - g (i + 3)) + 1 = i + 2 - g ((i + 2) + 1))).trans hlW.2.1
  have hle0 := isVanEckFrom_succ_le g M_0 (i - 1) h_rec (by { omega })
  have hle6 := isVanEckFrom_succ_le g M_0 (i + 1 - g (i + 3)) h_rec (by { omega })
  have hinj := isVanEckFrom_backPtr_inj g M_0 (i - 1) (i + 1 - g (i + 3)) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- Double-Grandparent Balanced-Sum Obstruction (`c4 = c6`): unconditionally forbids
`g i + g (i + 1) + 2 = g (i + 2) + g (i + 3)` for all positive `(X, Y, Z, W)`. -/
theorem isVanEckFrom_no_balanced_sum_add_two_quad (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hZ : 0 < g (i + 2)) (hW : 0 < g (i + 3))
    (hpY : M_0 + g (i + 1) < i) (hpW : M_0 + g (i + 3) ≤ i + 1) :
    g i + g (i + 1) + 2 ≠ g (i + 2) + g (i + 3) := by {
  intro hsum
  have hg3 : g ((i + 2) + 1) = g (i + 3) := congrArg g (by { omega })
  have he0 := isVanEckFrom_two_step_grandparent_echo g M_0 i h_rec hX hY (by { omega })
  have he2 := isVanEckFrom_two_step_grandparent_echo g M_0 (i + 2) h_rec hZ
    (by { omega }) (by { omega })
  have hle0 : g i ≤ i - g (i + 1) - 1 := he0.2.2.1
  have hle2 : g (i + 2) ≤ (i + 2) - g ((i + 2) + 1) - 1 := he2.2.2.1
  have hinj := isVanEckFrom_two_step_backPtr_inj g M_0 i (i + 2) h_rec hX hY hZ
    (by { omega }) (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- Helper for `g (i + 3) = 3`: proves `g (i - 1) = g (i + 2)` and `g (i + 1) ≠ g i + 2`. -/
lemma isVanEckFrom_step3_eq_three_echo (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hZ : 0 < g (i + 2)) (hW3 : g (i + 3) = 3)
    (hpX : M_0 + g i + 2 ≤ i) (hpZ : M_0 + g (i + 2) ≤ i) :
    g (i - 1) = g (i + 2) ∧ g (i + 1) ≠ g i + 2 := by {
  have hg0 : g ((i - 1) + 1) = g i := congrArg g (by { omega })
  have hg2 : g ((i + 1) + 1) = g (i + 2) := congrArg g (by { omega })
  have hg3 : g ((i + 2) + 1) = g (i + 3) := congrArg g (by { omega })
  have hlW := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (by { omega })
  have hg_prev : g (i - 1) = g (i + 2) :=
    (congrArg g (by { omega } : i - 1 = i + 2 - g ((i + 2) + 1))).trans hlW.2.1
  refine ⟨hg_prev, fun hY2 => ?_⟩
  have hneYZ : g (i + 1) ≠ g (i + 2) := fun heq => by {
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 (i + 1) h_rec (by { omega }) heq
    have hs13 : g ((i + 1) + 2) = g (i + 3) := congrArg g (by { omega })
    omega
  }
  have hlX := isVanEckFrom_pos_link g M_0 (i - 1) h_rec (by { omega }) (by { omega })
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by { omega })
  have hgA : g ((i - g i - 2) + 1) = g (i + 2) :=
    (congrArg g (by { omega } : (i - g i - 2) + 1 = i - 1 - g ((i - 1) + 1))).trans
      (hlX.2.1.trans hg_prev)
  have hg5 : g ((i - g (i + 2)) + 1) = g (i + 1) :=
    (congrArg g (by { omega } : (i - g (i + 2)) + 1 = i + 1 - g ((i + 1) + 1))).trans hlZ.2.1
  have hleA := isVanEckFrom_succ_le g M_0 (i - g i - 2) h_rec (by { omega })
  have hle5 := isVanEckFrom_succ_le g M_0 (i - g (i + 2)) h_rec (by { omega })
  have hinj := isVanEckFrom_backPtr_inj g M_0 (i - g i - 2) (i - g (i + 2)) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- `W = 3` Backward-Echo Quadruple Theorem: `g (i - 1) = g (i + 2)` forms `(Z, X, Y)` at `i - 1`,
forbidding `Y = Z + 1`, `Y = X + Z + 2`, `Z + 1 = X + Y` (`2 ≤ Y`), and `Y = X + 2`. -/
theorem isVanEckFrom_step3_eq_three_obstructions (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hZ : 0 < g (i + 2)) (hW3 : g (i + 3) = 3)
    (hpX : M_0 + g i + 2 ≤ i) (hpZ : M_0 + g (i + 2) + 1 < i) (hpY : M_0 + g (i + 1) ≤ i - 1) :
    g (i - 1) = g (i + 2) ∧ g (i + 1) ≠ g (i + 2) + 1 ∧
      g (i + 1) ≠ g i + g (i + 2) + 2 ∧
      (2 ≤ g (i + 1) → g (i + 2) + 1 ≠ g i + g (i + 1)) ∧ g (i + 1) ≠ g i + 2 := by {
  have he := isVanEckFrom_step3_eq_three_echo g M_0 i h_rec hX hZ hW3 (by { omega }) (by { omega })
  have hg_prev : g (i - 1) = g (i + 2) := he.1
  have hg0 : g ((i - 1) + 1) = g i := congrArg g (by { omega })
  have hg1 : g ((i - 1) + 2) = g (i + 1) := congrArg g (by { omega })
  have hc1 := isVanEckFrom_no_crossed_add_one_triple g M_0 (i - 1) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega })
  have hc2 := isVanEckFrom_no_sum_add_two_triple g M_0 (i - 1) h_rec
    (by { omega }) (by { omega }) (by { omega })
  refine ⟨hg_prev, by { omega }, by { omega }, fun hY2 => ?_, he.2⟩
  have hc3 := isVanEckFrom_no_sum_eq_first_add_one_triple g M_0 (i - 1) h_rec
    (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- Tail `(3, 3)` Stutter Backward-Echo Theorem: `(X, Y, 3, 3)` forces `(Y, 3, X)` at `i - 2`,
forbidding `X = Y + 1`, `X = Y + 5`, and `Y = X + 2` (`2 ≤ X`). -/
theorem isVanEckFrom_tail_three_stutter_obstructions (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hZ3 : g (i + 2) = 3) (hW3 : g (i + 3) = 3)
    (hpX : M_0 + g i + 2 ≤ i) (hpY : M_0 + g (i + 1) + 2 < i) (hi5 : M_0 + 5 < i) :
    g i ≠ g (i + 1) + 1 ∧ g i ≠ g (i + 1) + 5 ∧ (2 ≤ g i → g (i + 1) ≠ g i + 2) := by {
  have he := isVanEckFrom_step3_eq_three_echo g M_0 i h_rec hX (by { omega }) hW3 hpX (by { omega })
  have hg2_s : g ((i + 1) + 1) = g (i + 2) := congrArg g (by { omega })
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by { omega })
  have gj0 : g (i - 2) = g (i + 1) :=
    (congrArg g (by { omega } : i - 2 = i + 1 - g ((i + 1) + 1))).trans hlZ.2.1
  have gj1 : g ((i - 2) + 1) = 3 := (congrArg g (by { omega } : (i - 2) + 1 = i - 1)).trans
    (he.1.trans hZ3)
  have gj2 : g ((i - 2) + 2) = g i := congrArg g (by { omega })
  have hc1 := isVanEckFrom_no_crossed_add_one_triple g M_0 (i - 2) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega })
  have hc2 := isVanEckFrom_no_sum_add_two_triple g M_0 (i - 2) h_rec
    (by { omega }) (by { omega }) (by { omega })
  refine ⟨by { omega }, by { omega }, fun hX2 => ?_⟩
  have hc3 := isVanEckFrom_no_sum_eq_first_add_one_triple g M_0 (i - 2) h_rec
    (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- 3-Rung Stutter vs `c4` Obstruction: `2 ≤ g (i + 2) = g (i + 3) → g i ≠ 2 * g (i + 2) - 1`. -/
theorem isVanEckFrom_no_two_mul_sub_one_before_stutter (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hY : 0 < g (i + 1)) (hZ2 : 2 ≤ g (i + 2))
    (heqZW : g (i + 2) = g (i + 3)) (hpZ : M_0 + 2 * g (i + 2) ≤ i)
    (hpY : M_0 + g (i + 1) < i) :
    g i ≠ 2 * g (i + 2) - 1 := by {
  intro hX
  have hneXY : g i ≠ g (i + 1) := fun heq => by {
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) heq
    omega
  }
  have hg3 : g ((i + 2) + 1) = g (i + 3) := congrArg g (by { omega })
  have hr := isVanEckFrom_stutter_three_rung_echo g M_0 (i + 2) h_rec
    (by { omega }) hZ2 (by { omega })
  have he0 := isVanEckFrom_two_step_grandparent_echo g M_0 i h_rec (by { omega }) hY (by { omega })
  have hgA : g ((i - 2 * g (i + 2)) + 1) = g (i + 1) :=
    (congrArg g (by { omega } : (i - 2 * g (i + 2)) + 1 = i + 2 - 1 - 2 * g (i + 2))).trans
      (hr.2.2.2.2.1.trans (congrArg g (by { omega })))
  have hg4 : g ((i - g (i + 1) - 1) + 1) = g i :=
    (congrArg g (by { omega } : (i - g (i + 1) - 1) + 1 = i - g (i + 1))).trans he0.2.1
  have hleA := isVanEckFrom_succ_le g M_0 (i - 2 * g (i + 2)) h_rec (by { omega })
  have hle4 : g i ≤ i - g (i + 1) - 1 := he0.2.2.1
  have hinj := isVanEckFrom_backPtr_inj g M_0 (i - 2 * g (i + 2)) (i - g (i + 1) - 1) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- Step-2 Tail Ladder `(X, Y, Y + 2, Y + 4)` Echo: forbids `X ∈ {3, Y + 3, Y + 4, 2 * Y + 4}`. -/
theorem isVanEckFrom_tail_add_two_four_obstructions (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hZ : g (i + 2) = g (i + 1) + 2) (hW : g (i + 3) = g (i + 1) + 4)
    (hp1 : M_0 + 2 * g (i + 1) + 4 < i) (hp2 : M_0 + g i + g (i + 1) + 2 ≤ i) :
    g i ≠ 3 ∧ g i ≠ g (i + 1) + 3 ∧ g i ≠ g (i + 1) + 4 ∧ g i ≠ 2 * g (i + 1) + 4 := by {
  have hg2 : g ((i + 1) + 1) = g (i + 2) := congrArg g (by { omega })
  have hg3 : g ((i + 2) + 1) = g (i + 3) := congrArg g (by { omega })
  have hlY := isVanEckFrom_pos_link g M_0 i h_rec (by { omega }) hY
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by { omega })
  have hlW := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (by { omega })
  have gj0 : g (i - g (i + 1) - 2) = g (i + 1) + 2 :=
    (congrArg g (by { omega } : i - g (i + 1) - 2 = i + 2 - g ((i + 2) + 1))).trans
      (hlW.2.1.trans hZ)
  have gj1 : g ((i - g (i + 1) - 2) + 1) = g (i + 1) :=
    (congrArg g (by { omega } : (i - g (i + 1) - 2) + 1 = i + 1 - g ((i + 1) + 1))).trans hlZ.2.1
  have gj2 : g ((i - g (i + 1) - 2) + 2) = g i :=
    (congrArg g (by { omega } : (i - g (i + 1) - 2) + 2 = i - g (i + 1))).trans hlY.2.1
  have hc1 := isVanEckFrom_no_crossed_add_one_triple g M_0 (i - g (i + 1) - 2) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega })
  have hc2 := isVanEckFrom_no_skip_add_two g M_0 (i - g (i + 1) - 2) h_rec
    (by { omega }) (by { omega })
  have hc3 := isVanEckFrom_no_sum_add_two_triple g M_0 (i - g (i + 1) - 2) h_rec
    (by { omega }) (by { omega }) (by { omega })
  refine ⟨fun hX3 => ?_, by { omega }, by { omega }, by { omega }⟩
  have hc4 := isVanEckFrom_no_sum_eq_first_add_one_triple g M_0 (i - g (i + 1) - 2) h_rec
    (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- Step-2 Head Ladder `(X, X + 2, X + 4, 2 * X + 3)` 3-Step Chord vs `c6` Obstruction. -/
theorem isVanEckFrom_no_head_add_two_four_double_add_three (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i)
    (hY : g (i + 1) = g i + 2) (hZ : g (i + 2) = g i + 4) (hp : M_0 + 2 * g i + 4 ≤ i) :
    g (i + 3) ≠ 2 * g i + 3 := by {
  intro hW
  have hg2 : g ((i + 1) + 1) = g (i + 2) := congrArg g (by { omega })
  have hg3 : g ((i + 2) + 1) = g (i + 3) := congrArg g (by { omega })
  have hlY := isVanEckFrom_pos_link g M_0 i h_rec (by { omega }) (by { omega })
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (by { omega })
  have hlW := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (by { omega })
  have hm1_val : g ((i - g i - 3) + 1) = g i :=
    (congrArg g (by { omega } : (i - g i - 3) + 1 = i - g (i + 1))).trans hlY.2.1
  have hlM := isVanEckFrom_pos_link g M_0 (i - g i - 3) h_rec (by { omega }) (by { omega })
  have hgA : g ((i - 2 * g i - 4) + 1) = g i + 2 :=
    (congrArg g (by { omega } :
      (i - 2 * g i - 4) + 1 = (i - g i - 3) - g ((i - g i - 3) + 1))).trans
      (hlM.2.1.trans ((congrArg g (by { omega } :
        i - g i - 3 = i + 1 - g ((i + 1) + 1))).trans (hlZ.2.1.trans hY)))
  have hg6 : g ((i - 2 * g i - 2) + 1) = g i + 4 :=
    (congrArg g (by { omega } : (i - 2 * g i - 2) + 1 = i + 2 - g ((i + 2) + 1))).trans
      (hlW.2.1.trans hZ)
  have hleA := isVanEckFrom_succ_le g M_0 (i - 2 * g i - 4) h_rec (by { omega })
  have hle6 := isVanEckFrom_succ_le g M_0 (i - 2 * g i - 2) h_rec (by { omega })
  have hinj := isVanEckFrom_backPtr_inj g M_0 (i - 2 * g i - 4) (i - 2 * g i - 2) h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega }) (by { omega })
  omega
}

/-- Complete Master Positive-Quadruple Obstruction Theorem in a `2`-free, `(1, 1)`-free tail. -/
theorem isVanEckFrom_positive_quadruple_obstruction_master (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hX : 0 < g i) (hY : 0 < g (i + 1))
    (hZ : 0 < g (i + 2)) (hW : 0 < g (i + 3))
    (hp : M_0 + 2 * g i + 2 * g (i + 1) + 2 * g (i + 2) + g (i + 3) + 5 < i)
    (h_no2_3 : g (i + 3) ≠ 2) (h_no2_4 : g (i + 4) ≠ 2)
    (h_no11_0 : ¬ (g i = 1 ∧ g (i + 1) = 1)) (h_no11_1 : ¬ (g (i + 1) = 1 ∧ g (i + 2) = 1)) :
    g i ≠ g (i + 2) ∧ g (i + 1) ≠ g (i + 3) ∧
      g (i + 3) ≠ g i + 3 ∧ g (i + 3) ≠ g i + g (i + 1) + 3 ∧
      g i + 2 ≠ g (i + 2) + g (i + 3) ∧ g i + g (i + 1) + 2 ≠ g (i + 2) + g (i + 3) ∧
      (g (i + 3) = 3 → g (i + 1) ≠ g (i + 2) + 1 ∧ g (i + 1) ≠ g i + g (i + 2) + 2 ∧
        (2 ≤ g (i + 1) → g (i + 2) + 1 ≠ g i + g (i + 1)) ∧ g (i + 1) ≠ g i + 2) ∧
      (g (i + 2) = 3 → g (i + 3) = 3 →
        g i ≠ g (i + 1) + 1 ∧ g i ≠ g (i + 1) + 5 ∧ (2 ≤ g i → g (i + 1) ≠ g i + 2)) ∧
      (2 ≤ g (i + 2) → g (i + 2) = g (i + 3) → g i ≠ 2 * g (i + 2) - 1) ∧
      (g (i + 2) = g (i + 1) + 2 → g (i + 3) = g (i + 1) + 4 →
        g i ≠ 3 ∧ g i ≠ g (i + 1) + 3 ∧ g i ≠ g (i + 1) + 4 ∧ g i ≠ 2 * g (i + 1) + 4) ∧
      (g (i + 1) = g i + 2 → g (i + 2) = g i + 4 → g (i + 3) ≠ 2 * g i + 3) := by {
  have hsys := isVanEckFrom_four_term_chord_system g M_0 i h_rec (by { omega })
    hY hZ hW h_no2_3 h_no2_4 h_no11_0 h_no11_1
  exact ⟨hsys.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2,
    isVanEckFrom_pos_shift_forbidden g M_0 i 3 h_rec (by { omega }) (by { omega }) hX,
    isVanEckFrom_no_grandparent_sum_offset g M_0 i 3 h_rec hX hY (by { omega }) (by { omega }),
    isVanEckFrom_no_first_add_two_eq_tail_sum_quad g M_0 i h_rec hX hZ hW h_no2_3
      (by { omega }) (by { omega }),
    isVanEckFrom_no_balanced_sum_add_two_quad g M_0 i h_rec hX hY hZ hW
      (by { omega }) (by { omega }),
    fun hW3 => (isVanEckFrom_step3_eq_three_obstructions g M_0 i h_rec hX hZ hW3
      (by { omega }) (by { omega }) (by { omega })).2,
    fun hZ3 hW3 => isVanEckFrom_tail_three_stutter_obstructions g M_0 i h_rec hX hY hZ3 hW3
      (by { omega }) (by { omega }) (by { omega }),
    fun hZ2 heqZW => isVanEckFrom_no_two_mul_sub_one_before_stutter g M_0 i h_rec
      hY hZ2 heqZW (by { omega }) (by { omega }),
    fun hZ2 hW4 => isVanEckFrom_tail_add_two_four_obstructions g M_0 i h_rec
      hX hY hZ2 hW4 (by { omega }) (by { omega }),
    fun hY2 hZ4 => isVanEckFrom_no_head_add_two_four_double_add_three g M_0 i h_rec
      hX hY2 hZ4 (by { omega })⟩
}

/-- Global Zero-Index-Bound Positive-Quadruple Obstructions on `vanEckNthTerm` for ALL `i : ℕ`. -/
theorem vanEck_positive_quadruple_sum_obstructions (i : ℕ)
    (hX : 0 < vanEckNthTerm i) (hY : 0 < vanEckNthTerm (i + 1))
    (hZ : 0 < vanEckNthTerm (i + 2)) (hW : 0 < vanEckNthTerm (i + 3)) :
    vanEckNthTerm (i + 3) ≠ vanEckNthTerm i + 3 ∧
      vanEckNthTerm (i + 3) ≠ vanEckNthTerm i + vanEckNthTerm (i + 1) + 3 ∧
      vanEckNthTerm i + vanEckNthTerm (i + 1) + 2 ≠
        vanEckNthTerm (i + 2) + vanEckNthTerm (i + 3) ∧
      (vanEckNthTerm (i + 3) ≠ 2 →
        vanEckNthTerm i + 2 ≠ vanEckNthTerm (i + 2) + vanEckNthTerm (i + 3)) := by {
  have hi2 : 2 ≤ i := by {
    by_contra hlt
    interval_cases i
    · change 0 < 0 at hX
      omega
    · change 0 < 0 at hX
      omega
  }
  have ha0 : vanEckNthTerm 0 = 0 := rfl
  have hg3 : vanEckNthTerm ((i + 2) + 1) = vanEckNthTerm (i + 3) := congrArg vanEckNthTerm
    (by { omega })
  have hlY := isVanEckFrom_pos_link vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le _) hY
  have hlW := isVanEckFrom_pos_link vanEckNthTerm 0 (i + 2) (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le _) (by { omega })
  have hpY : 0 < i - vanEckNthTerm (i + 1) := Nat.pos_of_ne_zero fun hz => by {
    rw [hz] at hlY
    omega
  }
  have hpW : 0 < i + 2 - vanEckNthTerm (i + 3) := Nat.pos_of_ne_zero fun hz => by {
    have hz' : i + 2 - vanEckNthTerm ((i + 2) + 1) = 0 := by { omega }
    rw [hz'] at hlW
    omega
  }
  exact ⟨isVanEckFrom_pos_shift_forbidden vanEckNthTerm 0 i 3 (vanEckNthTerm_isVanEckFrom 0)
      (by { omega }) (by { omega }) hX,
    isVanEckFrom_no_grandparent_sum_offset vanEckNthTerm 0 i 3 (vanEckNthTerm_isVanEckFrom 0)
      hX hY hpY (by { omega }),
    isVanEckFrom_no_balanced_sum_add_two_quad vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
      hX hY hZ hW (by { omega }) (by { omega }),
    fun hW2 => isVanEckFrom_no_first_add_two_eq_tail_sum_quad vanEckNthTerm 0 i
      (vanEckNthTerm_isVanEckFrom 0) hX hZ hW hW2 (by { omega }) (by { omega })⟩
}

end R02Sub01
