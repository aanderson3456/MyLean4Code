/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub02

/-- Zero-Birth Horizon: `g (i + 1) = 0` makes `g i` brand-new and forces `2 ≤ g i, g (i + 2)`. -/
lemma zero_birth_horizon (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i)
    (hz : g (i + 1) = 0) :
    (∀ r < i, g r ≠ g i) ∧ (∀ n, M_0 ≤ n → g n = g i → 0 < g (n + 1) → i ≤ n - g (n + 1)) ∧
      ((∃ r < i, g r = 0) → (∃ s < i, g s = 1) → 2 ≤ g i ∧ 2 ≤ g (i + 2)) := by {
  have hfirst := (isVanEckFrom_zero_iff_first_occ g M_0 i h_rec hi).mp hz
  refine ⟨hfirst, fun n hn hval hpos => ?_, fun ⟨r, hr, hr0⟩ ⟨s, hs, hs1⟩ => ?_⟩
  · have hl := isVanEckFrom_pos_link g M_0 n h_rec hn hpos
    exact Nat.not_lt.mp (fun hlt => hfirst (n - g (n + 1)) hlt (hl.2.1.trans hval))
  · have hne0 : g i ≠ 0 := fun e0 => hfirst r hr (hr0.trans e0.symm)
    have hne1 : g i ≠ 1 := fun e1 => hfirst s hs (hs1.trans e1.symm)
    have hposY : 0 < g (i + 2) := (isVanEckFrom_pos_iff_seen g M_0 (i + 1) h_rec
      (by { omega })).mpr ⟨r, by { omega }, hr0.trans hz.symm⟩
    have hneY1 : g (i + 2) ≠ 1 := fun eY1 =>
      hne0 (((isVanEckFrom_eq_one_iff_consec_eq g M_0 i h_rec (by { omega })).mp eY1).trans hz)
    exact ⟨by { omega }, by { omega }⟩
}

/-- Anchor Sum-Echo Collision: `g (i + 2) + g (i + 3) ≠ g (m + 1) + (i + 1 - m)` for `m ≤ i`. -/
lemma anchor_sum_echo_collision (g : ℕ → ℕ) (M_0 m i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ m) (hmi : m ≤ i) (hp : M_0 + g (i + 3) ≤ i + 1) (hX : 0 < g (m + 1))
    (hY : 0 < g (i + 2)) (hZ : 0 < g (i + 3)) (hne : g (i + 3) ≠ i + 1 - m) :
    g (i + 2) + g (i + 3) ≠ g (m + 1) + (i + 1 - m) := by {
  intro hsum
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) hZ
  let mp := i + 1 - g (i + 3)
  have hmp_s : mp + 1 = i + 2 - g (i + 3) := by { omega }
  have hle_m := isVanEckFrom_succ_le g M_0 m h_rec hm
  have hle_p := isVanEckFrom_succ_le g M_0 mp h_rec (by { omega })
  rw [hmp_s, hlZ.2.1] at hle_p
  have hptr : m - g (m + 1) = mp - g (mp + 1) := by {
    rw [hmp_s, hlZ.2.1]
    exact (by { omega } : m - g (m + 1) = i + 1 - g (i + 3) - g (i + 2))
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 m mp h_rec hm (by { omega }) hX
    (hmp_s.symm ▸ (hlZ.2.1.symm ▸ hY)) hptr
  change m = i + 1 - g (i + 3) at hinj
  omega
}

/-- Zero-Sandwiched `(X, 0, Y, Z)`: `2 ≤ X, Y`, `Z = 2 ↔ Y = X`, and `Y + Z ≠ X + 2`. -/
theorem zero_sandwiched_quad_obstruction (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 < i) (hp : M_0 + g (i + 3) ≤ i + 1) (hz : g (i + 1) = 0)
    (h_seen0 : ∃ r < i, g r = 0) (h_seen1 : ∃ s < i, g s = 1) :
    2 ≤ g i ∧ 2 ≤ g (i + 2) ∧ (g (i + 3) = 2 ↔ g (i + 2) = g i) ∧ g (i + 2) ≠ g i + 2 ∧
      g (i + 3) ≠ 1 ∧ g (i + 3) ≠ g (i + 2) + 1 ∧ g (i + 3) ≠ g i + 3 ∧
      (0 < g (i + 3) → g (i + 2) ≠ g i → g (i + 2) + g (i + 3) ≠ g i + 2) := by {
  have hb := (zero_birth_horizon g M_0 i h_rec (by { omega }) hz).2.2 h_seen0 h_seen1
  have htwo_iff : g (i + 3) = 2 ↔ g (i + 2) = g i :=
    (isVanEckFrom_add_three_eq_two_iff g M_0 i h_rec (by { omega }) (by { omega })).trans eq_comm
  have hne1 : g (i + 3) ≠ 1 := fun e1 => (by { omega } : g (i + 1) ≠ g (i + 2))
    ((isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 1) h_rec (by { omega })).mp e1)
  refine ⟨hb.1, hb.2, htwo_iff, isVanEckFrom_no_skip_add_two g M_0 i h_rec hi (by { omega }),
    hne1, isVanEckFrom_no_succ_pair g M_0 (i + 2) h_rec (by { omega }) (by { omega }),
    isVanEckFrom_pos_shift_forbidden g M_0 i 3 h_rec hi (by { omega }) (by { omega }),
    fun hZ hYX => ?_⟩
  have hs0 : i - 1 + 1 = i := by { omega }
  have hne2 : g (i + 3) ≠ i + 1 - (i - 1) := fun e => hYX (htwo_iff.mp (by { omega }))
  have hcol := anchor_sum_echo_collision g M_0 (i - 1) i h_rec (by { omega }) (by { omega }) hp
    (hs0.symm ▸ (by { omega } : 0 < g i)) (by { omega }) hZ hne2
  rw [hs0] at hcol
  exact fun hbad => hcol (by { omega })
}

/-- Post-Cut `2`-Free `(X, 0, Y, Z)`: `3 ≤ g i, g (i + 2), g (i + 3)` and `Y + Z ≠ X + 2`. -/
theorem zero_sandwiched_two_free_obstruction (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_no2 : ∀ j > M_0, g j ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (hi : M_0 < i)
    (hp : M_0 + g (i + 3) ≤ i + 1) (hz : g (i + 1) = 0)
    (h_seen0 : ∃ r < i, g r = 0) (h_seen1 : ∃ s < i, g s = 1) :
    3 ≤ g i ∧ 3 ≤ g (i + 2) ∧ 3 ≤ g (i + 3) ∧ g (i + 2) ≠ g i ∧ g (i + 2) ≠ g i + 2 ∧
      g (i + 3) ≠ g (i + 2) + 1 ∧ g (i + 3) ≠ g i + 3 ∧ g (i + 2) + g (i + 3) ≠ g i + 2 := by {
  have hq := zero_sandwiched_quad_obstruction g M_0 i h_rec hi hp hz h_seen0 h_seen1
  have hnX2 := h_no2 i hi
  have hnY2 := h_no2 (i + 2) (by { omega })
  have hnZ2 := h_no2 (i + 3) (by { omega })
  have hnZ0 : g (i + 3) ≠ 0 := fun e0 =>
    no_step_two_repeat_from g M_0 (i + 1) h_rec (h_no2 (i + 4) (by { omega })) (h_no11 (i + 1))
      (by { omega }) (hz.trans e0.symm)
  have hYX : g (i + 2) ≠ g i := fun e => hnZ2 (hq.2.2.1.mpr e)
  exact ⟨by { omega }, by { omega }, by { omega }, hYX, hq.2.2.2.1, hq.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2 (by { omega }) hYX⟩
}

/-- Zero-Leading `(0, X, Y, Z)`: `2 ≤ X`, `Y ≠ 1`, `Z = 2 ↔ Y = 0`, and positive `(X, Y, Z)`. -/
theorem zero_leading_quad_obstruction (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 < i) (hz : g i = 0) (h_seen0 : ∃ r < i - 1, g r = 0) :
    2 ≤ g (i + 1) ∧ g (i + 2) ≠ 1 ∧ (g (i + 3) = 2 ↔ g (i + 2) = 0) ∧
      (2 ≤ g (i + 2) → M_0 + g (i + 2) < i + 1 → M_0 + g (i + 1) < i + 1 →
        M_0 + g (i + 3) ≤ i + 1 → (g (i + 3) = 1 ↔ g (i + 1) = g (i + 2)) ∧
          g (i + 2) ≠ g (i + 1) + 1 ∧ g (i + 3) ≠ g (i + 2) + 1 ∧ g (i + 3) ≠ g (i + 1) + 1 ∧
          g (i + 3) ≠ g (i + 1) + 2 ∧ g (i + 3) ≠ g (i + 1) + g (i + 2) + 2 ∧
          (2 ≤ g (i + 3) → g (i + 1) + 1 ≠ g (i + 2) + g (i + 3))) := by {
  rcases h_seen0 with ⟨r, hr_lt, hr0⟩
  have hposX : 0 < g (i + 1) := (isVanEckFrom_pos_iff_seen g M_0 i h_rec
    (by { omega })).mpr ⟨r, by { omega }, hr0.trans hz.symm⟩
  have hneX1 : g (i + 1) ≠ 1 := fun eX1 => by {
    have hc := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i - 1) h_rec (by { omega })).mp
      (((by { omega } : i - 1 + 2 = i + 1).symm) ▸ eX1)
    have hf := (isVanEckFrom_zero_iff_first_occ g M_0 (i - 1) h_rec (by { omega })).mp
      (((by { omega } : i - 1 + 1 = i).symm) ▸ hz)
    rw [(by { omega } : i - 1 + 1 = i), hz] at hc
    exact hf r hr_lt (hr0.trans hc.symm)
  }
  have hneY1 : g (i + 2) ≠ 1 := fun eY1 =>
    absurd ((isVanEckFrom_eq_one_iff_consec_eq g M_0 i h_rec (by { omega })).mp eY1) (by { omega })
  have hiff := isVanEckFrom_add_three_eq_two_iff g M_0 i h_rec (by { omega }) (by { omega })
  rw [hz] at hiff
  refine ⟨by { omega }, hneY1, hiff.trans eq_comm, fun hY2 hp1 hp2 hp3 => ?_⟩
  have hposY : 0 < g (i + 2) := by { omega }
  exact ⟨isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 1) h_rec (by { omega }),
    isVanEckFrom_no_succ_pair g M_0 (i + 1) h_rec (by { omega }) hposX,
    isVanEckFrom_no_succ_pair g M_0 (i + 2) h_rec (by { omega }) hposY,
    isVanEckFrom_no_crossed_add_one_triple g M_0 (i + 1) h_rec hposX hposY hp1 hp2,
    isVanEckFrom_no_skip_add_two g M_0 (i + 1) h_rec (by { omega }) hposX,
    isVanEckFrom_no_sum_add_two_triple g M_0 (i + 1) h_rec hposX hposY (Nat.lt_sub_of_add_lt hp1),
    fun hZ2 => isVanEckFrom_no_sum_eq_first_add_one_triple g M_0 (i + 1) h_rec hposY hZ2 hp3⟩
}

/-- Universal `(1, Y, 2)` Impossibility: `1 ≤ g (m + 1) → g m = 1 → g (m + 2) ≠ 2`. -/
theorem one_pos_two_impossible (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 + 4 + g (m + 1) ≤ m) (hY : 1 ≤ g (m + 1)) (h1 : g m = 1) :
    g (m + 2) ≠ 2 := by {
  intro h2
  have hl := isVanEckFrom_pos_link g M_0 (m + 1) h_rec (by { omega }) (h2.symm ▸ Nat.zero_lt_two)
  rw [show g (m + 1 + 1) = 2 from h2, (by { omega } : m + 1 - 2 = m - 1)] at hl
  by_cases hY1 : g (m + 1) = 1
  · have hc := isVanEckFrom_consec_eq_emits_one g M_0 m h_rec (by { omega }) (h1.trans hY1.symm)
    omega
  · have hm2 : m - 2 + 2 = m := by { omega }
    have hm1 : m - 2 + 1 = m - 1 := by { omega }
    have hprev := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m - 2) h_rec
      (by { omega })).mp (hm2.symm ▸ h1)
    have hgj : g (m - 2) = g (m + 1) := hprev.trans (hm1.symm ▸ hl.2.1)
    have hself := isVanEckFrom_stutter_step3_ne_self g M_0 (m - 2) h_rec
      (by { omega }) (by { omega }) hprev
    rw [(by { omega } : m - 2 + 3 = m + 1), hgj] at hself
    exact hself rfl
}

/-- Global `(1, Y, 2)` Uniqueness: `(vanEckNthTerm m = 1 ∧ vanEckNthTerm (m + 2) = 2) ↔ m = 2`. -/
theorem vanEck_one_skip_two_iff (m : ℕ) :
    (vanEckNthTerm m = 1 ∧ vanEckNthTerm (m + 2) = 2) ↔ m = 2 := by {
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    by_cases hm2 : m ≤ 2
    · interval_cases m
      · exact absurd h1 (by { decide })
      · exact absurd h1 (by { decide })
      · rfl
    · have hrec := vanEckNthTerm_isVanEckFrom 0
      have hposY : 0 < vanEckNthTerm (m + 1) := (isVanEckFrom_pos_iff_seen vanEckNthTerm 0 m
        hrec (Nat.zero_le _)).mpr ⟨2, by { omega }, (rfl : vanEckNthTerm 2 = 1).trans h1.symm⟩
      have hneY1 : vanEckNthTerm (m + 1) ≠ 1 := fun e1 => vanEck_no_consecutive_ones m ⟨h1, e1⟩
      have hl2 := isVanEckFrom_pos_link vanEckNthTerm 0 (m + 1) hrec (Nat.zero_le _)
        (h2.symm ▸ Nat.zero_lt_two)
      rw [show vanEckNthTerm (m + 1 + 1) = 2 from h2, (by { omega } : m + 1 - 2 = m - 1)] at hl2
      have hms1 : m - 2 + 1 = m - 1 := by { omega }
      have hprev := (isVanEckFrom_eq_one_iff_consec_eq vanEckNthTerm 0 (m - 2) hrec
        (Nat.zero_le _)).mp (((by { omega } : m - 2 + 2 = m).symm) ▸ h1)
      have hg1 : vanEckNthTerm (m - 2 + 1) = vanEckNthTerm (m + 1) := hms1.symm ▸ hl2.2.1
      have hlY := isVanEckFrom_pos_link vanEckNthTerm 0 (m - 2) hrec (Nat.zero_le _)
        (hg1.symm ▸ hposY)
      have hleY : vanEckNthTerm (m + 1) ≤ m - 2 := hg1 ▸ hlY.1
      have hp_val := hlY.2.1
      rw [hg1, hprev, hg1] at hp_val
      have hp0 : m - 2 - vanEckNthTerm (m + 1) ≠ 0 := fun e => by {
        rw [e] at hp_val
        change 0 = vanEckNthTerm (m + 1) at hp_val
        omega
      }
      have hp1 : m - 2 - vanEckNthTerm (m + 1) ≠ 1 := fun e => by {
        rw [e] at hp_val
        change 0 = vanEckNthTerm (m + 1) at hp_val
        omega
      }
      exact False.elim (one_pos_two_impossible vanEckNthTerm 0 m hrec
        (by { omega }) (by { omega }) h1 h2)
  · rintro rfl
    exact ⟨rfl, rfl⟩
}

/-- Helper: `(X, 1, Y, Z)` (`2 ≤ g i`) forces `Y ≠ 2` and `Z ∉ {X + 3, X + 4, 2 * X + 4}`. -/
lemma one_sandwiched_shifts_and_ne_two (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 3 + 2 * g i ≤ i) (hX : 2 ≤ g i) (h1 : g (i + 1) = 1) :
    g (i - 1) = g i ∧ g (i - 1 - g i) = g i ∧ g (i + 2) ≠ 2 ∧ g (i + 3) ≠ g i + 3 ∧
      g (i + 3) ≠ g i + 4 ∧ g (i + 3) ≠ 2 * g i + 4 := by {
  have hsk := isVanEckFrom_skip_one_forbidden_master g M_0 i h_rec hi hX h1
  have hneY2 : g (i + 2) ≠ 2 := fun e2 => by {
    have hl := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (e2.symm ▸ Nat.zero_lt_two)
    rw [show g (i + 1 + 1) = 2 from e2, (by { omega } : i + 1 - 2 = i - 1), hsk.1, h1] at hl
    omega
  }
  have hs1 : i - 1 + 1 = i := by { omega }
  have hf := isVanEckFrom_stutter_first_echo g M_0 (i - 1) h_rec
    (hsk.1.symm ▸ (by { omega } : M_0 + 1 + g i ≤ i - 1)) (hsk.1.symm ▸ hX) (hs1.symm ▸ hsk.1)
  rw [hsk.1] at hf
  have hsh4 := isVanEckFrom_pos_shift_forbidden g M_0 (i - 1) 4 h_rec
    (by { omega }) (by { omega }) (hsk.1.symm ▸ (by { omega } : 0 < g i))
  rw [(by { omega } : i - 1 + 4 = i + 3), hsk.1] at hsh4
  have hsh2X4 := isVanEckFrom_pos_shift_forbidden g M_0 (i - 1 - g i) (g i + 4) h_rec
    (by { omega }) (by { omega }) (hf.1.symm ▸ (by { omega } : 0 < g i))
  rw [(by { omega } : i - 1 - g i + (g i + 4) = i + 3), hf.1] at hsh2X4
  exact ⟨hsk.1, hf.1, hneY2,
    isVanEckFrom_pos_shift_forbidden g M_0 i 3 h_rec (by { omega }) (by { omega }) (by { omega }),
    hsh4, fun e => hsh2X4 (by { omega })⟩
}

/-- Twin-Tail `(X, 1, Y, Y)` Obstruction: `g i ∉ {2 * g (i + 2) - 1, 2 * g (i + 2)}`. -/
lemma one_sandwiched_twin_tail_obstruction (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 3 + 2 * g i + 2 * g (i + 2) ≤ i) (hX : 2 ≤ g i) (h1 : g (i + 1) = 1)
    (hY : 3 ≤ g (i + 2)) (hZY : g (i + 3) = g (i + 2)) :
    g i ≠ 2 * g (i + 2) - 1 ∧ g i ≠ 2 * g (i + 2) := by {
  have hprev := (one_sandwiched_shifts_and_ne_two g M_0 i h_rec (by { omega }) hX h1).1
  have hposY : 0 < g (i + 2) := by { omega }
  have hlZ := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (hZY.symm ▸ hposY)
  have hlY := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) hposY
  rw [show g (i + 2 + 1) = g (i + 2) from hZY] at hlZ
  rw [show g (i + 1 + 1) = g (i + 2) from rfl, h1] at hlY
  let q := i + 1 - g (i + 2)
  have hq_s : q + 1 = i + 2 - g (i + 2) := by { omega }
  have hl2 := isVanEckFrom_pos_link g M_0 q h_rec (by { omega })
    (hq_s.symm ▸ (hlZ.2.1.symm ▸ hposY))
  rw [hq_s, hlZ.2.1, hlY.2.1, (by { omega } : q - g (i + 2) = i - 1 - 2 * g (i + 2) + 2)] at hl2
  have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (i - 1 - 2 * g (i + 2)) h_rec
    (by { omega })).mp hl2.2.1
  have hf := isVanEckFrom_stutter_first_echo g M_0 (i - 1) h_rec
    (hprev.symm ▸ (by { omega } : M_0 + 1 + g i ≤ i - 1)) (hprev.symm ▸ hX)
    (((by { omega } : i - 1 + 1 = i).symm) ▸ hprev)
  rw [hprev] at hf
  refine ⟨fun he1 => ?_, fun he2 => ?_⟩
  · rw [(by { omega } : i - 1 - 2 * g (i + 2) = i - 1 - 1 - g i),
      (by { omega } : i - 1 - 1 - g i + 1 = i - 1 - g i), hf.2.2.2.1, hf.1] at hcon
    exact hf.2.2.1 hcon
  · rw [(by { omega } : i - 1 - 2 * g (i + 2) = i - 1 - g i),
      (by { omega } : i - 1 - g i + 1 = i - g i), hf.1] at hcon
    exact hf.2.1 (i - g i) (by { omega }) (by { omega }) hcon.symm
}

/-- Master `1`-Sandwiched `(X, 1, Y, Z)` Classification: 8-value `Y/Z` & sum-echo exclusions. -/
theorem one_sandwiched_quad_obstruction (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 + 4 + 2 * g i + 2 * g (i + 2) + g (i + 3) ≤ i) (hX : 2 ≤ g i)
    (h1 : g (i + 1) = 1) (h_seen1 : ∃ s < i + 1, g s = 1) :
    g (i - 1) = g i ∧ 3 ≤ g (i + 2) ∧ g (i + 2) ≠ g i ∧ g (i + 2) ≠ g i + 1 ∧
      g (i + 2) ≠ g i + 2 ∧ g (i + 2) ≠ g i + 3 ∧ g (i + 2) ≠ 2 * g i + 1 ∧
      g (i + 2) ≠ 2 * g i + 3 ∧ g (i + 3) ≠ 1 ∧ g (i + 3) ≠ 2 ∧ g (i + 3) ≠ 3 ∧
      g (i + 3) ≠ g (i + 2) + 1 ∧ g (i + 3) ≠ g (i + 2) + 3 ∧ g (i + 3) ≠ g i + 3 ∧
      g (i + 3) ≠ g i + 4 ∧ g (i + 3) ≠ 2 * g i + 4 ∧
      (0 < g (i + 3) → g (i + 2) + g (i + 3) ≠ g i + 2 ∧
        g (i + 2) + g (i + 3) ≠ g i + 3 ∧ g (i + 2) + g (i + 3) ≠ 2 * g i + 3) ∧
      (g (i + 3) = g (i + 2) → g i ≠ 2 * g (i + 2) - 1 ∧ g i ≠ 2 * g (i + 2)) := by {
  rcases h_seen1 with ⟨s, hs_lt, hs1⟩
  have hsk := isVanEckFrom_skip_one_forbidden_master g M_0 i h_rec (by { omega }) hX h1
  have hsh := one_sandwiched_shifts_and_ne_two g M_0 i h_rec (by { omega }) hX h1
  have hposY : 0 < g (i + 2) := (isVanEckFrom_pos_iff_seen g M_0 (i + 1) h_rec
    (by { omega })).mpr ⟨s, hs_lt, hs1.trans h1.symm⟩
  have hneY1 : g (i + 2) ≠ 1 := hsk.2.1
  have hneY2 : g (i + 2) ≠ 2 := hsh.2.2.1
  have hnZ1 : g (i + 3) ≠ 1 := fun e1 => (by { omega } : g (i + 1) ≠ g (i + 2))
    ((isVanEckFrom_eq_one_iff_consec_eq g M_0 (i + 1) h_rec (by { omega })).mp e1)
  have hnZ2 : g (i + 3) ≠ 2 := one_pos_two_impossible g M_0 (i + 1) h_rec
    (by { omega } : M_0 + 4 + g (i + 2) ≤ i + 1) (by { omega } : 1 ≤ g (i + 2)) h1
  have hnZ3 : g (i + 3) ≠ 3 :=
    isVanEckFrom_one_skip_three_impossible g M_0 (i + 1) h_rec (by { omega }) h1
  have hpY : M_0 < i + 1 - g (i + 2) := Nat.lt_sub_of_add_lt (by { omega })
  have hnZY3 : g (i + 3) ≠ g (i + 1) + g (i + 2) + 2 :=
    isVanEckFrom_no_sum_add_two_triple g M_0 (i + 1) h_rec (by { omega }) hposY hpY
  rw [h1] at hnZY3
  refine ⟨hsk.1, by { omega }, hsk.2.2.1, hsk.2.2.2.1, hsk.2.2.2.2.1, hsk.2.2.2.2.2.1,
    hsk.2.2.2.2.2.2.1, hsk.2.2.2.2.2.2.2, hnZ1, hnZ2, hnZ3,
    isVanEckFrom_no_succ_pair g M_0 (i + 2) h_rec (by { omega }) hposY,
    fun e => hnZY3 (by { omega }), hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2, fun hZ => ?_,
    one_sandwiched_twin_tail_obstruction g M_0 i h_rec (by { omega }) hX h1 (by { omega })⟩
  have hm0 : i - 1 + 1 = i := by { omega }
  have hm1 : i - 2 + 1 = i - 1 := by { omega }
  have hm2 : i - 2 - g i + 1 = i - 1 - g i := by { omega }
  have hposX : 0 < g i := by { omega }
  have hc0 := anchor_sum_echo_collision g M_0 (i - 1) i h_rec (by { omega }) (by { omega })
    (by { omega }) (hm0.symm ▸ hposX) hposY hZ (fun e => hnZ2 (by { omega }))
  have hc1 := anchor_sum_echo_collision g M_0 (i - 2) i h_rec (by { omega }) (by { omega })
    (by { omega }) (hm1.symm ▸ (hsk.1.symm ▸ hposX)) hposY hZ (fun e => hnZ3 (by { omega }))
  have hpos2 : 0 < g (i - 2 - g i + 1) := hm2.symm ▸ (hsh.2.1.symm ▸ hposX)
  have hc2 := anchor_sum_echo_collision g M_0 (i - 2 - g i) i h_rec (by { omega }) (by { omega })
    (by { omega }) hpos2 hposY hZ (fun e => hsh.2.2.2.1 (by { omega }))
  rw [hm0] at hc0
  rw [hm1, hsk.1] at hc1
  rw [hm2, hsh.2.1] at hc2
  exact ⟨fun e => hc0 (by { omega }), fun e => hc1 (by { omega }), fun e => hc2 (by { omega })⟩
}

end R02Sub02
