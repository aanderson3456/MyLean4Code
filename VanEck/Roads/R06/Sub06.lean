/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 06.06: Coupled Consecutive `1`-Resonances at Distance `d ∈ {3, 4, 5}`.
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road02_SwapEchoDynamics

/-!
# Sub-Road 06.06: Coupled Consecutive `1`-Resonances at Distance `d ∈ {3, 4, 5}`

In `PostCutTwoFree g M_0 A`, any `1`s at distance `d = q_2 - q_1 ∈ {3, 4, 5}` are consecutive and
couple `X = g (q_1 - 1)`, `W = g (q_1 + 1)`, and `Y = g (q_2 - 1)` (`d + 1 ≤ Y`, `Y ≠ X`).
-/

namespace R06Sub06

/-- Two `1`s at distance `≤ 5` (`A ≤ q_1`) are automatically consecutive and emit `q_2 - q_1`. -/
lemma postCut_ones_le_five_consec {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A ≤ q_1) (hlt : q_1 < q_2) (hle5 : q_2 - q_1 ≤ 5)
    (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) :
    (∀ k, q_1 < k → k < q_2 → g k ≠ 1) ∧ 3 ≤ q_2 - q_1 ∧ g (q_2 + 1) = q_2 - q_1 := by {
  have h_cut := hT.cut_le
  have h_no1 : ∀ k, q_1 < k → k < q_2 → g k ≠ 1 := fun k hk1 hk2 hk_eq => by {
    have hd1 := postCut_one_gap_ge_three hT hq1 hk1 ho1 hk_eq
    have hd2 := postCut_one_gap_ge_three hT (by { omega }) hk2 hk_eq ho2
    omega
  }
  exact ⟨h_no1, postCut_one_gap_ge_three hT hq1 hlt ho1 ho2, isVanEckFrom_consec_gap_at g M_0
    q_1 q_2 (q_2 + 1) hT.rec_from (by { omega }) hlt rfl (ho1.trans ho2.symm)
    (fun k hk1 hk2 => ho2 ▸ h_no1 k hk1 hk2)⟩
}

/-- Universal local frame for consecutive `1`s `q_1 < q_2` (`A + 2 ≤ q_1`). -/
lemma postCut_consec_ones_frame {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 2 ≤ q_1) (hlt : q_1 < q_2)
    (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) (h_no1 : ∀ k, q_1 < k → k < q_2 → g k ≠ 1) :
    3 ≤ q_2 - q_1 ∧ g (q_2 + 1) = q_2 - q_1 ∧ 3 ≤ g (q_1 - 1) ∧ IsSelfResonantAt g (q_1 - 1) ∧
      3 ≤ g (q_2 - 1) ∧ IsSelfResonantAt g (q_2 - 1) ∧ 3 ≤ g (q_1 + 1) ∧ g (q_1 + 1) ≤ q_1 ∧
      g (q_1 - g (q_1 + 1)) = 1 ∧ (∀ k, q_1 - g (q_1 + 1) < k → k < q_1 → g k ≠ 1) ∧
      g (q_1 - 1) ≠ g (q_1 + 1) := by {
  have h_cut := hT.cut_le
  have hsr1 := (postCut_succ_eq_one_iff_selfResonant hT (by { omega } : A + 1 ≤ q_1 - 1)).mp
    ((by { omega } : q_1 - 1 + 1 = q_1).symm ▸ ho1)
  have hsr2 := (postCut_succ_eq_one_iff_selfResonant hT (by { omega } : A + 1 ≤ q_2 - 1)).mp
    ((by { omega } : q_2 - 1 + 1 = q_2).symm ▸ ho2)
  have hW3 := hT.small_next_ge_three q_1 (by { omega }) (by { omega })
  have hlW := isVanEckFrom_pos_link g M_0 q_1 hT.rec_from (by { omega }) (by { omega })
  rw [ho1] at hlW
  exact ⟨postCut_one_gap_ge_three hT (by { omega }) hlt ho1 ho2,
    isVanEckFrom_consec_gap_at g M_0 q_1 q_2 (q_2 + 1) hT.rec_from (by { omega }) hlt rfl
      (ho1.trans ho2.symm) (fun k hk1 hk2 => ho2 ▸ h_no1 k hk1 hk2),
    hsr1.1, hsr1.2, hsr2.1, hsr2.2, hW3, hlW.1, hlW.2.1, hlW.2.2,
    (by { omega } : q_1 - 1 + 2 = q_1 + 1) ▸
      postCut_no_step_two_repeat hT (by { omega } : A ≤ (q_1 - 1) + 2)⟩
}

/-- **Sharp `d + 1 ≤ Y` & `Y ≠ X` Law (`d ≤ 7`)** for consecutive `1`s (`A + 2 ≤ q_1`). -/
theorem postCut_consec_ones_second_ge_dist_add_one {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 2 ≤ q_1) (hlt : q_1 < q_2) (hle7 : q_2 - q_1 ≤ 7)
    (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) (h_no1 : ∀ k, q_1 < k → k < q_2 → g k ≠ 1) :
    q_2 - q_1 + 1 ≤ g (q_2 - 1) ∧ g (q_2 - 1) ≠ g (q_1 - 1) := by {
  have h_cut := hT.cut_le
  have hf := postCut_consec_ones_frame hT hq1 hlt ho1 ho2 h_no1
  have hY3 : 3 ≤ g (q_2 - 1) := hf.2.2.2.2.1
  have hsr2 : IsSelfResonantAt g (q_2 - 1) := hf.2.2.2.2.2.1
  have hd_eq : g (q_2 + 1) = q_2 - q_1 := hf.2.1
  have hs3 : q_2 - 2 + 3 = q_2 + 1 := by { omega }
  have hY_eq2 : g (q_2 - 2) = g (q_2 - 1) := (by { omega } : q_2 - 1 - 1 = q_2 - 2) ▸ hsr2.2.2.1
  have heqY : g (q_2 - 2) = g (q_2 - 2 + 1) := (by { omega } : q_2 - 2 + 1 = q_2 - 1).symm ▸ hY_eq2
  have hY_gt : q_2 - q_1 + 1 ≤ g (q_2 - 1) := by {
    by_contra hbad
    have h0 : g (q_2 - 1) ≠ q_2 - q_1 := fun he => postCut_no_step_two_repeat hT
      (by { omega } : A ≤ (q_2 - 1) + 2) ((by { omega } : q_2 - 1 + 2 = q_2 + 1).symm ▸
        (he.trans hd_eq.symm))
    have h1 := hs3 ▸ isVanEckFrom_stutter_step3_ne_add_one g M_0 (q_2 - 2) hT.rec_from
      (by { omega }) (by { omega }) heqY
    have h2 := hs3 ▸ isVanEckFrom_stutter_step3_ne_add_two g M_0 (q_2 - 2) hT.rec_from
      (by { omega }) (by { omega }) heqY
    have h3 := hs3 ▸ isVanEckFrom_stutter_step3_ne_add_three g M_0 (q_2 - 2) hT.rec_from
      (by { omega }) (by { omega }) heqY
    have h7 : g (q_2 - 1) = 3 → g (q_2 + 1) ≠ 2 * g (q_2 - 2) + 1 := fun _ => hs3 ▸
      isVanEckFrom_stutter_step3_ne_two_mul_add_one g M_0 (q_2 - 2) hT.rec_from
        (by { omega }) (by { omega }) heqY
    omega
  }
  have hle_m : g (q_2 - 1) + 1 ≤ q_2 - 1 := hsr2.2.1
  exact ⟨hY_gt, fun hYX => hsr2.2.2.2.2 (q_1 - 1) (by { omega }) (by { omega }) hYX.symm⟩
}

/-- **Exact `d = 3` Coupling & `(Y, Y, 3)` Triple-Gap Lock**: `Y = g (q_1 + 1) ≥ 4` and `Y ≠ X`. -/
theorem postCut_ones_dist_three_lock {g : ℕ → ℕ} {M_0 A q_1 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 2 ≤ q_1)
    (ho1 : g q_1 = 1) (ho2 : g (q_1 + 3) = 1) :
    g (q_1 + 4) = 3 ∧ g (q_1 + 2) = g (q_1 + 1) ∧ 4 ≤ g (q_1 + 2) ∧ g (q_1 + 2) ≠ g (q_1 - 1) ∧
      g (q_1 + 2) ≤ q_1 ∧ g (q_1 - g (q_1 + 2)) = 1 ∧
      (∀ k, q_1 - g (q_1 + 2) < k → k < q_1 → g k ≠ 1) ∧
      g (q_1 - g (q_1 + 2) + 1) = g (q_1 + 2) ∧
      (∀ k, q_1 - g (q_1 + 2) + 1 < k → k < q_1 + 1 → g k ≠ g (q_1 + 2)) ∧
      (M_0 + g (q_1 + 2) ≤ q_1 → 2 * g (q_1 + 2) ≤ q_1 ∧ g (q_1 - 2 * g (q_1 + 2)) = 1 ∧
        ∀ k, q_1 - 2 * g (q_1 + 2) < k → k < q_1 - g (q_1 + 2) → g k ≠ 1) := by {
  have hc := postCut_ones_le_five_consec hT (by { omega }) (by { omega }) (by { omega }) ho1 ho2
  have hf := postCut_consec_ones_frame hT hq1 (by { omega }) ho1 ho2 hc.1
  have hb := postCut_consec_ones_second_ge_dist_add_one hT hq1 (by { omega }) (by { omega })
    ho1 ho2 hc.1
  rw [(by { omega } : q_1 + 3 - 1 = q_1 + 2)] at hf hb
  rw [(by { omega } : q_1 + 3 + 1 = q_1 + 4)] at hc
  have hsr2 : IsSelfResonantAt g (q_1 + 2) := hf.2.2.2.2.2.1
  have hYW : g (q_1 + 2) = g (q_1 + 1) := ((by { omega } : q_1 + 2 - 1 = q_1 + 1) ▸ hsr2.2.2.1).symm
  have hYle : g (q_1 + 2) ≤ q_1 := hYW.symm ▸ hf.2.2.2.2.2.2.2.1
  have h1_prev : g (q_1 - g (q_1 + 2)) = 1 := hYW.symm ▸ hf.2.2.2.2.2.2.2.2.1
  have hYecho : g (q_1 - g (q_1 + 2) + 1) = g (q_1 + 2) :=
    (by { omega } : q_1 + 2 - 1 - g (q_1 + 2) = q_1 - g (q_1 + 2) + 1) ▸ hsr2.2.2.2.1
  refine ⟨by { omega }, hYW, by { omega }, hb.2, hYle, h1_prev,
    hYW.symm ▸ hf.2.2.2.2.2.2.2.2.2.1, hYecho,
    fun k hk1 hk2 => hsr2.2.2.2.2 k (by { omega }) (by { omega }), fun hM => ?_⟩
  have hl0 := isVanEckFrom_pos_link g M_0 (q_1 - g (q_1 + 2)) hT.rec_from (by { omega })
    (hYecho.symm ▸ (by { omega } : 0 < g (q_1 + 2)))
  rw [hYecho, h1_prev, (by { omega } : q_1 - g (q_1 + 2) - g (q_1 + 2) = q_1 - 2 * g (q_1 + 2))]
    at hl0
  exact ⟨by { omega }, hl0.2.1, hl0.2.2⟩
}

/-- **Nine-Value `d = 3` Exclusion & `X = 3` Specialization (`(Y = 8 ∨ 11 ≤ Y) ∧ g(q_1+5)=5`)**. -/
theorem postCut_ones_dist_three_nine_exclusions {g : ℕ → ℕ} {M_0 A q_1 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ho1 : g q_1 = 1) (ho2 : g (q_1 + 3) = 1)
    (hq1 : max (A + 2) (M_0 + 4 + 2 * g (q_1 - 1)) ≤ q_1) :
    4 ≤ g (q_1 + 2) ∧ g (q_1 + 2) ≠ g (q_1 - 1) ∧ g (q_1 + 2) ≠ g (q_1 - 1) + 1 ∧
      g (q_1 + 2) ≠ g (q_1 - 1) + 2 ∧ g (q_1 + 2) ≠ g (q_1 - 1) + 3 ∧
      g (q_1 + 2) ≠ g (q_1 - 1) + 4 ∧ g (q_1 + 2) ≠ 2 * g (q_1 - 1) + 1 ∧
      g (q_1 + 2) ≠ 2 * g (q_1 - 1) + 3 ∧ g (q_1 + 2) ≠ 2 * g (q_1 - 1) + 4 ∧
      (g (q_1 - 1) = 3 → (g (q_1 + 2) = 8 ∨ 11 ≤ g (q_1 + 2)) ∧ g (q_1 + 5) = 5) := by {
  have h_cut := hT.cut_le
  have hc := postCut_ones_le_five_consec hT (by { omega }) (by { omega }) (by { omega }) ho1 ho2
  have hl := postCut_ones_dist_three_lock hT (by { omega }) ho1 ho2
  have hf := postCut_consec_ones_frame hT (by { omega }) (by { omega }) ho1 ho2 hc.1
  have heqX : g (q_1 - 2) = g (q_1 - 1) := (by { omega } : q_1 - 1 - 1 = q_1 - 2) ▸ hf.2.2.2.1.2.2.1
  have hs1 : g (q_1 - 2) = g (q_1 - 2 + 1) := (by { omega } : q_1 - 2 + 1 = q_1 - 1).symm ▸ heqX
  have hm := isVanEckFrom_stutter_next_forbidden_master g M_0 (q_1 - 2) hT.rec_from
    (by { omega }) (by { omega }) hs1
  have h3r := isVanEckFrom_stutter_three_rung_echo g M_0 (q_1 - 2) hT.rec_from
    (by { omega }) (by { omega }) hs1
  rw [(by { omega } : q_1 - 2 + 3 = q_1 + 1), ← hl.2.1, heqX] at hm
  rw [heqX, (by { omega } : q_1 - 2 - 1 = q_1 - 3)] at h3r
  have hne4 : g (q_1 + 2) ≠ g (q_1 - 1) + 4 := fun h4 =>
    hl.2.2.2.2.2.2.2.2.1 (q_1 - 3) (by { omega }) (by { omega }) (h3r.2.2.1.symm.trans
      ((by { omega } : q_1 - g (q_1 + 2) + 1 = q_1 - 3 - g (q_1 - 1)) ▸ hl.2.2.2.2.2.2.2.1))
  have hne24 : g (q_1 + 2) ≠ 2 * g (q_1 - 1) + 4 := fun h24 =>
    hl.2.2.2.2.2.2.2.2.1 (q_1 - 3) (by { omega }) (by { omega }) (h3r.2.2.2.2.1.symm.trans
      ((by { omega } : q_1 - g (q_1 + 2) + 1 = q_1 - 3 - 2 * g (q_1 - 1)) ▸ hl.2.2.2.2.2.2.2.1))
  refine ⟨hl.2.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hne4, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, hne24, fun hX3 => ⟨by { omega }, ?_⟩⟩
  have hg5 := isVanEckFrom_consec_gap_at g M_0 (q_1 - 1) (q_1 + 4) (q_1 + 5) hT.rec_from
    (by { omega }) (by { omega }) (by { omega }) (hX3.trans hl.1.symm) (fun k hk1 hk2 => by {
      rw [hl.1]
      rcases (by { omega } : k = q_1 ∨ k = q_1 + 1 ∨ k = q_1 + 2 ∨ k = q_1 + 3) with
        rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
    })
  omega
}

/-- **Exact `d = 4` Echo & `(X, Y)` Coupling (`(X, X, 1, W, Y, Y, 1, 4)`)**. -/
theorem postCut_ones_dist_four_echo_and_first {g : ℕ → ℕ} {M_0 A q_1 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 2 ≤ q_1)
    (ho1 : g q_1 = 1) (ho2 : g (q_1 + 4) = 1) :
    g (q_1 + 5) = 4 ∧ g (q_1 + 2) = g (q_1 + 3) ∧ 5 ≤ g (q_1 + 3) ∧ g (q_1 + 3) ≤ q_1 + 1 ∧
      g (q_1 + 1 - g (q_1 + 3)) = g (q_1 + 1) ∧
      (∀ k, q_1 + 1 - g (q_1 + 3) < k → k < q_1 + 1 → g k ≠ g (q_1 + 1)) ∧
      g (q_1 + 3) ≠ g (q_1 - 1) ∧ g (q_1 + 3) ≠ g (q_1 - 1) + 3 ∧
      g (q_1 + 3) ≠ g (q_1 - 1) + 4 ∧ g (q_1 + 3) ≠ g (q_1 - 1) + 5 := by {
  have h_cut := hT.cut_le
  have hc := postCut_ones_le_five_consec hT (by { omega }) (by { omega }) (by { omega }) ho1 ho2
  have hf := postCut_consec_ones_frame hT hq1 (by { omega }) ho1 ho2 hc.1
  have hb := postCut_consec_ones_second_ge_dist_add_one hT hq1 (by { omega }) (by { omega })
    ho1 ho2 hc.1
  rw [(by { omega } : q_1 + 4 - 1 = q_1 + 3)] at hf hb
  rw [(by { omega } : q_1 + 4 + 1 = q_1 + 5)] at hc
  have hsr1 : IsSelfResonantAt g (q_1 - 1) := hf.2.2.2.1
  have hsr2 : IsSelfResonantAt g (q_1 + 3) := hf.2.2.2.2.2.1
  have hg23 : g (q_1 + 2) = g (q_1 + 3) := (by { omega } : q_1 + 3 - 1 = q_1 + 2) ▸ hsr2.2.2.1
  have hlW_Y := isVanEckFrom_pos_link g M_0 (q_1 + 1) hT.rec_from (by { omega })
    ((by { omega } : q_1 + 1 + 1 = q_1 + 2).symm ▸ hg23.symm ▸ (by { omega } : 0 < g (q_1 + 3)))
  rw [(by { omega } : q_1 + 1 + 1 = q_1 + 2), hg23] at hlW_Y
  have hY_echo : g (q_1 + 2 - g (q_1 + 3)) = g (q_1 + 3) :=
    (by { omega } : q_1 + 3 - 1 - g (q_1 + 3) = q_1 + 2 - g (q_1 + 3)) ▸ hsr2.2.2.2.1
  have hX_echo : g (q_1 - 2 - g (q_1 - 1)) = g (q_1 - 1) :=
    (by { omega } : q_1 - 1 - 1 - g (q_1 - 1) = q_1 - 2 - g (q_1 - 1)) ▸ hsr1.2.2.2.1
  have hX_le : g (q_1 - 1) + 1 ≤ q_1 - 1 := hsr1.2.1
  refine ⟨by { omega }, hg23, by { omega }, hlW_Y.1, hlW_Y.2.1, hlW_Y.2.2, hb.2,
    fun he => hf.2.2.2.2.2.2.2.2.2.2 (hX_echo.symm.trans
      ((by { omega } : q_1 + 1 - g (q_1 + 3) = q_1 - 2 - g (q_1 - 1)) ▸ hlW_Y.2.1)),
    fun he => absurd (hX_echo.symm.trans
      ((by { omega } : q_1 + 2 - g (q_1 + 3) = q_1 - 2 - g (q_1 - 1)) ▸ hY_echo)) (by { omega }),
    fun he => ?_⟩
  have hgX2 : g (q_1 - 2) = g (q_1 - 1) := (by { omega } : q_1 - 1 - 1 = q_1 - 2) ▸ hsr1.2.2.1
  have hlB := isVanEckFrom_pos_link g M_0 (q_1 - 3) hT.rec_from (by { omega })
    ((by { omega } : q_1 - 3 + 1 = q_1 - 2).symm ▸ hgX2.symm ▸ (by { omega } : 0 < g (q_1 - 1)))
  rw [(by { omega } : q_1 - 3 + 1 = q_1 - 2), hgX2] at hlB
  exact hsr2.2.2.2.2 (q_1 - 3) (by { omega }) (by { omega }) (hlB.2.1.symm.trans
    ((by { omega } : q_1 + 2 - g (q_1 + 3) = q_1 - 3 - g (q_1 - 1)) ▸ hY_echo))
}

/-- **Exact `d = 4` Prior-Gap Exclusions (`(W, Y)`)**: `Y ∉ {W .. W + 4}`. -/
theorem postCut_ones_dist_four_prior_gap_exclusions {g : ℕ → ℕ} {M_0 A q_1 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 2 ≤ q_1)
    (ho1 : g q_1 = 1) (ho2 : g (q_1 + 4) = 1) :
    g (q_1 + 3) ≠ g (q_1 + 1) ∧ g (q_1 + 3) ≠ g (q_1 + 1) + 1 ∧ g (q_1 + 3) ≠ g (q_1 + 1) + 2 ∧
      (M_0 + g (q_1 + 1) + 2 ≤ q_1 →
        g (q_1 + 3) ≠ g (q_1 + 1) + 3 ∧ g (q_1 + 3) ≠ g (q_1 + 1) + 4) := by {
  have h_cut := hT.cut_le
  have hc := postCut_ones_le_five_consec hT (by { omega }) (by { omega }) (by { omega }) ho1 ho2
  have he4 := postCut_ones_dist_four_echo_and_first hT hq1 ho1 ho2
  have hf := postCut_consec_ones_frame hT hq1 (by { omega }) ho1 ho2 hc.1
  rw [(by { omega } : q_1 + 4 - 1 = q_1 + 3)] at hf
  have hsr2 : IsSelfResonantAt g (q_1 + 3) := hf.2.2.2.2.2.1
  have hY_echo : g (q_1 + 2 - g (q_1 + 3)) = g (q_1 + 3) :=
    (by { omega } : q_1 + 3 - 1 - g (q_1 + 3) = q_1 + 2 - g (q_1 + 3)) ▸ hsr2.2.2.2.1
  have hW_le : g (q_1 + 1) ≤ q_1 := hf.2.2.2.2.2.2.2.1
  have hneWY : g (q_1 + 3) ≠ g (q_1 + 1) := fun he =>
    he4.2.2.2.2.2.1 (q_1 + 2 - g (q_1 + 3)) (by { omega }) (by { omega }) (hY_echo.trans he)
  refine ⟨hneWY, he4.2.1 ▸ isVanEckFrom_no_succ_pair g M_0 (q_1 + 1) hT.rec_from
      (by { omega }) (by { omega }),
    fun he => absurd (hf.2.2.2.2.2.2.2.2.1.symm.trans
      ((by { omega } : q_1 + 2 - g (q_1 + 3) = q_1 - g (q_1 + 1)) ▸ hY_echo)) (by { omega }),
    fun hMW => ?_⟩
  have hconW := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (q_1 - g (q_1 + 1) - 2) hT.rec_from
    (by { omega })).mp ((by { omega } : q_1 - g (q_1 + 1) - 2 + 2 = q_1 - g (q_1 + 1)).symm ▸
      hf.2.2.2.2.2.2.2.2.1)
  rw [(by { omega } : q_1 - g (q_1 + 1) - 2 + 1 = q_1 - g (q_1 + 1) - 1)] at hconW
  exact ⟨fun h3 => hneWY (((by { omega } : q_1 + 2 - g (q_1 + 3) = q_1 - g (q_1 + 1) - 1) ▸
      hY_echo).symm.trans (hconW.symm.trans
        ((by { omega } : q_1 + 1 - g (q_1 + 3) = q_1 - g (q_1 + 1) - 2) ▸ he4.2.2.2.2.1))),
    fun h4 => hsr2.2.2.2.2 (q_1 - g (q_1 + 1) - 1) (by { omega }) (by { omega }) (hconW.symm.trans
      ((by { omega } : q_1 + 2 - g (q_1 + 3) = q_1 - g (q_1 + 1) - 2) ▸ hY_echo))⟩
}

/-- **Exact `d = 5` Coupling & Bridge Dichotomy (`(X, X, 1, W, Z, Y, Y, 1, 5)`)**. -/
theorem postCut_ones_dist_five_dichotomy {g : ℕ → ℕ} {M_0 A q_1 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 2 ≤ q_1)
    (ho1 : g q_1 = 1) (ho2 : g (q_1 + 5) = 1) :
    g (q_1 + 6) = 5 ∧ g (q_1 + 3) = g (q_1 + 4) ∧ 6 ≤ g (q_1 + 4) ∧ g (q_1 + 4) ≠ g (q_1 - 1) ∧
      g (q_1 + 4) ≤ q_1 + 2 ∧ g (q_1 + 2 - g (q_1 + 4)) = g (q_1 + 2) ∧
      ((g (q_1 + 2) = 0 ∧ (∀ j < q_1 + 1, g j ≠ g (q_1 + 1)) ∧ g (q_1 + 1) ≠ g (q_1 + 4) ∧
          ∀ k, q_1 + 2 - g (q_1 + 4) < k → k < q_1 + 2 → g k ≠ 0) ∨
        (4 ≤ g (q_1 + 2) ∧ g (q_1 + 2) ≠ g (q_1 + 1) ∧ g (q_1 + 2) ≠ g (q_1 + 1) + 1 ∧
          (M_0 + g (q_1 + 1) < q_1 → g (q_1 + 2) ≠ g (q_1 + 1) + 3) ∧
          g (q_1 + 4) ≠ g (q_1 + 2) ∧ g (q_1 + 4) ≠ g (q_1 + 2) + 1 ∧
          g (q_1 + 4) ≠ g (q_1 + 2) + 2)) := by {
  have h_cut := hT.cut_le
  have hc := postCut_ones_le_five_consec hT (by { omega }) (by { omega }) (by { omega }) ho1 ho2
  have hf := postCut_consec_ones_frame hT hq1 (by { omega }) ho1 ho2 hc.1
  have hb := postCut_consec_ones_second_ge_dist_add_one hT hq1 (by { omega }) (by { omega })
    ho1 ho2 hc.1
  rw [(by { omega } : q_1 + 5 - 1 = q_1 + 4)] at hf hb
  rw [(by { omega } : q_1 + 5 + 1 = q_1 + 6)] at hc
  have hsr2 : IsSelfResonantAt g (q_1 + 4) := hf.2.2.2.2.2.1
  have hg34 : g (q_1 + 3) = g (q_1 + 4) := (by { omega } : q_1 + 4 - 1 = q_1 + 3) ▸ hsr2.2.2.1
  have hlZ := isVanEckFrom_pos_link g M_0 (q_1 + 2) hT.rec_from (by { omega })
    ((by { omega } : q_1 + 2 + 1 = q_1 + 3).symm ▸ hg34.symm ▸ (by { omega } : 0 < g (q_1 + 4)))
  rw [(by { omega } : q_1 + 2 + 1 = q_1 + 3), hg34] at hlZ
  have hY_echo : g (q_1 + 3 - g (q_1 + 4)) = g (q_1 + 4) :=
    (by { omega } : q_1 + 4 - 1 - g (q_1 + 4) = q_1 + 3 - g (q_1 + 4)) ▸ hsr2.2.2.2.1
  refine ⟨by { omega }, hg34, by { omega }, hb.2, hlZ.1, hlZ.2.1, ?_⟩
  have hne1 := hc.1 (q_1 + 2) (by { omega }) (by { omega })
  have hne2 := hT.no_two (q_1 + 2) (by { omega })
  have hne3 := isVanEckFrom_one_skip_three_impossible g M_0 q_1 hT.rec_from (by { omega }) ho1
  rcases (by { omega } : g (q_1 + 2) = 0 ∨ 4 ≤ g (q_1 + 2)) with hz0 | hz4
  · have hnew := postCut_one_zero_mid_new_and_ge_three hT (by { omega }) ho1 hz0
    exact Or.inl ⟨hz0, hnew.2, fun he => hnew.2 (q_1 + 3 - g (q_1 + 4)) (by { omega })
      (hY_echo.trans he.symm), hz0 ▸ hlZ.2.2⟩
  · refine Or.inr ⟨hz4, fun he => absurd ((by { omega } : q_1 + 1 + 2 = q_1 + 3) ▸
        isVanEckFrom_consec_eq_emits_one g M_0 (q_1 + 1) hT.rec_from (by { omega }) he.symm)
        (by { omega }),
      isVanEckFrom_no_succ_pair g M_0 (q_1 + 1) hT.rec_from (by { omega }) (by { omega }),
      fun hM h3 => isVanEckFrom_no_sum_add_two_triple g M_0 q_1 hT.rec_from
        (by { omega }) (by { omega }) (by { omega }) (by { omega }),
      fun he => hsr2.2.2.2.2 (q_1 + 2) (by { omega }) (by { omega }) he.symm,
      hg34 ▸ isVanEckFrom_no_succ_pair g M_0 (q_1 + 2) hT.rec_from (by { omega }) (by { omega }),
      fun he => ?_⟩
    have hlW_Z := isVanEckFrom_pos_link g M_0 (q_1 + 1) hT.rec_from (by { omega })
      ((by { omega } : q_1 + 1 + 1 = q_1 + 2).symm ▸ (by { omega } : 0 < g (q_1 + 2)))
    rw [(by { omega } : q_1 + 1 + 1 = q_1 + 2)] at hlW_Z
    exact hsr2.2.2.2.2 (q_1 + 1) (by { omega }) (by { omega }) (hlW_Z.2.1.symm.trans
      ((by { omega } : q_1 + 3 - g (q_1 + 4) = q_1 + 1 - g (q_1 + 2)) ▸ hY_echo))
}

/-- **Concrete `vanEckNthTerm` Master Classification for `d ∈ {3, 4, 5}`** in any `2`-free tail. -/
theorem no_twos_vanEck_coupled_ones_three_four_five (N_0 q_1 q_2 : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (hq1 : max N_0 3 + 3 ≤ q_1)
    (hlt : q_1 < q_2) (hle5 : q_2 - q_1 ≤ 5)
    (ho1 : vanEckNthTerm q_1 = 1) (ho2 : vanEckNthTerm q_2 = 1) :
    3 ≤ q_2 - q_1 ∧ vanEckNthTerm (q_2 + 1) = q_2 - q_1 ∧
      q_2 - q_1 + 1 ≤ vanEckNthTerm (q_2 - 1) ∧ vanEckNthTerm (q_2 - 1) ≠ vanEckNthTerm (q_1 - 1) ∧
      (q_2 = q_1 + 3 → vanEckNthTerm (q_1 + 2) = vanEckNthTerm (q_1 + 1) ∧
        4 ≤ vanEckNthTerm (q_1 + 2) ∧ vanEckNthTerm (q_1 - 2 * vanEckNthTerm (q_1 + 2)) = 1) ∧
      (q_2 = q_1 + 4 →
        vanEckNthTerm (q_1 + 1 - vanEckNthTerm (q_1 + 3)) = vanEckNthTerm (q_1 + 1) ∧
          vanEckNthTerm (q_1 + 3) ≠ vanEckNthTerm (q_1 + 1) ∧
          vanEckNthTerm (q_1 + 3) ≠ vanEckNthTerm (q_1 + 1) + 1 ∧
          vanEckNthTerm (q_1 + 3) ≠ vanEckNthTerm (q_1 + 1) + 2) ∧
      (q_2 = q_1 + 5 → vanEckNthTerm (q_1 + 2) = 0 ∨ 4 ≤ vanEckNthTerm (q_1 + 2)) := by {
  have hT := vanEck_postCutTwoFree N_0 h_no_twos
  have hc := postCut_ones_le_five_consec hT (by { omega }) hlt hle5 ho1 ho2
  have hb := postCut_consec_ones_second_ge_dist_add_one hT (by { omega }) hlt (by { omega })
    ho1 ho2 hc.1
  refine ⟨hc.2.1, hc.2.2, hb.1, hb.2, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
  · have hl3 := postCut_ones_dist_three_lock hT (by { omega }) ho1 (h3 ▸ ho2)
    exact ⟨hl3.2.1, hl3.2.2.1, (hl3.2.2.2.2.2.2.2.2.2 (by { omega })).2.1⟩
  · have he4 := postCut_ones_dist_four_echo_and_first hT (by { omega }) ho1 (h4 ▸ ho2)
    have hp4 := postCut_ones_dist_four_prior_gap_exclusions hT (by { omega }) ho1 (h4 ▸ ho2)
    exact ⟨he4.2.2.2.2.1, hp4.1, hp4.2.1, hp4.2.2.1⟩
  · rcases (postCut_ones_dist_five_dichotomy hT (by { omega }) ho1 (h5 ▸ ho2)).2.2.2.2.2.2 with
      h0 | hge4
    · exact Or.inl h0.1
    · exact Or.inr hge4.1
}

end R06Sub06
