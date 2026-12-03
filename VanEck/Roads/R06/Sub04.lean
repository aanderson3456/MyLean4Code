/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 06.04: Minimum Recurrence Span Between Two Self-Resonances `(X, X, 1)` of the Same Value.
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road02_SwapEchoDynamics

namespace R06Sub04

/-! ## Section 1: Post-Stutter Return Obstructions & Unconditional `X + 3` Recurrence Span -/

/-- **Self-Distance Obstruction**: `g (m_1 - 1) = g m_1 = X ≥ 2` forbids `g (m_1 + X) = X`. -/
theorem isVanEckFrom_stutter_self_dist_forbidden (g : ℕ → ℕ) (M_0 m_1 X : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1 : 1 ≤ m_1) (hX : 2 ≤ X) (hM : M_0 ≤ m_1 + X - 1)
    (hs0 : g (m_1 - 1) = X) (hs1 : g m_1 = X) : g (m_1 + X) ≠ X := by {
  intro h_eq
  have h_succ : m_1 + X - 1 + 1 = m_1 + X := by { omega }
  have hl := isVanEckFrom_pos_link g M_0 (m_1 + X - 1) h_rec hM
    (h_succ.symm ▸ h_eq.symm ▸ by { omega })
  rw [h_succ, h_eq, (by { omega } : m_1 + X - 1 - X = m_1 - 1), hs0] at hl
  exact hl.2.2 m_1 (by { omega }) (by { omega }) (hs1.trans hl.2.1)
}

/-- **First-Return Non-Stutter Theorem**: the first return `q > m_1` of `X` has `g (q + 1) ≠ X`. -/
theorem isVanEckFrom_stutter_first_return_cannot_stutter (g : ℕ → ℕ) (M_0 m_1 q X : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1_M : M_0 ≤ m_1) (hm1 : 1 ≤ m_1) (hX : 2 ≤ X)
    (hs0 : g (m_1 - 1) = X) (hs1 : g m_1 = X)
    (hq_gt : m_1 < q) (hq_val : g q = X) (hq_no : ∀ k, m_1 < k → k < q → g k ≠ X) :
    g (m_1 + 1) = 1 ∧ m_1 + 2 ≤ q ∧ q - m_1 ≠ X ∧ g (q + 1) = q - m_1 ∧ g (q + 1) ≠ X := by {
  have h_one : g (m_1 + 1) = 1 :=
    (isVanEckFrom_succ_eq_one_iff g M_0 m_1 h_rec hm1_M hm1).mpr (hs0.trans hs1.symm)
  have hq_ge2 : m_1 + 2 ≤ q := not_lt.mp (fun hlt =>
    absurd ((by { omega } : q = m_1 + 1) ▸ hq_val : g (m_1 + 1) = X) (by { omega }))
  have h_gap_ne : q - m_1 ≠ X := fun hd =>
    isVanEckFrom_stutter_self_dist_forbidden g M_0 m_1 X h_rec hm1 hX (by { omega }) hs0 hs1
      ((by { omega } : q = m_1 + X) ▸ hq_val)
  have h_next : g (q + 1) = q - m_1 := isVanEckFrom_eq_gap_of_consec g M_0 m_1 q h_rec
    (by { omega }) hq_gt (hs1.trans hq_val.symm) (fun k hk1 hk2 => hq_val ▸ hq_no k hk1 hk2)
  exact ⟨h_one, hq_ge2, h_gap_ne, h_next, h_next.symm ▸ h_gap_ne⟩
}

/-- **Unconditional `X + 3` Recurrence Span & Mandatory Intermediate Return** (`2 ≤ X`). -/
theorem isVanEckFrom_same_stutter_span_ge_add_three (g : ℕ → ℕ) (M_0 m_1 m_2 X : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1_M : M_0 ≤ m_1) (hm1 : 1 ≤ m_1) (hlt : m_1 < m_2)
    (hX : 2 ≤ X) (hs1_0 : g (m_1 - 1) = X) (hs1_1 : g m_1 = X)
    (hs2_0 : g (m_2 - 1) = X) (hs2_1 : g m_2 = X) :
    m_2 ≠ m_1 + 1 ∧ m_1 + 2 ≤ m_2 - 1 - X ∧ g (m_2 - 1 - X) = X ∧
      (∃ q, m_1 + 2 ≤ q ∧ q ≤ m_2 - 1 - X ∧ g q = X ∧
        (∀ k, m_1 < k → k < q → g k ≠ X) ∧ q - m_1 ≠ X ∧ g (q + 1) ≠ X) ∧
      X + 3 ≤ m_2 - m_1 := by {
  classical
  have h_one : g (m_1 + 1) = 1 :=
    (isVanEckFrom_succ_eq_one_iff g M_0 m_1 h_rec hm1_M hm1).mpr (hs1_0.trans hs1_1.symm)
  have hm2_ne : m_2 ≠ m_1 + 1 := fun heq => absurd (heq ▸ hs2_1 : g (m_1 + 1) = X) (by { omega })
  have hl2 := isVanEckFrom_pos_link g M_0 (m_2 - 1) h_rec (by { omega })
    ((by { omega } : m_2 - 1 + 1 = m_2).symm ▸ hs2_1 ▸ by { omega })
  rw [(by { omega } : m_2 - 1 + 1 = m_2), hs2_1, hs2_0] at hl2
  have hp_ge_m1 : m_1 ≤ m_2 - 1 - X :=
    not_lt.mp (fun hlt_p => hl2.2.2 m_1 hlt_p (by { omega }) hs1_1)
  have hp_ne_m1 : m_2 - 1 - X ≠ m_1 := fun heq =>
    isVanEckFrom_stutter_self_dist_forbidden g M_0 m_1 X h_rec hm1 hX (by { omega }) hs1_0 hs1_1
      ((by { omega } : m_2 - 1 = m_1 + X) ▸ hs2_0)
  have hp_ne_m1_1 : m_2 - 1 - X ≠ m_1 + 1 := fun heq =>
    absurd (heq ▸ hl2.2.1 : g (m_1 + 1) = X) (by { omega })
  have hex : ∃ r, m_1 < r ∧ g r = X := ⟨m_2 - 1 - X, by { omega }, hl2.2.1⟩
  let q := Nat.find hex
  have hq_no : ∀ k, m_1 < k → k < q → g k ≠ X :=
    fun k hk1 hk2 hkX => Nat.find_min hex hk2 ⟨hk1, hkX⟩
  have hfr := isVanEckFrom_stutter_first_return_cannot_stutter g M_0 m_1 q X h_rec hm1_M hm1 hX
    hs1_0 hs1_1 (Nat.find_spec hex).1 (Nat.find_spec hex).2 hq_no
  have hX_le : X ≤ m_2 - 1 := hl2.1
  exact ⟨hm2_ne, by { omega }, hl2.2.1, ⟨q, hfr.2.1, Nat.find_min' hex ⟨by { omega }, hl2.2.1⟩,
    (Nat.find_spec hex).2, hq_no, hfr.2.2.1, hfr.2.2.2.2⟩, by { omega }⟩
}

/-! ## Section 2: Sharp `X + 4` Upgrade (`2`-Free or Deep Post-Cut) & `vanEckNthTerm` Law -/

/-- **Sharp `X + 4` Recurrence Span Theorem** under `g (m_1 + 3) ≠ 2` or `M_0 + X + 3 ≤ m_1`. -/
theorem isVanEckFrom_same_stutter_span_ge_add_four (g : ℕ → ℕ) (M_0 m_1 m_2 X : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1_M : M_0 ≤ m_1) (hm1 : 1 ≤ m_1) (hlt : m_1 < m_2)
    (hX : 2 ≤ X) (hs1_0 : g (m_1 - 1) = X) (hs1_1 : g m_1 = X)
    (hs2_0 : g (m_2 - 1) = X) (hs2_1 : g m_2 = X)
    (h_cond : g (m_1 + 3) ≠ 2 ∨ M_0 + X + 3 ≤ m_1) :
    g (m_1 + 2) ≠ X ∧ m_1 + 3 ≤ m_2 - 1 - X ∧
      (∃ q, m_1 + 3 ≤ q ∧ q ≤ m_2 - 1 - X ∧ g q = X) ∧ X + 4 ≤ m_2 - m_1 := by {
  rcases isVanEckFrom_same_stutter_span_ge_add_three g M_0 m_1 m_2 X h_rec hm1_M hm1 hlt hX
    hs1_0 hs1_1 hs2_0 hs2_1 with ⟨_, hp_ge2, hpX, _, hsp3⟩
  have h_one : g (m_1 + 1) = 1 :=
    (isVanEckFrom_succ_eq_one_iff g M_0 m_1 h_rec hm1_M hm1).mpr (hs1_0.trans hs1_1.symm)
  have hne2 : g (m_1 + 2) ≠ X := fun heq2 => by {
    rcases h_cond with h_no2 | h_deep
    · exact h_no2 (isVanEckFrom_add_three_eq_two_of_ne g M_0 m_1 h_rec (by { omega })
        (hs1_1.trans heq2.symm) (by { omega }))
    · have hs := isVanEckFrom_stutter_step3_ne_self g M_0 (m_1 - 1) h_rec (by { omega })
        (by { omega }) (((by { omega } : m_1 - 1 + 1 = m_1).symm ▸ hs1_1) |> hs1_0.trans ∘ Eq.symm)
      exact (((by { omega } : m_1 - 1 + 3 = m_1 + 2) ▸ hs1_0 ▸ hs) : g (m_1 + 2) ≠ X) heq2 }
  have hp_ne2 : m_2 - 1 - X ≠ m_1 + 2 := fun heq => hne2 (heq ▸ hpX)
  exact ⟨hne2, by { omega }, ⟨m_2 - 1 - X, by { omega }, le_rfl, hpX⟩, by { omega }⟩
}

/-- **Unconditional `X + 4` Stutter Recurrence Law for `vanEckNthTerm`** (no `2`-freeness). -/
theorem vanEck_same_stutter_span_ge_add_four (m_1 m_2 X : ℕ)
    (hm1 : 1 ≤ m_1) (hlt : m_1 < m_2) (hX : 2 ≤ X)
    (hs1_0 : vanEckNthTerm (m_1 - 1) = X) (hs1_1 : vanEckNthTerm m_1 = X)
    (hs2_0 : vanEckNthTerm (m_2 - 1) = X) (hs2_1 : vanEckNthTerm m_2 = X) :
    X + 3 ≤ m_1 ∧ X + 4 ≤ m_2 - m_1 := by {
  have h_rec := vanEckNthTerm_isVanEckFrom 0
  have hl1 := isVanEckFrom_pos_link vanEckNthTerm 0 (m_1 - 1) h_rec (Nat.zero_le _)
    ((by { omega } : m_1 - 1 + 1 = m_1).symm ▸ hs1_1 ▸ by { omega })
  rw [(by { omega } : m_1 - 1 + 1 = m_1), hs1_1, hs1_0] at hl1
  have h01 : vanEckNthTerm 0 = 0 ∧ vanEckNthTerm 1 = 0 := ⟨rfl, rfl⟩
  have hne0 : m_1 - 1 - X ≠ 0 := fun e => absurd (e ▸ hl1.2.1 : vanEckNthTerm 0 = X) (by { omega })
  have hne1 : m_1 - 1 - X ≠ 1 := fun e => absurd (e ▸ hl1.2.1 : vanEckNthTerm 1 = X) (by { omega })
  have hX_le : X ≤ m_1 - 1 := hl1.1
  exact ⟨by { omega }, (isVanEckFrom_same_stutter_span_ge_add_four vanEckNthTerm 0 m_1 m_2 X h_rec
    (Nat.zero_le _) hm1 hlt hX hs1_0 hs1_1 hs2_0 hs2_1 (Or.inr (by { omega }))).2.2.2⟩
}

/-! ## Section 3: The `X = 3` Jump to `10`, `PostCutTwoFree` Master Law & `X + 4` Sharpness -/

/-- **The `X = 3` Resonance Jump Theorem**: `g (m_1 + 3) ≠ 2` forces `(3, 3)` span `≥ 10`. -/
theorem isVanEckFrom_three_same_stutter_span_ge_ten (g : ℕ → ℕ) (M_0 m_1 m_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1_M : M_0 ≤ m_1) (hm1 : 1 ≤ m_1) (hlt : m_1 < m_2)
    (h_no2 : g (m_1 + 3) ≠ 2) (hs1_0 : g (m_1 - 1) = 3) (hs1_1 : g m_1 = 3)
    (hs2_0 : g (m_2 - 1) = 3) (hs2_1 : g m_2 = 3) : 10 ≤ m_2 - m_1 := by {
  rcases isVanEckFrom_same_stutter_span_ge_add_three g M_0 m_1 m_2 3 h_rec hm1_M hm1 hlt
    (by { omega }) hs1_0 hs1_1 hs2_0 hs2_1 with ⟨_, hp_ge2, hp3, _, hsp6⟩
  have hc := isVanEckFrom_three_stutter_clears_three_steps g M_0 (m_1 - 1) h_rec (by { omega })
    hs1_0 ((by { omega } : m_1 - 1 + 1 = m_1).symm ▸ hs1_1)
    ((by { omega } : m_1 - 1 + 4 = m_1 + 3).symm ▸ h_no2)
  rw [(by { omega } : m_1 - 1 + 2 = m_1 + 1), (by { omega } : m_1 - 1 + 3 = m_1 + 2),
    (by { omega } : m_1 - 1 + 4 = m_1 + 3)] at hc
  have back3 : ∀ k, M_0 ≤ k → g (k + 1) = 3 → g (k - 3) = g k := fun k hk hk3 =>
    hk3 ▸ (isVanEckFrom_pos_link g M_0 k h_rec hk (hk3 ▸ by { omega })).2.1
  have hne4 : g (m_1 + 4) ≠ 3 := fun e4 => hc.2.2
    (((by { omega } : m_1 + 3 - 3 = m_1) ▸ back3 (m_1 + 3) (by { omega }) e4).symm.trans hs1_1)
  have hcl : ∀ k, m_1 < k → k < m_1 + 5 → g k ≠ 3 := fun k hk1 hk2 => by {
    rcases (by { omega } : k = m_1 + 1 ∨ k = m_1 + 2 ∨ k = m_1 + 3 ∨ k = m_1 + 4) with
      rfl | rfl | rfl | rfl
    · omega
    · exact hc.2.1
    · exact hc.2.2
    · exact hne4 }
  have hp_ge5 : m_1 + 5 ≤ m_2 - 1 - 3 :=
    not_lt.mp (fun hlt5 => hcl (m_2 - 1 - 3) (by { omega }) hlt5 hp3)
  by_contra hlt10
  have hg5 : g (m_1 + 5) = 3 := (by { omega } : m_2 - 1 - 3 = m_1 + 5) ▸ hp3
  have hg8 : g (m_1 + 8) = 3 := (by { omega } : m_2 - 1 = m_1 + 8) ▸ hs2_0
  have hg6 : g (m_1 + 6) = m_1 + 5 - m_1 := isVanEckFrom_eq_gap_of_consec g M_0 m_1 (m_1 + 5)
    h_rec (by { omega }) (by { omega }) (hs1_1.trans hg5.symm)
    (fun k hk1 hk2 => hg5 ▸ hcl k hk1 hk2)
  have e4 : g (m_1 + 4) = 1 :=
    ((by { omega } : m_1 + 4 - 3 = m_1 + 1) ▸ back3 (m_1 + 4) (by { omega }) hg5).symm.trans hc.1
  have e7 : g (m_1 + 6 + 1) = 1 := (by { omega } : m_1 + 6 + 1 = m_1 + 7).symm ▸
    (((by { omega } : m_1 + 7 - 3 = m_1 + 4) ▸ back3 (m_1 + 7) (by { omega }) hg8).symm.trans e4)
  have hst6 := (isVanEckFrom_succ_eq_one_iff g M_0 (m_1 + 6) h_rec (by { omega })
    (by { omega })).mp e7
  rw [(by { omega } : m_1 + 6 - 1 = m_1 + 5)] at hst6
  omega
}

/-- **Master `PostCutTwoFree` Self-Resonance Span Theorem**: `(if X = 3 then 10 else X + 4) ≤ Δ`. -/
theorem postCut_same_selfResonant_sharp_span {g : ℕ → ℕ} {M_0 A m_1 m_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hm1 : A + 1 ≤ m_1) (hlt : m_1 < m_2)
    (ho1 : g (m_1 + 1) = 1) (ho2 : g (m_2 + 1) = 1) (hsame : g m_1 = g m_2) :
    3 ≤ g m_1 ∧ (if g m_1 = 3 then 10 else g m_1 + 4) ≤ m_2 - m_1 ∧
      max (g m_1 + 4) 8 ≤ m_2 - m_1 := by {
  have h_cut := hT.cut_le
  have hsr1 := (postCut_succ_eq_one_iff_selfResonant hT hm1).mp ho1
  have hsr2 := (postCut_succ_eq_one_iff_selfResonant hT (by { omega })).mp ho2
  have h_no2 : g (m_1 + 3) ≠ 2 := hT.no_two (m_1 + 3) (by { omega })
  have hge3 : 3 ≤ g m_1 := hsr1.1
  by_cases hX3 : g m_1 = 3
  · have h10 := isVanEckFrom_three_same_stutter_span_ge_ten g M_0 m_1 m_2 hT.rec_from
      (by { omega }) (by { omega }) hlt h_no2 (hsr1.2.2.2.1.trans hX3) hX3
      (hsr2.2.2.2.1.trans (hsame.symm.trans hX3)) (hsame.symm.trans hX3)
    rw [if_pos hX3]
    exact ⟨hge3, h10, by { omega }⟩
  · have h4 := (isVanEckFrom_same_stutter_span_ge_add_four g M_0 m_1 m_2 (g m_1) hT.rec_from
      (by { omega }) (by { omega }) hlt (by { omega }) hsr1.2.2.2.1 rfl
      (hsr2.2.2.2.1.trans hsame.symm) hsame.symm (Or.inl h_no2)).2.2.2
    rw [if_neg hX3]
    exact ⟨hge3, h4, by { omega }⟩
}

/-- **Window Multiplicity Bound for Self-Resonances of a Fixed Value `X`** on `[a + 1, a + L]`. -/
theorem postCut_selfResonant_val_window_card_le {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L X : ℕ) (ha : A ≤ a) :
    let B := if X = 3 then 10 else max (X + 4) 8
    B * ((Finset.Icc (a + 1) (a + L)).filter (fun m => g m = X ∧ g (m + 1) = 1)).card ≤
      L + (B - 1) := by {
  intro B
  have hB : 8 ≤ B := by {
    dsimp only [B]
    split_ifs
    · omega
    · omega }
  have h_pair : ∀ x y, a + 1 ≤ x → x < y → (g x = X ∧ g (x + 1) = 1) →
      (g y = X ∧ g (y + 1) = 1) → B ≤ y - x := fun x y hx hxy px py => by {
    have hsp := postCut_same_selfResonant_sharp_span hT (by { omega }) hxy px.2 py.2
      (px.1.trans py.1.symm)
    rw [px.1] at hsp
    dsimp only [B]
    split_ifs with h3
    · rw [if_pos h3] at hsp
      exact hsp.2.1
    · exact hsp.2.2 }
  simpa using window_linear_bound_of_block (fun m => g m = X ∧ g (m + 1) = 1) a B 1 (B - 1)
    (by { omega }) (fun r hr => by {
      by_cases hr0 : r = 0
      · simp [hr0]
      · rw [(by { omega } : a + r = (a + 1) + (r - 1))]
        have hc := icc_card_le_one_of_pair_span (fun m => g m = X ∧ g (m + 1) = 1)
          (a + 1) (r - 1) B (by { omega }) (fun x y hx hxy px py => h_pair x y hx hxy px py)
        have hm := Nat.mul_le_mul_left B hc
        omega })
    (fun m hm => icc_card_le_one_of_pair_span (fun n => g n = X ∧ g (n + 1) = 1) m (B - 1) B
      (by { omega }) (fun x y hx hxy px py => h_pair x y (by { omega }) hxy px py)) L
}

/-- Canonical Van Eck completion of any prefix `s` past index `K`. -/
def completeVanEckFrom (s : ℕ → ℕ) (K n : ℕ) : ℕ :=
  if n ≤ K then s n else
    let prev : ℕ → ℕ := fun i => if i < n then completeVanEckFrom s K i else 0
    match lastOccBeforeFn prev (n - 1) (prev (n - 1)) with | none => 0 | some p => (n - 1) - p
termination_by n

/-- Prefix agreement and `IsVanEckFrom` soundness of `completeVanEckFrom`. -/
lemma isVanEckFrom_completeVanEckFrom (s : ℕ → ℕ) (M_0 K : ℕ)
    (h_pre : ∀ m ∈ Finset.Ico M_0 K,
      s (m + 1) = match lastOccBeforeFn s m (s m) with | none => 0 | some p => m - p) :
    (∀ n ≤ K, completeVanEckFrom s K n = s n) ∧ IsVanEckFrom (completeVanEckFrom s K) M_0 := by {
  have h_ag : ∀ n ≤ K, completeVanEckFrom s K n = s n := fun n hn => by {
    rw [completeVanEckFrom, if_pos hn] }
  have h_occ : ∀ (f_1 f_2 : ℕ → ℕ) (m v : ℕ), (∀ i < m, f_1 i = f_2 i) →
      lastOccBeforeFn f_1 m v = lastOccBeforeFn f_2 m v := fun f_1 f_2 m v heq => by {
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [lastOccBeforeFn, heq k (Nat.lt_succ_self k),
        ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))] }
  refine ⟨h_ag, fun m hm => ?_⟩
  by_cases hlt : m < K
  · rw [h_ag (m + 1) (by { omega }), h_ag m (by { omega }),
      h_occ _ s m (s m) (fun i hi => h_ag i (by { omega }))]
    exact h_pre m (Finset.mem_Ico.mpr ⟨hm, hlt⟩)
  · conv_lhs => rw [completeVanEckFrom]
    rw [if_neg (by { omega } : ¬ m + 1 ≤ K)]
    dsimp only
    rw [(by { omega } : m + 1 - 1 = m), if_pos (Nat.lt_succ_self m),
      h_occ _ (completeVanEckFrom s K) m _ (fun i hi => if_pos (by { omega }))]
    rfl
}

/-- **Exact Sharpness of `X + 4` Under `2`-Freeness (`X = 4` Refuting `X + 5 ≤ m_2 - m_1`)**. -/
theorem exists_two_free_four_stutter_span_eight :
    ∃ g : ℕ → ℕ, IsVanEckFrom g 8 ∧ g 0 = 0 ∧ (∀ n ∈ Finset.Icc 8 19, g n ≠ 2) ∧
      (∀ n ∈ Finset.Icc 8 18, ¬ (g n = 1 ∧ g (n + 1) = 1) ∧ (g n ≤ 1 → 3 ≤ g (n + 1))) ∧
      g 8 = 4 ∧ g 9 = 4 ∧ g 16 = 4 ∧ g 17 = 4 ∧ 17 - 9 = 4 + 4 := by {
  let s : ℕ → ℕ := fun n => [0, 99, 1, 98, 4, 97, 0, 8, 4, 4, 1, 8, 4, 3, 0, 8, 4, 4, 1, 8].getD n 0
  have hs : (∀ m ∈ Finset.Ico 8 19,
      s (m + 1) = match lastOccBeforeFn s m (s m) with | none => 0 | some p => m - p) ∧
      s 0 = 0 ∧ (∀ n ∈ Finset.Icc 8 19, s n ≠ 2) ∧
      (∀ n ∈ Finset.Icc 8 18, ¬ (s n = 1 ∧ s (n + 1) = 1) ∧ (s n ≤ 1 → 3 ≤ s (n + 1))) ∧
      s 8 = 4 ∧ s 9 = 4 ∧ s 16 = 4 ∧ s 17 = 4 := by { decide }
  have hc := isVanEckFrom_completeVanEckFrom s 8 19 hs.1
  refine ⟨completeVanEckFrom s 19, hc.2, (hc.1 0 (by { omega })).trans hs.2.1,
    fun n hn => (hc.1 n (Finset.mem_Icc.mp hn).2).symm ▸ hs.2.2.1 n hn, fun n hn => ?_,
    (hc.1 8 (by { omega })).trans hs.2.2.2.2.1, (hc.1 9 (by { omega })).trans hs.2.2.2.2.2.1,
    (hc.1 16 (by { omega })).trans hs.2.2.2.2.2.2.1,
    (hc.1 17 (by { omega })).trans hs.2.2.2.2.2.2.2, rfl⟩
  have hni := Finset.mem_Icc.mp hn
  rw [hc.1 n (by { omega }), hc.1 (n + 1) (by { omega })]
  exact hs.2.2.2.1 n hn
}

end R06Sub04
