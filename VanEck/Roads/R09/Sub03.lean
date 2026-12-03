/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 09.03: Linear `O(1)`-Slack `{0, 1}` Density Bound `3 * #{0, 1} ≤ L + C` via Symbolic
Lindley-Queue State Potential and Self-Clearing `(1, X, 0)` Consecutive-Motif Intervals.
-/
import Roads.Road09_SymbolicAutomataAndEntropy
import Roads.Road06_OnesZerosTwosTriad

namespace R09Sub03

/-- One-step symbolic Lindley-queue transition (`+2` on `{0, 1}`, truncated `-1` on `≥ 2`). -/
def smallQueueStep (u x : ℕ) : ℕ := if x ≤ 1 then u + 2 else u - 1

/-- Symbolic `{0, 1}` queue state potential along `[a + 1, a + t]`. -/
def smallQueuePot (g : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => smallQueueStep (smallQueuePot g a t) (g (a + t + 1))

/-- Idle surplus step offsets `t < L` where `smallQueuePot` is `0` and `g (a + t + 1) > 1`. -/
def smallQueueIdleIdx (g : ℕ → ℕ) (a L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun t => smallQueuePot g a t = 0 ∧ ¬ g (a + t + 1) ≤ 1)

/-- Exceptional `{3, 6, 9, 11, 12}` birth palette for tight step-`3` `(1, X, 0)` transitions. -/
def excOneZeroPalette : Finset ℕ := {3, 6, 9, 11, 12}

/-- Right-endpoint step for `{n ∈ [b, a + t] | g n ≤ 1}` when `b ≤ a + t + 1`. -/
lemma icc_small_card_succ_right (g : ℕ → ℕ) (a b t : ℕ) (hle : b ≤ a + t + 1) :
    ((Finset.Icc b (a + (t + 1))).filter (fun n => g n ≤ 1)).card =
      ((Finset.Icc b (a + t)).filter (fun n => g n ≤ 1)).card +
        if g (a + t + 1) ≤ 1 then 1 else 0 := by {
  have h_ins : Finset.Icc b (a + t + 1) = insert (a + t + 1) (Finset.Icc b (a + t)) := by {
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega }
  rw [(by { omega } : a + (t + 1) = a + t + 1), h_ins, Finset.filter_insert]
  split_ifs with hg
  · rw [Finset.card_insert_of_notMem (fun hm =>
      absurd (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (by { omega }))]
  · omega
}

/-- **Exact Symbolic Queue Conservation Law**: for every sequence `g`, anchor `a`, and length `L`,
`3 * #{n ∈ [a + 1, a + L] | g n ≤ 1} + #idle = L + smallQueuePot g a L`. -/
theorem smallQueuePot_exact_conservation (g : ℕ → ℕ) (a L : ℕ) :
    3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card +
      (smallQueueIdleIdx g a L).card = L + smallQueuePot g a L := by {
  induction L with
  | zero => simp [smallQueueIdleIdx, smallQueuePot]
  | succ t ih =>
    have hc0 := icc_small_card_succ_right g a (a + 1) t (by { omega })
    have h_idle : (smallQueueIdleIdx g a (t + 1)).card = (smallQueueIdleIdx g a t).card +
        if smallQueuePot g a t = 0 ∧ ¬ g (a + t + 1) ≤ 1 then 1 else 0 := by {
      simp only [smallQueueIdleIdx, Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (fun hm =>
          absurd (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) (by { omega }))]
      · rfl }
    simp only [smallQueuePot, smallQueueStep]
    by_cases hg : g (a + t + 1) ≤ 1
    · simp only [hg, ↓reduceIte, not_true_eq_false, and_false] at hc0 h_idle ⊢
      omega
    · by_cases hu0 : smallQueuePot g a t = 0
      · simp only [hg, hu0, ↓reduceIte, not_false_eq_true, and_self] at hc0 h_idle ⊢
        omega
      · simp only [hg, hu0, ↓reduceIte, false_and] at hc0 h_idle ⊢
        omega
}

/-- **Exact Lindley Suffix Duality**: `smallQueuePot g a L` equals the maximum suffix excess
`max_{s ≤ L} (3 * #{n ∈ [a + s + 1, a + L] | g n ≤ 1} - (L - s))`. -/
theorem smallQueuePot_lindley_duality (g : ℕ → ℕ) (a L : ℕ) :
    (∀ s ≤ L, 3 * ((Finset.Icc (a + s + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤
      (L - s) + smallQueuePot g a L) ∧
    ∃ s ≤ L, 3 * ((Finset.Icc (a + s + 1) (a + L)).filter (fun n => g n ≤ 1)).card =
      (L - s) + smallQueuePot g a L := by {
  induction L with
  | zero =>
    refine ⟨fun s hs => ?_, 0, le_rfl, by { simp [smallQueuePot] }⟩
    rw [(by { omega } : s = 0)]
    simp [smallQueuePot]
  | succ t ih =>
    rcases ih with ⟨h_ub, s₀, hs₀, h_att⟩
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hlt
      · rw [Finset.Icc_eq_empty (by { omega })]
        simp
      · have hcs := icc_small_card_succ_right g a (a + s + 1) t (by { omega })
        have hub_t := h_ub s (by { omega })
        simp only [smallQueuePot, smallQueueStep]
        split_ifs at hcs ⊢
        · omega
        · omega
    · by_cases hid : smallQueuePot g a t = 0 ∧ ¬ g (a + t + 1) ≤ 1
      · refine ⟨t + 1, le_rfl, ?_⟩
        rw [Finset.Icc_eq_empty (by { omega })]
        simp [smallQueuePot, smallQueueStep, hid.1, hid.2]
      · refine ⟨s₀, by { omega }, ?_⟩
        have hcs := icc_small_card_succ_right g a (a + s₀ + 1) t (by { omega })
        simp only [smallQueuePot, smallQueueStep]
        by_cases hg : g (a + t + 1) ≤ 1
        · simp only [hg, ↓reduceIte] at hcs ⊢
          omega
        · have hu_ne : smallQueuePot g a t ≠ 0 := fun hu0 => hid ⟨hu0, hg⟩
          simp only [hg, ↓reduceIte] at hcs ⊢
          omega
}

/-- Pre-`1` stutter in `PostCutTwoFree`: `g q = 1` (`q ≥ A + 1`) forces `g(q-2) = g(q-1) ≥ 3`. -/
lemma postCut_one_prev_two_ge_three {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq : A + 1 ≤ q) (hone : g q = 1) :
    g (q - 2) = g (q - 1) ∧ 3 ≤ g (q - 2) ∧ 3 ≤ g (q - 1) := by {
  have h_cut := hT.cut_le
  have hone' : g (q - 1 + 1) = 1 := (by { omega } : q - 1 + 1 = q).symm ▸ hone
  have h_st : g (q - 2) = g (q - 1) := (by { omega } : q - 1 - 1 = q - 2) ▸
    (isVanEckFrom_succ_eq_one_iff g M_0 (q - 1) hT.rec_from (by { omega }) (by { omega })).mp hone'
  have hne0 : g (q - 1) ≠ 0 := fun hz1 => by {
    rcases hT.zero_seen with ⟨z_0, hz0_lt, hz0⟩
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 (q - 2) hT.rec_from (by { omega })).mpr
      ⟨z_0, by { omega }, hz0.trans (h_st.trans hz1).symm⟩
    rw [(by { omega } : q - 2 + 1 = q - 1), hz1] at hpos
    omega }
  have hne1 : g (q - 1) ≠ 1 := fun h1 => hT.no_one_stutter (q - 1) (by { omega }) ⟨h1, hone'⟩
  have hne2 : g (q - 1) ≠ 2 := hT.no_two (q - 1) (by { omega })
  exact ⟨h_st, by { omega }, by { omega }⟩
}

/-- One-step left peel on `(Finset.Ico m q).filter P`. -/
lemma ico_filter_peel_left (P : ℕ → Prop) [DecidablePred P] (m q : ℕ) (hlt : m < q) :
    ((Finset.Ico m q).filter P).card =
      (if P m then 1 else 0) + ((Finset.Ico (m + 1) q).filter P).card := by {
  rw [Road09.ico_succ_left m q hlt, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (fun hm =>
      absurd (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1 (by { omega }))]
    omega
  · omega
}

/-- **`(1, *, 0)`-Free Interval Bound & Step-`3` Tightness**: on `[m, q)` with no `(1, *, 0)` start
and `g(q-2), g(q-1) ≥ 3`, `3 * #{0, 1} ≤ q - m`, with equality only on an exact step-`3` tiling. -/
lemma postCut_no_oneZero_ico_bound_and_tight {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) :
    ∀ d m, q - m = d → A ≤ m → m ≤ q → (m < q → 3 ≤ g (q - 1)) → (m + 2 ≤ q → 3 ≤ g (q - 2)) →
      (∀ u, m ≤ u → u < q → ¬ (g u = 1 ∧ g (u + 2) = 0)) →
      let S := (Finset.Ico m q).filter (fun u => g u ≤ 1)
      3 * S.card ≤ q - m ∧ (3 * S.card = q - m → (q - m) % 3 = 0 ∧
        (∀ r, 1 ≤ r → 3 * r ≤ q - m → g (q - 3 * r) ≤ 1) ∧
        ∀ u, m ≤ u → u < q → g u ≤ 1 → (q - u) % 3 = 0) := by {
  refine fun d => Nat.strong_induction_on d (fun d ih m hd hmA hmq hq1 hq2 hno => ?_)
  dsimp only
  rcases eq_or_lt_of_le hmq with rfl | hlt
  · simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, mul_zero, Nat.sub_self]
    exact ⟨le_rfl, fun _ => ⟨by { omega }, fun _ _ _ => by { omega }, fun _ _ _ _ => by { omega }⟩⟩
  · by_cases hgm : g m ≤ 1
    · have hm3 : m + 3 ≤ q := by_contra fun _ => if e1 : m = q - 1 then
          absurd (e1 ▸ hgm) (Nat.not_le.mpr (lt_of_lt_of_le (by { omega }) (hq1 hlt)))
        else absurd ((by { omega } : m = q - 2) ▸ hgm) (Nat.not_le.mpr (lt_of_lt_of_le
          (by { omega }) (hq2 (by { omega }))))
      have hn1 : ¬ g (m + 1) ≤ 1 := Nat.not_le.mpr (lt_of_lt_of_le (by { omega })
        (hT.small_next_ge_three m hmA hgm))
      have hn2 : ¬ g (m + 2) ≤ 1 := fun hs2 =>
        hno m le_rfl hlt ((postCut_small_step_two_small_iff hT hmA).mp ⟨hgm, hs2⟩)
      have p0 := ico_filter_peel_left (fun u => g u ≤ 1) m q hlt
      have p1 := (by { rfl } : m + 1 + 1 = m + 2) ▸
        ico_filter_peel_left (fun u => g u ≤ 1) (m + 1) q (by { omega })
      have p2 := (by { rfl } : m + 2 + 1 = m + 3) ▸
        ico_filter_peel_left (fun u => g u ≤ 1) (m + 2) q (by { omega })
      simp only [if_pos hgm, if_neg hn1, if_neg hn2] at p0 p1 p2
      have h_ih := ih (q - (m + 3)) (by { omega }) (m + 3) rfl (by { omega }) hm3
        (fun _ => hq1 hlt) (fun _ => hq2 (by { omega })) (fun u hu1 => hno u (by { omega }))
      dsimp only at h_ih
      refine ⟨by { omega }, fun heq => ?_⟩
      rcases h_ih.2 (by { omega }) with ⟨hmod, hr_ih, hu_ih⟩
      refine ⟨by { omega }, fun r hr1 hr2 => if hr_sub : 3 * r ≤ q - (m + 3) then
          hr_ih r hr1 hr_sub else (by { omega } : q - 3 * r = m) ▸ hgm, fun u hu1 hu2 hus => ?_⟩
      rcases (by { omega } : u = m ∨ u = m + 1 ∨ u = m + 2 ∨ m + 3 ≤ u) with rfl | rfl | rfl | hg3
      · omega
      · exact absurd hus hn1
      · exact absurd hus hn2
      · exact hu_ih u hg3 hu2 hus
    · have p0 := ico_filter_peel_left (fun u => g u ≤ 1) m q hlt
      rw [if_neg hgm] at p0
      have h_ih := (ih (q - (m + 1)) (by { omega }) (m + 1) rfl (by { omega }) (by { omega })
        (fun _ => hq1 hlt) (fun _ => hq2 (by { omega })) (fun u hu1 => hno u (by { omega }))).1
      exact ⟨by { omega }, fun heq => absurd heq (by { omega })⟩
}

/-- Exclusion of `X_2 = 8` at step-`8` `(1, *, 0)` spacing (`g(q_1 + 5) = 0 ⇒ g(q_1 - 1) = 0`). -/
lemma postCut_oneZero_step_eight_ne_eight {g : ℕ → ℕ} {M_0 A q_1 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 1 ≤ q_1)
    (ho1 : g q_1 = 1) (hz1 : g (q_1 + 2) = 0) (hs5 : g (q_1 + 5) ≤ 1)
    (ho2 : g (q_1 + 8) = 1) :
    g (q_1 + 9) ≠ 8 := by {
  intro h8
  have h_cut := hT.cut_le
  have hl8 := isVanEckFrom_pos_link g M_0 (q_1 + 8) hT.rec_from (by { omega }) (by {
    rw [(by { omega } : q_1 + 8 + 1 = q_1 + 9), h8]
    omega })
  rw [(by { omega } : q_1 + 8 + 1 = q_1 + 9), h8, ho2] at hl8
  have hn1_5 : g (q_1 + 5) ≠ 1 := hl8.2.2 (q_1 + 5) (by { omega }) (by { omega })
  have hz5 : g (q_1 + 2 + 3) = 0 := (by { omega } : q_1 + 2 + 3 = q_1 + 5).symm ▸ (by { omega })
  have hg6 : g (q_1 + 6) = 3 := (by { omega } : q_1 + 2 + 4 = q_1 + 6) ▸
    postCut_step_three_zero_emits_three hT (by { omega }) hz1 hz5
  have hst7 : g (q_1 + 6) = g (q_1 + 7) := (by { omega } : q_1 + 8 - 2 = q_1 + 6) ▸
    (by { omega } : q_1 + 8 - 1 = q_1 + 7) ▸
      (postCut_one_prev_two_ge_three hT (by { omega }) ho2).1
  have hl6 := isVanEckFrom_pos_link g M_0 (q_1 + 6) hT.rec_from (by { omega }) (by {
    rw [(by { omega } : q_1 + 6 + 1 = q_1 + 7), ← hst7, hg6]
    omega })
  rw [(by { omega } : q_1 + 6 + 1 = q_1 + 7), ← hst7, hg6] at hl6
  have hg3 : g (q_1 + 2 + 1) = 3 := (by { omega } : q_1 + 6 - 3 = q_1 + 2 + 1) ▸ hl6.2.1
  have hl2 := isVanEckFrom_pos_link g M_0 (q_1 + 2) hT.rec_from (by { omega }) (by {
    rw [hg3]
    omega })
  rw [hg3, hz1] at hl2
  have hz_prev : g (q_1 - 1) = 0 := (by { omega } : q_1 + 2 - 3 = q_1 - 1) ▸ hl2.2.1
  have hge3 := hT.small_next_ge_three (q_1 - 1) (by { omega }) (by { omega })
  rw [(by { omega } : q_1 - 1 + 1 = q_1), ho1] at hge3
  omega
}

/-- Tight step-`3` tiling on `[q_1 + 5, q_2)` forces `g (q_2 + 1) ∈ {3, 6, 9, 11, 12}`. -/
lemma postCut_tight_oneZero_mem_palette {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 1 ≤ q_1) (hd8 : 8 ≤ q_2 - q_1)
    (ho1 : g q_1 = 1) (hz1 : g (q_1 + 2) = 0) (ho2 : g q_2 = 1) (hz2 : g (q_2 + 2) = 0)
    (hmod : (q_2 - (q_1 + 5)) % 3 = 0) (hr_sm : ∀ r, 1 ≤ r → 3 * r ≤ q_2 - (q_1 + 5) →
      g (q_2 - 3 * r) ≤ 1) (hu_mod : ∀ u, q_1 + 5 ≤ u → u < q_2 → g u ≤ 1 → (q_2 - u) % 3 = 0) :
    g (q_2 + 1) ∈ excOneZeroPalette := by {
  have h_cut := hT.cut_le
  have hg1 := hT.small_next_ge_three q_1 (by { omega }) (by { omega })
  have hclr := postCut_zero_two_step_clearance hT (by { omega }) hz1
  have hX3 := (postCut_one_zero_mid_new_and_ge_three hT (by { omega }) ho2 hz2).1
  have hlX := isVanEckFrom_pos_link g M_0 q_2 hT.rec_from (by { omega }) (by { omega })
  rw [ho2] at hlX
  have hq1_le : q_1 ≤ q_2 - g (q_2 + 1) := by_contra fun _ =>
    hlX.2.2 q_1 (by { omega }) (by { omega }) ho1
  have hX_le12 : g (q_2 + 1) ≤ 12 := by_contra fun _ => by {
    have hs12 : g (q_2 - 12) ≤ 1 := if _ : q_2 - q_1 = 14 then
        (by { omega } : q_2 - 12 = q_1 + 2) ▸ (by { omega } : g (q_1 + 2) ≤ 1)
      else hr_sm 4 (by { omega }) (by { omega })
    have hz_of : ∀ r, 1 ≤ r → r ≤ 4 → g (q_2 - 3 * r) ≤ 1 → g (q_2 - 3 * r) = 0 :=
      fun r _ _ hle1 => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_le_of_ne hle1
        (hlX.2.2 (q_2 - 3 * r) (by { omega }) (by { omega }))))
    exact absurd (postCut_four_zeros_span_ge_ten hT (by { omega } : A ≤ q_2 - 12) (by { omega })
      (by { omega }) (by { omega }) (hz_of 4 (by { omega }) le_rfl hs12)
      (hz_of 3 (by { omega }) (by { omega }) (hr_sm 3 (by { omega }) (by { omega })))
      (hz_of 2 (by { omega }) (by { omega }) (hr_sm 2 (by { omega }) (by { omega })))
      (hz_of 1 le_rfl (by { omega }) (hr_sm 1 le_rfl (by { omega })))) (by { omega }) }
  have h_div_or_eq : g (q_2 + 1) = q_2 - q_1 ∨ g (q_2 + 1) % 3 = 0 := by {
    by_cases hge5 : q_1 + 5 ≤ q_2 - g (q_2 + 1)
    · exact Or.inr ((by { omega } : q_2 - (q_2 - g (q_2 + 1)) = g (q_2 + 1)) ▸
        hu_mod (q_2 - g (q_2 + 1)) hge5 (by { omega }) (by { omega }))
    · have hc1 := (by { omega } : q_1 + 2 + 1 = q_1 + 3) ▸ hclr.1
      have hc2 := (by { omega } : q_1 + 2 + 2 = q_1 + 4) ▸ hclr.2
      refine Or.inl (by_contra fun _ => ?_)
      rcases (by { omega } : q_2 - g (q_2 + 1) = q_1 + 1 ∨ q_2 - g (q_2 + 1) = q_1 + 2 ∨
        q_2 - g (q_2 + 1) = q_1 + 3 ∨ q_2 - g (q_2 + 1) = q_1 + 4) with h | h | h | h
      · exact absurd (h ▸ hlX.2.1) (by { omega })
      · exact absurd (h ▸ hlX.2.1) (by { omega })
      · exact absurd (h ▸ hlX.2.1) (by { omega })
      · exact absurd (h ▸ hlX.2.1) (by { omega }) }
  have hne8 : g (q_2 + 1) ≠ 8 := fun h8 => h_div_or_eq.elim (fun heq =>
      postCut_oneZero_step_eight_ne_eight hT hq1 ho1 hz1
        ((by { omega } : q_2 - 3 * 1 = q_1 + 5) ▸ hr_sm 1 le_rfl (by { omega }))
        ((by { omega } : q_2 = q_1 + 8) ▸ ho2) ((by { omega } : q_1 + 9 = q_2 + 1) ▸ h8))
    (fun _ => by { omega })
  simp only [excOneZeroPalette, Finset.mem_insert, Finset.mem_singleton]
  exact h_div_or_eq.elim (fun _ => by { omega }) (fun _ => by { omega })
}

/-- **Self-Clearing Consecutive `(1, *, 0)` Interval Theorem**: across consecutive `(1, *, 0)`
motifs `q_1 < q_2` (`A + 1 ≤ q_1`), `3 * #{0, 1 on [q_1, q_2)} ≤ (q_2 - q_1) + 1` always, and
`3 * #{0, 1 on [q_1, q_2)} ≤ q_2 - q_1` whenever `g (q_2 + 1) ∉ {3, 6, 9, 11, 12}`! -/
theorem postCut_consec_oneZero_interval_bound {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A + 1 ≤ q_1) (hlt : q_1 < q_2)
    (ho1 : g q_1 = 1) (hz1 : g (q_1 + 2) = 0) (ho2 : g q_2 = 1) (hz2 : g (q_2 + 2) = 0)
    (h_consec : ∀ u, q_1 < u → u < q_2 → ¬ (g u = 1 ∧ g (u + 2) = 0)) :
    let S := (Finset.Ico q_1 q_2).filter (fun n => g n ≤ 1)
    3 * S.card ≤ (q_2 - q_1) + 1 ∧
      (g (q_2 + 1) ∉ excOneZeroPalette → 3 * S.card ≤ q_2 - q_1) := by {
  have hd8 := postCut_one_zero_pair_dist_ge_eight hT (by { omega }) hlt ho1 hz1 ho2 hz2
  have hg1 := hT.small_next_ge_three q_1 (by { omega }) (by { omega })
  have hclr := postCut_zero_two_step_clearance hT (by { omega }) hz1
  have hpre2 := postCut_one_prev_two_ge_three hT (by { omega }) ho2
  have p0 := ico_filter_peel_left (fun n => g n ≤ 1) q_1 q_2 hlt
  have p1 := (by { rfl } : q_1 + 1 + 1 = q_1 + 2) ▸
    ico_filter_peel_left (fun n => g n ≤ 1) (q_1 + 1) q_2 (by { omega })
  have p2 := (by { rfl } : q_1 + 2 + 1 = q_1 + 3) ▸
    ico_filter_peel_left (fun n => g n ≤ 1) (q_1 + 2) q_2 (by { omega })
  have p3 := (by { rfl } : q_1 + 3 + 1 = q_1 + 4) ▸
    ico_filter_peel_left (fun n => g n ≤ 1) (q_1 + 3) q_2 (by { omega })
  have p4 := (by { rfl } : q_1 + 4 + 1 = q_1 + 5) ▸
    ico_filter_peel_left (fun n => g n ≤ 1) (q_1 + 4) q_2 (by { omega })
  rw [if_pos (by { omega })] at p0
  rw [if_neg (by { omega })] at p1
  rw [if_pos (by { omega })] at p2
  rw [if_neg (Nat.not_le.mpr (lt_of_lt_of_le (by { omega })
    ((by { omega } : q_1 + 2 + 1 = q_1 + 3) ▸ hclr.1)))] at p3
  rw [if_neg (Nat.not_le.mpr (lt_of_lt_of_le (by { omega })
    ((by { omega } : q_1 + 2 + 2 = q_1 + 4) ▸ hclr.2)))] at p4
  have h_mid := postCut_no_oneZero_ico_bound_and_tight hT (q_2 - (q_1 + 5)) (q_1 + 5) rfl
    (by { omega }) (by { omega }) (fun _ => hpre2.2.2) (fun _ => hpre2.2.1)
    (fun u hu1 hu2 => h_consec u (by { omega }) hu2)
  dsimp only at h_mid ⊢
  refine ⟨by { omega }, fun hnot_pal => by_contra fun hgt => hnot_pal ?_⟩
  rcases h_mid.2 (by { omega }) with ⟨hmod, hr_sm, hu_mod⟩
  exact postCut_tight_oneZero_mem_palette hT hq1 hd8 ho1 hz1 ho2 hz2 hmod hr_sm hu_mod
}

/-- Partitioning `{n ∈ [b, c] | P n}` at an interior cut `q ∈ [b, c]` into `[b, q)` and `[q, c]`. -/
lemma icc_filter_split_at (P : ℕ → Prop) [DecidablePred P] (b q c : ℕ)
    (hbq : b ≤ q) (hqc : q ≤ c) :
    ((Finset.Icc b c).filter P).card =
      ((Finset.Ico b q).filter P).card + ((Finset.Icc q c).filter P).card := by {
  have h_eq : (Finset.Icc b c).filter P =
      (Finset.Ico b q).filter P ∪ (Finset.Icc q c).filter P := by {
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    exact ⟨fun ⟨⟨hx1, hx2⟩, hpx⟩ => if hlt : x < q then Or.inl ⟨⟨hx1, hlt⟩, hpx⟩
        else Or.inr ⟨⟨by { omega }, hx2⟩, hpx⟩,
      fun h => h.elim (fun ⟨⟨hx1, hx2⟩, hpx⟩ => ⟨⟨hx1, by { omega }⟩, hpx⟩)
        (fun ⟨⟨hx1, hx2⟩, hpx⟩ => ⟨⟨by { omega }, hx2⟩, hpx⟩)⟩ }
  rw [h_eq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun x hx1 hx2 => by {
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2).1).1
    omega }))]
}

/-- Tail subset inclusion for exceptional `oneZeroPairs` when advancing `q_0 → q_1`. -/
lemma excOneZero_tail_subset_erase (g : ℕ → ℕ) (q_0 q_1 K : ℕ)
    (hq0 : 1 ≤ q_0) (hlt : q_0 < q_1) :
    (((oneZeroPairs g (q_1 - 1) (K - (q_1 - q_0))).erase q_1).filter
      (fun q => g (q + 1) ∈ excOneZeroPalette)) ⊆
    (((oneZeroPairs g (q_0 - 1) K).erase q_0).filter
      (fun q => g (q + 1) ∈ excOneZeroPalette)).erase q_1 := fun q hq => by {
  have fq := Finset.mem_filter.mp hq
  have eq1 := Finset.mem_erase.mp fq.1
  have foz := Finset.mem_filter.mp eq1.2
  have ioz := Finset.mem_Icc.mp foz.1
  exact Finset.mem_erase.mpr ⟨eq1.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by { omega }, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega },
      by { omega }⟩, by { omega }, foz.2.2.1, foz.2.2.2⟩⟩, fq.2⟩⟩
}

/-- Inductive `(1, *, 0)`-anchored suffix bound on `[q_0, q_0 - 1 + K]` (`q_0 ≥ A + 1`). -/
lemma postCut_anchored_oneZero_bound {g : ℕ → ℕ} {M_0 A : ℕ} (hT : PostCutTwoFree g M_0 A) :
    ∀ K q_0, A + 1 ≤ q_0 → q_0 ∈ oneZeroPairs g (q_0 - 1) K →
      3 * ((Finset.Icc q_0 (q_0 - 1 + K)).filter (fun n => g n ≤ 1)).card ≤
        K + 3 + (((oneZeroPairs g (q_0 - 1) K).erase q_0).filter
          (fun q => g (q + 1) ∈ excOneZeroPalette)).card := by {
  refine fun K => Nat.strong_induction_on K (fun K ih q_0 hq0 hmem0 => ?_)
  have hf0 := Finset.mem_filter.mp hmem0
  have hi0 := Finset.mem_Icc.mp hf0.1
  set Q := oneZeroPairs g (q_0 - 1) K
  by_cases hne : (Q.erase q_0).Nonempty
  · set q_1 := (Q.erase q_0).min' hne
    have hq1_er : q_1 ∈ Q.erase q_0 := Finset.min'_mem (Q.erase q_0) hne
    have hf1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1_er)
    have hi1 := Finset.mem_Icc.mp hf1.1
    have hlt01 : q_0 < q_1 := lt_of_le_of_ne (by { omega }) (Finset.ne_of_mem_erase hq1_er).symm
    have h_iv := postCut_consec_oneZero_interval_bound hT hq0 hlt01 hf0.2.2.1 hf0.2.2.2
      hf1.2.2.1 hf1.2.2.2 (fun u hu1 hu2 ⟨hou, hzu⟩ => absurd (Finset.min'_le (Q.erase q_0) u
        (Finset.mem_erase.mpr ⟨by { omega }, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by { omega }, by { omega }⟩, by { omega }, hou, hzu⟩⟩)) (by { omega }))
    have h_ih := (by { omega } : q_1 - 1 + (K - (q_1 - q_0)) = q_0 - 1 + K) ▸
      ih (K - (q_1 - q_0)) (by { omega }) q_1 (by { omega }) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, by { omega }, hf1.2.2.1, hf1.2.2.2⟩)
    have h_sp := icc_filter_split_at (fun n => g n ≤ 1) q_0 q_1 (q_0 - 1 + K)
      (by { omega }) (by { omega })
    have h_sub_er := excOneZero_tail_subset_erase g q_0 q_1 K (by { omega }) hlt01
    set E_all := (Q.erase q_0).filter (fun q => g (q + 1) ∈ excOneZeroPalette)
    by_cases hpal : g (q_1 + 1) ∈ excOneZeroPalette
    · have hq1_E : q_1 ∈ E_all := Finset.mem_filter.mpr ⟨hq1_er, hpal⟩
      have hc_er := Finset.card_erase_of_mem hq1_E
      have hpos_E : 1 ≤ E_all.card := Finset.card_pos.mpr ⟨q_1, hq1_E⟩
      have hc_le := Finset.card_le_card h_sub_er
      have hiv1 := h_iv.1
      omega
    · have hc_le := le_trans (Finset.card_le_card h_sub_er) Finset.card_erase_le
      have hiv2 := h_iv.2 hpal
      omega
  · have hQ_le : Q.card ≤ 1 := le_trans (Finset.card_le_card (s := Q) (t := {q_0})
      (fun q hq => Finset.mem_singleton.mpr (by_contra fun hne_q =>
        hne ⟨q, Finset.mem_erase.mpr ⟨hne_q, hq⟩⟩))) (by { simp })
    have h_r6 := (by { omega } : q_0 - 1 + 1 = q_0) ▸
      postCut_small_three_mul_le_add_oneZeroPairs hT K (q_0 - 1) (by { omega })
    change 3 * ((Finset.Icc q_0 (q_0 - 1 + K)).filter (fun n => g n ≤ 1)).card ≤
      K + 2 + Q.card at h_r6
    omega
}

/-- Unseen-palette cap on `(oneZeroPairs g (q_0 - 1) K).erase q_0` inside `[b + 1, b + M]`. -/
lemma postCut_exc_oneZero_card_le_unseen {g : ℕ → ℕ} {M_0 A b q_0 K : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hb : A ≤ b) (hq0 : b + 1 ≤ q_0) :
    (((oneZeroPairs g (q_0 - 1) K).erase q_0).filter
      (fun q => g (q + 1) ∈ excOneZeroPalette)).card ≤
      (excOneZeroPalette \ (Finset.range (b + 2)).image g).card := by {
  set E0 := ((oneZeroPairs g (q_0 - 1) K).erase q_0).filter
    (fun q => g (q + 1) ∈ excOneZeroPalette)
  have h_inj : Set.InjOn (fun q => g (q + 1)) (E0 : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by {
    have f₁ := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq₁).1)
    have f₂ := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq₂).1)
    have i₁ := Finset.mem_Icc.mp f₁.1
    have i₂ := Finset.mem_Icc.mp f₂.1
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · exact absurd heq ((postCut_one_zero_mid_new_and_ge_three hT
        (by { omega }) f₂.2.2.1 f₂.2.2.2).2 (q₁ + 1) (by { omega }))
    · rfl
    · exact absurd heq.symm ((postCut_one_zero_mid_new_and_ge_three hT
        (by { omega }) f₁.2.2.1 f₁.2.2.2).2 (q₂ + 1) (by { omega })) }
  have h_img : E0.image (fun q => g (q + 1)) ⊆
      excOneZeroPalette \ (Finset.range (b + 2)).image g := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have fq := Finset.mem_filter.mp hq
    have foz := Finset.mem_filter.mp (Finset.mem_of_mem_erase fq.1)
    have ioz := Finset.mem_Icc.mp foz.1
    have hnew := (postCut_one_zero_mid_new_and_ge_three hT (by { omega }) foz.2.2.1 foz.2.2.2).2
    refine Finset.mem_sdiff.mpr ⟨fq.2, fun him => ?_⟩
    rcases Finset.mem_image.mp him with ⟨j, hj, hjeq⟩
    exact hnew j (lt_of_lt_of_le (Finset.mem_range.mp hj) (by { omega })) hjeq }
  exact Finset.card_image_of_injOn h_inj ▸ Finset.card_le_card h_img
}

/-- Window `{0, 1}` linear bound with unseen `{3, 6, 9, 11, 12}` slack on `[b + 1, b + M]`. -/
lemma postCut_window_small_le_add_unseen {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (b M : ℕ) (hb : A ≤ b) :
    3 * ((Finset.Icc (b + 1) (b + M)).filter (fun n => g n ≤ 1)).card ≤
      M + 3 + (excOneZeroPalette \ (Finset.range (b + 2)).image g).card := by {
  set Q := oneZeroPairs g b M
  by_cases hne : Q.Nonempty
  · set q_0 := Q.min' hne
    have hq0_mem : q_0 ∈ Q := Finset.min'_mem Q hne
    have hf0 := Finset.mem_filter.mp hq0_mem
    have hi0 := Finset.mem_Icc.mp hf0.1
    have hpre0 := postCut_one_prev_two_ge_three hT (by { omega }) hf0.2.2.1
    have h_pre_iv := (postCut_no_oneZero_ico_bound_and_tight hT (q_0 - (b + 1)) (b + 1) rfl
      (by { omega }) hi0.1 (fun _ => hpre0.2.2) (fun _ => hpre0.2.1)
      (fun u hu1 hu2 ⟨hou, hzu⟩ => absurd (Finset.min'_le Q u (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu1, by { omega }⟩, by { omega }, hou, hzu⟩)) (by { omega }))).1
    have h_anc := (by { omega } : q_0 - 1 + (M - (q_0 - (b + 1))) = b + M) ▸
      postCut_anchored_oneZero_bound hT (M - (q_0 - (b + 1))) q_0 (by { omega })
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩,
          by { omega }, hf0.2.2.1, hf0.2.2.2⟩)
    have h_sp := icc_filter_split_at (fun n => g n ≤ 1) (b + 1) q_0 (b + M) hi0.1 hi0.2
    have hc_E0 := postCut_exc_oneZero_card_le_unseen hT hb hi0.1 (K := M - (q_0 - (b + 1)))
    have h_len : (q_0 - (b + 1)) + (M - (q_0 - (b + 1))) = M := by { omega }
    omega
  · have h0 : Q.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.card_empty
    have hr6 := postCut_small_three_mul_le_add_oneZeroPairs hT M b hb
    change 3 * ((Finset.Icc (b + 1) (b + M)).filter (fun n => g n ≤ 1)).card ≤
      M + 2 + Q.card at hr6
    omega
}

/-- **Master `PostCutTwoFree` Linear `1 / 3` Window & Queue Potential Theorem (`O(1)` Slack!)**:
eliminates Road 06's `O(√L)` error completely on EVERY `PostCutTwoFree` tail (`A ≤ a`):
`3 * #{0, 1} ≤ L + 8` and `smallQueuePot g a L ≤ 8` unconditionally, sharpening to exact `+ 3`
and `smallQueuePot ≤ 3` once `{3, 6, 9, 11, 12}` has appeared before `a + 2`. -/
theorem postCut_small_linear_and_queue_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    let U_pal := excOneZeroPalette \ (Finset.range (a + 2)).image g
    3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤ L + 3 + U_pal.card ∧
      3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤ L + 8 ∧
      smallQueuePot g a L ≤ 8 ∧
      ((∀ v ∈ excOneZeroPalette, ∃ j < a + 2, g j = v) →
        3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤ L + 3 ∧
          smallQueuePot g a L ≤ 3) := by {
  dsimp only
  have h_aL := postCut_window_small_le_add_unseen hT a L ha
  have h_pal5 : (excOneZeroPalette \ (Finset.range (a + 2)).image g).card ≤ 5 :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (by { decide })
  rcases (smallQueuePot_lindley_duality g a L).2 with ⟨s, hsL, h_att⟩
  have h_as := postCut_window_small_le_add_unseen hT (a + s) (L - s) (by { omega })
  rw [(by { omega } : a + s + (L - s) = a + L)] at h_as
  have h_pal_s : (excOneZeroPalette \ (Finset.range (a + s + 2)).image g).card ≤
      (excOneZeroPalette \ (Finset.range (a + 2)).image g).card := Finset.card_le_card (fun v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun him => (Finset.mem_sdiff.mp hv).2
      (Finset.image_subset_image (Finset.range_mono (by { omega })) him)⟩)
  refine ⟨h_aL, by { omega }, by { omega }, fun h_seen => ?_⟩
  have h_emp : excOneZeroPalette \ (Finset.range (a + 2)).image g = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by {
      rcases h_seen v (Finset.mem_sdiff.mp hv).1 with ⟨j, hj, hjeq⟩
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hjeq⟩) })
  rw [h_emp, Finset.card_empty] at h_aL h_pal_s
  exact ⟨by { omega }, by { omega }⟩
}

/-- Depth-`9` trie evaluator (`i ≤ 512`) for `vanEckNthTerm`. -/
lemma vanEck_eval_via_trie9 (i v : ℕ) (hi : i ≤ 512)
    (heval : (fastTwosRun 9 i (0, 0, .empty, 0)).2.1 = v) :
    vanEckNthTerm i = v := by {
  have hv0 : ValidTwosState 9 (0, 0, .empty, 0) :=
    ⟨rfl, fun w _ => trieGet_empty 9 w, rfl⟩
  have hrun := fastTwosRun_valid 9 i (0, 0, .empty, 0) (by { omega }) hv0
  have h1 := hrun.2.1
  rw [hrun.1, Nat.zero_add] at h1
  exact h1.symm.trans heval
}

-- Depth-9 trie reduction at index 301 unfolds 301 steps in the kernel.
set_option maxRecDepth 40000 in
/-- **Sharp `vanEckNthTerm` Linear `1 / 3` `{0, 1}` Density Theorem (`3 * #{0, 1} ≤ L + 3`)**:
under the exact Road 06 hypothesis `ha : max N_0 3 + 1 ≤ a` (`∀ m > N_0, a(m) ≠ 2`), eliminates
Road 06's `O(√L)` error completely with sharp constant `3` (attained at `a = 49, L = 3`). -/
theorem no_twos_vanEck_small_linear_third_and_sharp :
    (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 3 + 1 ≤ a →
      3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 1)).card ≤ L + 3 ∧
        smallQueuePot vanEckNthTerm a L ≤ 3) ∧
      ((∀ j, 49 ≤ j → j ≤ 52 → vanEckNthTerm j ≠ 2) ∧
        3 * ((Finset.Icc (49 + 1) (49 + 3)).filter (fun n => vanEckNthTerm n ≤ 1)).card = 3 + 3) ∧
      ((∀ N_0, ∃ a ≥ max N_0 3 + 1, ∃ L,
        L + 3 < 3 * ((Finset.Icc (a + 1) (a + L)).filter
          (fun n => vanEckNthTerm n ≤ 1)).card) → InfiniteTwos) := by {
  have h9 := vanEck_eval_via_trie9 9 6 (by { omega }) rfl
  have h19 := vanEck_eval_via_trie9 19 3 (by { omega }) rfl
  have h23 := vanEck_eval_via_trie9 23 9 (by { omega }) rfl
  have h43 := vanEck_eval_via_trie9 43 11 (by { omega }) rfl
  have h172 := vanEck_eval_via_trie9 172 12 (by { omega }) rfl
  have h301 := vanEck_eval_via_trie9 301 2 (by { omega }) rfl
  have h49 := Road09.vanEck_eval_via_trie 49 3 (by { omega }) rfl
  have h50 := Road09.vanEck_eval_via_trie 50 1 (by { omega }) rfl
  have h51 := Road09.vanEck_eval_via_trie 51 42 (by { omega }) rfl
  have h52 := Road09.vanEck_eval_via_trie 52 0 (by { omega }) rfl
  have h_main : ∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 3 + 1 ≤ a →
      3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 1)).card ≤ L + 3 ∧
        smallQueuePot vanEckNthTerm a L ≤ 3 := fun N_0 a L h_no2 ha => by {
    have h301_le : 301 ≤ N_0 := by_contra fun hlt => h_no2 301 (by { omega }) h301
    refine (postCut_small_linear_and_queue_bound (vanEck_postCutTwoFree N_0 h_no2) a L ha).2.2.2
      (fun v hv => ?_)
    simp only [excOneZeroPalette, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨19, by { omega }, h19⟩
    · exact ⟨9, by { omega }, h9⟩
    · exact ⟨23, by { omega }, h23⟩
    · exact ⟨43, by { omega }, h43⟩
    · exact ⟨172, by { omega }, h172⟩ }
  refine ⟨h_main, ⟨fun j hj1 hj2 => ?_, ?_⟩, fun h_exc N_0 => ?_⟩
  · interval_cases j
    · omega
    · omega
    · omega
    · omega
  · rw [(by { decide } : Finset.Icc (49 + 1) (49 + 3) = ({50, 51, 52} : Finset ℕ))]
    simp [Finset.filter_insert, Finset.filter_singleton, h50, h51, h52]
  · by_contra h_none
    push Not at h_none
    rcases h_exc N_0 with ⟨a, ha, L, hgt⟩
    exact absurd (h_main N_0 a L h_none ha).1 (by { omega })
}

/-- **Mean-Gap `> 2` Barrier Upgrade (`61 / 30 > 2.033`)**: combining `3 * #{0, 1} ≤ L + 8` with
`10 * #0s ≤ 3 * L + 9` upgrades Road 06's `39 / 20 = 1.95` window gap-sum floor past `2.0`. -/
theorem postCut_window_gap_sum_sixty_one_bound {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hN : a ≤ N) :
    61 * (N - a) ≤ 30 * (∑ m ∈ Finset.Ico a N, g (m + 1)) + 187 := by {
  have h_pt : ∀ m ∈ Finset.Ico a N,
      3 ≤ g (m + 1) + (if g (m + 1) ≤ 1 then 2 else 0) +
        (if g (m + 1) = 0 then 1 else 0) := fun m hm => by {
    have mi := Finset.mem_Ico.mp hm
    have hne2 := hT.no_two (m + 1) (by { omega })
    split_ifs
    · omega
    · omega
    · omega
    · omega }
  have h_sum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Finset.sum_add_distrib,
    Finset.sum_ite] at h_sum
  rw [ico_succ_filter_card_eq_icc_card (fun n => g n ≤ 1) a N hN,
    ico_succ_filter_card_eq_icc_card (fun n => g n = 0) a N hN] at h_sum
  have hb01 := (postCut_small_linear_and_queue_bound hT a (N - a) ha).2.1
  have hb0 := postCut_zeros_ten_window_bound hT a (N - a) ha
  omega
}

end R09Sub03
