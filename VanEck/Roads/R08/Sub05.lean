/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 08.05: Sharp Minimum Spacing Between Consecutive Strict Records (`r_1 < r_2`).
-/
import Roads.Road08_DormancyAndGrowthJump
import Roads.Road06_OnesZerosTwosTriad

namespace R08Sub05

/-! ## Section 1: Unconditional Spacing `r_1 + 2 ≤ r_2` & Exact `r_2 = r_1 + 2` Anatomy -/
/-- Zero at any positive index `m ≥ 1` is never a strict global record. -/
lemma not_isStrictRecordAt_of_eq_zero (g : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (hz : g m = 0) :
    ¬ IsStrictRecordAt g m := by {
  exact fun hrec => Nat.not_lt_zero (g 0) (hz ▸ hrec 0 (by { omega }))
}

/-- Unconditional minimum spacing `r_1 + 2 ≤ r_2` for `IsVanEckFrom` (`M_0 ≤ r_1 < r_2`). -/
theorem isVanEckFrom_strictRecord_spacing_ge_two (g : ℕ → ℕ) (M_0 r_1 r_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr1 : M_0 ≤ r_1) (hlt : r_1 < r_2)
    (hs1 : IsStrictRecordAt g r_1) (hs2 : IsStrictRecordAt g r_2) :
    g (r_1 + 1) = 0 ∧ ¬ IsStrictRecordAt g (r_1 + 1) ∧ r_1 + 2 ≤ r_2 := by {
  have hz := isVanEckFrom_strictRecord_forces_next_zero g M_0 r_1 h_rec hr1 hs1
  have hnot := not_isStrictRecordAt_of_eq_zero g (by { omega }) hz
  have hne : r_2 ≠ r_1 + 1 := fun heq => hnot (heq ▸ hs2)
  exact ⟨hz, hnot, by { omega }⟩
}

/-- Exact `0`-return-gap criterion for `r_2 = r_1 + 2` (`M_0 ≤ r_1`, `IsStrictRecordAt g r_1`). -/
theorem isVanEckFrom_strictRecord_add_two_iff (g : ℕ → ℕ) (M_0 r_1 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr1 : M_0 ≤ r_1) (hs1 : IsStrictRecordAt g r_1) :
    (IsStrictRecordAt g (r_1 + 2) ↔ g r_1 < g (r_1 + 2)) ∧
      (IsStrictRecordAt g (r_1 + 2) ↔ ∃ z_prev < r_1 + 1, g z_prev = 0 ∧
        (∀ k, z_prev < k → k < r_1 + 1 → g k ≠ 0) ∧ g r_1 < r_1 + 1 - z_prev) := by {
  have hz1 := isVanEckFrom_strictRecord_forces_next_zero g M_0 r_1 h_rec hr1 hs1
  have h12 : r_1 + 1 + 1 = r_1 + 2 := rfl
  have hiff1 : IsStrictRecordAt g (r_1 + 2) ↔ g r_1 < g (r_1 + 2) :=
    ⟨fun hs2 => hs2 r_1 (by { omega }), fun hgt i hi => by {
      rcases (by { omega } : i < r_1 ∨ i = r_1 ∨ i = r_1 + 1) with hlt | rfl | rfl
      · exact lt_trans (hs1 i hlt) hgt
      · exact hgt
      · omega }⟩
  refine ⟨hiff1, hiff1.trans ⟨fun hgt => ?_, fun ⟨z_prev, hzp_lt, hzp0, hno, hgap_gt⟩ => ?_⟩⟩
  · have hl := isVanEckFrom_pos_link g M_0 (r_1 + 1) h_rec (by { omega })
      (lt_of_le_of_lt (Nat.zero_le (g r_1)) (h12.symm ▸ hgt))
    rw [h12, hz1] at hl
    exact ⟨r_1 + 1 - g (r_1 + 2), by { omega }, hl.2.1, hl.2.2, by { omega }⟩
  · have hgap := isVanEckFrom_eq_gap_of_consec g M_0 z_prev (r_1 + 1) h_rec (by { omega })
      hzp_lt (hzp0.trans hz1.symm) (fun k hk1 hk2 hk_eq => hno k hk1 hk2 (hk_eq.trans hz1))
    rw [h12] at hgap
    omega
}

/-- `(0, G, 0, 2)` collision & anchor anatomy of `r_2 = r_1 + 2`: forces `g (r_1 + 4) = 2`. -/
theorem isVanEckFrom_strictRecord_add_two_anatomy (g : ℕ → ℕ) (M_0 r_1 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr1 : M_0 ≤ r_1) (hs1 : IsStrictRecordAt g r_1)
    (hs2 : IsStrictRecordAt g (r_1 + 2)) :
    g (r_1 + 1) = 0 ∧ g (r_1 + 3) = 0 ∧ g (r_1 + 4) = 2 ∧
      (M_0 + 1 ≤ r_1 → r_1 + 1 - g (r_1 + 2) < r_1 ∧ g (r_1 + 1 - g (r_1 + 2)) = 0 ∧
        r_1 + 1 - g (r_1 + 2) ≠ r_1 - 1 - g r_1 ∧ (r_1 + 1 - g (r_1 + 2) < r_1 - 1 - g r_1 ∨
          r_1 + 1 - g (r_1 + 2) = r_1 - 1 - g r_1 + 1)) := by {
  have hz1 := isVanEckFrom_strictRecord_forces_next_zero g M_0 r_1 h_rec hr1 hs1
  have hz3 := isVanEckFrom_strictRecord_forces_next_zero g M_0 (r_1 + 2) h_rec (by { omega }) hs2
  have hgt := (isVanEckFrom_strictRecord_add_two_iff g M_0 r_1 h_rec hr1 hs1).1.mp hs2
  have h12 : r_1 + 1 + 1 = r_1 + 2 := rfl
  have hg4 : g (r_1 + 4) = 2 := (by { omega } : r_1 + 1 + 3 = r_1 + 4) ▸
    isVanEckFrom_add_three_eq_two_of_ne g M_0 (r_1 + 1) h_rec (by { omega })
      (hz1.trans hz3.symm) (h12.symm ▸ by { omega })
  refine ⟨hz1, hz3, hg4, fun hr1_pos => ?_⟩
  have hd := isVanEckFrom_strictRecord_generator_decomp g M_0 r_1 h_rec hr1_pos hs1
  have hr1_le : g r_1 ≤ r_1 - 1 := (by { omega } : r_1 - 1 + 1 = r_1) ▸
    isVanEckFrom_succ_le g M_0 (r_1 - 1) h_rec (by { omega })
  have hl := isVanEckFrom_pos_link g M_0 (r_1 + 1) h_rec (by { omega })
    (lt_of_le_of_lt (Nat.zero_le (g r_1)) (h12.symm ▸ hgt))
  rw [h12, hz1] at hl
  have hzp_ne_r1 : r_1 + 1 - g (r_1 + 2) ≠ r_1 := fun heq =>
    absurd (heq ▸ hl.2.1 : g r_1 = 0) (by { omega })
  have hzp_ne_p1 : r_1 + 1 - g (r_1 + 2) ≠ r_1 - 1 - g r_1 := fun heq =>
    hl.2.2 (r_1 - 1) (by { omega }) (by { omega }) (hd.2.2.2.1.symm.trans (heq ▸ hl.2.1))
  exact ⟨by { omega }, hl.2.1, hzp_ne_p1, by { omega }⟩
}

/-! ## Section 2: `r_1 + 3 ≤ r_2` Upgrades, `InfiniteTwos` Bridge & Sharp Witnesses -/

/-- When `g (r_1 + 4) ≠ 2`, strict records `M_0 ≤ r_1 < r_2` satisfy `r_1 + 3 ≤ r_2`. -/
theorem isVanEckFrom_strictRecord_spacing_ge_three_of_ne_two (g : ℕ → ℕ) (M_0 r_1 r_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr1 : M_0 ≤ r_1) (hlt : r_1 < r_2)
    (hs1 : IsStrictRecordAt g r_1) (hs2 : IsStrictRecordAt g r_2) (hne2 : g (r_1 + 4) ≠ 2) :
    r_1 + 3 ≤ r_2 := by {
  have hge2 := (isVanEckFrom_strictRecord_spacing_ge_two g M_0 r_1 r_2 h_rec hr1 hlt hs1 hs2).2.2
  have hne : r_2 ≠ r_1 + 2 := fun heq => hne2
    ((isVanEckFrom_strictRecord_add_two_anatomy g M_0 r_1 h_rec hr1 hs1 (heq ▸ hs2)).2.2.1)
  omega
}

/-- `PostCutTwoFree` upgrade (`r_1 + 3 ≤ r_2`) and `vanEckNthTerm` dichotomy to `InfiniteTwos`. -/
theorem postCut_and_vanEck_strictRecord_spacing_ge_three :
    (∀ {g : ℕ → ℕ} {M_0 A r_1 r_2 : ℕ}, PostCutTwoFree g M_0 A → M_0 ≤ r_1 → A ≤ r_1 + 4 →
      r_1 < r_2 → IsStrictRecordAt g r_1 → IsStrictRecordAt g r_2 → r_1 + 3 ≤ r_2) ∧
    ((∀ N, ∃ r_1 > N, IsStrictRecordAt vanEckNthTerm r_1 ∧
      IsStrictRecordAt vanEckNthTerm (r_1 + 2)) → InfiniteTwos) ∧
    (∀ N_0 r_1 r_2, (∀ m > N_0, vanEckNthTerm m ≠ 2) → N_0 ≤ r_1 → r_1 < r_2 →
      IsStrictRecordAt vanEckNthTerm r_1 → IsStrictRecordAt vanEckNthTerm r_2 →
      r_1 + 3 ≤ r_2) := by {
  refine ⟨fun {g M_0 A r_1 r_2} hT hr1 hA hlt hs1 hs2 =>
    isVanEckFrom_strictRecord_spacing_ge_three_of_ne_two g M_0 r_1 r_2 hT.rec_from hr1 hlt
      hs1 hs2 (hT.no_two (r_1 + 4) hA), fun h_inf N => ?_,
    fun N_0 r_1 r_2 h_no2 hr1 hlt hs1 hs2 => isVanEckFrom_strictRecord_spacing_ge_three_of_ne_two
      vanEckNthTerm 0 r_1 r_2 (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le r_1) hlt hs1 hs2
      (h_no2 (r_1 + 4) (by { omega }))⟩
  rcases h_inf N with ⟨r_1, hr_gt, hs1, hs2⟩
  exact ⟨r_1 + 4, by { omega }, (isVanEckFrom_strictRecord_add_two_anatomy vanEckNthTerm 0 r_1
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le r_1) hs1 hs2).2.2.1⟩
}

/-- Iterate the Van Eck step `n` times starting from cut `M_0` on initial prefix `init`. -/
def iterStepFrom (init : ℕ → ℕ) (M_0 : ℕ) : ℕ → ℕ → ℕ
  | 0, k => init k
  | n + 1, k =>
    let f := iterStepFrom init M_0 n
    if k = M_0 + n + 1 then
      match lastOccBeforeFn f (M_0 + n) (f (M_0 + n)) with | none => 0 | some p => M_0 + n - p
    else f k

/-- Canonical `IsVanEckFrom · M_0` extension of `init` beyond `M_0`. -/
def extendFrom (init : ℕ → ℕ) (M_0 k : ℕ) : ℕ := iterStepFrom init M_0 (k - M_0) k

/-- `extendFrom init M_0` preserves `init` on `[0, M_0]` and satisfies `IsVanEckFrom · M_0`. -/
lemma extendFrom_spec (init : ℕ → ℕ) (M_0 : ℕ) :
    (∀ i ≤ M_0, extendFrom init M_0 i = init i) ∧ IsVanEckFrom (extendFrom init M_0) M_0 := by {
  have h_stab : ∀ n k d, k ≤ M_0 + n →
      iterStepFrom init M_0 (n + d) k = iterStepFrom init M_0 n k := fun n k d hk => by {
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.add_succ, iterStepFrom, if_neg (by { omega }), ih] }
  have h_congr : ∀ (f h : ℕ → ℕ) m v, (∀ i < m, f i = h i) →
      lastOccBeforeFn f m v = lastOccBeforeFn h m v := fun f h m v => by {
    induction m with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun hfh => by { simp only [lastOccBeforeFn, hfh k (Nat.lt_succ_self k),
        ih (fun i hi => hfh i (Nat.lt_succ_of_lt hi))] } }
  refine ⟨fun i hi => by { rw [extendFrom, Nat.sub_eq_zero_of_le hi, iterStepFrom] },
    fun m hm => ?_⟩
  have h_eq : ∀ i ≤ m, extendFrom init M_0 i = iterStepFrom init M_0 (m - M_0) i := fun i hi => by {
    rw [extendFrom, (by { omega } : m - M_0 = (i - M_0) + ((m - M_0) - (i - M_0))),
      h_stab (i - M_0) i _ (by { omega })] }
  rw [extendFrom, (by { omega } : m + 1 - M_0 = (m - M_0) + 1), iterStepFrom,
    (by { omega } : M_0 + (m - M_0) = m), if_pos rfl, ← h_eq m le_rfl,
    h_congr _ _ m _ (fun i hi => (h_eq i (Nat.le_of_lt hi)).symm)]
  rfl
}

/-- Explicit `IsVanEckFrom` witnesses for spacing `2` (`M_0 = 2`) and spacing `3` (`M_0 = 0`). -/
theorem isVanEckFrom_post_zero_spacing_two_and_three_witnesses :
    (∃ g : ℕ → ℕ, IsVanEckFrom g 2 ∧ g 0 = 0 ∧ g 3 = 0 ∧
      IsStrictRecordAt g 7 ∧ IsStrictRecordAt g 9 ∧ g 7 = 4 ∧ g 9 = 5 ∧ g 11 = 2) ∧
    (∃ g : ℕ → ℕ, IsVanEckFrom g 0 ∧ g 1 = 0 ∧ IsStrictRecordAt g 10 ∧
      (∀ k, 10 < k → k < 13 → ¬ IsStrictRecordAt g k) ∧
      IsStrictRecordAt g 13 ∧ g 10 = 6 ∧ g 13 = 12) := by {
  let g₁ := extendFrom (fun i => [0, 3, 1].getD i 0) 2
  let g₂ := extendFrom (fun _ => 5) 0
  refine ⟨⟨g₁, (extendFrom_spec _ 2).2, rfl, rfl,
    (isStrictRecordAt_iff_prefixMaxFn_lt g₁ (m := 7) (by { omega })).mpr (by { decide }),
    (isStrictRecordAt_iff_prefixMaxFn_lt g₁ (m := 9) (by { omega })).mpr (by { decide }),
    rfl, rfl, rfl⟩, ⟨g₂, (extendFrom_spec _ 0).2, rfl,
    (isStrictRecordAt_iff_prefixMaxFn_lt g₂ (m := 10) (by { omega })).mpr (by { decide }), ?_,
    (isStrictRecordAt_iff_prefixMaxFn_lt g₂ (m := 13) (by { omega })).mpr (by { decide }),
    rfl, rfl⟩⟩
  intro k hk1 hk2 hsk
  have hlt := (isStrictRecordAt_iff_prefixMaxFn_lt g₂ (m := k) (by { omega })).mp hsk
  rcases (by { omega } : k = 11 ∨ k = 12) with rfl | rfl
  · exact absurd hlt (by { decide })
  · exact absurd hlt (by { decide })
}

/-! ## Section 3: Kernel-Verified `vanEckNthTerm` Census & Sharp `(207, 211)` Witness -/
/-- Depth-`8` trie-backed strict-record scanner state `(st, pmax, lastRec, ok)` at step `m`. -/
def recScanAt : ℕ → (ℕ × ℕ × VanEckTrie × ℕ) × ℕ × ℕ × Bool
  | 0 => ((0, 0, .empty, 0), 0, 0, true)
  | m + 1 =>
    let s := recScanAt m
    let bRec : Bool := decide (m = 0) || decide (s.2.1 < s.1.2.1)
    (fastTwosStep 8 s.1, if m = 0 then s.1.2.1 else max s.2.1 s.1.2.1,
      if bRec then m else s.2.2.1,
      s.2.2.2 && (if bRec && decide (4 ≤ s.2.2.1) then decide (s.2.2.1 + 4 ≤ m) else true))

/-- Soundness of `recScanAt m` for all `m ≤ 256` (`2 ^ 8`). -/
lemma recScanAt_valid (m : ℕ) (hm : m ≤ 256) :
    (recScanAt m).1.1 = m ∧ (recScanAt m).1.2.1 = vanEckNthTerm m ∧
      ValidTwosState 8 (recScanAt m).1 ∧
      (1 ≤ m → (recScanAt m).2.1 = prefixMaxFn vanEckNthTerm (m - 1)) ∧
      (∀ i < m, IsStrictRecordAt vanEckNthTerm i → i ≤ (recScanAt m).2.2.1) ∧
      ((recScanAt m).2.2.2 = true → ∀ a b, 4 ≤ a → a < b → b < m →
        IsStrictRecordAt vanEckNthTerm a → IsStrictRecordAt vanEckNthTerm b → a + 4 ≤ b) := by {
  induction m with
  | zero => exact ⟨rfl, rfl, ⟨rfl, fun v _ => trieGet_empty 8 v, rfl⟩, fun h => by { omega },
      fun _ hi => by { omega }, fun _ _ _ _ _ hr2 => by { omega }⟩
  | succ k ih =>
    rcases ih (by { omega }) with ⟨hm_eq, hcur, hv_st, hpmax, hlr_max, hok_inv⟩
    have hstep := fastTwosStep_valid 8 (recScanAt k).1 (by { omega }) hv_st
    have hm1 : (recScanAt (k + 1)).1.1 = k + 1 := hstep.1.trans (congrArg (· + 1) hm_eq)
    have hisRec : (decide (k = 0) || decide ((recScanAt k).2.1 < (recScanAt k).1.2.1)) = true ↔
        IsStrictRecordAt vanEckNthTerm k := by {
      cases k with
      | zero => exact ⟨fun _ _ hi => by { omega }, fun _ => rfl⟩
      | succ j =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_or, decide_eq_true_eq,
          hpmax (by { omega }), hcur]
        exact (isStrictRecordAt_iff_prefixMaxFn_lt vanEckNthTerm (m := j + 1) (by { omega })).symm }
    refine ⟨hm1, hstep.2.1.trans (congrArg vanEckNthTerm hm1), hstep.2, fun _ => ?_,
      fun i hi hsi => ?_, fun hok' r_1 r_2 hr4 hlt hr2 hs1 hs2 => ?_⟩
    · cases k with
      | zero => exact hcur
      | succ j =>
        change max (recScanAt (j + 1)).2.1 (recScanAt (j + 1)).1.2.1 = _
        exact congrArg₂ max (hpmax (by { omega })) hcur
    · change i ≤ if _ then k else _
      by_cases hb : (decide (k = 0) || decide ((recScanAt k).2.1 < (recScanAt k).1.2.1)) = true
      · rw [if_pos hb]
        omega
      · rw [if_neg hb]
        exact hlr_max i (lt_of_le_of_ne (by { omega }) (fun e => hb (hisRec.mpr (e ▸ hsi)))) hsi
    · change ((recScanAt k).2.2.2 && _) = true at hok'
      rw [Bool.and_eq_true] at hok'
      rcases (by { omega } : r_2 < k ∨ r_2 = k) with hr2_k | hr2_eq
      · exact hok_inv hok'.1 r_1 r_2 hr4 hlt hr2_k hs1 hs2
      · have hr1_le := hlr_max r_1 (hr2_eq ▸ hlt) hs1
        have hcond : ((decide (k = 0) || decide ((recScanAt k).2.1 < (recScanAt k).1.2.1)) &&
            decide (4 ≤ (recScanAt k).2.2.1)) = true := by {
          rw [Bool.and_eq_true]
          exact ⟨hisRec.mpr (hr2_eq ▸ hs2), decide_eq_true (by { omega })⟩ }
        have hdec := hok'.2
        rw [if_pos hcond] at hdec
        have hle4 : (recScanAt k).2.2.1 + 4 ≤ k := of_decide_eq_true hdec
        omega
}

-- Raise recursion depth for 220-step kernel trie evaluation at depth 8.
set_option maxRecDepth 20000 in
/-- Sharp `vanEckNthTerm` strict-record spacing census and `(207, 211)` spacing-`4` witness. -/
theorem vanEck_strictRecord_spacing_sharp_and_207_211_witness :
    (∀ r_1 r_2, r_1 < r_2 → IsStrictRecordAt vanEckNthTerm r_1 →
      IsStrictRecordAt vanEckNthTerm r_2 → r_1 + 2 ≤ r_2) ∧
    (IsStrictRecordAt vanEckNthTerm 0 ∧ ¬ IsStrictRecordAt vanEckNthTerm 1 ∧
      IsStrictRecordAt vanEckNthTerm 2 ∧ ¬ IsStrictRecordAt vanEckNthTerm 3 ∧
      IsStrictRecordAt vanEckNthTerm 4 ∧ vanEckNthTerm 4 = 2) ∧
    (∀ r_1 r_2, 4 ≤ r_1 → r_1 < r_2 → r_2 < 220 →
      IsStrictRecordAt vanEckNthTerm r_1 → IsStrictRecordAt vanEckNthTerm r_2 →
      r_1 + 4 ≤ r_2 ∧ r_1 + 3 ≤ r_2) ∧
    (IsStrictRecordAt vanEckNthTerm 207 ∧ vanEckNthTerm 207 = 152 ∧
      (∀ k, 207 < k → k < 211 → ¬ IsStrictRecordAt vanEckNthTerm k) ∧
      IsStrictRecordAt vanEckNthTerm 211 ∧ vanEckNthTerm 211 = 170) := by {
  have hev : (recScanAt 207).1.2.1 = 152 ∧ (recScanAt 207).2.1 = 131 ∧
      (recScanAt 211).1.2.1 = 170 ∧ (recScanAt 211).2.1 = 152 ∧
      (recScanAt 211).2.2.1 = 207 ∧ (recScanAt 220).2.2.2 = true := by { decide }
  have hs207 := recScanAt_valid 207 (by { decide })
  have hs211 := recScanAt_valid 211 (by { decide })
  have hs220 := recScanAt_valid 220 (by { decide })
  have hv207 := hs207.2.1.symm.trans hev.1
  have hm206 := (hs207.2.2.2.1 (by { omega })).symm.trans hev.2.1
  have hv211 := hs211.2.1.symm.trans hev.2.2.1
  have hm210 := (hs211.2.2.2.1 (by { omega })).symm.trans hev.2.2.2.1
  have hmk := fun m (h1 : 1 ≤ m) =>
    (isStrictRecordAt_iff_prefixMaxFn_lt vanEckNthTerm (m := m) h1).mpr
  refine ⟨fun r_1 r_2 hlt hs1 hs2 => (isVanEckFrom_strictRecord_spacing_ge_two vanEckNthTerm
    0 r_1 r_2 (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le r_1) hlt hs1 hs2).2.2,
    ⟨fun _ hi => by { omega }, not_isStrictRecordAt_of_eq_zero vanEckNthTerm le_rfl rfl,
      hmk 2 (by { omega }) (by { decide }), not_isStrictRecordAt_of_eq_zero _ (by { omega }) rfl,
      hmk 4 (by { omega }) (by { decide }), rfl⟩, fun r_1 r_2 hr4 hlt hr2 hs1 hs2 => ?_,
    ⟨hmk 207 (by { omega }) (by { omega }), hv207, fun k _ hk2 hsk => ?_,
      hmk 211 (by { omega }) (by { omega }), hv211⟩⟩
  · have h4 := hs220.2.2.2.2.2 hev.2.2.2.2.2 r_1 r_2 hr4 hlt hr2 hs1 hs2
    exact ⟨h4, by { omega }⟩
  · have hle := hs211.2.2.2.2.1 k hk2 hsk
    rw [hev.2.2.2.2.1] at hle
    omega
}

end R08Sub05
