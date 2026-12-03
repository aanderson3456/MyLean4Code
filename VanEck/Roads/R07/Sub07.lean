/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 07.07 — Mod-4 Odd-Subpalette Dichotomy (`{0} ∪ {x % 4 = 1}` vs `{0} ∪ {x % 4 = 3}`).
-/
import Roads.Road07_ParityCascadeAndEvens
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R07Sub07

def OnlyModFourOneFrom (g : ℕ → ℕ) (N_0 : ℕ) : Prop := ∀ n > N_0, g n = 0 ∨ g n % 4 = 1
def OnlyModFourThreeFrom (g : ℕ → ℕ) (N_0 : ℕ) : Prop := ∀ n > N_0, g n = 0 ∨ g n % 4 = 3
def fromModFourOneIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => g (m + 1) % 4 = 1)
def fromModFourThreeIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => g (m + 1) % 4 = 3)
def modFourResCard (S : Finset ℕ) (c : ℕ) : ℕ := (S.filter (fun k => k % 4 = c % 4)).card

/-- Mod-4 odd subpalettes refine `OnlyOddsAndZerosFrom` and partition `fromOddGapIdx`. -/
lemma sum_fromModFourIdx_and_odds_refinement {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ) (N_0 A N : ℕ) (h : ℕ → M) :
    (OnlyModFourOneFrom g N_0 → OnlyOddsAndZerosFrom g N_0) ∧
      (OnlyModFourThreeFrom g N_0 → OnlyOddsAndZerosFrom g N_0) ∧
      ∑ m ∈ fromModFourOneIdx g A N, h m + ∑ m ∈ fromModFourThreeIdx g A N, h m =
        ∑ m ∈ fromOddGapIdx g A N, h m := by {
  have h1 : fromModFourOneIdx g A N =
      (fromOddGapIdx g A N).filter (fun m => g (m + 1) % 4 = 1) := by {
    rw [fromOddGapIdx, Finset.filter_filter, fromModFourOneIdx]
    exact Finset.filter_congr (fun _ _ => ⟨fun hm => ⟨by { omega }, hm⟩, fun hm => hm.2⟩)
  }
  have h3 : fromModFourThreeIdx g A N =
      (fromOddGapIdx g A N).filter (fun m => ¬ g (m + 1) % 4 = 1) := by {
    rw [fromOddGapIdx, Finset.filter_filter, fromModFourThreeIdx]
    exact Finset.filter_congr (fun _ _ =>
      ⟨fun hm => ⟨by { omega }, by { omega }⟩, fun hm => by { omega }⟩)
  }
  refine ⟨fun ho n hn => by { have x := ho n hn
                              omega },
    fun ht n hn => by { have x := ht n hn
                        omega }, ?_⟩
  rw [h1, h3]
  exact Finset.sum_filter_add_sum_filter_not _ _ _
}

/-- **Directed Mod-4 Walk Laws**: `1 mod 4` gaps step backward by `+3 mod 4` (forward `+1`),
whereas `3 mod 4` gaps step backward by `+1 mod 4` (forward `+3`). -/
theorem isVanEckFrom_modFour_directed_walk_laws (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 ≤ m) :
    (g (m + 1) % 4 = 1 → g (m + 1) ≤ m ∧ g (m - g (m + 1)) = g m ∧
        (m - g (m + 1)) % 4 = (m + 3) % 4 ∧ m % 4 = (m - g (m + 1) + 1) % 4) ∧
      (g (m + 1) % 4 = 3 → g (m + 1) ≤ m ∧ g (m - g (m + 1)) = g m ∧
        (m - g (m + 1)) % 4 = (m + 1) % 4 ∧ m % 4 = (m - g (m + 1) + 3) % 4) := by {
  refine ⟨fun h1 => ?_, fun h3 => ?_⟩
  · have hl := isVanEckFrom_pos_link g M_0 m h_rec hm (by { omega })
    exact ⟨hl.1, hl.2.1, by { omega }, by { omega }⟩
  · have hl := isVanEckFrom_pos_link g M_0 m h_rec hm (by { omega })
    exact ⟨hl.1, hl.2.1, by { omega }, by { omega }⟩
}

lemma sum_modFour_ite_and_Ico (A L c : ℕ) :
    (∀ S : Finset ℕ, ∀ d,
      ∑ k ∈ S, (if k % 4 = d % 4 then (1 : ℤ) else 0) = (modFourResCard S d : ℤ)) ∧
      modFourResCard (Finset.Ico A (A + 4 * L)) c = L := by {
  have hs : ∀ S : Finset ℕ, ∀ d,
      ∑ k ∈ S, (if k % 4 = d % 4 then (1 : ℤ) else 0) = (modFourResCard S d : ℤ) := fun S d => by {
    rw [modFourResCard, ← Finset.sum_filter]
    simp
  }
  refine ⟨hs, ?_⟩
  suffices h_int : (modFourResCard (Finset.Ico A (A + 4 * L)) c : ℤ) = (L : ℤ) by { omega }
  rw [← hs]
  induction L with
  | zero => simp
  | succ k ih =>
    have h4 : A + 4 * (k + 1) = A + 4 * k + 3 + 1 := by { omega }
    rw [h4, Finset.sum_Ico_succ_top (by { omega }), Finset.sum_Ico_succ_top (by { omega }),
      Finset.sum_Ico_succ_top (by { omega }), Finset.sum_Ico_succ_top (by { omega }), ih]
    omega
}

/-- **Cyclic Mod-4 Frontier–Birth Shift Law**: on `[A, A + 4 * L)` (`M_0 ≤ A`), `1 mod 4` vs
`3 mod 4` gaps shift `fromZeroIdx` oppositely (`c + 1` vs `c + 3 mod 4`) into `fromLastIdx`. -/
theorem isVanEckFrom_modFour_cyclic_frontier_shift (g : ℕ → ℕ) (M_0 A L c : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ((∀ m ∈ Finset.Ico A (A + 4 * L), g (m + 1) = 0 ∨ g (m + 1) % 4 = 1) →
        modFourResCard (fromLastIdx g A (A + 4 * L)) c =
          modFourResCard (fromZeroIdx g A (A + 4 * L)) (c + 1) +
            modFourResCard (fromPreAnchorIdx g A (A + 4 * L)) c) ∧
      ((∀ m ∈ Finset.Ico A (A + 4 * L), g (m + 1) = 0 ∨ g (m + 1) % 4 = 3) →
        modFourResCard (fromLastIdx g A (A + 4 * L)) c =
          modFourResCard (fromZeroIdx g A (A + 4 * L)) (c + 3) +
            modFourResCard (fromPreAnchorIdx g A (A + 4 * L)) c) := by {
  have h_gen : ∀ r, r = 1 ∨ r = 3 →
      (∀ m ∈ Finset.Ico A (A + 4 * L), g (m + 1) = 0 ∨ g (m + 1) % 4 = r) →
      modFourResCard (fromLastIdx g A (A + 4 * L)) c =
        modFourResCard (fromZeroIdx g A (A + 4 * L)) (c + r) +
          modFourResCard (fromPreAnchorIdx g A (A + 4 * L)) c := fun r hr h_win => by {
    have h_ic := (sum_modFour_ite_and_Ico A L c).1
    have hb := isVanEckFrom_sum_return_chain_diff_eq g M_0 A (A + 4 * L) h_rec hA
      (fun k => if k % 4 = c % 4 then (1 : ℤ) else 0)
    rw [sum_chain_diff_eq_sum_fromPosIdx, Finset.sum_sub_distrib] at hb
    have h_sh : ∑ m ∈ fromPosIdx g A (A + 4 * L),
        (if (m - g (m + 1)) % 4 = c % 4 then (1 : ℤ) else 0) =
        ∑ m ∈ fromPosIdx g A (A + 4 * L), (if m % 4 = (c + r) % 4 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl (fun m hm => by {
        have hmf := Finset.mem_filter.mp hm
        have hmi := Finset.mem_Ico.mp hmf.1
        have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
        have hrm := (h_win m hmf.1).resolve_left (by { omega })
        omega
      })
    have hpc := sum_fromPosIdx_add_fromZeroIdx g A (A + 4 * L)
      (fun k => if k % 4 = c % 4 then (1 : ℤ) else 0)
    have hpcr := sum_fromPosIdx_add_fromZeroIdx g A (A + 4 * L)
      (fun k => if k % 4 = (c + r) % 4 then (1 : ℤ) else 0)
    rw [h_sh] at hb
    simp only [h_ic, (sum_modFour_ite_and_Ico A L c).2,
      (sum_modFour_ite_and_Ico A L (c + r)).2] at hb hpc hpcr
    omega
  }
  exact ⟨h_gen 1 (Or.inl rfl), h_gen 3 (Or.inr rfl)⟩
}

/-- **Stutter-Freeness, Self-Resonance Exclusion & `3 mod 4` Zero-Gaps (`{0} ∪ {x % 4 = 3}`)**. -/
theorem onlyModFourThree_stutter_free_and_zero_gaps (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_three : OnlyModFourThreeFrom g N_0) :
    (∀ i ≥ max M_0 N_0, g i ≠ g (i + 1) ∧ g i ≠ g (i + 2)) ∧
      (∀ p q, max M_0 N_0 ≤ q → p < q → g p = g q →
        (∀ k, p < k → k < q → g k ≠ g q) → q - p ≠ g q) ∧
      (∀ z_1 z_2, max M_0 N_0 ≤ z_1 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 →
        (∀ k, z_1 < k → k < z_2 → g k ≠ 0) →
        3 ≤ z_2 - z_1 ∧ (z_2 - z_1) % 4 = 3 ∧ z_2 % 4 = (z_1 + 3) % 4) := by {
  have h_stut : ∀ i ≥ max M_0 N_0, g i ≠ g (i + 1) := fun i hi heq => by {
    have h1 := isVanEckFrom_stutter_forces_one g M_0 i h_rec (by { omega }) heq
    have h3 := h_three (i + 2) (by { omega })
    omega
  }
  refine ⟨fun i hi => ⟨h_stut i hi, fun heq2 => ?_⟩, fun p q hq hpq heq hno hself => ?_,
    fun z_1 z_2 hz1 hlt hz1_0 hz2_0 hbet => ?_⟩
  · have hg3 := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 2) h_rec (by { omega }) (by { omega })
      heq2 (fun k hk1 hk2 => (by { omega } : k = i + 1) ▸ heq2 ▸ Ne.symm (h_stut i hi))
    have ht := h_three (i + 2 + 1) (by { omega })
    omega
  · exact h_stut q hq (hself.symm.trans (isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec
      (by { omega }) hpq heq hno).symm)
  · have hg := isVanEckFrom_eq_gap_of_consec g M_0 z_1 z_2 h_rec (by { omega }) hlt
      (hz1_0.trans hz2_0.symm) (fun k hk1 hk2 => hz2_0.symm ▸ hbet k hk1 hk2)
    have ht := (h_three (z_2 + 1) (by { omega })).resolve_left (by { omega })
    exact ⟨by { omega }, hg ▸ ht, by { omega }⟩
}

lemma onlyModFourThree_forbidden_small_offsets (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_three : OnlyModFourThreeFrom g N_0) (hi : max M_0 N_0 ≤ i) :
    (g (i + 4) = 3 ↔ g i = g (i + 3)) ∧ g i ≠ g (i + 4) ∧ g i ≠ g (i + 5) ∧ g i ≠ g (i + 6) ∧
      ¬ (g i = g (i + 3) ∧ g (i + 3) = g (i + 6)) := by {
  have hb := (onlyModFourThree_stutter_free_and_zero_gaps g M_0 N_0 h_rec h_three).1
  have h_eq3 : ∀ j ≥ max M_0 N_0, g (j + 4) = 3 ↔ g j = g (j + 3) := fun j hj => ⟨fun h3 => by {
    have hl := isVanEckFrom_pos_link g M_0 (j + 3) h_rec (by { omega })
      (by { change 0 < g (j + 4)
            omega })
    exact ((by { change j + 3 - g (j + 4) = j
                 omega } : j + 3 - g (j + 3 + 1) = j) ▸ hl).2.1
  }, fun heq => by {
    have hg := isVanEckFrom_eq_gap_of_consec g M_0 j (j + 3) h_rec (by { omega }) (by { omega })
      heq (fun k hk1 hk2 => (by { omega } : k = j + 1 ∨ k = j + 2).elim
        (fun h => h ▸ heq ▸ Ne.symm (hb j hj).1) (fun h => h ▸ (hb (j + 2) (by { omega })).1))
    change g (j + 4) = (j + 3) - j at hg
    omega
  }⟩
  have hno33 : ¬ (g i = g (i + 3) ∧ g (i + 3) = g (i + 6)) := fun ⟨h03, h36⟩ =>
    (hb (i + 7) (by { omega })).1 (((h_eq3 (i + 3) (by { omega })).mpr h36).trans
      ((h_eq3 (i + 4) (by { omega })).mpr (((h_eq3 i hi).mpr h03).trans
        ((h_eq3 (i + 3) (by { omega })).mpr h36).symm)).symm)
  have h_con : ∀ d, 4 ≤ d → d ≤ 6 → g i = g (i + d) → (d = 5 ∨ g (i + 3) ≠ g i) → False :=
    fun d hd4 hd6 heqd h3ne => by {
      have hg := isVanEckFrom_eq_gap_of_consec g M_0 i (i + d) h_rec (by { omega }) (by { omega })
        heqd (fun k hk1 hk2 => by {
          rcases (by { omega } : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5) with
            rfl | rfl | rfl | rfl | rfl
          · exact heqd ▸ Ne.symm (hb i hi).1
          · exact heqd ▸ Ne.symm (hb i hi).2
          · exact h3ne.elim (fun h5 => h5 ▸ (hb (i + 3) (by { omega })).2) (fun h3 => heqd ▸ h3)
          · exact (by { omega } : d = 5 ∨ d = 6).elim (fun h => h ▸ (hb (i + 4) (by { omega })).1)
              (fun h => h ▸ (hb (i + 4) (by { omega })).2)
          · exact (by { omega } : d = 6) ▸ (hb (i + 5) (by { omega })).1
        })
      have ht := h_three (i + d + 1) (by { omega })
      omega
    }
  exact ⟨h_eq3 i hi, fun h4 => by_cases (fun h3 : g (i + 3) = g i => (hb (i + 3) (by { omega })).1
      (h3.trans h4)) (fun h3 => h_con 4 le_rfl (by { decide }) h4 (Or.inr h3)),
    fun h5 => h_con 5 (by { decide }) (by { decide }) h5 (Or.inl rfl),
    fun h6 => by_cases (fun h3 : g (i + 3) = g i => hno33 ⟨h3.symm, h3.trans h6⟩)
      (fun h3 => h_con 6 (by { decide }) le_rfl h6 (Or.inr h3)), hno33⟩
}

/-- **Same-Parity Return Distance `≥ 8` & Triple Span `≥ 10` under `{0} ∪ {x % 4 = 3}`**. -/
theorem onlyModFourThree_same_parity_ge_eight_and_triple_span (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_three : OnlyModFourThreeFrom g N_0) :
    (∀ p q, max M_0 N_0 ≤ p → p < q → p % 2 = q % 2 → g p = g q → 8 ≤ q - p) ∧
      (∀ p q, max M_0 N_0 ≤ p → p < q → g p = 3 → g q = 3 → 7 ≤ q - p) ∧
      (∀ q_1 q_2 q_3, max M_0 N_0 ≤ q_1 → q_1 < q_2 → q_2 < q_3 →
        g q_1 = g q_2 → g q_2 = g q_3 → 10 ≤ q_3 - q_1) := by {
  have hb := (onlyModFourThree_stutter_free_and_zero_gaps g M_0 N_0 h_rec h_three).1
  have hg37 : ∀ p q, max M_0 N_0 ≤ p → p < q → g p = g q → q - p = 3 ∨ 7 ≤ q - p :=
    fun p q hp hlt heq => by_contra (fun hbad => by {
      have hf := onlyModFourThree_forbidden_small_offsets g M_0 N_0 p h_rec h_three hp
      rcases (by { omega } : q = p + 1 ∨ q = p + 2 ∨ q = p + 4 ∨ q = p + 5 ∨ q = p + 6) with
        rfl | rfl | rfl | rfl | rfl
      · exact (hb p hp).1 heq
      · exact (hb p hp).2 heq
      · exact hf.2.1 heq
      · exact hf.2.2.1 heq
      · exact hf.2.2.2.1 heq
    })
  refine ⟨fun p q hp hlt hpar heq => by { have hd := hg37 p q hp hlt heq
                                          omega },
    fun p q hp hlt h3p h3q => ?_, fun q_1 q_2 q_3 hq1 h12 h23 he12 he23 => ?_⟩
  · refine (hg37 p q hp hlt (h3p.trans h3q.symm)).elim (fun h3 => False.elim ?_) id
    have hq : q = p + 3 := by { omega }
    rw [hq] at h3q
    exact (hb (p + 3) (by { omega })).1 (h3q.trans
      ((onlyModFourThree_forbidden_small_offsets g M_0 N_0 p h_rec h_three hp).1.mpr
        (h3p.trans h3q.symm)).symm)
  · rcases hg37 q_1 q_2 hq1 h12 he12 with hd1 | hd1
    · refine (hg37 q_2 q_3 (by { omega }) h23 he23).elim (fun hd2 => False.elim ?_)
        (fun hd2 => by { omega })
      exact (onlyModFourThree_forbidden_small_offsets g M_0 N_0 q_1 h_rec h_three hq1).2.2.2.2
        ⟨(by { omega } : q_2 = q_1 + 3) ▸ he12,
          (by { omega } : q_2 = q_1 + 3) ▸ (by { omega } : q_3 = q_1 + 6) ▸ he23⟩
    · have hd2 := hg37 q_2 q_3 (by { omega }) h23 he23
      omega
}

/-- **`{0} ∪ {x % 4 = 1}` Asymmetry: `0`-Spacing `≥ 5`, `1`-Spacing `≥ 5` & Same-Parity `≥ 6`**. -/
theorem onlyModFourOne_zero_one_and_same_parity_gaps (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_one : OnlyModFourOneFrom g N_0) :
    (∀ z_1 z_2, max M_0 (max N_0 1) ≤ z_1 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 → 5 ≤ z_2 - z_1) ∧
      (∀ p q, max M_0 N_0 ≤ p → p < q → g p = 1 → g q = 1 → 5 ≤ q - p) ∧
      (∀ p q, max M_0 N_0 ≤ p → p < q → p % 2 = q % 2 → g p = g q → 6 ≤ q - p) := by {
  have h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4 := fun j hj => by {
    have ho := h_one j hj
    exact ⟨by { omega }, by { omega }⟩
  }
  have h_sp6 := isVanEckFrom_no_two_four_same_parity_ge_six g M_0 N_0 hg0 h_rec h_no11 h_no24
  have h_adj0 : ∀ z ≥ max M_0 1, g z = 0 → g (z + 1) ≠ 0 := fun z hz hz0 hz1 =>
    ((isVanEckFrom_zero_iff_first_occ g M_0 z h_rec (by { omega })).mp hz1) 0 (by { omega })
      (hg0.trans hz0.symm)
  refine ⟨fun z_1 z_2 hz1 hlt hz1_0 hz2_0 => ?_, fun p q hp hlt hp1 hq1 => ?_,
    fun p q hp hlt hpar heq => ?_⟩
  · by_cases hpar : z_1 % 2 = z_2 % 2
    · exact le_trans (by { decide }) (h_sp6.2.1 z_1 z_2 hz1 hlt hpar hz1_0 hz2_0)
    · by_contra hlt5
      rcases (by { omega } : z_2 = z_1 + 1 ∨ z_2 = z_1 + 3) with rfl | rfl
      · exact h_adj0 z_1 (by { omega }) hz1_0 hz2_0
      · have hg4 := isVanEckFrom_eq_gap_of_consec g M_0 z_1 (z_1 + 3) h_rec (by { omega })
          (by { omega }) (hz1_0.trans hz2_0.symm) (fun k hk1 hk2 => (by { omega } :
            k = z_1 + 1 ∨ k = z_1 + 2).elim (fun h => h ▸ hz2_0 ▸ h_adj0 z_1 (by { omega }) hz1_0)
            (fun h hk0 => h_adj0 (z_1 + 2) (by { omega }) ((h ▸ hk0).trans hz2_0) hz2_0))
        have ho := h_one (z_1 + 3 + 1) (by { omega })
        omega
  · by_cases hpar : p % 2 = q % 2
    · exact le_trans (by { decide }) (h_sp6.2.2 p q hp hlt hpar hp1 hq1)
    · have h3 := isVanEckFrom_one_gap_ge_three g M_0 N_0 p q h_rec h_no11
        (fun j hj => (h_no24 j hj).1) hp hlt hp1 hq1
      by_contra hlt5
      have hg4 := isVanEckFrom_step_three_ones_forces_three g M_0 p h_rec h_no11 (by { omega })
        hp1 ((by { omega } : q = p + 3) ▸ hq1)
      have ho := h_one (p + 4) (by { omega })
      omega
  · have h4 := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 N_0 p q h_rec h_no11
      (fun j hj => (h_no24 j hj).1) hp hlt hpar heq
    by_contra hlt6
    rcases isVanEckFrom_step_four_trichotomy g M_0 N_0 p h_rec h_no11
        (fun j hj => (h_no24 j hj).1) hp ((by { omega } : q = p + 4) ▸ heq) with hc4 | hc3 | hc1
    · exact (h_no24 (p + 5) (by { omega })).2 hc4.2.2.2
    · have ho := h_one (p + 5) (by { omega })
      omega
    · have ho := h_one (p + 3) (by { omega })
      omega
}

/-- **Origin Forced-Escape, Joint Impossibility & `[C1]` Mod-4 Trichotomy**. -/
theorem isVanEckFrom_origin_escape_and_modFour_dichotomy :
    (∀ g : ℕ → ℕ, g 0 = 0 → IsVanEckFrom g 0 →
        g 2 = 1 ∧ g 4 = 2 ∧ ¬ OnlyModFourThreeFrom g 1 ∧ ¬ OnlyModFourOneFrom g 3) ∧
      (∀ (g : ℕ → ℕ) (M_0 N_0 : ℕ), IsVanEckFrom g M_0 →
        ¬ (OnlyModFourOneFrom g N_0 ∧ OnlyModFourThreeFrom g N_0)) ∧
      (∀ N_0, OnlyOddsAndZerosAfter N_0 →
        ((∀ N, ∃ m > N, vanEckNthTerm m % 4 = 1) ∧ (∀ N, ∃ m > N, vanEckNthTerm m % 4 = 3)) ∨
          (∃ N_1 ≥ N_0, OnlyModFourOneFrom vanEckNthTerm N_1) ∨
          (∃ N_1 ≥ N_0, OnlyModFourThreeFrom vanEckNthTerm N_1)) := by {
  refine ⟨fun g hg0 h_rec => ?_, fun g M_0 N_0 h_rec ⟨h1, h3⟩ => ?_, fun N_0 h_odds => ?_⟩
  · have hg1 : g 1 = 0 :=
      (isVanEckFrom_zero_iff_first_occ g 0 0 h_rec le_rfl).mpr (fun _ hi => by { omega })
    have hg2 : g 2 = 1 := isVanEckFrom_stutter_forces_one g 0 0 h_rec le_rfl (hg0.trans hg1.symm)
    have hg3 : g 3 = 0 := (isVanEckFrom_zero_iff_first_occ g 0 2 h_rec (Nat.zero_le _)).mpr
      (fun i hi => (by { omega } : i = 0 ∨ i = 1).elim
        (fun h heq => absurd (h ▸ heq) (by { omega }))
        (fun h heq => absurd (h ▸ heq) (by { omega })))
    have hg4 : g 4 = 2 := isVanEckFrom_eq_gap_of_consec g 0 1 3 h_rec (Nat.zero_le _)
      (by { decide }) (hg1.trans hg3.symm)
      (fun k hk1 hk2 heq => absurd ((by { omega } : k = 2) ▸ heq) (by { omega }))
    exact ⟨hg2, hg4, fun h3 => by { have h := h3 2 (by { decide })
                                    omega },
      fun h1 => by { have h := h1 4 (by { decide })
                     omega }⟩
  · have hz : ∀ j > N_0, g j = 0 := fun j hj => by {
      have a := h1 j hj
      have b := h3 j hj
      omega
    }
    have hk2 := isVanEckFrom_stutter_forces_one g M_0 (max M_0 (N_0 + 1)) h_rec (le_max_left _ _)
      ((hz _ (by { omega })).trans (hz _ (by { omega })).symm)
    have hz2 := hz (max M_0 (N_0 + 1) + 2) (by { omega })
    omega
  · by_cases hi1 : ∀ N, ∃ m > N, vanEckNthTerm m % 4 = 1
    · refine (em (∀ N, ∃ m > N, vanEckNthTerm m % 4 = 3)).elim (fun hi3 => Or.inl ⟨hi1, hi3⟩)
        (fun hnot3 => ?_)
      push Not at hnot3
      rcases hnot3 with ⟨N_3, hno3⟩
      exact Or.inr (Or.inl ⟨max N_0 N_3, le_max_left _ _, fun n hn => by {
        have ho := h_odds n (by { omega })
        have hn3 := hno3 n (by { omega })
        omega }⟩)
    · push Not at hi1
      rcases hi1 with ⟨N_1, hno1⟩
      exact Or.inr (Or.inr ⟨max N_0 N_1, le_max_left _ _, fun n hn => by {
        have ho := h_odds n (by { omega })
        have hn1 := hno1 n (by { omega })
        omega }⟩)
}

/-- **Unconditional Arithmetic-Progression & Geometric Mod-4 Odd-Subpalette Tail Refutations**. -/
theorem vanEck_not_eventually_modFour_divisible_or_power_subpalettes :
    (∀ M ≥ 3,
      (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m = 0 ∨ vanEckNthTerm m = 1 ∨
          (vanEckNthTerm m % 4 = 1 ∧ vanEckNthTerm m % M = 0)) ∧
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m = 0 ∨ vanEckNthTerm m = 3 ∨
          (vanEckNthTerm m % 4 = 3 ∧ vanEckNthTerm m % M = 0))) ∧
      (∀ B ≥ 3, B % 4 = 1 → (∀ k, B ^ k % 4 = 1) ∧
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m = 0 ∨ ∃ k, vanEckNthTerm m = B ^ k)) ∧
      (∀ B ≥ 3, B % 4 = 3 → (∀ k, B ^ (2 * k + 1) % 4 = 3 ∧ B ^ (2 * k) % 4 = 1) ∧
        (¬ ∃ N_0, ∀ m > N_0,
          vanEckNthTerm m = 0 ∨ vanEckNthTerm m = 1 ∨ ∃ k, vanEckNthTerm m = B ^ (2 * k + 1)) ∧
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m = 0 ∨ ∃ k, vanEckNthTerm m = B ^ (2 * k))) := by {
  refine ⟨fun M hM => ⟨fun ⟨N_0, h1⟩ => ?_, fun ⟨N_0, h3⟩ => ?_⟩,
    fun B hB hB1 => ⟨fun k => by { rw [Nat.pow_mod, hB1, one_pow, Nat.one_mod] },
      vanEck_not_eventually_powers_of_base B (by { omega })⟩,
    fun B hB hB3 => ⟨fun k => ?_, fun ⟨N_0, ho⟩ => ?_, fun ⟨N_0, he⟩ => ?_⟩⟩
  · refine vanEck_not_eventually_singleExceptMod M 1 hM
      (by { rw [Nat.mod_eq_of_lt (by { omega })]
            decide }) ⟨N_0, fun m hm =>
      (h1 m hm).elim (fun hz => Or.inr (hz ▸ Nat.zero_mod M))
        (fun h => h.elim Or.inl (fun hd => Or.inr hd.2))⟩
  · refine vanEck_not_eventually_singleExceptMod M 3 hM (by {
      rcases eq_or_lt_of_le hM with rfl | hM4
      · decide
      · rw [Nat.mod_eq_of_lt (by { omega })]
        decide
    }) ⟨N_0, fun m hm => (h3 m hm).elim (fun hz => Or.inr (hz ▸ Nat.zero_mod M))
      (fun h => h.elim Or.inl (fun hd => Or.inr hd.2))⟩
  · have hb2 : B ^ 2 % 4 = 1 := by { rw [Nat.pow_mod, hB3] }
    have hev : B ^ (2 * k) % 4 = 1 := by { rw [pow_mul, Nat.pow_mod, hb2, one_pow, Nat.one_mod] }
    exact ⟨by { rw [pow_succ, Nat.mul_mod, hev, hB3] }, hev⟩
  · refine vanEck_not_eventually_powers_of_base B (by { omega }) ⟨N_0, fun m hm =>
      (ho m hm).elim Or.inl (fun h => h.elim (fun h1 => Or.inr ⟨0, h1.trans (pow_zero B).symm⟩)
        (fun ⟨k, hk⟩ => Or.inr ⟨2 * k + 1, hk⟩))⟩
  · refine vanEck_not_eventually_powers_of_base (B ^ 2) (by { nlinarith }) ⟨N_0, fun m hm =>
      (he m hm).elim Or.inl (fun ⟨k, hk⟩ => Or.inr ⟨k, hk.trans (pow_mul B 2 k)⟩)⟩
}

end R07Sub07
