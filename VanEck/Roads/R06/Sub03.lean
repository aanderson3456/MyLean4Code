/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 06.03: Upgrading `PostCutTwoFree` Zero-Density from `3/10` to `2/7`.
-/
import Roads.Road06_OnesZerosTwosTriad

/-!
# Sub-Road 06.03: Sharp `2/7` Zero-Density (`7 * #0s ≤ 2 * L + 7`) & `5`-Zero Dichotomy

1. `(p, p + 3, p + 6)` zeros force `3 ≤ g (p + 10)`, forbidding `(3, 3, 3)` and `(3, 3, 4)` triples.
2. Five post-cut zeros satisfy `14 ≤ z_5 - z_1` except at most once at the birth `g (z_1 + 12) = 7`.
3. Left-peeling (`d ∈ {1, 4, 7, 11}`) proves `7 * #0s ≤ 2 * L + 7`, `K`-span, and `55/28` mean gap.
-/

namespace R06Sub03

/-- Triple step-3 zeros `(p, p + 3, p + 6)` push any next zero `z > p + 6` to `p + 11 ≤ z`. -/
theorem postCut_double_step_three_zeros_next_gap_ge_five {g : ℕ → ℕ} {M_0 A p z : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hp : A ≤ p) (hpz : p + 6 < z)
    (hz0 : g p = 0) (hz3 : g (p + 3) = 0) (hz6 : g (p + 6) = 0) (hzz : g z = 0) :
    p + 11 ≤ z := by {
  rcases postCut_triple_step_three_zeros_forces_one hT hp hz0 hz3 hz6 with ⟨hg7, hg8, hg9⟩
  have hg10 : 3 ≤ g (p + 10) := (by { omega } : p + 9 + 1 = p + 10) ▸
    hT.small_next_ge_three (p + 9) (by { omega }) (by { omega })
  by_contra hlt
  rcases (by { omega } : z = p + 7 ∨ z = p + 8 ∨ z = p + 9 ∨ z = p + 10) with
    rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
}

/-- Zeros `(p, p + 3, p + 7, p + 10, p + 13)` force `g (p + 12) = 7` as the first `7` in `g`. -/
lemma postCut_3433_zeros_forces_seven_birth {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hp : A ≤ p) (hz0 : g p = 0) (hz3 : g (p + 3) = 0)
    (hz7 : g (p + 7) = 0) (hz10 : g (p + 10) = 0) (hz13 : g (p + 13) = 0) :
    g (p + 12) = 7 ∧ ∀ j < p + 12, g j ≠ 7 := by {
  have h_cut := hT.cut_le
  have hg4 := postCut_step_three_zero_emits_three hT hp hz0 hz3
  have hg8 := isVanEckFrom_consec_gap_at g M_0 (p + 3) (p + 7) (p + 8) hT.rec_from
    (by { omega }) (by { omega }) (by { omega }) (hz3.trans hz7.symm) (fun k hk1 hk2 hk0 =>
      absurd (postCut_zero_gap_ge_three hT (by { omega }) hk1 hz3 (hk0.trans hz7)) (by {
        have hd2 := postCut_zero_gap_ge_three hT (by { omega }) hk2 (hk0.trans hz7) hz7
        omega
      }))
  have hg11 : g (p + 11) = 3 := (by { omega } : p + 7 + 4 = p + 11) ▸
    postCut_step_three_zero_emits_three hT (by { omega } : A ≤ p + 7) hz7
      ((by { omega } : p + 7 + 3 = p + 10).symm ▸ hz10)
  have hnew6 := (isVanEckFrom_zero_iff_first_occ g M_0 (p + 6) hT.rec_from (by { omega })).mp
    ((by { omega } : p + 6 + 1 = p + 7).symm ▸ hz7) (p + 4) (by { omega })
  have hnew9 := (isVanEckFrom_zero_iff_first_occ g M_0 (p + 9) hT.rec_from (by { omega })).mp
    ((by { omega } : p + 9 + 1 = p + 10).symm ▸ hz10) (p + 4) (by { omega })
  have hne5 : g (p + 5) ≠ 3 := fun hg5 => by {
    have hg6 : g (p + 6) = 1 := (by { omega } : p + 5 + 1 = p + 6) ▸
      (isVanEckFrom_succ_eq_one_iff g M_0 (p + 5) hT.rec_from (by { omega }) (by { omega })).mpr
        (((by { omega } : p + 5 - 1 = p + 4).symm ▸ hg4).trans hg5.symm)
    exact absurd ((by { omega } : p + 6 + 1 = p + 7) ▸
      hT.small_next_ge_three (p + 6) (by { omega }) (by { omega })) (by { omega })
  }
  have hc12 := isVanEckFrom_consec_gap_at g M_0 (p + 4) (p + 11) (p + 12) hT.rec_from
    (by { omega }) (by { omega }) (by { omega }) (hg4.trans hg11.symm) (fun k hk1 hk2 => by {
      rw [hg11]
      rcases (by { omega } : k = p + 5 ∨ k = p + 6 ∨ k = p + 7 ∨ k = p + 8 ∨
        k = p + 9 ∨ k = p + 10) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hne5
      · exact fun he => hnew6 (hg4.trans he.symm)
      · omega
      · omega
      · exact fun he => hnew9 (hg4.trans he.symm)
      · omega
    })
  have hg12 : g (p + 12) = 7 := by { omega }
  have hnew12 := (isVanEckFrom_zero_iff_first_occ g M_0 (p + 12) hT.rec_from (by { omega })).mp
    ((by { omega } : p + 12 + 1 = p + 13).symm ▸ hz13)
  exact ⟨hg12, hg12 ▸ hnew12⟩
}

/-- **Exact `5`-Zero Span Dichotomy**: `14 ≤ z_5 - z_1` or `(3, 4, 3, 3)` at the birth of `7`. -/
theorem postCut_five_zeros_span_dichotomy {g : ℕ → ℕ} {M_0 A z_1 z_2 z_3 z_4 z_5 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hz1 : A ≤ z_1)
    (h12 : z_1 < z_2) (h23 : z_2 < z_3) (h34 : z_3 < z_4) (h45 : z_4 < z_5)
    (gz1 : g z_1 = 0) (gz2 : g z_2 = 0) (gz3 : g z_3 = 0) (gz4 : g z_4 = 0) (gz5 : g z_5 = 0) :
    14 ≤ z_5 - z_1 ∨
      (z_2 = z_1 + 3 ∧ z_3 = z_1 + 7 ∧ z_4 = z_1 + 10 ∧ z_5 = z_1 + 13 ∧
        g (z_1 + 12) = 7 ∧ ∀ j < z_1 + 12, g j ≠ 7) := by {
  by_cases h14 : 14 ≤ z_5 - z_1
  · exact Or.inl h14
  · refine Or.inr ?_
    have d1 := postCut_zero_gap_ge_three hT hz1 h12 gz1 gz2
    have d2 := postCut_zero_gap_ge_three hT (by { omega }) h23 gz2 gz3
    have d3 := postCut_zero_gap_ge_three hT (by { omega }) h34 gz3 gz4
    have d4 := postCut_zero_gap_ge_three hT (by { omega }) h45 gz4 gz5
    have s14 := postCut_four_zeros_span_ge_ten hT hz1 h12 h23 h34 gz1 gz2 gz3 gz4
    have s25 := postCut_four_zeros_span_ge_ten hT (by { omega }) h23 h34 h45 gz2 gz3 gz4 gz5
    obtain ⟨rfl, rfl, rfl⟩ : z_2 = z_1 + 3 ∧ z_4 = z_1 + 10 ∧ z_5 = z_1 + 13 :=
      ⟨by { omega }, by { omega }, by { omega }⟩
    have hne6 : z_3 ≠ z_1 + 6 := fun ez3 => absurd
      (postCut_double_step_three_zeros_next_gap_ge_five hT hz1 (by { omega })
        gz1 gz2 (ez3 ▸ gz3) gz4) (by { omega })
    obtain rfl : z_3 = z_1 + 7 := by { omega }
    rcases postCut_3433_zeros_forces_seven_birth hT hz1 gz1 gz2 gz3 gz4 gz5 with ⟨hg12, hnew12⟩
    exact ⟨rfl, rfl, rfl, rfl, hg12, hnew12⟩
}

/-- Trimming zero-free `(a + r, a + d]` and peeling `d` steps preserves `7 * #0s ≤ 2 * L + 7`. -/
lemma icc_zero_trim_peel (g : ℕ → ℕ) (a r d k L : ℕ) (hd : d ≤ L) (hkd : 7 * k ≤ 2 * d)
    (h_clr : ∀ x, a + r < x → x ≤ a + d → g x ≠ 0)
    (h_head : ((Finset.Icc (a + 1) (a + r)).filter (fun n => g n = 0)).card ≤ k)
    (h_tail : 7 * ((Finset.Icc (a + d + 1) (a + d + (L - d))).filter
      (fun n => g n = 0)).card ≤ 2 * (L - d) + 7) :
    7 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ 2 * L + 7 := by {
  have h_sub : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0) ⊆
      (Finset.Icc (a + 1) (a + r)).filter (fun n => g n = 0) ∪
        (Finset.Icc (a + d + 1) (a + d + (L - d))).filter (fun n => g n = 0) := by {
    intro x hx
    have hxf := Finset.mem_filter.mp hx
    have hxi := Finset.mem_Icc.mp hxf.1
    by_cases hxd : x ≤ a + d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hxi.1, not_lt.mp (fun hgt => h_clr x hgt hxd hxf.2)⟩, hxf.2⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxf.2⟩)
  }
  have h_card := le_trans (Finset.card_le_card h_sub) (Finset.card_union_le _ _)
  omega
}

/-- Four-branch inductive step (`d ∈ {1, 4, 7, 11}`) of `7 * #0s ≤ 2 * L + 7` for `11 ≤ L`. -/
lemma postCut_zeros_icc_step_ge_eleven {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a + 1) (hL11 : 11 ≤ L)
    (ih : ∀ m < L, ∀ b, A ≤ b + 1 →
      7 * ((Finset.Icc (b + 1) (b + m)).filter (fun n => g n = 0)).card ≤ 2 * m + 7) :
    7 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ 2 * L + 7 := by {
  by_cases hz1 : g (a + 1) = 0
  · by_cases hz4 : g (a + 4) = 0
    · by_cases hz7 : g (a + 7) = 0
      · have hr7 := ih 7 (by { omega }) a ha
        refine icc_zero_trim_peel g a 7 11 3 L hL11 (by { omega }) (fun x hx1 hx2 hzx => ?_)
          (by { omega }) (ih (L - 11) (by { omega }) (a + 11) (by { omega }))
        have h12 := postCut_double_step_three_zeros_next_gap_ge_five hT ha (by { omega }) hz1
          ((by { omega } : a + 1 + 3 = a + 4).symm ▸ hz4)
          ((by { omega } : a + 1 + 6 = a + 7).symm ▸ hz7) hzx
        omega
      · have hr6 := ih 6 (by { omega }) a ha
        exact icc_zero_trim_peel g a 6 7 2 L (by { omega }) (by { omega })
          (fun x hx1 hx2 => (by { omega } : x = a + 7).symm ▸ hz7)
          (by { omega }) (ih (L - 7) (by { omega }) (a + 7) (by { omega }))
    · have hr3 := ih 3 (by { omega }) a ha
      exact icc_zero_trim_peel g a 3 4 1 L (by { omega }) (by { omega })
        (fun x hx1 hx2 => (by { omega } : x = a + 4).symm ▸ hz4)
        (by { omega }) (ih (L - 4) (by { omega }) (a + 4) (by { omega }))
  · exact icc_zero_trim_peel g a 0 1 0 L (by { omega }) (by { omega })
      (fun x hx1 hx2 => (by { omega } : x = a + 1).symm ▸ hz1)
      (by { simp }) (ih (L - 1) (by { omega }) (a + 1) (by { omega }))
}

/-- **Sharp `2/7` Zero-Density Bound**: `7 * #0s ≤ 2 * L + 7` on `[a + 1, a + L]` (`A ≤ a + 1`). -/
theorem postCut_zeros_seven_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a + 1) :
    7 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ 2 * L + 7 := by {
  induction L using Nat.strong_induction_on generalizing a with
  | h L ih =>
    by_cases hL10 : L ≤ 10
    · by_cases hL0 : L = 0
      · rw [hL0]
        simp
      · rw [(by { omega } : a + L = (a + 1) + (L - 1))]
        by_cases hL3 : L ≤ 3
        · have hc := icc_card_le_one_of_pair_span (fun n => g n = 0) (a + 1) (L - 1) 3
            (by { omega }) (fun x y hx hxy zx zy =>
              postCut_zero_gap_ge_three hT (by { omega }) hxy zx zy)
          omega
        · by_cases hL6 : L ≤ 6
          · have hc := icc_card_le_two_of_triple_span (fun n => g n = 0) (a + 1) (L - 1) 6
              (by { omega }) (fun x y z hx hxy hyz zx zy zz => by {
                have d1 := postCut_zero_gap_ge_three hT (by { omega }) hxy zx zy
                have d2 := postCut_zero_gap_ge_three hT (by { omega }) hyz zy zz
                omega
              })
            omega
          · have hc := icc_card_le_three_of_quad_span (fun n => g n = 0) (a + 1) (L - 1) 10
              (by { omega }) (fun w x y z hw hwx hxy hyz zw zx zy zz =>
                postCut_four_zeros_span_ge_ten hT (by { omega }) hwx hxy hyz zw zx zy zz)
            omega
    · exact postCut_zeros_icc_step_ge_eleven hT ha (by { omega }) ih
}

/-- **Sharp `K`-Gap Zero Span**: `7 * (S.card - 1) ≤ 2 * (S.max' hne - S.min' hne) + 2`. -/
theorem postCut_zero_finset_span_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ z ∈ S, A ≤ z ∧ g z = 0) :
    7 * (S.card - 1) ≤ 2 * (S.max' hne - S.min' hne) + 2 := by {
  have h_cut := hT.cut_le
  have hmin_A := (hS (S.min' hne) (Finset.min'_mem S hne)).1
  have hmin_le : S.min' hne ≤ S.max' hne := Finset.min'_le S _ (Finset.max'_mem S hne)
  let W := S.max' hne - S.min' hne + 1
  have h_sub : S ⊆ (Finset.Icc (S.min' hne - 1 + 1) (S.min' hne - 1 + W)).filter
      (fun n => g n = 0) := fun z hz => by {
    have hlo := Finset.min'_le S z hz
    have hhi := Finset.le_max' S z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, (hS z hz).2⟩
  }
  have hc := Finset.card_le_card h_sub
  have hw := postCut_zeros_seven_window_bound hT (S.min' hne - 1) W (by { omega })
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
  omega
}

/-- **Upgraded `55/28` Gap-Sum Floor**: `55 * (N - a) ≤ 28 * ∑_{m ∈ Ico a N} g (m + 1) + 77`. -/
theorem postCut_window_gap_sum_fifty_five_bound {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hN : a ≤ N) :
    55 * (N - a) ≤ 28 * ∑ m ∈ Finset.Ico a N, g (m + 1) + 77 := by {
  have h_pt : ∀ m ∈ Finset.Ico a N,
      3 ≤ g (m + 1) + (if g (m + 1) ≤ 1 then 2 else 0) + (if g (m + 1) = 0 then 1 else 0) := by {
    intro m hm
    have hne2 := hT.no_two (m + 1) (by {
      have mi := Finset.mem_Ico.mp hm
      omega
    })
    split_ifs with h1 h0
    · omega
    · omega
    · omega
    · omega
  }
  have h_sum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Finset.sum_add_distrib,
    Finset.sum_ite] at h_sum
  rw [ico_succ_filter_card_eq_icc_card (fun n => g n ≤ 1) a N hN,
    ico_succ_filter_card_eq_icc_card (fun n => g n = 0) a N hN] at h_sum
  have hb01 := postCut_small_eight_window_bound hT a (N - a) ha
  have hb0 := postCut_zeros_seven_window_bound hT a (N - a) (by { omega })
  omega
}

set_option maxRecDepth 20000 in
/-- **Concrete `2/7` Zero-Density & `14`-Span Theorem for `vanEckNthTerm`**. -/
theorem no_twos_vanEck_zeros_seven_window_bound (N_0 : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) :
    (∀ a L, max N_0 3 ≤ a →
      7 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 0)).card ≤
        2 * L + 7) ∧
      ∀ z_1 z_2 z_3 z_4 z_5, max (max N_0 3 + 1) 54 ≤ z_1 →
        z_1 < z_2 → z_2 < z_3 → z_3 < z_4 → z_4 < z_5 →
        vanEckNthTerm z_1 = 0 → vanEckNthTerm z_2 = 0 → vanEckNthTerm z_3 = 0 →
        vanEckNthTerm z_4 = 0 → vanEckNthTerm z_5 = 0 → 14 ≤ z_5 - z_1 := by {
  have hT := vanEck_postCutTwoFree N_0 h_no_twos
  refine ⟨fun a L ha => postCut_zeros_seven_window_bound hT a L (by { omega }), ?_⟩
  have h65 : vanEckNthTerm 65 = 7 := by {
    have hv0 : ValidTwosState 7 (0, 0, .empty, 0) := ⟨rfl, fun w _ => trieGet_empty 7 w, rfl⟩
    have hrun := fastTwosRun_valid 7 65 (0, 0, .empty, 0) (by { omega }) hv0
    have heval : (fastTwosRun 7 65 (0, 0, .empty, 0)).2.1 = 7 := rfl
    have h1 := hrun.2.1
    rw [hrun.1, Nat.zero_add] at h1
    exact h1.symm.trans heval
  }
  intro z_1 z_2 z_3 z_4 z_5 hz1 h12 h23 h34 h45 gz1 gz2 gz3 gz4 gz5
  rcases postCut_five_zeros_span_dichotomy hT (by { omega }) h12 h23 h34 h45
    gz1 gz2 gz3 gz4 gz5 with h14 | hbirth
  · exact h14
  · exact False.elim (hbirth.2.2.2.2.2 65 (by { omega }) h65)
}

/-- **`2/7` Zero-Density Trap → `InfiniteTwos`**: `2 * L + 7 < 7 * #0s` forces `InfiniteTwos`. -/
theorem infinite_twos_of_zero_density_exceeds_two_sevenths
    (h_exceed : ∀ N_0, ∃ a ≥ max N_0 3, ∃ L,
      2 * L + 7 < 7 * ((Finset.Icc (a + 1) (a + L)).filter
        (fun n => vanEckNthTerm n = 0)).card) :
    InfiniteTwos := by {
  intro N_0
  by_contra h_none
  push Not at h_none
  rcases h_exceed N_0 with ⟨a, ha, L, hgt⟩
  have hle := (no_twos_vanEck_zeros_seven_window_bound N_0 h_none).1 a L ha
  omega
}

end R06Sub03
