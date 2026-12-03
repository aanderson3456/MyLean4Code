/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 06.05: Sharpened `{1, 2}`-Free Zero-Gap Automaton, Equal-Step Zero-AP Exclusion (`d ≤ 6`),
Exact `z_5 - z_1 ≥ 15` (`4/15 < 2/7`) Window Bound, and Asymptotic `1/4` `(4, 3)`-Depletion Theorem.
-/
import Roads.Road06_OnesZerosTwosTriad

namespace R06Sub05

/-! ## Section 1: Distance-3 Clearance & Equal-Step Zero-AP Exclusion (`3 ≤ d ≤ 6`) -/

/-- In any `{1, 2}`-free `PostCutTwoFree` tail, equal terms from `A` onward have gap `≥ 3`. -/
lemma one_two_free_val_gap_ge_three {g : ℕ → ℕ} {M_0 A i j : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1)
    (hi : A ≤ i) (hij : i < j) (heq : g i = g j) :
    3 ≤ j - i := by {
  have htr := postCut_one_two_free_triple_distinct hT h_no1 hi
  by_contra hlt
  rcases (by { omega } : j = i + 1 ∨ j = i + 2) with rfl | rfl
  · exact htr.1 heq
  · exact htr.2.2.1 heq
}

/-- Consecutive equal-value gap emission in `{1, 2}`-free tails: distance-1 and distance-2
positions near `p` and `q` are automatically clear, leaving only `[p + 3, q - 3]`. -/
lemma one_two_free_consec_gap {g : ℕ → ℕ} {M_0 A p q d next : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1)
    (hp : A ≤ p) (hpq : p < q) (hd : q - p = d) (hnext : q + 1 = next) (heq : g p = g q)
    (h_mid : ∀ k, p + 3 ≤ k → k + 3 ≤ q → g k ≠ g q) :
    g next = d := by {
  have h_cut := hT.cut_le
  have h_no : ∀ k, p < k → k < q → g k ≠ g q := fun k hk1 hk2 hkeq => by {
    have hd1 := one_two_free_val_gap_ge_three hT h_no1 hp hk1 (heq.trans hkeq.symm)
    have hd2 := one_two_free_val_gap_ge_three hT h_no1 (by { omega }) hk2 hkeq
    exact h_mid k (by { omega }) (by { omega }) hkeq }
  have hc := isVanEckFrom_consec_gap_at g M_0 p q next hT.rec_from
    (by { omega }) hpq hnext heq h_no
  omega
}

/-- **Equal-Step Zero-AP Exclusion (`3 ≤ d ≤ 6`)**: in any `{1, 2}`-free `PostCutTwoFree` tail,
no 3-term arithmetic progression of zeros `g p = g (p + d) = g (p + 2 * d) = 0` can occur for
`3 ≤ d ≤ 6` (sharp: `d = 7` is feasible by splitting `7 = 4 + 3`). -/
theorem one_two_free_no_equal_zero_step_le_six {g : ℕ → ℕ} {M_0 A p d : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1)
    (hp : A ≤ p) (hd3 : 3 ≤ d) (hd6 : d ≤ 6) :
    ¬ (g p = 0 ∧ g (p + d) = 0 ∧ g (p + 2 * d) = 0) := by {
  rintro ⟨hz0, hzd, hz2d⟩
  have hgd : g (p + d + 1) = d := one_two_free_consec_gap hT h_no1 hp (by { omega })
    (by { omega }) rfl (hz0.trans hzd.symm) (fun k hk1 hk2 hkeq => by {
      have hsp := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1 hp
        (by { omega } : p < k) (by { omega } : k < p + d) hz0 (hkeq.trans hzd) hzd
      omega })
  have hg2d : g (p + 2 * d + 1) = d := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + d < p + 2 * d) (by { omega }) rfl (hzd.trans hz2d.symm)
    (fun k hk1 hk2 hkeq => by {
      have hsp := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1 (by { omega })
        (by { omega } : p + d < k) (by { omega } : k < p + 2 * d) hzd (hkeq.trans hz2d) hz2d
      omega })
  by_cases hd5 : d ≤ 5
  · have hst : g (p + 2 * d + 2) = d := one_two_free_consec_gap hT h_no1 (by { omega })
      (by { omega } : p + d + 1 < p + 2 * d + 1) (by { omega }) (by { omega })
      (hgd.trans hg2d.symm) (fun _ h1 h2 => by { omega })
    have hgap := one_two_free_val_gap_ge_three hT h_no1 (by { omega })
      (by { omega } : p + 2 * d + 1 < p + 2 * d + 2) (hg2d.trans hst.symm)
    omega
  · have hd_eq : d = 6 := by { omega }
    subst hd_eq
    have hg7 : g (p + 7) = 6 := (by { omega } : p + 6 + 1 = p + 7) ▸ hgd
    have hg13 : g (p + 13) = 6 := (by { omega } : p + 2 * 6 + 1 = p + 13) ▸ hg2d
    by_cases hk10 : g (p + 10) = 6
    · have hg11 : g (p + 11) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
        (by { omega } : p + 7 < p + 10) (by { omega }) (by { omega }) (hg7.trans hk10.symm)
        (fun _ h1 h2 => by { omega })
      have hg14 : g (p + 14) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
        (by { omega } : p + 10 < p + 13) (by { omega }) (by { omega }) (hk10.trans hg13.symm)
        (fun _ h1 h2 => by { omega })
      have hg15 : g (p + 15) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
        (by { omega } : p + 11 < p + 14) (by { omega }) (by { omega }) (hg11.trans hg14.symm)
        (fun _ h1 h2 => by { omega })
      exact absurd (one_two_free_val_gap_ge_three hT h_no1 (by { omega })
        (by { omega } : p + 14 < p + 15) (hg14.trans hg15.symm)) (by { omega })
    · have hg14 : g (p + 14) = 6 := one_two_free_consec_gap hT h_no1 (by { omega })
        (by { omega } : p + 7 < p + 13) (by { omega }) (by { omega }) (hg7.trans hg13.symm)
        (fun k h1 h2 hkeq => hk10 (((by { omega } : k = p + 10) ▸ hkeq).trans hg13))
      exact absurd (one_two_free_val_gap_ge_three hT h_no1 (by { omega })
        (by { omega } : p + 13 < p + 14) (hg13.trans hg14.symm)) (by { omega })
}

/-! ## Section 2: Twin Period-7 Echo Collisions, `z_5 - z_1 ≥ 15` & `4/15` Window Bound -/

/-- Zero-gaps `(3, 4, 3, 4)` are impossible in `{1, 2}`-free tails: `3`s at `(p + 4, p + 11)` and
`4`s at `(p + 8, p + 15)` force `g (p + 12) = g (p + 16) = 7` and `g (p + 17) = 4 = g (p + 15)`. -/
lemma one_two_free_no_3434_zeros {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (hp : A ≤ p) :
    ¬ (g p = 0 ∧ g (p + 3) = 0 ∧ g (p + 7) = 0 ∧ g (p + 10) = 0 ∧ g (p + 14) = 0) := by {
  rintro ⟨hz0, hz3, hz7, hz10, hz14⟩
  have hg4 : g (p + 4) = 3 := one_two_free_consec_gap hT h_no1 hp (by { omega } : p < p + 3)
    (by { omega }) (by { omega }) (hz0.trans hz3.symm) (fun _ h1 h2 => by { omega })
  have hg8 : g (p + 8) = 4 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 3 < p + 7) (by { omega }) (by { omega }) (hz3.trans hz7.symm)
    (fun _ h1 h2 => by { omega })
  have hg11 : g (p + 11) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 7 < p + 10) (by { omega }) (by { omega }) (hz7.trans hz10.symm)
    (fun _ h1 h2 => by { omega })
  have hg15 : g (p + 15) = 4 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 10 < p + 14) (by { omega }) (by { omega }) (hz10.trans hz14.symm)
    (fun _ h1 h2 => by { omega })
  have hg12 : g (p + 12) = 7 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 4 < p + 11) (by { omega }) (by { omega }) (hg4.trans hg11.symm)
    (fun k h1 h2 hkeq => by {
      rcases (by { omega } : k = p + 7 ∨ k = p + 8) with rfl | rfl
      · omega
      · omega })
  have hg16 : g (p + 16) = 7 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 8 < p + 15) (by { omega }) (by { omega }) (hg8.trans hg15.symm)
    (fun k h1 h2 hkeq => by {
      rcases (by { omega } : k = p + 11 ∨ k = p + 12) with rfl | rfl
      · omega
      · omega })
  have hg17 : g (p + 17) = 4 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 12 < p + 16) (by { omega }) (by { omega }) (hg12.trans hg16.symm)
    (fun _ h1 h2 => by { omega })
  exact absurd (one_two_free_val_gap_ge_three hT h_no1 (by { omega })
    (by { omega } : p + 15 < p + 17) (hg15.trans hg17.symm)) (by { omega })
}

/-- Zero-gaps `(4, 3, 4, 3)` are impossible in `{1, 2}`-free tails: `4`s at `(p + 5, p + 12)` and
`3`s at `(p + 8, p + 15)` force `g (p + 13) = g (p + 16) = 7` and `g (p + 17) = 3 = g (p + 15)`. -/
lemma one_two_free_no_4343_zeros {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (hp : A ≤ p) :
    ¬ (g p = 0 ∧ g (p + 4) = 0 ∧ g (p + 7) = 0 ∧ g (p + 11) = 0 ∧ g (p + 14) = 0) := by {
  rintro ⟨hz0, hz4, hz7, hz11, hz14⟩
  have hg5 : g (p + 5) = 4 := one_two_free_consec_gap hT h_no1 hp (by { omega } : p < p + 4)
    (by { omega }) (by { omega }) (hz0.trans hz4.symm) (fun _ h1 h2 => by { omega })
  have hg8 : g (p + 8) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 4 < p + 7) (by { omega }) (by { omega }) (hz4.trans hz7.symm)
    (fun _ h1 h2 => by { omega })
  have hg12 : g (p + 12) = 4 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 7 < p + 11) (by { omega }) (by { omega }) (hz7.trans hz11.symm)
    (fun _ h1 h2 => by { omega })
  have hg15 : g (p + 15) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 11 < p + 14) (by { omega }) (by { omega }) (hz11.trans hz14.symm)
    (fun _ h1 h2 => by { omega })
  have hg9_ne : g (p + 9) ≠ 4 := fun hg9 => by {
    have hg10 : g (p + 10) = 4 := one_two_free_consec_gap hT h_no1 (by { omega })
      (by { omega } : p + 5 < p + 9) (by { omega }) (by { omega }) (hg5.trans hg9.symm)
      (fun _ h1 h2 => by { omega })
    exact absurd (one_two_free_val_gap_ge_three hT h_no1 (by { omega })
      (by { omega } : p + 9 < p + 10) (hg9.trans hg10.symm)) (by { omega }) }
  have hg13 : g (p + 13) = 7 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 5 < p + 12) (by { omega }) (by { omega }) (hg5.trans hg12.symm)
    (fun k h1 h2 hkeq => by {
      rcases (by { omega } : k = p + 8 ∨ k = p + 9) with rfl | rfl
      · omega
      · exact hg9_ne (hkeq.trans hg12) })
  have hg16 : g (p + 16) = 7 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 8 < p + 15) (by { omega }) (by { omega }) (hg8.trans hg15.symm)
    (fun k h1 h2 hkeq => by {
      rcases (by { omega } : k = p + 11 ∨ k = p + 12) with rfl | rfl
      · omega
      · omega })
  have hg17 : g (p + 17) = 3 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : p + 13 < p + 16) (by { omega }) (by { omega }) (hg13.trans hg16.symm)
    (fun _ h1 h2 => by { omega })
  exact absurd (one_two_free_val_gap_ge_three hT h_no1 (by { omega })
    (by { omega } : p + 15 < p + 17) (hg15.trans hg17.symm)) (by { omega })
}

/-- **Sharp 5-Zero Span Theorem (`z_5 - z_1 ≥ 15`)**: any five post-cut zeros in a `{1, 2}`-free
`PostCutTwoFree` tail span at least `15` (attained by `(3, 4, 3, 5)` and `(3, 5, 3, 4)`). -/
theorem postCut_one_two_free_five_zeros_span_ge_fifteen {g : ℕ → ℕ}
    {M_0 A z_1 z_2 z_3 z_4 z_5 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (hz1 : A ≤ z_1)
    (h12 : z_1 < z_2) (h23 : z_2 < z_3) (h34 : z_3 < z_4) (h45 : z_4 < z_5)
    (gz1 : g z_1 = 0) (gz2 : g z_2 = 0) (gz3 : g z_3 = 0)
    (gz4 : g z_4 = 0) (gz5 : g z_5 = 0) :
    15 ≤ z_5 - z_1 := by {
  have d1 := postCut_zero_gap_ge_three hT hz1 h12 gz1 gz2
  have d2 := postCut_zero_gap_ge_three hT (by { omega }) h23 gz2 gz3
  have d3 := postCut_zero_gap_ge_three hT (by { omega }) h34 gz3 gz4
  have d4 := postCut_zero_gap_ge_three hT (by { omega }) h45 gz4 gz5
  have s13 := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1 hz1 h12 h23 gz1 gz2 gz3
  have s24 := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1
    (by { omega }) h23 h34 gz2 gz3 gz4
  have s35 := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1
    (by { omega }) h34 h45 gz3 gz4 gz5
  by_contra hlt
  have ez3 : z_3 = z_1 + 7 := by { omega }
  have ez5 : z_5 = z_1 + 14 := by { omega }
  rcases (by { omega } :
      (z_2 = z_1 + 3 ∧ z_4 = z_1 + 10) ∨
      (z_2 = z_1 + 4 ∧ z_4 = z_1 + 11) ∨
      (z_2 = z_1 + 3 ∧ z_4 = z_1 + 11)) with ⟨ez2, ez4⟩ | ⟨ez2, ez4⟩ | ⟨ez2, ez4⟩
  · exact one_two_free_no_3434_zeros hT h_no1 hz1
      ⟨gz1, ez2 ▸ gz2, ez3 ▸ gz3, ez4 ▸ gz4, ez5 ▸ gz5⟩
  · exact one_two_free_no_4343_zeros hT h_no1 hz1
      ⟨gz1, ez2 ▸ gz2, ez3 ▸ gz3, ez4 ▸ gz4, ez5 ▸ gz5⟩
  · exact one_two_free_no_equal_zero_step_le_six hT h_no1 (by { omega } : A ≤ z_1 + 3)
      (by { omega } : 3 ≤ 4) (by { omega } : 4 ≤ 6)
      ⟨ez2 ▸ gz2, (by { omega } : z_1 + 3 + 4 = z_3) ▸ gz3,
        (by { omega } : z_1 + 3 + 2 * 4 = z_4) ▸ gz4⟩
}

/-- Quintuple span `≥ B` implies at most `4` filtered elements in `[m, m + d]` for `d < B`. -/
lemma icc_card_le_four_of_quint_span (P : ℕ → Prop) [DecidablePred P] (m d B : ℕ)
    (hd : d < B)
    (h_span : ∀ u w x y z, m ≤ u → u < w → w < x → x < y → y < z →
      P u → P w → P x → P y → P z → B ≤ z - u) :
    ((Finset.Icc m (m + d)).filter P).card ≤ 4 := by {
  by_contra hgt
  have hne : ((Finset.Icc m (m + d)).filter P).Nonempty := Finset.card_pos.mp (by { omega })
  let u := ((Finset.Icc m (m + d)).filter P).min' hne
  have hu : u ∈ (Finset.Icc m (m + d)).filter P := Finset.min'_mem _ hne
  have hc_er : 3 < (((Finset.Icc m (m + d)).filter P).erase u).card := by {
    have he := Finset.card_erase_of_mem hu
    omega }
  rcases finset_exists_four_of_three_lt_card _ hc_er with
    ⟨w, hw, x, hx, y, hy, z, hz, hwx, hxy, hyz⟩
  have hwT := Finset.mem_of_mem_erase hw
  have huw : u < w := lt_of_le_of_ne (Finset.min'_le _ w hwT) (Finset.ne_of_mem_erase hw).symm
  have hui := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
  have hzi := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).1
  have hsp := h_span u w x y z hui.1 huw hwx hxy hyz
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hwT).2
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
  omega
}

/-- **Sharp `4/15` Uniform Linear Zero-Density Bound (`< 2/7`)**: in any `{1, 2}`-free
`PostCutTwoFree` window `[a + 1, a + L]` (`A ≤ a`), `15 * #0s ≤ 4 * L + 16` (sharp at `L = 11`). -/
theorem postCut_one_two_free_zeros_fifteen_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (a L : ℕ) (ha : A ≤ a) :
    15 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ 4 * L + 16 := by {
  refine window_linear_bound_of_block (fun n => g n = 0) a 15 4 16 (by { omega }) ?_ ?_ L
  · intro r hr
    by_cases hr0 : r = 0
    · rw [hr0]
      simp
    · rw [(by { omega } : a + r = (a + 1) + (r - 1))]
      by_cases hr3 : r ≤ 3
      · have hc := icc_card_le_one_of_pair_span (fun n => g n = 0) (a + 1) (r - 1) 3
          (by { omega }) (fun x y hx hxy zx zy =>
            postCut_zero_gap_ge_three hT (by { omega }) hxy zx zy)
        omega
      · by_cases hr7 : r ≤ 7
        · have hc := icc_card_le_two_of_triple_span (fun n => g n = 0) (a + 1) (r - 1) 7
            (by { omega }) (fun x y z hx hxy hyz zx zy zz =>
              postCut_one_two_free_three_zeros_span_ge_seven hT h_no1
                (by { omega }) hxy hyz zx zy zz)
          omega
        · by_cases hr10 : r ≤ 10
          · have hc := icc_card_le_three_of_quad_span (fun n => g n = 0) (a + 1) (r - 1) 10
              (by { omega }) (fun w x y z hw hwx hxy hyz zw zx zy zz =>
                postCut_four_zeros_span_ge_ten hT (by { omega }) hwx hxy hyz zw zx zy zz)
            omega
          · have hc := icc_card_le_four_of_quint_span (fun n => g n = 0) (a + 1) (r - 1) 15
              (by { omega }) (fun u w x y z hu huw hwx hxy hyz zu zw zx zy zz =>
                postCut_one_two_free_five_zeros_span_ge_fifteen hT h_no1
                  (by { omega }) huw hwx hxy hyz zu zw zx zy zz)
            omega
  · intro m hm
    exact icc_card_le_four_of_quint_span (fun n => g n = 0) m 14 15 (by { omega })
      (fun u w x y z hu huw hwx hxy hyz zu zw zx zy zz =>
        postCut_one_two_free_five_zeros_span_ge_fifteen hT h_no1
          (by { omega }) huw hwx hxy hyz zu zw zx zy zz)
}

/-! ## Section 3: `(4, 3)` Brand-New `4`-Return Depletion & Asymptotic `1/4` Zero-Density Bound -/

/-- In-window `(4, 3)` zero triples `(z, z + 4, z + 7)` inside `[a + 1, a + L]`. -/
def fourThreeZeros (g : ℕ → ℕ) (a L : ℕ) : Finset ℕ :=
  (Finset.Icc (a + 1) (a + L)).filter
    (fun z => z + 7 ≤ a + L ∧ g z = 0 ∧ g (z + 4) = 0 ∧ g (z + 7) = 0)

/-- Peel `[a + 1, a + d]` (`d' ≤ d ≤ L`) when `(a + d', a + d]` contains no zero. -/
lemma icc_peel_zero_free_tail (g : ℕ → ℕ) (a d' d L : ℕ) (hd' : d' ≤ d) (hd : d ≤ L)
    (h_clr : ∀ k, a + d' < k → k ≤ a + d → g k ≠ 0) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤
      ((Finset.Icc (a + 1) (a + d')).filter (fun n => g n = 0)).card +
        ((Finset.Icc (a + d + 1) (a + d + (L - d))).filter (fun n => g n = 0)).card ∧
      fourThreeZeros g (a + d) (L - d) ⊆ fourThreeZeros g a L := by {
  refine ⟨?_, fun z hz => ?_⟩
  · have hsub : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0) ⊆
        (Finset.Icc (a + 1) (a + d')).filter (fun n => g n = 0) ∪
          (Finset.Icc (a + d + 1) (a + d + (L - d))).filter (fun n => g n = 0) := fun x hx => by {
      have xf := Finset.mem_filter.mp hx
      have xi := Finset.mem_Icc.mp xf.1
      by_cases hle : x ≤ a + d
      · have hle' : x ≤ a + d' := by {
          by_contra hgt
          exact h_clr x (by { omega }) hle xf.2 }
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨xi.1, hle'⟩, xf.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, xf.2⟩) }
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  · have hzf := Finset.mem_filter.mp hz
    have hzi := Finset.mem_Icc.mp hzf.1
    rw [(by { omega } : a + d + (L - d) = a + L)] at hzi hzf
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, hzi.2⟩, hzf.2⟩
}

/-- Inductive step (`12 ≤ L`) of `4 * #0s ≤ L + 4 + |fourThreeZeros|` via `(4, 8, 7, 12)` peels. -/
lemma fourThreeZeros_step_ge_twelve {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (ha : A ≤ a) (hL : 12 ≤ L)
    (ih : ∀ m < L, ∀ b, A ≤ b →
      4 * ((Finset.Icc (b + 1) (b + m)).filter (fun n => g n = 0)).card ≤
        m + 4 + (fourThreeZeros g b m).card) :
    4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤
      L + 4 + (fourThreeZeros g a L).card := by {
  have hb3 := postCut_one_two_free_zeros_fifteen_window_bound hT h_no1 a 3 ha
  have hb7 := postCut_one_two_free_zeros_fifteen_window_bound hT h_no1 a 7 ha
  have hb10 := postCut_one_two_free_zeros_fifteen_window_bound hT h_no1 a 10 ha
  by_cases hz4 : g (a + 4) = 0
  · by_cases hz8 : g (a + 8) = 0
    · by_cases hz11 : g (a + 11) = 0
      · rcases icc_peel_zero_free_tail g a 7 7 L le_rfl (by { omega })
          (fun _ h1 h2 => by { omega }) with ⟨hsp, hmo⟩
        have hm4 : a + 4 ∈ fourThreeZeros g a L := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, by { omega }, hz4, hz8, hz11⟩
        have hsub : fourThreeZeros g (a + 7) (L - 7) ⊆ (fourThreeZeros g a L).erase (a + 4) :=
          fun z hz => Finset.mem_erase.mpr ⟨by {
            have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
            omega }, hmo hz⟩
        have hc := Finset.card_le_card hsub
        have he := Finset.card_erase_of_mem hm4
        have hpos : 1 ≤ (fourThreeZeros g a L).card := Finset.card_pos.mpr ⟨a + 4, hm4⟩
        have h_ih := ih (L - 7) (by { omega }) (a + 7) (by { omega })
        omega
      · have hne12 : g (a + 12) ≠ 0 := fun hz12 => one_two_free_no_equal_zero_step_le_six hT h_no1
          (by { omega } : A ≤ a + 4) (by { omega } : 3 ≤ 4) (by { omega } : 4 ≤ 6) ⟨hz4, hz8, hz12⟩
        rcases icc_peel_zero_free_tail g a 10 12 L (by { omega }) hL (fun k h1 h2 => by {
          rcases (by { omega } : k = a + 11 ∨ k = a + 12) with rfl | rfl
          · exact hz11
          · exact hne12 }) with ⟨hsp, hmo⟩
        have hfc := Finset.card_le_card hmo
        have h_ih := ih (L - 12) (by { omega }) (a + 12) (by { omega })
        omega
    · rcases icc_peel_zero_free_tail g a 7 8 L (by { omega }) (by { omega })
        (fun k h1 h2 => (by { omega } : k = a + 8) ▸ hz8) with ⟨hsp, hmo⟩
      have hfc := Finset.card_le_card hmo
      have h_ih := ih (L - 8) (by { omega }) (a + 8) (by { omega })
      omega
  · rcases icc_peel_zero_free_tail g a 3 4 L (by { omega }) (by { omega })
      (fun k h1 h2 => (by { omega } : k = a + 4) ▸ hz4) with ⟨hsp, hmo⟩
    have hfc := Finset.card_le_card hmo
    have h_ih := ih (L - 4) (by { omega }) (a + 4) (by { omega })
    omega
}

/-- **Exact `1/4` Window Decomposition**: in any `{1, 2}`-free `PostCutTwoFree` window
`[a + 1, a + L]` (`A ≤ a`), `4 * #0s ≤ L + 4 + (fourThreeZeros g a L).card` (sharp at `L = 4`). -/
theorem postCut_one_two_free_zeros_four_mul_le_add_fourThree {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) :
    ∀ L a, A ≤ a →
      4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤
        L + 4 + (fourThreeZeros g a L).card := by {
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro a ha
    by_cases hL0 : L = 0
    · rw [hL0]
      simp
    · by_cases hL10 : L ≤ 10
      · have hb := postCut_one_two_free_zeros_fifteen_window_bound hT h_no1 a L ha
        omega
      · by_cases hL11 : L = 11
        · subst hL11
          have hb := postCut_one_two_free_zeros_fifteen_window_bound hT h_no1 a 11 ha
          by_cases hc3 : ((Finset.Icc (a + 1) (a + 11)).filter (fun n => g n = 0)).card ≤ 3
          · omega
          · rcases finset_exists_four_of_three_lt_card
              ((Finset.Icc (a + 1) (a + 11)).filter (fun n => g n = 0)) (by { omega }) with
              ⟨w, hw, x, hx, y, hy, z, hz, hwx, hxy, hyz⟩
            have wi := Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1
            have zi := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
            have zw := (Finset.mem_filter.mp hw).2
            have zx := (Finset.mem_filter.mp hx).2
            have zy := (Finset.mem_filter.mp hy).2
            have zz := (Finset.mem_filter.mp hz).2
            have d1 := postCut_zero_gap_ge_three hT (by { omega }) hwx zw zx
            have d2 := postCut_zero_gap_ge_three hT (by { omega }) hxy zx zy
            have d3 := postCut_zero_gap_ge_three hT (by { omega }) hyz zy zz
            have s1 := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1
              (by { omega }) hwx hxy zw zx zy
            have s2 := postCut_one_two_free_three_zeros_span_ge_seven hT h_no1
              (by { omega }) hxy hyz zx zy zz
            have hex : x = a + 4 ∧ y = a + 8 ∧ z = a + 11 := by { omega }
            have hm : a + 4 ∈ fourThreeZeros g a 11 := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, by { omega },
                hex.1 ▸ zx, hex.2.1 ▸ zy, hex.2.2 ▸ zz⟩
            have hpos : 1 ≤ (fourThreeZeros g a 11).card := Finset.card_pos.mpr ⟨a + 4, hm⟩
            omega
        · exact fourThreeZeros_step_ge_twelve hT h_no1 ha (by { omega }) ih
}

/-- Each `z ∈ (fourThreeZeros g a L) \ {min}` emits `g (z + 5) = 4` with a `4`-free return interval
`[z + 5 - g (z + 6), z + 5) ⊆ [min + 5, a + L)` and brand-new `3 ≤ g (z + 6)`. -/
lemma postCut_fourThreeZeros_prev_spec {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (ha : A ≤ a)
    (hne : (fourThreeZeros g a L).Nonempty)
    {z : ℕ} (hz : z ∈ (fourThreeZeros g a L).erase ((fourThreeZeros g a L).min' hne)) :
    g (z + 5) = 4 ∧ 3 ≤ g (z + 6) ∧ g (z + 6) ≤ z + 5 ∧
      (fourThreeZeros g a L).min' hne + 5 ≤ z + 5 - g (z + 6) ∧
      (∀ k, z + 5 - g (z + 6) < k → k < z + 5 → g k ≠ 4) ∧
      ∀ j < z + 6, g j ≠ g (z + 6) := by {
  have h_cut := hT.cut_le
  have hz0_f := Finset.mem_filter.mp (Finset.min'_mem (fourThreeZeros g a L) hne)
  have hz0_i := Finset.mem_Icc.mp hz0_f.1
  have hzF := Finset.mem_of_mem_erase hz
  have zf := Finset.mem_filter.mp hzF
  have zi := Finset.mem_Icc.mp zf.1
  have hgt : (fourThreeZeros g a L).min' hne < z :=
    lt_of_le_of_ne (Finset.min'_le _ z hzF) (Finset.ne_of_mem_erase hz).symm
  have hg4_0 : g ((fourThreeZeros g a L).min' hne + 5) = 4 := one_two_free_consec_gap hT h_no1
    (by { omega }) (by { omega } : (fourThreeZeros g a L).min' hne <
      (fourThreeZeros g a L).min' hne + 4) (by { omega }) (by { omega })
    (hz0_f.2.2.1.trans hz0_f.2.2.2.1.symm) (fun _ h1 h2 => by { omega })
  have hg4_z : g (z + 5) = 4 := one_two_free_consec_gap hT h_no1 (by { omega })
    (by { omega } : z < z + 4) (by { omega }) (by { omega })
    (zf.2.2.1.trans zf.2.2.2.1.symm) (fun _ h1 h2 => by { omega })
  have hclr := postCut_zero_two_step_clearance hT (by { omega } : A ≤ z + 4) zf.2.2.2.1
  have hge3 : 3 ≤ g (z + 6) := (by { omega } : z + 4 + 2 = z + 6) ▸ hclr.2
  have hl := isVanEckFrom_pos_link g M_0 (z + 5) hT.rec_from (by { omega })
    ((by { omega } : z + 5 + 1 = z + 6).symm ▸ (by { omega } : 0 < g (z + 6)))
  rw [(by { omega } : z + 5 + 1 = z + 6), hg4_z] at hl
  have hge0 : (fourThreeZeros g a L).min' hne + 5 ≤ z + 5 - g (z + 6) := by {
    by_contra hlt
    exact hl.2.2 ((fourThreeZeros g a L).min' hne + 5) (by { omega }) (by { omega }) hg4_0 }
  have hz7 : g ((z + 6) + 1) = 0 := (by { omega } : (z + 6) + 1 = z + 7) ▸ zf.2.2.2.2
  exact ⟨hg4_z, hge3, hl.1, hge0, hl.2.2,
    (isVanEckFrom_zero_iff_first_occ g M_0 (z + 6) hT.rec_from (by { omega })).mp hz7⟩
}

/-- Sum of `4`-return gaps `g (z + 6)` across `(fourThreeZeros g a L) \ {min}` is `≤ L`. -/
lemma postCut_fourThreeZeros_erase_sum_le {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (ha : A ≤ a)
    (hne : (fourThreeZeros g a L).Nonempty) :
    ∑ z ∈ (fourThreeZeros g a L).erase ((fourThreeZeros g a L).min' hne), g (z + 6) ≤ L := by {
  have hz0_i := Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.min'_mem (fourThreeZeros g a L) hne)).1
  have h_disj : (((fourThreeZeros g a L).erase ((fourThreeZeros g a L).min' hne) : Finset ℕ) :
      Set ℕ).PairwiseDisjoint (fun z => Finset.Ico (z + 5 - g (z + 6)) (z + 5)) :=
    fun z_1 hz1 z_2 hz2 hne12 => by {
      refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
      have hi1 := Finset.mem_Ico.mp hk1
      have hi2 := Finset.mem_Ico.mp hk2
      rcases lt_trichotomy z_1 z_2 with hlt | heq | hgt
      · exact (postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz2).2.2.2.2.1 (z_1 + 5)
          (by { omega }) (by { omega }) (postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz1).1
      · exact hne12 heq
      · exact (postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz1).2.2.2.2.1 (z_2 + 5)
          (by { omega }) (by { omega }) (postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz2).1 }
  have h_sub : ((fourThreeZeros g a L).erase ((fourThreeZeros g a L).min' hne)).biUnion
      (fun z => Finset.Ico (z + 5 - g (z + 6)) (z + 5)) ⊆
      Finset.Ico ((fourThreeZeros g a L).min' hne + 5) (a + L) := fun k hk => by {
    rcases Finset.mem_biUnion.mp hk with ⟨z, hz, hkz⟩
    have hi := Finset.mem_Ico.mp hkz
    have hl := postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz
    have zf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)
    exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩ }
  have hc_le := Finset.card_le_card h_sub
  rw [Finset.card_biUnion h_disj] at hc_le
  simp only [Nat.card_Ico] at hc_le
  have h_sum : ∑ z ∈ (fourThreeZeros g a L).erase ((fourThreeZeros g a L).min' hne),
      (z + 5 - (z + 5 - g (z + 6))) =
      ∑ z ∈ (fourThreeZeros g a L).erase ((fourThreeZeros g a L).min' hne), g (z + 6) :=
    Finset.sum_congr rfl (fun z hz => by {
      have hl := (postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz).2.2.1
      omega })
  rw [h_sum] at hc_le
  omega
}

/-- **Sharp Asymptotic `1/4` Zero-Density Bound in `{1, 2}`-Free Tails**:
every `{1, 2}`-free `PostCutTwoFree` window `[a + 1, a + L]` (`A ≤ a`) satisfies
`(4 * #0s - L - 5) ^ 2 ≤ 2 * L` (sharpening `2/7` and `4/15` asymptotically to `1/4`). -/
theorem postCut_one_two_free_zeros_asymptotic_quarter_sq_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (a L : ℕ) (ha : A ≤ a) :
    (4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card - L - 5) ^ 2 ≤ 2 * L := by {
  let S := (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)
  let F := fourThreeZeros g a L
  have h_dec := postCut_one_two_free_zeros_four_mul_le_add_fourThree hT h_no1 L a ha
  change 4 * S.card ≤ L + 4 + F.card at h_dec
  have h_quad_F : (F.card - 1) * (F.card + 4) ≤ 2 * L := by {
    by_cases hne : F.Nonempty
    · let F' := F.erase (F.min' hne)
      have h_inj : Set.InjOn (fun z => g (z + 6)) (F' : Set ℕ) := fun z_1 hz1 z_2 hz2 heq => by {
        rcases lt_trichotomy z_1 z_2 with hlt | rfl | hgt
        · exact absurd heq ((postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz2).2.2.2.2.2
            (z_1 + 6) (by { omega }))
        · rfl
        · exact absurd heq.symm ((postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz1).2.2.2.2.2
            (z_2 + 6) (by { omega })) }
      let V := F'.image (fun z => g (z + 6))
      have hV3 : ∀ v ∈ V, 3 ≤ v := fun v hv => by {
        rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
        exact (postCut_fourThreeZeros_prev_spec hT h_no1 ha hne hz).2.1 }
      have hq := finset_sum_ge_three_quad_lower V hV3
      rw [Finset.card_image_of_injOn h_inj, Finset.sum_image h_inj] at hq
      have hc_er : F'.card = F.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem F hne)
      have h_up := postCut_fourThreeZeros_erase_sum_le hT h_no1 ha hne
      change ∑ z ∈ F', g (z + 6) ≤ L at h_up
      have h_pos : 1 ≤ F.card := Finset.card_pos.mpr hne
      rw [hc_er, (by { omega } : F.card - 1 + 5 = F.card + 4)] at hq
      omega
    · have hc0 : F.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.card_empty
      rw [hc0]
      simp }
  change (4 * S.card - L - 5) ^ 2 ≤ 2 * L
  by_cases hle : 4 * S.card ≤ L + 5
  · rw [(by { omega } : 4 * S.card - L - 5 = 0)]
    simp
  · have hm : (4 * S.card - L - 5) ^ 2 ≤ (F.card - 1) * (F.card + 4) := by {
      rw [sq]
      exact Nat.mul_le_mul (by { omega }) (by { omega }) }
    exact le_trans hm h_quad_F
}

/-- **Concrete `{1, 2}`-Free `vanEckNthTerm` Zero-Density & Mean-Gap Theorem**: if `vanEckNthTerm`
avoids `1` past `N_1` and `2` past `N_2`, then on every window `[a + 1, a + L]`
(`max (max N_2 3 + 1) (N_1 + 1) ≤ a`), `15 * #0s ≤ 4 * L + 16`, `(4 * #0s - L - 5) ^ 2 ≤ 2 * L`,
and `11 * L ≤ 5 * ∑_{m ∈ Ico a (a + L)} vanEckNthTerm (m + 1) + 16` (`11/5 = 2.20` mean gap). -/
theorem vanEck_one_two_free_zero_density_bounds (N_1 N_2 a L : ℕ)
    (h_no1 : ∀ m > N_1, vanEckNthTerm m ≠ 1)
    (h_no2 : ∀ m > N_2, vanEckNthTerm m ≠ 2)
    (ha : max (max N_2 3 + 1) (N_1 + 1) ≤ a) :
    15 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 0)).card ≤
        4 * L + 16 ∧
      (4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 0)).card -
          L - 5) ^ 2 ≤ 2 * L ∧
      11 * L ≤ 5 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 16 := by {
  let A := max (max N_2 3 + 1) (N_1 + 1)
  have hT0 := vanEck_postCutTwoFree N_2 h_no2
  have hT : PostCutTwoFree vanEckNthTerm 0 A :=
    ⟨hT0.rec_from, by { omega },
      ⟨0, by { omega }, rfl⟩,
      fun n hn => hT0.no_two n (by { omega }),
      fun n hn => hT0.no_one_stutter n (by { omega }),
      fun n hn => hT0.small_next_ge_three n (by { omega })⟩
  have hn1 : ∀ n ≥ A, vanEckNthTerm n ≠ 1 := fun n hn => h_no1 n (by { omega })
  have hb15 := postCut_one_two_free_zeros_fifteen_window_bound hT hn1 a L ha
  have hb4 := postCut_one_two_free_zeros_asymptotic_quarter_sq_bound hT hn1 a L ha
  refine ⟨hb15, hb4, ?_⟩
  have h_pt : ∀ m ∈ Finset.Ico a (a + L),
      3 ≤ vanEckNthTerm (m + 1) + (if vanEckNthTerm (m + 1) = 0 then 3 else 0) := fun m hm => by {
    have mi := Finset.mem_Ico.mp hm
    have he1 := hn1 (m + 1) (by { omega })
    have he2 := hT.no_two (m + 1) (by { omega })
    split_ifs with hz
    · omega
    · omega }
  have h_sum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Finset.sum_add_distrib,
    Finset.sum_ite] at h_sum
  rw [ico_succ_filter_card_eq_icc_card (fun n => vanEckNthTerm n = 0) a (a + L) (by { omega }),
    (by { omega } : a + L - a = L)] at h_sum
  omega
}

end R06Sub05
