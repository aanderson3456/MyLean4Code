/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 06.01: Upgrading `PostCutTwoFree` `1`-Density from `3/11` to `1/4` (`4 * #1s ≤ L + 5`)
and Sharpening `2`-Free Window Gap-Sum Lower Bounds.
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R06Sub01

/-! ## Section 1: `PostCutTwoFree` `1/4` Window Density & Arbitrary `1`-Chain Span -/

/-- **Direct `PostCutTwoFree` `1/4` Window Density Bridge (`Ico` Form)**: for `A ≤ a + 1`
(in particular `A = a`), `4 * #1s ≤ L + 5` on `[a, a + L)`. -/
theorem postCut_ones_quarter_ico_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a + 1) :
    4 * ((Finset.Ico a (a + L)).filter (fun n => g n = 1)).card ≤ L + 5 := by {
  have h_cut := hT.cut_le
  refine Road09.ones_quarter_window_density_bound g M_0 a L hT.rec_from (by { omega }) ?_ ?_
  · intro j hj1 _
    exact hT.no_two j (by { omega })
  · intro j hj1 _
    exact hT.no_one_stutter j (by { omega })
}

/-- **Upgraded `1/4` Window Bound on `1`s (`Icc` Form)**: in any `PostCutTwoFree` window
`[a + 1, a + L]` (`A ≤ a + 1`), `4 * #1s ≤ L + 5` (upgrading `3/11` to `1/4`, sharp at `L = 15`). -/
theorem postCut_ones_quarter_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a + 1) :
    4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ L + 5 := by {
  have h_eq : Finset.Icc (a + 1) (a + L) = Finset.Ico (a + 1) (a + 1 + L) := by {
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega }
  rw [h_eq]
  exact postCut_ones_quarter_ico_bound hT (a + 1) L (by { omega })
}

/-- **General `(K + 1)`-Tuple `1`-Span Bound**: any strictly increasing chain `q 0 < ... < q K`
of `1`s (`g (q r) = 1`, `A ≤ q 0`, not assumed consecutive) satisfies `4 * K ≤ (q K - q 0) + 2`. -/
theorem postCut_ones_chain_span_ge_four_mul_sub_two {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (K : ℕ) (q : ℕ → ℕ) (hq0 : A ≤ q 0)
    (hmono : ∀ r < K, q r < q (r + 1)) (hones : ∀ r ≤ K, g (q r) = 1) :
    4 * K ≤ (q K - q 0) + 2 := by {
  rcases Road09.chain_strict_mono_bounds K q hmono with ⟨hlo_all, hhi_all⟩
  have hlt : ∀ i j, i < j → j ≤ K → q i < q j := by {
    intro i j hij hjK
    induction j with
    | zero => omega
    | succ m ihm =>
      have hstep := hmono m (by { omega })
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt'
      · exact hstep
      · exact lt_trans (ihm hlt' (by { omega })) hstep }
  have hq0K : q 0 ≤ q K := hlo_all K le_rfl
  let S := (Finset.Ico (q 0) (q 0 + (q K - q 0 + 1))).filter (fun n => g n = 1)
  have h_sub : (Finset.range (K + 1)).image q ⊆ S := fun x hx => by {
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hrK : r ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hhi : q r ≤ q K := hhi_all r hrK
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hlo_all r hrK, by { omega }⟩, hones r hrK⟩ }
  have h_inj : Set.InjOn q (Finset.range (K + 1)) := fun i hi j hj heq => by {
    have hiK : i ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hjK : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (ne_of_lt (hlt i j hij hjK))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hlt j i hji hiK)) }
  have hc_le : K + 1 ≤ S.card := by {
    have hc := Finset.card_le_card h_sub
    rwa [Finset.card_image_of_injOn h_inj, Finset.card_range] at hc }
  have hq_bnd := postCut_ones_quarter_ico_bound hT (q 0) (q K - q 0 + 1) (by { omega })
  change 4 * S.card ≤ q K - q 0 + 1 + 5 at hq_bnd
  omega
}

/-- **Concrete `1/4` `1`-Density Window Bound for `vanEckNthTerm`**: for `∀ m > N_0, a(m) ≠ 2`
and `max N_0 3 ≤ a`, `4 * #1s ≤ L + 5` on `[a + 1, a + L]`. -/
theorem no_twos_vanEck_ones_quarter_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 ≤ a) :
    4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 1)).card ≤ L + 5 := by {
  exact postCut_ones_quarter_window_bound (vanEck_postCutTwoFree N_0 h_no_twos) a L (by { omega })
}

/-- **`1/4` `1`-Density Trap → `InfiniteTwos`**: if for every `N_0` some window `[a + 1, a + L]`
(`a ≥ max N_0 3`) violates `4 * #1s ≤ L + 5`, then `InfiniteTwos` holds unconditionally. -/
theorem infinite_twos_of_ones_density_exceeds_quarter
    (h_exceed : ∀ N_0, ∃ a ≥ max N_0 3, ∃ L,
      L + 5 < 4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 1)).card) :
    InfiniteTwos := by {
  intro N_0
  by_contra h_none
  push Not at h_none
  rcases h_exceed N_0 with ⟨a, ha, L, hgt⟩
  have hle := no_twos_vanEck_ones_quarter_window_bound N_0 a L h_none ha
  omega
}

/-! ## Section 2: Self-Paying Zero Predecessors & Elementary `5/2` Window Gap-Sum Floor -/

/-- Every in-window zero after `a + 1` in `[a, N)` (`A ≤ a + 1`) is preceded by a distinct value
`≥ 3`, absorbing `3 * #0s` into the window's `(g (m + 1) - 3)` excess up to additive slack `9`. -/
lemma postCut_zero_preds_excess_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a N : ℕ) (ha : A ≤ a + 1) :
    3 * ((Finset.Ico a N).filter (fun m => g (m + 1) = 0)).card ≤
      (∑ m ∈ Finset.Ico a N, (g (m + 1) - 3)) + 9 := by {
  have h_cut := hT.cut_le
  let ZSet := (Finset.Ico a N).filter (fun m => g (m + 1) = 0)
  let PSet := (Finset.Ico a N).filter (fun m => m + 1 < N ∧ g (m + 2) = 0)
  have hP_ge3 : ∀ m ∈ PSet, 3 ≤ g (m + 1) := fun m hm => by {
    have mf := Finset.mem_filter.mp hm
    have mi := (Finset.mem_Ico.mp mf.1).1
    have hnot1 : ¬ (g (m + 1) ≤ 1) := fun hle => by {
      have h3 := hT.small_next_ge_three (m + 1) (by { omega }) hle
      rw [(by { omega } : m + 1 + 1 = m + 2), mf.2.2] at h3
      omega }
    have hne2 := hT.no_two (m + 1) (by { omega })
    omega }
  have h_inj : Set.InjOn (fun m => g (m + 1)) PSet := fun m_1 hm1 m_2 hm2 heq => by {
    have f1 := Finset.mem_filter.mp hm1
    have f2 := Finset.mem_filter.mp hm2
    have i1 := (Finset.mem_Ico.mp f1.1).1
    have i2 := (Finset.mem_Ico.mp f2.1).1
    exact Nat.succ.inj (Road09.isVanEckFrom_birth_val_inj g M_0 (m_1 + 1) (m_2 + 1) hT.rec_from
      (by { omega }) (by { omega }) f1.2.2 f2.2.2 heq) }
  have h_quad := finset_sum_ge_three_quad_lower (PSet.image (fun m => g (m + 1)))
    (Finset.forall_mem_image.mpr hP_ge3)
  rw [Finset.card_image_of_injOn h_inj, Finset.sum_image h_inj,
    ← Finset.sum_congr rfl (fun m hm => Nat.add_sub_of_le (hP_ge3 m hm)),
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h_quad
  have h_ex_le : ∑ m ∈ PSet, (g (m + 1) - 3) ≤ ∑ m ∈ Finset.Ico a N, (g (m + 1) - 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have h_z_sub : ZSet ⊆ insert a (PSet.image (fun m => m + 1)) := fun k hk => by {
    have kf := Finset.mem_filter.mp hk
    have ki := Finset.mem_Ico.mp kf.1
    rcases eq_or_lt_of_le ki.1 with rfl | hgt
    · exact Finset.mem_insert_self a _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, by { omega },
          (by { omega } : k - 1 + 2 = k + 1).symm ▸ kf.2⟩, by { omega }⟩) }
  have h_z_le : ZSet.card ≤ PSet.card + 1 := (Finset.card_le_card h_z_sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  change 3 * ZSet.card ≤ (∑ m ∈ Finset.Ico a N, (g (m + 1) - 3)) + 9
  rcases le_or_gt PSet.card 3 with hb3 | hb4
  · nlinarith
  · nlinarith
}

/-- **Upgraded Elementary `5/2 = 2.50` Window Gap-Sum Lower Bound**: on `[a, N)` (`A ≤ a + 1`,
`a ≤ N`), `3 * (N - a) ≤ ∑ g(m+1) + 2 * #1s + 9` and `5 * (N - a) ≤ 2 * ∑ g(m+1) + 23`. -/
theorem postCut_window_gap_sum_five_halves_bound {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a + 1) (hN : a ≤ N) :
    3 * (N - a) ≤ ∑ m ∈ Finset.Ico a N, g (m + 1) +
        2 * ((Finset.Icc (a + 1) (a + (N - a))).filter (fun n => g n = 1)).card + 9 ∧
      5 * (N - a) ≤ 2 * ∑ m ∈ Finset.Ico a N, g (m + 1) + 23 := by {
  have h_pt : ∀ m ∈ Finset.Ico a N,
      3 + (g (m + 1) - 3) = g (m + 1) + (if g (m + 1) = 0 then 3 else 0) +
        (if g (m + 1) = 1 then 2 else 0) := by {
    intro m hm
    have mi := Finset.mem_Ico.mp hm
    have hne2 := hT.no_two (m + 1) (by { omega })
    split_ifs with h0 h1
    · omega
    · omega
    · omega
    · omega }
  have h_eq := Finset.sum_congr rfl h_pt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Ico,
    Finset.sum_ite] at h_eq
  rw [ico_succ_filter_card_eq_icc_card (fun n => g n = 1) a N hN] at h_eq
  have hz_ex := postCut_zero_preds_excess_bound hT a N ha
  have ho_q := postCut_ones_quarter_window_bound hT a (N - a) ha
  exact ⟨by { omega }, by { omega }⟩
}

/-- **Concrete `5/2` Window Gap-Sum Floor for `vanEckNthTerm`**: for `∀ m > N_0, a(m) ≠ 2` and
`max N_0 3 ≤ a ≤ N`, `5 * (N - a) ≤ 2 * ∑_{m ∈ Ico a N} a(m + 1) + 23`. -/
theorem no_twos_vanEck_window_gap_sum_five_halves_bound (N_0 a N : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 ≤ a) (hN : a ≤ N) :
    5 * (N - a) ≤ 2 * ∑ m ∈ Finset.Ico a N, vanEckNthTerm (m + 1) + 23 := by {
  exact (postCut_window_gap_sum_five_halves_bound
    (vanEck_postCutTwoFree N_0 h_no_twos) (by { omega }) hN).2
}

/-! ## Section 3: Full `3.0` Mean-Gap & Return-Forest Upgrade via `Road09` `H = 5` Splitting -/

/-- Strong-induction birth-cut splitting: `k` small births `g m ≤ 5 ∧ g(m+1) = 0` in `[a, N)`
yield `3 * (N - a) ≤ (∑_{m ∈ Ico a N} g (m + 1)) + (12 + 15 * k)`. -/
lemma postCut_gap_sum_three_of_births_card {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a N : ℕ) (ha : A ≤ a) (hN : a ≤ N) :
    3 * (N - a) ≤ (∑ m ∈ Finset.Ico a N, g (m + 1)) +
      (12 + 15 * ((Finset.Ico a N).filter (fun m => g m ≤ 5 ∧ g (m + 1) = 0)).card) := by {
  have h_cut := hT.cut_le
  have h_bf : ∀ u v, A ≤ u → u ≤ v → (∀ t < v - u, g (u + t) ≤ 5 → g (u + t + 1) ≠ 0) →
      3 * (v - u) ≤ (∑ m ∈ Finset.Ico u v, g (m + 1)) + 12 := fun u v hu huv hpost => by {
    have hm := (Road09.horizon_H5_moment_and_density_bounds g M_0 u (v - u) hT.rec_from
      (by { omega }) (fun j hj1 _ => hT.no_two j (by { omega }))
      (fun j hj1 _ => hT.no_one_stutter j (by { omega })) hpost).1
    rwa [(by { omega } : u + (v - u) = v)] at hm }
  induction hc : ((Finset.Ico a N).filter (fun m => g m ≤ 5 ∧ g (m + 1) = 0)).card
      using Nat.strong_induction_on generalizing a with
  | h k ih =>
    let B := (Finset.Ico a N).filter (fun m => g m ≤ 5 ∧ g (m + 1) = 0)
    by_cases hne : B.Nonempty
    · let m_0 := B.min' hne
      have hm0_mem : m_0 ∈ B := Finset.min'_mem B hne
      have hm0_i := Finset.mem_Ico.mp (Finset.mem_filter.mp hm0_mem).1
      have h_left := h_bf a m_0 ha hm0_i.1 (fun t ht hle hz => by {
        have hge := Finset.min'_le B (a + t) (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hle, hz⟩)
        omega })
      let B' := (Finset.Ico (m_0 + 1) N).filter (fun m => g m ≤ 5 ∧ g (m + 1) = 0)
      have h_sub : B' ⊆ B.erase m_0 := fun x hx => by {
        have xf := Finset.mem_filter.mp hx
        have xi := Finset.mem_Ico.mp xf.1
        exact Finset.mem_erase.mpr
          ⟨by { omega }, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, xi.2⟩, xf.2⟩⟩ }
      have hlt_k : B'.card < k := by {
        have hlt_b := (Finset.card_le_card h_sub).trans_lt (Finset.card_erase_lt_of_mem hm0_mem)
        rwa [hc] at hlt_b }
      have h_right := ih B'.card hlt_k (m_0 + 1) (by { omega }) (by { omega }) rfl
      have h_sp1 := (Finset.sum_Ico_consecutive (fun m => g (m + 1)) hm0_i.1
        (Nat.le_of_lt hm0_i.2)).symm
      have h_sp2 := (Finset.sum_Ico_consecutive (fun m => g (m + 1))
        (by { omega } : m_0 ≤ m_0 + 1) hm0_i.2).symm
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h_sp2
      omega
    · have h0 := h_bf a N ha hN (fun t ht hle hz => hne ⟨a + t, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hle, hz⟩⟩)
      omega
}

/-- **Full `3.0` Mean-Gap Bound & Return-Forest Squeeze for Arbitrary `PostCutTwoFree` Tails**:
at most `3` indices (`g m ∈ {3, 4, 5}`) in `[a, N)` emit `0`, proving `3 * (N - a) ≤ ∑ g(m+1) + 57`
and `3 * (N - a) + ∑_{Zero} m + ∑_{Pre} p ≤ ∑_{Last} p + 57` for all `A ≤ a ≤ N`. -/
theorem postCut_window_gap_sum_and_forest_three_bound {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hN : a ≤ N) :
    3 * (N - a) ≤ (∑ m ∈ Finset.Ico a N, g (m + 1)) + 57 ∧
      3 * (N - a) + ∑ m ∈ fromZeroIdx g a N, m + ∑ p ∈ fromPreAnchorIdx g a N, p ≤
        (∑ p ∈ fromLastIdx g a N, p) + 57 := by {
  have h_cut := hT.cut_le
  let B := (Finset.Ico a N).filter (fun m => g m ≤ 5 ∧ g (m + 1) = 0)
  have h_sub : B.image g ⊆ Finset.Icc 3 5 := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    have mf := Finset.mem_filter.mp hm
    have mi := Finset.mem_Ico.mp mf.1
    have hnot1 : ¬ (g m ≤ 1) := fun hle => by {
      have h3 := hT.small_next_ge_three m (by { omega }) hle
      omega }
    have hne2 := hT.no_two m (by { omega })
    exact Finset.mem_Icc.mpr ⟨by { omega }, mf.2.1⟩ }
  have h_inj : Set.InjOn g B := fun m_1 hm1 m_2 hm2 heq => by {
    have f1 := Finset.mem_filter.mp hm1
    have f2 := Finset.mem_filter.mp hm2
    have i1 := Finset.mem_Ico.mp f1.1
    have i2 := Finset.mem_Ico.mp f2.1
    exact Road09.isVanEckFrom_birth_val_inj g M_0 m_1 m_2 hT.rec_from
      (by { omega }) (by { omega }) f1.2.2 f2.2.2 heq }
  have hc3 : B.card ≤ 3 := by {
    have hc := Finset.card_le_card h_sub
    rw [Finset.card_image_of_injOn h_inj] at hc
    exact le_trans hc (by { decide }) }
  have h_gap := postCut_gap_sum_three_of_births_card hT a N ha hN
  have h_for := isVanEckFrom_sum_succ_eq g M_0 a N hT.rec_from (by { omega })
  change 3 * (N - a) ≤ (∑ m ∈ Finset.Ico a N, g (m + 1)) + (12 + 15 * B.card) at h_gap
  exact ⟨by { omega }, by { omega }⟩
}

end R06Sub01
