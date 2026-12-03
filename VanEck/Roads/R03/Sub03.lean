/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 03.03: Exponential & Moment-Generating Return-Forest Conservation (`h(k) = -(b^(N-1-k))`).
1. Forward (`b^k`, `r^k`) and right-reflected (`-(b^(N-1-k))`, `-(r^(N-1-k))`) forest conservation.
2. Factored exponential boundary caps `(b^L - 1)(b^(N - L) - 1)` and `3`-spaced `2`-free caps.
3. Real (`r > 1`) and integer (`b ≥ 2`) Chernoff/Markov bounds on `#{m ∈ [A, N) : g(m + 1) ≥ G}`.
-/
import Roads.Road03_NonlinearForestPotentials

namespace R03Sub03

/-- Windowed large-gap indices: `m ∈ [A, N)` whose emitted gap satisfies `G ≤ g (m + 1)`. -/
def largeGapIdx (g : ℕ → ℕ) (A N G : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => G ≤ g (m + 1))

/-- **Forward & Right-Reflected Exponential Return-Forest Conservation (`CommRing`)**:
evaluates `isVanEckFrom_sum_return_chain_diff_eq` on `r^k` and `-(r^(N - 1 - k))` (`ℤ` and `ℝ`). -/
theorem isVanEckFrom_exp_forest_eq_ring {R : Type*} [CommRing R] (g : ℕ → ℕ)
    (M_0 A N : ℕ) (r : R) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∑ m ∈ Finset.Ico A N, r ^ (m - g (m + 1)) * (r ^ g (m + 1) - 1) =
        ∑ p ∈ fromLastIdx g A N, r ^ p - ∑ m ∈ fromZeroIdx g A N, r ^ m -
          ∑ p ∈ fromPreAnchorIdx g A N, r ^ p) ∧
      (∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m) * (r ^ g (m + 1) - 1) +
          ∑ p ∈ fromLastIdx g A N, r ^ (N - 1 - p) =
        ∑ m ∈ fromZeroIdx g A N, r ^ (N - 1 - m) +
          ∑ p ∈ fromPreAnchorIdx g A N, r ^ (N - 1 - p)) := by {
  constructor
  · rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => r ^ k)]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by {
      have hmi := Finset.mem_Ico.mp hm
      omega
    })
    conv_rhs =>
      lhs
      rw [(Nat.sub_add_cancel hle).symm, pow_add]
    ring
  · have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA
      (fun k => -(r ^ (N - 1 - k)))
    have h_lhs : ∑ m ∈ Finset.Ico A N,
        (-(r ^ (N - 1 - m)) - -(r ^ (N - 1 - (m - g (m + 1))))) =
        ∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m) * (r ^ g (m + 1) - 1) := by {
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hmi := Finset.mem_Ico.mp hm
      have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
      rw [(by { omega } : N - 1 - (m - g (m + 1)) = N - 1 - m + g (m + 1)), pow_add]
      ring
    }
    rw [h_lhs] at h_law
    simp only [Finset.sum_neg_distrib] at h_law
    linear_combination h_law
}

/-- **Forward & Right-Reflected Exponential Return-Forest Conservation (`ℕ`)** for `1 ≤ b`. -/
theorem isVanEckFrom_exp_forest_eq_nat (g : ℕ → ℕ) (M_0 A N b : ℕ) (hb : 1 ≤ b)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∑ m ∈ Finset.Ico A N, b ^ (m - g (m + 1)) * (b ^ g (m + 1) - 1) +
          ∑ m ∈ fromZeroIdx g A N, b ^ m + ∑ p ∈ fromPreAnchorIdx g A N, b ^ p =
        ∑ p ∈ fromLastIdx g A N, b ^ p) ∧
      (∑ m ∈ Finset.Ico A N, b ^ (N - 1 - m) * (b ^ g (m + 1) - 1) +
          ∑ p ∈ fromLastIdx g A N, b ^ (N - 1 - p) =
        ∑ m ∈ fromZeroIdx g A N, b ^ (N - 1 - m) +
          ∑ p ∈ fromPreAnchorIdx g A N, b ^ (N - 1 - p)) := by {
  have h_int := isVanEckFrom_exp_forest_eq_ring g M_0 A N (b : ℤ) h_rec hA
  have h_sub : ∀ d : ℕ, (((b ^ d - 1 : ℕ) : ℤ)) = (b : ℤ) ^ d - 1 := fun d => by {
    rw [Int.ofNat_sub (Nat.one_le_pow d b hb)]
    push_cast
    rfl
  }
  refine ⟨Int.ofNat_inj.mp ?_, Int.ofNat_inj.mp ?_⟩
  · push_cast
    simp only [h_sub]
    linarith [h_int.1]
  · push_cast
    simp only [h_sub]
    linarith [h_int.2]
}

/-- **Right-Reflected Exponential Conservation for `vanEckNthTerm` (`ℕ`)** on `[1, N]`. -/
theorem vanEck_right_exp_forest_eq_nat (N b : ℕ) (hb : 1 ≤ b) :
    ∑ n ∈ Finset.Icc 1 N, b ^ (N - n) * (b ^ vanEckNthTerm n - 1) +
        ∑ p ∈ lastOccIndices N, b ^ (N - 1 - p) =
      ∑ m ∈ firstOccIndices N, b ^ (N - 1 - m) := by {
  have h := (isVanEckFrom_exp_forest_eq_nat vanEckNthTerm 0 0 N b hb
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0)).2
  have hP : fromPreAnchorIdx vanEckNthTerm 0 N = ∅ := by { simp [fromPreAnchorIdx] }
  have hL : fromLastIdx vanEckNthTerm 0 N = lastOccIndices N := by {
    simp [fromLastIdx, lastOccIndices]
  }
  have hZ : fromZeroIdx vanEckNthTerm 0 N = firstOccIndices N := by {
    simp [fromZeroIdx, firstOccIndices]
  }
  rw [hP, hL, hZ, Finset.sum_empty, add_zero] at h
  have h_sh := sum_ico_succ_eq_sum_ioc (fun n => b ^ (N - n) * (b ^ vanEckNthTerm n - 1)) 0 N
  rw [Nat.zero_add] at h_sh
  have h_ioc : Finset.Ioc 0 N = Finset.Icc 1 N := by {
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  }
  have h_congr : ∑ m ∈ Finset.Ico 0 N, b ^ (N - 1 - m) * (b ^ vanEckNthTerm (m + 1) - 1) =
      ∑ m ∈ Finset.Ico 0 N, b ^ (N - (m + 1)) * (b ^ vanEckNthTerm (m + 1) - 1) :=
    Finset.sum_congr rfl (fun m _ => by { rw [(by { omega } : N - 1 - m = N - (m + 1))] })
  rw [h_congr, h_sh, h_ioc] at h
  exact h
}

/-- Geometric sum `(r - 1) * ∑_{j < K} r^j = r^K - 1` and monotone `Finset ℕ` power lower bound. -/
lemma real_geom_and_range_pow_le {r : ℝ} (hr : 1 ≤ r) :
    (∀ K : ℕ, (r - 1) * ∑ j ∈ Finset.range K, r ^ j = r ^ K - 1) ∧
      (∀ T : Finset ℕ, ∑ j ∈ Finset.range T.card, r ^ j ≤ ∑ x ∈ T, r ^ x) := by {
  refine ⟨fun K => ?_, fun T => ?_⟩
  · induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  · induction h_card : T.card using Nat.strong_induction_on generalizing T with
    | h k ih =>
      cases k with
      | zero =>
        rw [Finset.card_eq_zero.mp h_card]
        simp
      | succ k' =>
        have hne : T.Nonempty := Finset.card_pos.mp (by { omega })
        let m := T.max' hne
        have hm_mem : m ∈ T := Finset.max'_mem T hne
        let T' := T.erase m
        have hT'_card : T'.card = k' := (Finset.card_erase_of_mem hm_mem).trans (by { omega })
        have h_ih := ih k' (Nat.lt_succ_self k') T' hT'_card
        have hT'_sub : T' ⊆ Finset.range m := fun x hx =>
          Finset.mem_range.mpr (Nat.lt_of_le_of_ne
            (Finset.le_max' T x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1)
        have hc := Finset.card_le_card hT'_sub
        rw [hT'_card, Finset.card_range] at hc
        have h_pow : r ^ k' ≤ r ^ m := pow_le_pow_right₀ hr hc
        rw [Finset.sum_range_succ, ← Finset.add_sum_erase T (fun x => r ^ x) hm_mem]
        linarith
}

/-- Tight lower & upper bounds on `(r - 1) * ∑_{x ∈ S} r^(N - 1 - x)` for `S ⊆ range N`, `1 ≤ r`. -/
lemma real_rev_pow_sum_bounds {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N)
    {r : ℝ} (hr : 1 ≤ r) :
    r ^ S.card - 1 ≤ (r - 1) * ∑ x ∈ S, r ^ (N - 1 - x) ∧
      (r - 1) * ∑ x ∈ S, r ^ (N - 1 - x) ≤ r ^ N - r ^ (N - S.card) := by {
  have hg := real_geom_and_range_pow_le hr
  have hr0 : 0 ≤ r - 1 := by { linarith }
  have h_lo_any : ∀ U : Finset ℕ, U ⊆ Finset.range N →
      r ^ U.card - 1 ≤ (r - 1) * ∑ x ∈ U, r ^ (N - 1 - x) := fun U hU => by {
    let T := U.image (fun x => N - 1 - x)
    have h_inj : Set.InjOn (fun x => N - 1 - x) U := fun x hx y hy h_eq => by {
      change N - 1 - x = N - 1 - y at h_eq
      have hxi := Finset.mem_range.mp (hU hx)
      have hyi := Finset.mem_range.mp (hU hy)
      omega
    }
    have h_lo := mul_le_mul_of_nonneg_left (hg.2 T) hr0
    rw [hg.1 T.card, Finset.card_image_of_injOn h_inj,
      Finset.sum_image (f := fun y => r ^ y) h_inj] at h_lo
    exact h_lo
  }
  refine ⟨h_lo_any S hS, ?_⟩
  let C := Finset.range N \ S
  have hC_lo := h_lo_any C Finset.sdiff_subset
  rw [Finset.card_sdiff_of_subset hS, Finset.card_range] at hC_lo
  have h_part := Finset.sum_sdiff hS (f := fun x => r ^ (N - 1 - x))
  have h_mul : (r - 1) * ∑ x ∈ C, r ^ (N - 1 - x) + (r - 1) * ∑ x ∈ S, r ^ (N - 1 - x) =
      r ^ N - 1 := by {
    rw [← mul_add, h_part, Finset.sum_range_reflect (fun j => r ^ j) N, hg.1 N]
  }
  linarith
}

/-- Position-packed large-gap lower bound `(r^G - 1)(r^K - 1)` for `1 ≤ r`. -/
lemma real_largeGap_exp_lower (g : ℕ → ℕ) (A N G : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (r ^ G - 1) * (r ^ (largeGapIdx g A N G).card - 1) ≤
      (r - 1) * ∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m) * (r ^ g (m + 1) - 1) := by {
  have hr0 : 0 ≤ r - 1 := by { linarith }
  have hrG : 0 ≤ r ^ G - 1 := sub_nonneg.mpr (one_le_pow₀ hr)
  have hS_sub : largeGapIdx g A N G ⊆ Finset.Ico A N := Finset.filter_subset _ _
  have hS_rng : largeGapIdx g A N G ⊆ Finset.range N := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (hS_sub hx)).2
  have hK_lo := (real_rev_pow_sum_bounds hS_rng hr).1
  have h_step : (r ^ G - 1) * ∑ m ∈ largeGapIdx g A N G, r ^ (N - 1 - m) ≤
      ∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m) * (r ^ g (m + 1) - 1) := by {
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun m hm => ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      hS_sub (fun _ _ _ => mul_nonneg (pow_nonneg (by { linarith }) _)
        (sub_nonneg.mpr (one_le_pow₀ hr))))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (pow_le_pow_right₀ hr (Finset.mem_filter.mp hm).2) 1)
      (pow_nonneg (by { linarith }) _)
  }
  have h1 := mul_le_mul_of_nonneg_left hK_lo hrG
  have h2 := mul_le_mul_of_nonneg_left h_step hr0
  nlinarith
}

/-- **Factored Exponential Boundary Packing Cap (`ℝ`, `1 ≤ r`)**:
`(r - 1) * ∑_{m ∈ [A, N)} r^(N - 1 - m) * (r^g(m+1) - 1) ≤ (r^L - 1) * (r^(N - L) - 1)`. -/
theorem isVanEckFrom_right_exp_factored_cap_real (g : ℕ → ℕ) (M_0 A N : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hAN : A ≤ N) :
    (r - 1) * ∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m) * (r ^ g (m + 1) - 1) ≤
      (r ^ (fromLastIdx g A N).card - 1) * (r ^ (N - (fromLastIdx g A N).card) - 1) := by {
  have h_eq := (isVanEckFrom_exp_forest_eq_ring g M_0 A N r h_rec hA).2
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  let L := (fromLastIdx g A N).card
  let B := fromZeroIdx g A N ∪ fromPreAnchorIdx g A N
  have h_disj : Disjoint (fromZeroIdx g A N) (fromPreAnchorIdx g A N) :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 => by {
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
      omega
    })
  have h_ico_rng : ∀ U : Finset ℕ, U ⊆ Finset.Ico A N → U ⊆ Finset.range N := fun U hU x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (hU hx)).2
  have hB_sub : B ⊆ Finset.range N := Finset.union_subset
    (h_ico_rng _ (Finset.filter_subset _ _))
    ((Finset.filter_subset _ _).trans (Finset.range_mono hAN))
  have hL_sub : fromLastIdx g A N ⊆ Finset.range N := h_ico_rng _ (Finset.filter_subset _ _)
  have hB_hi := (real_rev_pow_sum_bounds hB_sub hr).2
  have hL_lo := (real_rev_pow_sum_bounds hL_sub hr).1
  rw [Finset.card_union_of_disjoint h_disj, ← h_card, Finset.sum_union h_disj] at hB_hi
  have hL_le : L ≤ N := (Finset.card_le_card hL_sub).trans_eq (Finset.card_range N)
  have h_alg : r ^ N - r ^ (N - L) - (r ^ L - 1) = (r ^ L - 1) * (r ^ (N - L) - 1) := by {
    conv_lhs =>
      lhs
      lhs
      rw [(Nat.add_sub_cancel' hL_le).symm, pow_add]
    ring
  }
  have h_mul := congrArg (fun x => (r - 1) * x) h_eq
  linarith
}

/-- `3`-spaced exponential zero-sum cap `(r^3 - 1) * ∑_{x ∈ S} r^(A + W - 1 - x)` (`1 ≤ r`). -/
lemma three_spaced_rev_pow_sum_le_real {S : Finset ℕ} {A W : ℕ}
    (hS : S ⊆ Finset.Ico A (A + W)) (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → 3 ≤ y - x)
    {r : ℝ} (hr : 1 ≤ r) :
    (r ^ 3 - 1) * ∑ x ∈ S, r ^ (A + W - 1 - x) ≤ r ^ (W + 2) - r ^ (W + 2 - 3 * S.card) := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S A W with
  | h k ih =>
    cases k with
    | zero =>
      rw [Finset.card_eq_zero.mp h_card]
      simp
    | succ k' =>
      let m := S.min' (Finset.card_pos.mp (by { omega }))
      have hm_mem : m ∈ S := Finset.min'_mem S _
      have hm_i := Finset.mem_Ico.mp (hS hm_mem)
      have hr3 : 0 ≤ r ^ 3 - 1 := sub_nonneg.mpr (one_le_pow₀ hr)
      have hm_pow : (r ^ 3 - 1) * r ^ (A + W - 1 - m) ≤ r ^ (W + 2) - r ^ (W - 1) := by {
        have h1 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr (by { omega } : A + W - 1 - m ≤ W - 1)) hr3
        rw [(by { omega } : W + 2 = 3 + (W - 1)), pow_add]
        linarith
      }
      have hSc : (S.erase m).card = k' := (Finset.card_erase_of_mem hm_mem).trans (by { omega })
      rw [← Finset.add_sum_erase S (fun x => r ^ (A + W - 1 - x)) hm_mem, mul_add]
      cases k' with
      | zero =>
        rw [Finset.card_eq_zero.mp hSc, Finset.sum_empty, mul_zero, add_zero,
          (by { omega } : W + 2 - 3 * (0 + 1) = W - 1)]
        exact hm_pow
      | succ k'' =>
        have hS'_sub : S.erase m ⊆ Finset.Ico (A + 3) (A + W) := fun x hx => by {
          have hxe := Finset.mem_erase.mp hx
          have hxg := hsp m hm_mem x hxe.2
            (Nat.lt_of_le_of_ne (Finset.min'_le S x hxe.2) hxe.1.symm)
          exact Finset.mem_Ico.mpr ⟨by { omega }, (Finset.mem_Ico.mp (hS hxe.2)).2⟩
        }
        rcases Finset.card_pos.mp (by { omega } : 0 < (S.erase m).card) with ⟨y, hy⟩
        have hy_i := Finset.mem_Ico.mp (hS'_sub hy)
        rw [(by { omega } : A + W = (A + 3) + (W - 3))] at hS'_sub
        have h_ih := ih (k'' + 1) (Nat.lt_succ_self _) hS'_sub
          (fun x hx z hz => hsp x (Finset.erase_subset m S hx) z (Finset.erase_subset m S hz)) hSc
        rw [(by { omega } : (A + 3) + (W - 3) = A + W), (by { omega } : W - 3 + 2 = W - 1),
          (by { omega } : W - 1 - 3 * (k'' + 1) = W + 2 - 3 * (k'' + 1 + 1))] at h_ih
        linarith
}

/-- **Real (`r > 1`) MGF & Chernoff/Markov Tail Bounds** on `#{m ∈ [A, N) : g(m + 1) ≥ G}`. -/
theorem isVanEckFrom_real_chernoff_largeGap_bounds (g : ℕ → ℕ) (M_0 A N G : ℕ) {r : ℝ}
    (hr : 1 < r) (hG : 1 ≤ G) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hAN : A ≤ N) :
    let K := (largeGapIdx g A N G).card
    let L := (fromLastIdx g A N).card
    let rhs := ∑ m ∈ fromZeroIdx g A N, r ^ (N - 1 - m) +
      ∑ p ∈ fromPreAnchorIdx g A N, r ^ (N - 1 - p) -
      ∑ p ∈ fromLastIdx g A N, r ^ (N - 1 - p)
    ∑ m ∈ Finset.Ico A N, (r ^ g (m + 1) - 1) ≤ rhs ∧
      (r ^ G - 1) * (r ^ K - 1) ≤ (r ^ L - 1) * (r ^ (N - L) - 1) ∧
      (K : ℝ) ≤ rhs / (r ^ G - 1) ∧
      (K : ℝ) ≤ ((r ^ L - 1) * (r ^ (N - L) - 1)) / ((r - 1) * (r ^ G - 1)) := by {
  have hr1 : 1 ≤ r := hr.le
  have hr_pos : 0 < r - 1 := sub_pos.mpr hr
  have hrG_pos : 0 < r ^ G - 1 := sub_pos.mpr (one_lt_pow₀ hr (by { omega }))
  have h_eq := (isVanEckFrom_exp_forest_eq_ring g M_0 A N r h_rec hA).2
  have h_super := (real_largeGap_exp_lower g A N G hr1).trans
    (isVanEckFrom_right_exp_factored_cap_real g M_0 A N hr1 h_rec hA hAN)
  have h_mgf : ∑ m ∈ Finset.Ico A N, (r ^ g (m + 1) - 1) ≤
      ∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m) * (r ^ g (m + 1) - 1) :=
    Finset.sum_le_sum (fun _ _ => le_mul_of_one_le_left
      (sub_nonneg.mpr (one_le_pow₀ hr1)) (one_le_pow₀ hr1))
  have h_lin_mgf : ((largeGapIdx g A N G).card : ℝ) * (r ^ G - 1) ≤
      ∑ m ∈ Finset.Ico A N, (r ^ g (m + 1) - 1) := by {
    have hc : ((largeGapIdx g A N G).card : ℝ) * (r ^ G - 1) =
        ∑ _m ∈ largeGapIdx g A N G, (r ^ G - 1) := by { rw [Finset.sum_const, nsmul_eq_mul] }
    rw [hc]
    exact (Finset.sum_le_sum (fun m hm =>
      sub_le_sub_right (pow_le_pow_right₀ hr1 (Finset.mem_filter.mp hm).2) 1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sub_nonneg.mpr (one_le_pow₀ hr1)))
  }
  have h_bern : ((largeGapIdx g A N G).card : ℝ) * (r - 1) ≤
      r ^ (largeGapIdx g A N G).card - 1 := by {
    have h1 : ((largeGapIdx g A N G).card : ℝ) ≤
        ∑ j ∈ Finset.range (largeGapIdx g A N G).card, r ^ j := by {
      calc ((largeGapIdx g A N G).card : ℝ)
        _ = ∑ _j ∈ Finset.range (largeGapIdx g A N G).card, (1 : ℝ) := by { simp }
        _ ≤ ∑ j ∈ Finset.range (largeGapIdx g A N G).card, r ^ j :=
          Finset.sum_le_sum (fun _ _ => one_le_pow₀ hr1)
    }
    have h2 := mul_le_mul_of_nonneg_left h1 hr_pos.le
    rw [(real_geom_and_range_pow_le hr1).1] at h2
    linarith
  }
  refine ⟨by { linarith }, h_super, (le_div_iff₀ hrG_pos).mpr (by { linarith }),
    (le_div_iff₀ (mul_pos hr_pos hrG_pos)).mpr (by { nlinarith })⟩
}

/-- **Integer (`b ≥ 2`) Factored Exponential Cap & Chernoff Large-Gap Bound (`ℕ`)**. -/
theorem isVanEckFrom_nat_exp_and_chernoff_cap (g : ℕ → ℕ) (M_0 A N G b : ℕ) (hb : 1 ≤ b)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hAN : A ≤ N) :
    let L := (fromLastIdx g A N).card
    (b - 1) * ∑ m ∈ Finset.Ico A N, b ^ (N - 1 - m) * (b ^ g (m + 1) - 1) ≤
        (b ^ L - 1) * (b ^ (N - L) - 1) ∧
      (b ^ G - 1) * (b ^ (largeGapIdx g A N G).card - 1) ≤ (b ^ L - 1) * (b ^ (N - L) - 1) := by {
  have hr1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have h_sub : ∀ d : ℕ, (((b ^ d - 1 : ℕ) : ℝ)) = (b : ℝ) ^ d - 1 := fun d => by {
    rw [Nat.cast_sub (Nat.one_le_pow d b hb)]
    push_cast
    rfl
  }
  have h_lo := real_largeGap_exp_lower g A N G hr1
  have h_hi := isVanEckFrom_right_exp_factored_cap_real g M_0 A N hr1 h_rec hA hAN
  constructor
  · exact_mod_cast (by {
      push_cast
      rw [Nat.cast_sub hb]
      push_cast
      simp only [h_sub]
      exact h_hi
    } : (((b - 1) * ∑ m ∈ Finset.Ico A N, b ^ (N - 1 - m) * (b ^ g (m + 1) - 1) : ℕ) : ℝ) ≤
      (((b ^ (fromLastIdx g A N).card - 1) * (b ^ (N - (fromLastIdx g A N).card) - 1) : ℕ) : ℝ))
  · exact_mod_cast (by {
      push_cast
      simp only [h_sub]
      exact h_lo.trans h_hi
    } : (((b ^ G - 1) * (b ^ (largeGapIdx g A N G).card - 1) : ℕ) : ℝ) ≤
      (((b ^ (fromLastIdx g A N).card - 1) * (b ^ (N - (fromLastIdx g A N).card) - 1) : ℕ) : ℝ))
}

/-- **Post-Anchor `2`-Free `3`-Spaced Super-Exponential Chernoff Cap (`ℕ`)**. -/
theorem postAnchor_twoFree_exp_chernoff_cap (g : ℕ → ℕ) (M_0 A W G b : ℕ) (hb : 1 ≤ b)
    (hpa : IsPostAnchorTwoFree g M_0 A) (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    let Z := (fromZeroIdx g A (A + W)).card
    let K := (largeGapIdx g A (A + W) G).card
    (b ^ 2 + b + 1) * ((b ^ G - 1) * (b ^ K - 1) + (b ^ Z - 1)) ≤
      b ^ (W + 2) - b ^ (W + 2 - 3 * Z) := by {
  have hMA := hpa.2.2.1
  have hr1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have h_sub : ∀ d : ℕ, (((b ^ d - 1 : ℕ) : ℝ)) = (b : ℝ) ^ d - 1 := fun d => by {
    rw [Nat.cast_sub (Nat.one_le_pow d b hb)]
    push_cast
    rfl
  }
  have h_eq := (isVanEckFrom_exp_forest_eq_ring g M_0 A (A + W) (b : ℝ) hpa.2.1 (by { omega })).2
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A (A + W) hpa.2.1 (by { omega })
  rw [hP0, Finset.sum_empty, add_zero] at h_eq
  rw [hP0, Finset.card_empty, add_zero] at h_card
  have h3 := three_spaced_rev_pow_sum_le_real (S := fromZeroIdx g A (A + W)) (W := W)
    (Finset.filter_subset _ _) (postAnchor_fromZeroIdx_three_spaced hpa) hr1
  have hL_rng : fromLastIdx g A (A + W) ⊆ Finset.range (A + W) := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  have hL_lo := (real_rev_pow_sum_bounds hL_rng hr1).1
  rw [h_card] at hL_lo
  have h_lo := real_largeGap_exp_lower g A (A + W) G hr1
  have hr2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 + (b : ℝ) + 1 := by { positivity }
  have hm1 := mul_le_mul_of_nonneg_left h_lo hr2
  have hm2 := mul_le_mul_of_nonneg_left hL_lo hr2
  have h_eq3 : ((b : ℝ) ^ 2 + (b : ℝ) + 1) * (((b : ℝ) - 1) *
        ∑ m ∈ Finset.Ico A (A + W), (b : ℝ) ^ (A + W - 1 - m) * ((b : ℝ) ^ g (m + 1) - 1)) +
      ((b : ℝ) ^ 2 + (b : ℝ) + 1) * (((b : ℝ) - 1) *
        ∑ p ∈ fromLastIdx g A (A + W), (b : ℝ) ^ (A + W - 1 - p)) =
      ((b : ℝ) ^ 3 - 1) * ∑ m ∈ fromZeroIdx g A (A + W), (b : ℝ) ^ (A + W - 1 - m) := by {
    linear_combination ((b : ℝ) ^ 3 - 1) * h_eq
  }
  have h_pow_le := Nat.pow_le_pow_right hb
    (Nat.sub_le (W + 2) (3 * (fromZeroIdx g A (A + W)).card))
  refine Nat.cast_le (α := ℝ).mp ?_
  rw [Nat.cast_sub h_pow_le]
  push_cast
  simp only [h_sub]
  linarith
}

/-- **Exponential Chernoff Excess Forces a `2`** on post-depletion windows of `vanEckNthTerm`. -/
theorem vanEck_two_after_of_exp_chernoff_excess (N_0 A W G b : ℕ) (hb : 1 ≤ b)
    (hA : max (N_0 + 1) 2 ≤ A) (hP0 : fromPreAnchorIdx vanEckNthTerm A (A + W) = ∅)
    (h_ex : b ^ (W + 2) - b ^ (W + 2 - 3 * (fromZeroIdx vanEckNthTerm A (A + W)).card) <
      (b ^ 2 + b + 1) *
        ((b ^ G - 1) * (b ^ (largeGapIdx vanEckNthTerm A (A + W) G).card - 1) +
          (b ^ (fromZeroIdx vanEckNthTerm A (A + W)).card - 1))) :
    ∃ m > N_0, vanEckNthTerm m = 2 := by {
  by_contra h_none
  push Not at h_none
  have h_bd := postAnchor_twoFree_exp_chernoff_cap vanEckNthTerm N_0 A W G b hb
    (vanEck_isPostAnchorTwoFree N_0 A h_none hA) hP0
  omega
}

end R03Sub03
