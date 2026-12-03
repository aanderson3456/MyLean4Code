/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 04.09 — Real-Disk Geometric Quotient Squeeze (`(1 - r^d)/(1 - r) ≥ 1 + r + r^2`).
Dividing `isVanEckFrom_abel_disk_identity` by `1 - r` on `r ∈ (0, 1)` yields `revCutwidthPoly`,
lower-bounded on `2`-free windows by `H_1(r) + (1 + r + r^2) ∑_{d ≥ 3} H_d(r)` (`r → 1⁻` limit).
-/
import Roads.Road04_SpectralMirskyNewman

namespace R04Sub09

/-- **Real-Disk Geometric Quotient Squeeze**: for `r ∈ (0, 1)` and `d ≥ 3`, `(1 - r^d) / (1 - r)`
equals `∑_{j < d} r^j`, is at least `1 + r + r^2`, and is strictly larger when `4 ≤ d`. -/
theorem geom_quotient_ge_quadratic {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {d : ℕ} (hd : 3 ≤ d) :
    (1 - r ^ d) / (1 - r) = ∑ j ∈ Finset.range d, r ^ j ∧
      1 + r + r ^ 2 ≤ (1 - r ^ d) / (1 - r) ∧
      (4 ≤ d → 1 + r + r ^ 2 < (1 - r ^ d) / (1 - r)) := by {
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr.2)
  have h_quot : (1 - r ^ d) / (1 - r) = ∑ j ∈ Finset.range d, r ^ j := by {
    rw [← geom_sum_mul_neg r d, mul_div_cancel_right₀ _ h1r_ne]
  }
  have h_split := (Finset.sum_range_add_sum_Ico (fun j => r ^ j) hd).symm
  have h_r3 : ∑ j ∈ Finset.range 3, r ^ j = 1 + r + r ^ 2 := by {
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  }
  have h_rem_nn : 0 ≤ ∑ j ∈ Finset.Ico 3 d, r ^ j :=
    Finset.sum_nonneg (fun j _ => pow_nonneg hr.1.le j)
  refine ⟨h_quot, by { linarith }, fun hd4 => ?_⟩
  have h_pos3 : 0 < r ^ 3 := pow_pos hr.1 3
  have h_le_sum : r ^ 3 ≤ ∑ j ∈ Finset.Ico 3 d, r ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg hr.1.le j) (Finset.mem_Ico.mpr ⟨le_rfl, hd4⟩)
  linarith
}

/-- Real reversed-time fiber generating polynomial `H_d(r) = ∑_{m ∈ F_d} r ^ (N - 1 - m)`. -/
noncomputable def realAbelGapPoly (g : ℕ → ℕ) (A N d : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ fromGapFiber g A N d, r ^ (N - 1 - m)

/-- Real reversed-time boundary defect `L(r) - Z(r) - P(r)` on `[A, N)`. -/
noncomputable def realAbelRHS (g : ℕ → ℕ) (A N : ℕ) (r : ℝ) : ℝ :=
  ∑ p ∈ fromLastIdx g A N, r ^ (N - 1 - p) -
    ∑ m ∈ fromZeroIdx g A N, r ^ (N - 1 - m) -
    ∑ p ∈ fromPreAnchorIdx g A N, r ^ (N - 1 - p)

/-- Reversed active-cutwidth polynomial `Q_rev(r) = ∑_{k < N - 1} α(k) * r ^ (N - 2 - k)`. -/
noncomputable def revCutwidthPoly (g : ℕ → ℕ) (A N : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N - 1), (fromActiveCutwidth g A N k : ℝ) * r ^ (N - 2 - k)

/-- Active-link reversed-time expansion of `revCutwidthPoly g A N r`. -/
lemma revCutwidthPoly_eq_sum_posIdx_geom (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (r : ℝ) :
    revCutwidthPoly g A N r =
      ∑ m ∈ fromPosIdx g A N, (∑ j ∈ Finset.range (g (m + 1)), r ^ j) * r ^ (N - 1 - m) := by {
  unfold revCutwidthPoly fromActiveCutwidth
  have h_card : ∀ k ∈ Finset.range (N - 1),
      (((fromPosIdx g A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m)).card : ℝ) *
        r ^ (N - 2 - k) =
      ∑ m ∈ fromPosIdx g A N, if m - g (m + 1) ≤ k ∧ k < m then r ^ (N - 2 - k) else 0 :=
    fun k _ => by { rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] }
  rw [Finset.sum_congr rfl h_card, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  have h_set : (Finset.range (N - 1)).filter (fun k => m - g (m + 1) ≤ k ∧ k < m) =
      Finset.Ico (m - g (m + 1)) m := by {
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  }
  have h_sub : m - (m - g (m + 1)) = g (m + 1) := by { omega }
  rw [← Finset.sum_filter, h_set, Finset.sum_Ico_eq_sum_range, h_sub,
    ← Finset.sum_range_reflect, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt := Finset.mem_range.mp hj
  have hexp : N - 2 - (m - g (m + 1) + (g (m + 1) - 1 - j)) = j + (N - 1 - m) := by { omega }
  rw [hexp, pow_add]
}

/-- **Exact Fiber Expansion & `r = 1` Evaluation of `revCutwidthPoly`**. -/
theorem revCutwidthPoly_eq_sum_geom_fiber (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (r : ℝ) :
    revCutwidthPoly g A N r =
        ∑ d ∈ Finset.Icc 1 N, (∑ j ∈ Finset.range d, r ^ j) * realAbelGapPoly g A N d r ∧
      revCutwidthPoly g A N 1 = ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ) := by {
  refine ⟨?_, ?_⟩
  · unfold realAbelGapPoly
    rw [revCutwidthPoly_eq_sum_posIdx_geom g M_0 A N h_rec hA r,
      fromPosIdx_eq_biUnion_fromGapFiber g M_0 A N h_rec hA,
      Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 1 N : Set ℕ))]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m hm => by { rw [(Finset.mem_filter.mp hm).2] })
  · rw [revCutwidthPoly_eq_sum_posIdx_geom g M_0 A N h_rec hA 1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hz0 : ∑ m ∈ fromZeroIdx g A N, (g (m + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero (fun m hm => by { exact_mod_cast (Finset.mem_filter.mp hm).2 })
    rw [← sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (g (m + 1) : ℝ)), hz0, add_zero]
}

/-- **Divided Real-Disk Abel Identity**: dividing `isVanEckFrom_abel_disk_identity` by `1 - r` on
`r ∈ (0, 1)` equates `realAbelRHS g A N r / (1 - r)` to `revCutwidthPoly g A N r`. -/
theorem isVanEckFrom_divided_abel_disk_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    revCutwidthPoly g A N r = realAbelRHS g A N r / (1 - r) ∧
      revCutwidthPoly g A N r =
        ∑ d ∈ Finset.Icc 1 N, ((1 - r ^ d) / (1 - r)) * realAbelGapPoly g A N d r := by {
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr.2)
  have h_abel_c := isVanEckFrom_abel_disk_identity g M_0 A N h_rec hA (r : ℂ)
  have h_abel_r : ∑ d ∈ Finset.Icc 1 N, (1 - r ^ d) * realAbelGapPoly g A N d r =
      realAbelRHS g A N r := by {
    apply Complex.ofReal_inj.mp
    unfold realAbelGapPoly realAbelRHS
    unfold fromAbelLHS fromAbelRHS fromAbelGapPoly at h_abel_c
    push_cast
    exact h_abel_c
  }
  have h_geom_eq : revCutwidthPoly g A N r =
      ∑ d ∈ Finset.Icc 1 N, ((1 - r ^ d) / (1 - r)) * realAbelGapPoly g A N d r := by {
    rw [(revCutwidthPoly_eq_sum_geom_fiber g M_0 A N h_rec hA r).1]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← geom_sum_mul_neg r d, mul_div_cancel_right₀ _ h1r_ne]
  }
  refine ⟨h_geom_eq.trans ?_, h_geom_eq⟩
  rw [← h_abel_r, Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by { ring })
}

/-- Reindexing `∑_{d ∈ [3, N]} H_d(r)` into a single sum over `{m ∈ [A, N) | 3 ≤ g(m + 1)}`. -/
lemma sum_Icc_three_realAbelGapPoly_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (r : ℝ) :
    ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r =
      ∑ m ∈ (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1)), r ^ (N - 1 - m) := by {
  unfold realAbelGapPoly
  rw [← Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 3 N : Set ℕ))]
  refine congrArg (fun S => ∑ m ∈ S, r ^ (N - 1 - m)) ?_
  ext m
  simp only [fromGapFiber, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨d, ⟨hd3, _⟩, ⟨hAm, hmN⟩, hgd⟩
    exact ⟨⟨hAm, hmN⟩, by { omega }⟩
  · rintro ⟨⟨hAm, hmN⟩, hge3⟩
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    exact ⟨g (m + 1), ⟨hge3, by { omega }⟩, ⟨hAm, hmN⟩, rfl⟩
}

/-- **Sharp `2`-Free Real-Disk Reversed Cutwidth Squeeze**: on every `2`-free window `[A, N)` and
`r ∈ (0, 1)`, `H_1(r) + (1 + r + r^2) * ∑_{d ≥ 3} H_d(r)` lower-bounds `revCutwidthPoly g A N r`
and `realAbelRHS g A N r / (1 - r)`. -/
theorem isVanEckFrom_two_free_revCutwidth_squeeze (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    realAbelGapPoly g A N 1 r +
        (1 + r + r ^ 2) * ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r ≤
      revCutwidthPoly g A N r ∧
      realAbelGapPoly g A N 1 r +
        (1 + r + r ^ 2) * ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r ≤
      realAbelRHS g A N r / (1 - r) := by {
  have h_div := isVanEckFrom_divided_abel_disk_identity g M_0 A N h_rec hA hr
  suffices h_le : realAbelGapPoly g A N 1 r +
      (1 + r + r ^ 2) * ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r ≤
      revCutwidthPoly g A N r by { exact ⟨h_le, h_le.trans_eq h_div.1⟩ }
  have hp := fromPosIdx_two_free_partition g A N h_no2
  rw [revCutwidthPoly_eq_sum_posIdx_geom g M_0 A N h_rec hA r, hp.1, Finset.sum_union hp.2,
    sum_Icc_three_realAbelGapPoly_eq g M_0 A N h_rec hA r, Finset.mul_sum]
  have h1 : realAbelGapPoly g A N 1 r =
      ∑ m ∈ fromGapFiber g A N 1, (∑ j ∈ Finset.range (g (m + 1)), r ^ j) * r ^ (N - 1 - m) :=
    Finset.sum_congr rfl (fun m hm => by {
      rw [(Finset.mem_filter.mp hm).2, Finset.sum_range_one, pow_zero, one_mul]
    })
  have h3 : ∑ m ∈ (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1)),
        (1 + r + r ^ 2) * r ^ (N - 1 - m) ≤
      ∑ m ∈ (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1)),
        (∑ j ∈ Finset.range (g (m + 1)), r ^ j) * r ^ (N - 1 - m) := by {
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hgq := geom_quotient_ge_quadratic hr (Finset.mem_filter.mp hm).2
    rw [← hgq.1]
    exact mul_le_mul_of_nonneg_right hgq.2.1 (pow_nonneg hr.1.le _)
  }
  linarith
}

/-- **Real Abel–Tauberian Left-Limit (`r → 1⁻`)**: `realAbelRHS g A N r / (1 - r)` converges to
`∑_{m ∈ [A, N)} g(m + 1)` as `r → 1⁻`. -/
theorem tendsto_abelRHS_div_one_sub_nhdsLT (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    Filter.Tendsto (fun r => realAbelRHS g A N r / (1 - r))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ))) := by {
  have h_cont : Continuous (revCutwidthPoly g A N) := by {
    unfold revCutwidthPoly
    fun_prop
  }
  have h_tend_rev : Filter.Tendsto (revCutwidthPoly g A N)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ))) := by {
    rw [← (revCutwidthPoly_eq_sum_geom_fiber g M_0 A N h_rec hA 1).2]
    exact (h_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  }
  refine h_tend_rev.congr' ?_
  exact Filter.eventually_of_mem (Ioo_mem_nhdsLT (by { norm_num } : (0 : ℝ) < 1))
    (fun r hr => (isVanEckFrom_divided_abel_disk_identity g M_0 A N h_rec hA hr).1)
}

/-- **Left-Limit `r → 1⁻` Recovery of `L_1 + 3 * L_{≥ 3} ≤ ∑ g`**: passing to `r → 1⁻` in
`isVanEckFrom_two_free_revCutwidth_squeeze` recovers the combinatorial gap-sum lower bound. -/
theorem two_free_gap_sum_lower_bound_via_left_limit (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    Filter.Tendsto
        (fun r => realAbelGapPoly g A N 1 r +
          (1 + r + r ^ 2) * ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (((fromGapFiber g A N 1).card : ℝ) +
          3 * (((Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))).card : ℝ))) ∧
      (fromGapFiber g A N 1).card +
        3 * ((Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))).card ≤
      ∑ m ∈ Finset.Ico A N, g (m + 1) := by {
  let lhsFn : ℝ → ℝ := fun r => realAbelGapPoly g A N 1 r +
    (1 + r + r ^ 2) * ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r
  have h_cont : Continuous lhsFn := by {
    unfold lhsFn realAbelGapPoly
    fun_prop
  }
  have h_tend_lhs : Filter.Tendsto lhsFn (nhdsWithin 1 (Set.Iio 1)) (nhds (lhsFn 1)) :=
    (h_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have h_val1 : lhsFn 1 = ((fromGapFiber g A N 1).card : ℝ) +
      3 * (((Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))).card : ℝ) := by {
    change realAbelGapPoly g A N 1 1 +
        (1 + 1 + 1 ^ 2) * ∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d 1 = _
    rw [sum_Icc_three_realAbelGapPoly_eq g M_0 A N h_rec hA 1]
    unfold realAbelGapPoly
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  }
  rw [h_val1] at h_tend_lhs
  have h_tend_rhs := tendsto_abelRHS_div_one_sub_nhdsLT g M_0 A N h_rec hA
  have h_ev_le : lhsFn ≤ᶠ[nhdsWithin 1 (Set.Iio 1)] (fun r => realAbelRHS g A N r / (1 - r)) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by { norm_num } : (0 : ℝ) < 1))
      (fun r hr => (isVanEckFrom_two_free_revCutwidth_squeeze g M_0 A N h_rec hA h_no2 hr).2)
  exact ⟨h_tend_lhs, by { exact_mod_cast le_of_tendsto_of_tendsto h_tend_lhs h_tend_rhs h_ev_le }⟩
}

/-- **Full-Window Real-Disk Geometric Deficit**: eliminating `∑_{d ≥ 3} H_d(r)` on a `2`-free
window `[A, N)` bounds `(1 + r + r^2)` times the full window geometric sum on `r ∈ (0, 1)`. -/
theorem isVanEckFrom_two_free_window_geom_deficit (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (1 + r + r ^ 2) * (∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m)) ≤
      realAbelRHS g A N r / (1 - r) + (r + r ^ 2) * realAbelGapPoly g A N 1 r +
        (1 + r + r ^ 2) * ∑ m ∈ fromZeroIdx g A N, r ^ (N - 1 - m) := by {
  have h_sq := (isVanEckFrom_two_free_revCutwidth_squeeze g M_0 A N h_rec hA h_no2 hr).2
  have hp := fromPosIdx_two_free_partition g A N h_no2
  rw [← sum_fromPosIdx_add_fromZeroIdx g A N (fun m => r ^ (N - 1 - m)),
    hp.1, Finset.sum_union hp.2, ← sum_Icc_three_realAbelGapPoly_eq g M_0 A N h_rec hA r]
  change (1 + r + r ^ 2) * (realAbelGapPoly g A N 1 r +
    (∑ d ∈ Finset.Icc 3 N, realAbelGapPoly g A N d r) +
    ∑ m ∈ fromZeroIdx g A N, r ^ (N - 1 - m)) ≤ _
  nlinarith
}

/-- **Real-Disk Quotient Excess Criterion for `InfiniteTwos`**: violations of the `2`-free
full-window geometric deficit bound on arbitrarily late windows force `InfiniteTwos`. -/
theorem infinite_twos_of_real_disk_quotient_excess
    (h_exc : ∀ K : ℕ, ∃ A N : ℕ, ∃ r ∈ Set.Ioo (0 : ℝ) 1, K ≤ A ∧
      realAbelRHS vanEckNthTerm A N r / (1 - r) +
          (r + r ^ 2) * realAbelGapPoly vanEckNthTerm A N 1 r +
          (1 + r + r ^ 2) * ∑ m ∈ fromZeroIdx vanEckNthTerm A N, r ^ (N - 1 - m) <
        (1 + r + r ^ 2) * (∑ m ∈ Finset.Ico A N, r ^ (N - 1 - m))) :
    InfiniteTwos := by {
  intro K
  rcases h_exc K with ⟨A, N, r, hr, hKA, h_gt⟩
  by_contra h_none
  push Not at h_none
  have h_no2 : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) ≠ 2 :=
    fun m hm => h_none (m + 1) (Nat.lt_succ_of_le (hKA.trans (Finset.mem_Ico.mp hm).1))
  have h_le := isVanEckFrom_two_free_window_geom_deficit vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) h_no2 hr
  linarith
}

end R04Sub09
