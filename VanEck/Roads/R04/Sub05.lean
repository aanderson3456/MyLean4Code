/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 04 / Sub-Road 05 — Unit-Circle Destructive Interference Between `d = 1` and `d ≥ 3` Fibers.
-/
import Roads.Road04_SpectralMirskyNewman

namespace R04Sub05

/-- Spectral `d = 1` component `A_1(z) = (1 - z⁻¹) * F_1(z)` on `[A, N)`. -/
noncomputable def fromGapOneSpectral (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) : ℂ :=
  (1 - z⁻¹) * fromGapPoly g A N 1 z

/-- Aggregate spectral `d ≥ 3` component `B_{≥3}(z) = ∑_{d ∈ [3, N]} (1 - z⁻ᵈ) * F_d(z)`. -/
noncomputable def fromGapGeThreeSpectral (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 3 N, (1 - z⁻¹ ^ d) * fromGapPoly g A N d z

/-- Window indices `m ∈ [A, N)` whose emitted gap satisfies `3 ≤ g (m + 1)`. -/
def fromGapGeThreeIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))

/-- Discrete real inner product between `A_1` and `B_{≥3}` across `M`-th roots of unity. -/
noncomputable def fromFiberCrossInner (g : ℕ → ℕ) (A N M : ℕ) (ζ : ℂ) : ℝ :=
  ∑ j ∈ Finset.range M,
    (fromGapOneSpectral g A N (ζ ^ j) * starRingEnd ℂ (fromGapGeThreeSpectral g A N (ζ ^ j))).re

/-- **Two-Free Spectral Split**: on `[A, N)`, `fromSpectralLHS = A_1 + B_{≥3}` when `2`-free. -/
theorem fromSpectralLHS_eq_gapOne_add_gapGeThree_of_two_free (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (z : ℂ) :
    fromSpectralLHS g A N z = fromGapOneSpectral g A N z + fromGapGeThreeSpectral g A N z := by {
  rw [← fromDeletedSpectralLHS_eq_of_two_free g A N h_no2 z]
  unfold fromDeletedSpectralLHS fromGapOneSpectral fromGapGeThreeSpectral
  by_cases hN0 : N = 0
  · subst hN0
    simp [fromGapPoly, fromGapFiber]
  · have h_er : (Finset.Icc 1 N).erase 2 = insert 1 (Finset.Icc 3 N) := by {
      ext d
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
      omega
    }
    rw [h_er, Finset.sum_insert (by { simp }), pow_one]
}

/-- Complex polarity identity expanding `‖u + v‖ ^ 2` via `Re (u * conj v)`. -/
lemma norm_add_sq_eq_add_two_re_mul_conj (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re := by {
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring
}

/-- **Exact Root-of-Unity Real Inner-Product Identity**: twice `fromFiberCrossInner` plus
`∑ ‖B_{≥3}‖^2` equals `2 * M * (#Last - #(L∩Z) - |F_1|)` on `2`-free `(1, 1)`-free `[A, N)`. -/
theorem fromFiberCrossInner_identity (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hA1 : 1 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    2 * fromFiberCrossInner g A N M ζ + ∑ j ∈ Finset.range M,
      ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 = 2 * (M : ℝ) * (((fromLastIdx g A N).card : ℝ) -
        ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ) -
        ((fromGapFiber g A N 1).card : ℝ)) := by {
  have h_tot := isVanEckFrom_discrete_parseval_exact g M_0 A N M h_rec hA hM hNM hζ
  have h_one : ∑ j ∈ Finset.range M, ‖fromGapOneSpectral g A N (ζ ^ j)‖ ^ 2 =
      2 * (M : ℝ) * ((fromGapFiber g A N 1).card : ℝ) :=
    fromGapOne_diff_parseval_exact g A N M hA1 h_no11 hM hNM hζ
  have h_exp : ∀ j ∈ Finset.range M, ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
      ‖fromGapOneSpectral g A N (ζ ^ j)‖ ^ 2 + ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 +
        2 * (fromGapOneSpectral g A N (ζ ^ j) *
          starRingEnd ℂ (fromGapGeThreeSpectral g A N (ζ ^ j))).re := fun j _ => by {
    rw [fromSpectralLHS_eq_gapOne_add_gapGeThree_of_two_free g A N h_no2 (ζ ^ j)]
    exact norm_add_sq_eq_add_two_re_mul_conj _ _
  }
  rw [Finset.sum_congr rfl h_exp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h_one] at h_tot
  unfold fromFiberCrossInner
  linarith
}

/-- **Forced Destructive Interference (`|F_1| > #Last`)**: `fromFiberCrossInner` is bounded above
by `-M * (|F_1| - #Last) < 0` and at least one `M`-th root `ζ^j` has negative real correlation. -/
theorem forced_negative_correlation_of_gapOne_gt_last (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hA1 : 1 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (h_gt : (fromLastIdx g A N).card < (fromGapFiber g A N 1).card) :
    fromFiberCrossInner g A N M ζ ≤
        -(M : ℝ) * (((fromGapFiber g A N 1).card : ℝ) - ((fromLastIdx g A N).card : ℝ)) ∧
      fromFiberCrossInner g A N M ζ < 0 ∧ ∃ j ∈ Finset.range M,
        (fromGapOneSpectral g A N (ζ ^ j) * starRingEnd ℂ (fromGapGeThreeSpectral g A N (ζ ^ j))).re
          ≤ ((fromLastIdx g A N).card : ℝ) - ((fromGapFiber g A N 1).card : ℝ) := by {
  have h_id := fromFiberCrossInner_identity g M_0 A N M h_rec hA hA1 h_no2 h_no11 hM hNM hζ
  have h_e3 := Finset.sum_nonneg (s := Finset.range M)
    (fun j _ => sq_nonneg ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖)
  have h_s0 : (0 : ℝ) ≤ ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ) := Nat.cast_nonneg _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by { exact_mod_cast (Nat.pos_of_ne_zero (by { omega })) }
  have h_diff : (0 : ℝ) < ((fromGapFiber g A N 1).card : ℝ) - ((fromLastIdx g A N).card : ℝ) :=
    sub_pos.mpr (by { exact_mod_cast h_gt })
  have h_le : fromFiberCrossInner g A N M ζ ≤
      -(M : ℝ) * (((fromGapFiber g A N 1).card : ℝ) - ((fromLastIdx g A N).card : ℝ)) := by {
    nlinarith
  }
  refine ⟨h_le, by { nlinarith }, ?_⟩
  by_contra h_none
  push Not at h_none
  have h_sum_gt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by { omega })⟩ h_none
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_sum_gt
  unfold fromFiberCrossInner at h_le
  linarith
}

/-- Discrete Cauchy–Schwarz inequality for `fromFiberCrossInner` over `Finset.range M`. -/
lemma fromFiberCrossInner_sq_le_mul_parseval (g : ℕ → ℕ) (A N M : ℕ) (ζ : ℂ) :
    (fromFiberCrossInner g A N M ζ) ^ 2 ≤ (∑ j ∈ Finset.range M,
      ‖fromGapOneSpectral g A N (ζ ^ j)‖ ^ 2) * ∑ j ∈ Finset.range M,
        ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 := by {
  have h_abs : |fromFiberCrossInner g A N M ζ| ≤ ∑ j ∈ Finset.range M,
      ‖fromGapOneSpectral g A N (ζ ^ j)‖ * ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ := by {
    unfold fromFiberCrossInner
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    exact (Complex.abs_re_le_norm _).trans_eq (by { rw [norm_mul, Complex.norm_conj] })
  }
  have h_sq := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
  rw [sq_abs] at h_sq
  exact h_sq.trans (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
    (fun j => ‖fromGapOneSpectral g A N (ζ ^ j)‖) (fun j => ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖))
}

/-- Scalar Cauchy–Schwarz deduction yielding both rational and radical lower bounds on `E3`. -/
lemma polarity_cs_bounds (M F1 D E3 I : ℝ) (hM : 0 < M) (hF1 : 0 ≤ F1) (hD : 0 ≤ D)
    (hDF1 : D ≤ F1) (hE3 : 0 ≤ E3) (hid : 2 * I + E3 = 2 * M * (D - F1))
    (hcs : I ^ 2 ≤ 2 * M * F1 * E3) :
    M * (F1 - D) ^ 2 ≤ 2 * F1 * E3 ∧ 2 * M * (Real.sqrt F1 - Real.sqrt D) ^ 2 ≤ E3 := by {
  refine ⟨le_of_mul_le_mul_left ?_ hM, ?_⟩
  · have h_sq := pow_le_pow_left₀ (mul_nonneg (le_of_lt hM) (by { linarith }))
      (by { linarith } : M * (F1 - D) ≤ -I) 2
    calc M * (M * (F1 - D) ^ 2) = (M * (F1 - D)) ^ 2 := by { ring }
      _ ≤ (-I) ^ 2 := h_sq
      _ = I ^ 2 := by { ring }
      _ ≤ M * (2 * F1 * E3) := by { linarith }
  · have h2M : 0 ≤ 2 * M := by { linarith }
    set a := Real.sqrt (2 * M) * Real.sqrt F1
    set b := Real.sqrt E3
    set c := Real.sqrt (2 * M) * Real.sqrt D
    have ha2 : a ^ 2 = 2 * M * F1 := by { rw [mul_pow, Real.sq_sqrt h2M, Real.sq_sqrt hF1] }
    have hb2 : b ^ 2 = E3 := Real.sq_sqrt hE3
    have hc2 : c ^ 2 = 2 * M * D := by { rw [mul_pow, Real.sq_sqrt h2M, Real.sq_sqrt hD] }
    have hcs_ab : I ^ 2 ≤ (a * b) ^ 2 := by { rwa [mul_pow, ha2, hb2] }
    have hab : 0 ≤ a * b := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
    have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h_ab : -(a * b) ≤ I := by { nlinarith }
    have h_abc : (a - b) ^ 2 ≤ c ^ 2 := by { nlinarith }
    have h_sub : a - c ≤ b := by { nlinarith }
    have hca : c ≤ a := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDF1) (Real.sqrt_nonneg _)
    have h_sq := pow_le_pow_left₀ (by { linarith }) h_sub 2
    have h_lhs : 2 * M * (Real.sqrt F1 - Real.sqrt D) ^ 2 = (a - c) ^ 2 := by {
      rw [← Real.sq_sqrt h2M]
      ring
    }
    linarith
}

/-- **Cauchy–Schwarz Lower Bounds on `∑ ‖B_{≥3}‖^2`**: whenever `|F_1| ≥ #Last - #(L∩Z)`,
`∑ ‖B_{≥3}(ζ^j)‖^2` satisfies both rational and sharp `(√|F_1| - √(#Last - #(L∩Z)))^2` bounds. -/
theorem gapGeThree_parseval_cauchy_schwarz_bounds (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hA1 : 1 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (h_dom : (fromLastIdx g A N).card ≤
      (fromGapFiber g A N 1).card + (fromLastIdx g A N ∩ fromZeroIdx g A N).card) :
    (M : ℝ) * (((fromGapFiber g A N 1).card : ℝ) - (((fromLastIdx g A N).card : ℝ) -
          ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ))) ^ 2 ≤
        2 * ((fromGapFiber g A N 1).card : ℝ) *
          ∑ j ∈ Finset.range M, ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 ∧
      2 * (M : ℝ) * (Real.sqrt ((fromGapFiber g A N 1).card : ℝ) - Real.sqrt
        (((fromLastIdx g A N).card : ℝ) - ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ))) ^ 2
          ≤ ∑ j ∈ Finset.range M, ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 := by {
  have h_id := fromFiberCrossInner_identity g M_0 A N M h_rec hA hA1 h_no2 h_no11 hM hNM hζ
  have h_cs := fromFiberCrossInner_sq_le_mul_parseval g A N M ζ
  have h_one : ∑ j ∈ Finset.range M, ‖fromGapOneSpectral g A N (ζ ^ j)‖ ^ 2 =
      2 * (M : ℝ) * ((fromGapFiber g A N 1).card : ℝ) :=
    fromGapOne_diff_parseval_exact g A N M hA1 h_no11 hM hNM hζ
  rw [h_one] at h_cs
  have h_dom_r : ((fromLastIdx g A N).card : ℝ) ≤ ((fromGapFiber g A N 1).card : ℝ) +
      ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ) := by { exact_mod_cast h_dom }
  exact polarity_cs_bounds (M : ℝ) ((fromGapFiber g A N 1).card : ℝ)
    (((fromLastIdx g A N).card : ℝ) - ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ))
    (∑ j ∈ Finset.range M, ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2)
    (fromFiberCrossInner g A N M ζ) (by { exact_mod_cast (Nat.pos_of_ne_zero (by { omega })) })
    (Nat.cast_nonneg _) (sub_nonneg.mpr (by {
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    })) (by { linarith }) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by { linarith }) h_cs
}

/-- Back-pointer injectivity and degree `< N` indicator form for `fromGapGeThreeSpectral`. -/
lemma fromGapGeThreeSpectral_eq_indicator_poly (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz : z ≠ 0) :
    ((fromGapGeThreeIdx g A N).image (fun m => m - g (m + 1))).card =
        (fromGapGeThreeIdx g A N).card ∧ fromGapGeThreeSpectral g A N z = ∑ k ∈ Finset.range N,
      (((if k ∈ fromGapGeThreeIdx g A N then (1 : ℤ) else 0) -
        (if k ∈ (fromGapGeThreeIdx g A N).image (fun m => m - g (m + 1)) then 1 else 0) : ℤ) : ℂ) *
          z ^ k := by {
  set S3 := fromGapGeThreeIdx g A N
  set S3p := S3.image (fun m => m - g (m + 1))
  have h_inj : Set.InjOn (fun m => m - g (m + 1)) S3 := fun m1 hm1 m2 hm2 =>
    isVanEckFrom_backPtr_inj g M_0 m1 m2 h_rec
      (le_trans hA (Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1).1)
      (le_trans hA (Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1).1)
      (lt_of_lt_of_le (by { decide }) (Finset.mem_filter.mp hm1).2)
      (lt_of_lt_of_le (by { decide }) (Finset.mem_filter.mp hm2).2)
  have hS3 : S3 ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  have hS3p : S3p ⊆ Finset.range N := fun p hp => by {
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp (hS3 hm)))
  }
  refine ⟨Finset.card_image_of_injOn h_inj, ?_⟩
  have h_biu : (Finset.Icc 3 N).biUnion (fromGapFiber g A N) = S3 := by {
    ext m
    simp only [S3, fromGapGeThreeIdx, fromGapFiber, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨_, ⟨hd3, _⟩, hm, _⟩ => ⟨hm, by { omega }⟩, fun ⟨hm, hge3⟩ => ⟨g (m + 1),
      ⟨hge3, le_trans (isVanEckFrom_succ_le g M_0 m h_rec (by { omega })) (le_of_lt hm.2)⟩, hm,
        rfl⟩⟩
  }
  have h_step : ∀ k ∈ Finset.range N, (((if k ∈ S3 then (1 : ℤ) else 0) -
      (if k ∈ S3p then 1 else 0) : ℤ) : ℂ) * z ^ k =
        (if k ∈ S3 then z ^ k else 0) - (if k ∈ S3p then z ^ k else 0) :=
    fun _ _ => by { simp [sub_mul] }
  rw [Finset.sum_congr rfl h_step, Finset.sum_sub_distrib, sum_ite_mem_range_eq _ hS3,
    sum_ite_mem_range_eq _ hS3p, Finset.sum_image h_inj, ← Finset.sum_sub_distrib]
  unfold fromGapGeThreeSpectral fromGapPoly
  rw [← h_biu, Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 3 N : Set ℕ))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [← (Finset.mem_filter.mp hm).2]
  exact zpow_diff_eq_one_sub_inv_pow_curr z hz (isVanEckFrom_succ_le g M_0 m h_rec
    (le_trans hA (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1))
}

/-- **Exact Discrete Parseval Energy of `B_{≥3}`**: over `M`-th roots of unity (`N ≤ M`),
`∑ ‖B_{≥3}(ζ^j)‖^2 = 2 * M * (|S_{≥3}| - |S_{≥3} ∩ S_{≥3}^{prev}|)`. -/
theorem fromGapGeThree_parseval_exact (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 = 2 * (M : ℝ) *
      (((fromGapGeThreeIdx g A N).card : ℝ) - ((fromGapGeThreeIdx g A N ∩
        (fromGapGeThreeIdx g A N).image (fun m => m - g (m + 1))).card : ℝ)) := by {
  set S3 := fromGapGeThreeIdx g A N
  set S3p := S3.image (fun m => m - g (m + 1))
  have hc_inj : S3p.card = S3.card :=
    (fromGapGeThreeSpectral_eq_indicator_poly g M_0 A N h_rec hA 1 one_ne_zero).1
  have h_id : ∀ j ∈ Finset.range M, ‖fromGapGeThreeSpectral g A N (ζ ^ j)‖ ^ 2 =
      ‖∑ k ∈ Finset.range N, (((if k ∈ S3 then (1 : ℤ) else 0) -
        (if k ∈ S3p then 1 else 0) : ℤ) : ℂ) * (ζ ^ j) ^ k‖ ^ 2 := fun j _ => by {
    have hjM : (ζ ^ j) ^ M = 1 := by { rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow] }
    rw [(fromGapGeThreeSpectral_eq_indicator_poly g M_0 A N h_rec hA (ζ ^ j)
      (ne_zero_of_pow_eq_one_pos hM hjM)).2]
  }
  rw [Finset.sum_congr rfl h_id, discrete_parseval_sum_range hM hNM hζ]
  have h_sq : ∀ k ∈ Finset.range N,
      ‖(((if k ∈ S3 then (1 : ℤ) else 0) - (if k ∈ S3p then 1 else 0) : ℤ) : ℂ)‖ ^ 2 =
        (if k ∈ S3 \ S3p then (1 : ℝ) else 0) + (if k ∈ S3p \ S3 then 1 else 0) := fun k _ => by {
    rw [Complex.norm_intCast, sq_abs]
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] using
      congrArg (Int.cast (R := ℝ)) (ite_sub_ite_sq_eq S3 S3p k)
  }
  have hS3 : S3 \ S3p ⊆ Finset.range N := Finset.sdiff_subset.trans (fun m hm =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2)
  have hS3p : S3p \ S3 ⊆ Finset.range N := Finset.sdiff_subset.trans (fun p hp => by {
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2)
  })
  rw [Finset.sum_congr rfl h_sq, Finset.sum_add_distrib, sum_ite_mem_range_eq _ hS3,
    sum_ite_mem_range_eq _ hS3p]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc1 := Finset.card_sdiff_add_card_inter S3 S3p
  have hc2 := Finset.card_sdiff_add_card_inter S3p S3
  rw [Finset.inter_comm] at hc2
  have hr : (((S3 \ S3p).card + (S3p \ S3).card + 2 * (S3 ∩ S3p).card : ℕ) : ℝ) =
      ((2 * S3.card : ℕ) : ℝ) := by { exact_mod_cast (by { omega } :
        (S3 \ S3p).card + (S3p \ S3).card + 2 * (S3 ∩ S3p).card = 2 * S3.card) }
  push_cast at hr
  nlinarith
}

/-- **Frequency-Free Combinatorial Interference Squeeze**: instantiating primitive `(max N 1)`-th
roots of unity yields `(√|F_1| - √(#Last - #(L∩Z)))^2 ≤ |S_{≥3}| - |S_{≥3} ∩ S_{≥3}^{prev}|`. -/
theorem two_free_gapGeThree_sqrt_lower_bound (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hA1 : 1 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_dom : (fromLastIdx g A N).card ≤
      (fromGapFiber g A N 1).card + (fromLastIdx g A N ∩ fromZeroIdx g A N).card) :
    (Real.sqrt ((fromGapFiber g A N 1).card : ℝ) - Real.sqrt (((fromLastIdx g A N).card : ℝ) -
        ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ))) ^ 2 ≤ ((fromGapGeThreeIdx g A N).card :
      ℝ) - ((fromGapGeThreeIdx g A N ∩
        (fromGapGeThreeIdx g A N).image (fun m => m - g (m + 1))).card : ℝ) := by {
  set M := max N 1
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (M : ℕ))) M :=
    root_of_unity_exists M (by { omega })
  have h_cs := (gapGeThree_parseval_cauchy_schwarz_bounds g M_0 A N M h_rec hA hA1 h_no2
    h_no11 (le_max_right N 1) (le_max_left N 1) hζ h_dom).2
  rw [fromGapGeThree_parseval_exact g M_0 A N M h_rec hA (le_max_right N 1)
    (le_max_left N 1) hζ] at h_cs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by { exact_mod_cast (Nat.pos_of_ne_zero (by { omega })) }
  nlinarith
}

end R04Sub05
