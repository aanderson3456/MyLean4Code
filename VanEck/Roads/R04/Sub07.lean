/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 04.07 — Single-Fiber `L^2` Energy & Self-Shift Autocorrelation (`∑ ‖(1-ζ^{-jd}) F_d‖^2`).
Proves single-fiber Parseval, self-shift autocorrelation, Wiener–Khinchin cosine mode, `2*M`
non-vanishing (`d ≥ 1`), 3-rung equal-step AP echo, and `2`-free `3`-fiber zero-cancellation.
-/
import Roads.Road04_SpectralMirskyNewman
import Roads.Road02_SwapEchoDynamics

namespace R04Sub07

/-- **Single-Fiber Discrete `L^2` Parseval Identity**: `∑_{j<M} ‖F_d(ζ^j)‖^2 = M * |F_d|`. -/
theorem fromGapPoly_discrete_parseval_exact (g : ℕ → ℕ) (A N d M : ℕ) {ζ : ℂ}
    (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
      (M : ℝ) * ((fromGapFiber g A N d).card : ℝ) := by {
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hFd : fromGapFiber g A N d ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    have hid : ∀ j ∈ Finset.range M, ‖fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
        ‖∑ k ∈ Finset.range N,
          (if k ∈ fromGapFiber g A N d then (1 : ℂ) else 0) * (ζ ^ j) ^ k‖ ^ 2 := fun j _ => by {
      unfold fromGapPoly
      rw [← sum_ite_mem_range_eq (fromGapFiber g A N d) hFd]
      exact congrArg (‖·‖ ^ 2)
        (Finset.sum_congr rfl (fun _ _ => by { simp only [ite_mul, one_mul, zero_mul] }))
    }
    have hind : ∀ k ∈ Finset.range N, ‖(if k ∈ fromGapFiber g A N d then (1 : ℂ) else 0)‖ ^ 2 =
        if k ∈ fromGapFiber g A N d then (1 : ℝ) else 0 := fun k _ =>
      (apply_ite (fun w : ℂ => ‖w‖ ^ 2) (k ∈ fromGapFiber g A N d) 1 0).trans (by { simp })
    rw [Finset.sum_congr rfl hid, discrete_parseval_sum_range hM hNM hζ,
      Finset.sum_congr rfl hind, sum_ite_mem_range_eq (fromGapFiber g A N d) hFd]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
}

/-- General `ℓ^2` norm squared of `1_S - 1_T` over `Finset.range N` with arbitrary overlap. -/
lemma sum_norm_sq_ite_sub_eq {S T : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N)
    (hT : T ⊆ Finset.range N) : ∑ k ∈ Finset.range N,
      ‖(((if k ∈ S then (1 : ℤ) else 0) - (if k ∈ T then 1 else 0) : ℤ) : ℂ)‖ ^ 2 =
        (S.card : ℝ) + (T.card : ℝ) - 2 * ((S ∩ T).card : ℝ) := by {
  have hn : ∀ k ∈ Finset.range N,
      ‖(((if k ∈ S then (1 : ℤ) else 0) - (if k ∈ T then 1 else 0) : ℤ) : ℂ)‖ ^ 2 =
        (if k ∈ S \ T then (1 : ℝ) else 0) + (if k ∈ T \ S then 1 else 0) := fun k _ => by {
    rw [Complex.norm_intCast, sq_abs]
    simpa only [Int.cast_pow] using
      (congrArg (Int.cast (R := ℝ)) (ite_sub_ite_sq_eq S T k)).trans
        (by { simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] })
  }
  rw [Finset.sum_congr rfl hn, Finset.sum_add_distrib,
    sum_ite_mem_range_eq (S \ T) (Finset.sdiff_subset.trans hS),
    sum_ite_mem_range_eq (T \ S) (Finset.sdiff_subset.trans hT)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc1 : ((S \ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) :=
    by { exact_mod_cast Finset.card_sdiff_add_card_inter S T }
  have hc2 : ((T \ S).card : ℝ) + ((T ∩ S).card : ℝ) = (T.card : ℝ) :=
    by { exact_mod_cast Finset.card_sdiff_add_card_inter T S }
  rw [Finset.inter_comm] at hc2
  linarith
}

/-- Range inclusion, injectivity, cardinality, and overlap of `(fromGapFiber).image (· - d)`. -/
lemma fromGapFiber_shift_spec (g : ℕ → ℕ) (A N d : ℕ) (hle : ∀ m ∈ fromGapFiber g A N d, d ≤ m) :
    fromGapFiber g A N d ⊆ Finset.range N ∧
      (fromGapFiber g A N d).image (fun m => m - d) ⊆ Finset.range N ∧
      Set.InjOn (fun m => m - d) (fromGapFiber g A N d) ∧
      ((fromGapFiber g A N d).image (fun m => m - d)).card = (fromGapFiber g A N d).card ∧
      (fromGapFiber g A N d ∩ (fromGapFiber g A N d).image (fun m => m - d)).card =
        ((fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)).card := by {
  have hFd : fromGapFiber g A N d ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  have hFds : (fromGapFiber g A N d).image (fun m => m - d) ⊆ Finset.range N := fun p hp => by {
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le m d) (Finset.mem_range.mp (hFd hm)))
  }
  have hinj : Set.InjOn (fun m => m - d) (fromGapFiber g A N d) := fun m1 hm1 m2 hm2 heq =>
    (Nat.sub_add_cancel (hle m1 hm1)).symm.trans
      ((congrArg (· + d) heq).trans (Nat.sub_add_cancel (hle m2 hm2)))
  have hinter : fromGapFiber g A N d ∩ (fromGapFiber g A N d).image (fun m => m - d) =
      ((fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)).image (· - d) := by {
    ext p
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hp, m, hm, hmp⟩ => ⟨m, ⟨hm, hmp ▸ hp⟩, hmp⟩,
      fun ⟨m, ⟨hm, hp⟩, hmp⟩ => ⟨hmp ▸ hp, m, hm, hmp⟩⟩
  }
  exact ⟨hFd, hFds, hinj, Finset.card_image_of_injOn hinj,
    hinter ▸ Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))⟩
}

/-- Degree `< N` indicator-difference expansion of `(1 - z⁻¹ ^ d) * fromGapPoly g A N d z`. -/
lemma one_sub_inv_pow_mul_fromGapPoly_eq (g : ℕ → ℕ) (A N d : ℕ)
    (hle : ∀ m ∈ fromGapFiber g A N d, d ≤ m) (z : ℂ) (hz : z ≠ 0) :
    (1 - z⁻¹ ^ d) * fromGapPoly g A N d z = ∑ k ∈ Finset.range N,
      (((if k ∈ fromGapFiber g A N d then (1 : ℤ) else 0) -
        (if k ∈ (fromGapFiber g A N d).image (· - d) then 1 else 0) : ℤ) : ℂ) * z ^ k := by {
  have hsp := fromGapFiber_shift_spec g A N d hle
  unfold fromGapPoly
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun m hm =>
      zpow_diff_eq_one_sub_inv_pow_curr z hz (hle m hm)), Finset.sum_sub_distrib,
    ← Finset.sum_image hsp.2.2.1, ← sum_ite_mem_range_eq _ hsp.1,
    ← sum_ite_mem_range_eq _ hsp.2.1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by {
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, ite_mul, one_mul, zero_mul]
  })
}

/-- **Single-Fiber Difference-Weighted `L^2` & Self-Shift Autocorrelation Identity**. -/
theorem isVanEckFrom_fromGapPoly_diff_parseval_exact (g : ℕ → ℕ) (M_0 A N d M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ d) * fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
      2 * (M : ℝ) * (((fromGapFiber g A N d).card : ℝ) -
        (((fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)).card : ℝ)) := by {
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hle : ∀ m ∈ fromGapFiber g A N d, d ≤ m := fun m hm =>
      (Finset.mem_filter.mp hm).2 ▸ isVanEckFrom_succ_le g M_0 m h_rec
        (hA.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
    have hsp := fromGapFiber_shift_spec g A N d hle
    have hid : ∀ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ d) * fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
        ‖∑ k ∈ Finset.range N, (((if k ∈ fromGapFiber g A N d then (1 : ℤ) else 0) -
          (if k ∈ (fromGapFiber g A N d).image (· - d) then 1 else 0) : ℤ) : ℂ) *
            (ζ ^ j) ^ k‖ ^ 2 := fun j _ => by {
      have hjM : (ζ ^ j) ^ M = 1 := by { rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow] }
      rw [one_sub_inv_pow_mul_fromGapPoly_eq g A N d hle (ζ ^ j) (ne_zero_of_pow_eq_one_pos hM hjM)]
    }
    rw [Finset.sum_congr rfl hid, discrete_parseval_sum_range hM hNM hζ,
      sum_norm_sq_ite_sub_eq hsp.1 hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2]
    ring
}

/-- **Wiener–Khinchin Cosine Autocorrelation & Zero-Cancellation Criterion**. -/
theorem isVanEckFrom_wiener_khinchin_fiber_autocorrelation (g : ℕ → ℕ) (M_0 A N d M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ((ζ ^ j) ^ d).re * ‖fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
        (M : ℝ) * (((fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)).card : ℝ)
      ∧ (∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ d) * fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
          2 * (M : ℝ) * ((fromGapFiber g A N d).card : ℝ) ↔
        (fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d) = ∅) := by {
  have hp1 := fromGapPoly_discrete_parseval_exact g A N d M hNM hζ
  have hp2 := isVanEckFrom_fromGapPoly_diff_parseval_exact g M_0 A N d M h_rec hA hNM hζ
  have hζ_ne : ζ ≠ 0 := ne_zero_of_pow_eq_one_pos hM hζ.pow_eq_one
  have hζ_inv : ζ⁻¹ = starRingEnd ℂ ζ := mul_left_cancel₀ hζ_ne
    ((mul_inv_cancel₀ hζ_ne).trans (primRoot_mul_conj_eq_one hM hζ).symm)
  have h_pt : ∀ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ d) * fromGapPoly g A N d (ζ ^ j)‖ ^ 2 =
      2 * ‖fromGapPoly g A N d (ζ ^ j)‖ ^ 2 -
        2 * (((ζ ^ j) ^ d).re * ‖fromGapPoly g A N d (ζ ^ j)‖ ^ 2) := fun j _ => by {
    let u := (ζ ^ j) ^ d
    have hu_inv : (ζ ^ j)⁻¹ ^ d = starRingEnd ℂ u := by {
      rw [← inv_pow, hζ_inv, ← map_pow, ← map_pow]
    }
    have hu1 : u.re * u.re + u.im * u.im = 1 := by {
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_pow, norm_pow,
        hζ.norm'_eq_one (by { omega }), one_pow, one_pow, one_pow]
    }
    have hnsq : ‖1 - starRingEnd ℂ u‖ ^ 2 = 2 - 2 * u.re := by {
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re,
        Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
      linarith
    }
    rw [norm_mul, mul_pow, hu_inv, hnsq]
    ring
  }
  rw [Finset.sum_congr rfl h_pt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hp1] at hp2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by { exact_mod_cast hM }
  refine ⟨by { linarith }, ?_⟩
  rw [isVanEckFrom_fromGapPoly_diff_parseval_exact g M_0 A N d M h_rec hA hNM hζ]
  exact ⟨fun heq => Finset.card_eq_zero.mp (Nat.cast_eq_zero (R := ℝ).mp (by { nlinarith })),
    fun hemp => by { rw [hemp, Finset.card_empty, Nat.cast_zero, sub_zero] }⟩
}

/-- **Strict Spectral Non-Vanishing of Non-Empty Gap Fibers (`d ≥ 1`)**. -/
theorem isVanEckFrom_fiber_energy_ge_two_mul_of_nonempty (g : ℕ → ℕ) (M_0 A N d M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hd : 1 ≤ d) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) (hne : (fromGapFiber g A N d).Nonempty) :
    ((fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)).card + 1 ≤
        (fromGapFiber g A N d).card ∧ 2 * (M : ℝ) ≤
      ∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ d) * fromGapPoly g A N d (ζ ^ j)‖ ^ 2 := by {
  let m0 := (fromGapFiber g A N d).min' hne
  have hm0 : m0 ∈ fromGapFiber g A N d := Finset.min'_mem _ hne
  have hd_le : d ≤ m0 := (Finset.mem_filter.mp hm0).2 ▸ isVanEckFrom_succ_le g M_0 m0 h_rec
    (hA.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hm0).1).1)
  have hsub : (fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d) ⊆
      (fromGapFiber g A N d).erase m0 := fun m hm => Finset.mem_erase.mpr
    ⟨fun heq => absurd (Finset.min'_le _ (m0 - d) (heq ▸ (Finset.mem_filter.mp hm).2))
      (by { omega }), (Finset.mem_filter.mp hm).1⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hm0)
  have hpos : 1 ≤ (fromGapFiber g A N d).card := Finset.card_pos.mpr hne
  have h1 : ((fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)).card + 1 ≤
      (fromGapFiber g A N d).card := by { omega }
  refine ⟨h1, ?_⟩
  rw [isVanEckFrom_fromGapPoly_diff_parseval_exact g M_0 A N d M h_rec hA hNM hζ]
  have hcast : (((fromGapFiber g A N d).filter
      (fun m => m - d ∈ fromGapFiber g A N d)).card : ℝ) + 1 ≤ ((fromGapFiber g A N d).card : ℝ) :=
    by { exact_mod_cast h1 }
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith
}

/-- **3-Rung Equal-Step AP & Consecutive-Stutter Structure of `d`-Spaced Gap-Repeats**. -/
theorem isVanEckFrom_self_shift_repeat_structure (g : ℕ → ℕ) (M_0 A N d m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hd : 1 ≤ d)
    (hm : m ∈ (fromGapFiber g A N d).filter (fun m => m - d ∈ fromGapFiber g A N d)) :
    g (m + 1 - d) = d ∧ g (m + 1) = d ∧ 2 * d ≤ m ∧ g (m - 2 * d) = g m ∧ g (m - d) = g m ∧
      1 ≤ g (m + 2) ∧ g (m + 2) ≤ d ∧
      ((∀ k, m - d < k → k < m → k ∉ fromGapFiber g A N d) → g (m + 2) = d ∧ g (m + 3) = 1) := by {
  rcases Finset.mem_filter.mp hm with ⟨hmf1, hmf2⟩
  rcases Finset.mem_filter.mp hmf1 with ⟨hi1, hv1⟩
  rcases Finset.mem_filter.mp hmf2 with ⟨hi2, hv2⟩
  have _ := Finset.mem_Ico.mp hi1
  have _ := Finset.mem_Ico.mp hi2
  have hl1 := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) (by { omega })
  have hl2 := isVanEckFrom_pos_link g M_0 (m - d) h_rec (by { omega }) (by { omega })
  have hg_md : g (m + 1 - d) = d := (congrArg g (by { omega } : m + 1 - d = m - d + 1)).trans hv2
  have hg_1 : g (m - d) = g m := (congrArg g (by { omega } : m - d = m - g (m + 1))).trans hl1.2.1
  have hg_2 : g (m - 2 * d) = g m :=
    (congrArg g (by { omega } : m - 2 * d = m - d - g (m - d + 1))).trans (hl2.2.1.trans hg_1)
  have hg2_eq : g ((m + 1) + 1) = g (m + 2) := congrArg g (by { omega })
  have hseen : 0 < g ((m + 1) + 1) := (isVanEckFrom_pos_iff_seen g M_0 (m + 1) h_rec
    (by { omega })).mpr ⟨m + 1 - d, by { omega }, hg_md.trans hv1.symm⟩
  have hl_next := isVanEckFrom_pos_link g M_0 (m + 1) h_rec (by { omega }) hseen
  have hle_d : g (m + 2) ≤ d := by_contra fun hgt =>
    hl_next.2.2 (m + 1 - d) (by { omega }) (by { omega }) (hg_md.trans hv1.symm)
  refine ⟨hg_md, hv1, by { omega }, hg_2, hg_1, by { omega }, hle_d, fun hno => ?_⟩
  have h_gap := isVanEckFrom_eq_gap_of_consec g M_0 (m + 1 - d) (m + 1) h_rec (by { omega })
    (by { omega }) (hg_md.trans hv1.symm) (fun j hj1 hj2 hj_eq => hno (j - 1) (by { omega })
      (by { omega }) (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
        (congrArg g (by { omega } : j - 1 + 1 = j)).trans (hj_eq.trans hv1)⟩))
  have hd2 : g (m + 2) = d := hg2_eq.symm.trans (h_gap.trans (by { omega }))
  exact ⟨hd2, (congrArg g (by { omega } : m + 3 = (m + 1) + 2)).trans
    (isVanEckFrom_consec_eq_emits_one g M_0 (m + 1) h_rec (by { omega }) (hv1.trans hd2.symm))⟩
}

/-- **Exact `3`-Fiber Zero-Cancellation Law on `2`-Free `(3, 3)`-Stutter-Free Windows**. -/
theorem isVanEckFrom_two_free_three_fiber_parseval_exact (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 2) ≠ 2)
    (h_no33 : ∀ j, A + 3 ≤ j → j ≤ N → ¬ (g j = 3 ∧ g (j + 1) = 3)) :
    (fromGapFiber g A N 3).filter (fun m => m - 3 ∈ fromGapFiber g A N 3) = ∅ ∧
      ∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ 3) * fromGapPoly g A N 3 (ζ ^ j)‖ ^ 2 =
        2 * (M : ℝ) * ((fromGapFiber g A N 3).card : ℝ) := by {
  have hemp : (fromGapFiber g A N 3).filter (fun m => m - 3 ∈ fromGapFiber g A N 3) = ∅ := by {
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun m hm => ?_)
    have hst := isVanEckFrom_self_shift_repeat_structure g M_0 A N 3 m h_rec hA (by { omega }) hm
    have hmf := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    have _ := Finset.mem_Ico.mp hmf.1
    have _ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).2).1
    have hne2 : g (m + 2) ≠ 2 := h_no2 m hmf.1
    rcases (by { omega } : g (m + 2) = 1 ∨ g (m + 2) = 3) with h1 | h3
    · have hgm := (isVanEckFrom_eq_one_iff_consec_eq g M_0 m h_rec (by { omega })).mp h1
      exact h_no33 m (by { omega }) (by { omega }) ⟨hgm.trans hmf.2, hmf.2⟩
    · exact h_no33 (m + 1) (by { omega }) (by { omega }) ⟨hmf.2, h3⟩
  }
  refine ⟨hemp, ?_⟩
  rw [isVanEckFrom_fromGapPoly_diff_parseval_exact g M_0 A N 3 M h_rec hA hNM hζ, hemp,
    Finset.card_empty, Nat.cast_zero, sub_zero]
}

/-- **Global `vanEckNthTerm` Single-Fiber `L^2` Energy & Self-Shift Autocorrelation Master**. -/
theorem vanEck_single_fiber_parseval_and_autocorrelation (A N d M : ℕ) {ζ : ℂ}
    (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromGapPoly vanEckNthTerm A N d (ζ ^ j)‖ ^ 2 =
        (M : ℝ) * ((fromGapFiber vanEckNthTerm A N d).card : ℝ) ∧
      ∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ d) * fromGapPoly vanEckNthTerm A N d (ζ ^ j)‖ ^ 2 =
        2 * (M : ℝ) * (((fromGapFiber vanEckNthTerm A N d).card : ℝ) -
          (((fromGapFiber vanEckNthTerm A N d).filter
            (fun m => m - d ∈ fromGapFiber vanEckNthTerm A N d)).card : ℝ)) := by {
  exact ⟨fromGapPoly_discrete_parseval_exact vanEckNthTerm A N d M hNM hζ,
    isVanEckFrom_fromGapPoly_diff_parseval_exact vanEckNthTerm 0 A N d M
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hNM hζ⟩
}

end R04Sub07
