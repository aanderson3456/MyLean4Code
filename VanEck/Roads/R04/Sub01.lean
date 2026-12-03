/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 04.01 — Primitive 6th-Root (`z^2 - z + 1 = 0`) Mod-6 Spectral Sieve & Missing-`2` Skew.

Specializes the windowed cyclotomic Mirsky–Newman sieve of Road 04 to `M = 6` at the canonical
primitive sixth root `primSixthRoot = (1 + i √3) / 2` (`z^2 - z + 1 = 0`, `z^6 = 1`, `‖z‖ = 1`),
simplifies `1 - z^(6 - r)` for `r = 1..5`, shows `6 ∣ d` vanishes while `2`-freeness restricts
`r = 2` to `d ≥ 8`, bounds mod-6 circulation, and proves the mod-6 `InfiniteTwos` criterion.
-/
import Roads.Road04_SpectralMirskyNewman

namespace R04Sub01

/-- Canonical primitive sixth root of unity `(1 + i √3) / 2`, satisfying `z^2 - z + 1 = 0`. -/
noncomputable def primSixthRoot : ℂ :=
  (1 + Complex.I * Real.sqrt 3) / 2

/-- Net boundary return-chain circulation into residue class `s` modulo `6` on `[A, N)`. -/
def fromModSixCirculation (g : ℕ → ℕ) (A N s : ℕ) : ℤ :=
  (((fromLastIdx g A N).filter (fun p => p % 6 = s)).card : ℤ) -
    (((fromZeroIdx g A N).filter (fun m => m % 6 = s)).card : ℤ) -
    (((fromPreAnchorIdx g A N).filter (fun p => p % 6 = s)).card : ℤ)

/-- Power reductions `z^3 = -1`, `z^4 = -z`, `z^5 = 1 - z`, and `z^6 = 1` from `z^2 - z + 1 = 0`. -/
lemma cyclotomic_six_powers {z : ℂ} (hz : z ^ 2 - z + 1 = 0) :
    z ^ 3 = -1 ∧ z ^ 4 = -z ∧ z ^ 5 = 1 - z ∧ z ^ 6 = 1 := by {
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (z + 1) * hz
  · linear_combination (z ^ 2 + z) * hz
  · linear_combination (z ^ 3 + z ^ 2 - 1) * hz
  · linear_combination (z ^ 4 + z ^ 3 - z - 1) * hz
}

/-- Every complex root of `z^2 - z + 1 = 0` is a primitive 6th root of unity with unit norm. -/
lemma isPrimitiveRoot_six_of_cyclotomic {z : ℂ} (hz : z ^ 2 - z + 1 = 0) :
    IsPrimitiveRoot z 6 ∧ ‖z‖ = 1 := by {
  rcases cyclotomic_six_powers hz with ⟨hz3, hz4, hz5, hz6⟩
  have hprim : IsPrimitiveRoot z 6 := by {
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hz6, fun l hl => ?_⟩
    have hmod : z ^ (l % 6) = 1 := (pow_mod_eq_of_pow_eq_one z 6 l hz6).trans hl
    have hlt : l % 6 < 6 := Nat.mod_lt l (by { omega })
    interval_cases hrem : l % 6
    · exact Nat.dvd_of_mod_eq_zero hrem
    · rw [pow_one] at hmod
      rw [hmod] at hz
      norm_num at hz
    · have hzm1 : z = -1 := by { linear_combination hz3 - z * hmod }
      rw [hzm1] at hz
      norm_num at hz
    · rw [hz3] at hmod
      norm_num at hmod
    · rw [neg_eq_iff_eq_neg.mp (hz4.symm.trans hmod)] at hz
      norm_num at hz
    · rw [sub_eq_self.mp (hz5.symm.trans hmod)] at hz
      norm_num at hz
  }
  exact ⟨hprim, hprim.norm'_eq_one (by { omega })⟩
}

/-- **Algebraic & Metric Specification of `primSixthRoot`**: satisfies `z^2 - z + 1 = 0`,
`z^6 = 1`, `‖z‖ = 1`, `conj z = 1 - z`, and `IsPrimitiveRoot z 6`. -/
theorem primSixthRoot_spec :
    primSixthRoot ^ 2 - primSixthRoot + 1 = 0 ∧ primSixthRoot ^ 6 = 1 ∧ ‖primSixthRoot‖ = 1 ∧
      starRingEnd ℂ primSixthRoot = 1 - primSixthRoot ∧ IsPrimitiveRoot primSixthRoot 6 := by {
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by {
    exact_mod_cast Real.sq_sqrt (by { norm_num } : (0 : ℝ) ≤ 3)
  }
  have hcyc : primSixthRoot ^ 2 - primSixthRoot + 1 = 0 := by {
    have hring : primSixthRoot ^ 2 - primSixthRoot + 1 =
        (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by {
      unfold primSixthRoot
      ring
    }
    rw [hring, Complex.I_sq, hsq3]
    norm_num
  }
  have hconj : starRingEnd ℂ primSixthRoot = 1 - primSixthRoot := by {
    unfold primSixthRoot
    simp only [map_div₀, map_add, map_one, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  }
  rcases cyclotomic_six_powers hcyc with ⟨_, _, _, hz6⟩
  rcases isPrimitiveRoot_six_of_cyclotomic hcyc with ⟨hprim, hnorm⟩
  exact ⟨hcyc, hz6, hnorm, hconj, hprim⟩
}

/-- **Exact Mod-6 Cyclotomic Residue Weights**: for any `z` with `z^2 - z + 1 = 0`, the five
non-zero residue factors `1 - z^(6 - r)` (`r = 1..5`) simplify to `z, 1 + z, 2, 2 - z, 1 - z`. -/
theorem cyclotomic_six_residue_weights {z : ℂ} (hz : z ^ 2 - z + 1 = 0) :
    1 - z ^ (6 - 1) = z ∧ 1 - z ^ (6 - 2) = 1 + z ∧ 1 - z ^ (6 - 3) = 2 ∧
      1 - z ^ (6 - 4) = 2 - z ∧ 1 - z ^ (6 - 5) = 1 - z := by {
  rcases cyclotomic_six_powers hz with ⟨hz3, hz4, hz5, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 1 - z ^ 5 = z
    rw [hz5, sub_sub_cancel]
  · change 1 - z ^ 4 = 1 + z
    rw [hz4, sub_neg_eq_add]
  · change 1 - z ^ 3 = 2
    rw [hz3]
    norm_num
  · change 1 - z ^ 2 = 2 - z
    linear_combination -hz
  · change 1 - z ^ 1 = 1 - z
    rw [pow_one]
}

/-- **Exact Euclidean Norms of Mod-6 Residue Weights at `primSixthRoot`**: the five non-zero
classes `r = 1..5` carry norms `1, √3, 2, √3, 1`. -/
theorem primSixthRoot_residue_weight_norms :
    ‖1 - primSixthRoot ^ (6 - 1)‖ = 1 ∧ ‖1 - primSixthRoot ^ (6 - 2)‖ = Real.sqrt 3 ∧
      ‖1 - primSixthRoot ^ (6 - 3)‖ = 2 ∧ ‖1 - primSixthRoot ^ (6 - 4)‖ = Real.sqrt 3 ∧
      ‖1 - primSixthRoot ^ (6 - 5)‖ = 1 := by {
  rcases primSixthRoot_spec with ⟨hcyc, _, hnorm, hconj, _⟩
  rcases cyclotomic_six_residue_weights hcyc with ⟨hw1, hw2, hw3, hw4, hw5⟩
  rw [hw1, hw2, hw3, hw4, hw5]
  have h_mul : (1 + primSixthRoot) * starRingEnd ℂ (1 + primSixthRoot) = 3 := by {
    rw [map_add, map_one, hconj]
    linear_combination -hcyc
  }
  have h_sq : ‖1 + primSixthRoot‖ ^ 2 = (Real.sqrt 3) ^ 2 := by {
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h_mul
    have h3 : ‖1 + primSixthRoot‖ ^ 2 = 3 := by { exact_mod_cast h_mul }
    rw [h3, Real.sq_sqrt (by { norm_num } : (0 : ℝ) ≤ 3)]
  }
  have hn2 : ‖1 + primSixthRoot‖ = Real.sqrt 3 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).mp h_sq
  have hn4 : ‖2 - primSixthRoot‖ = Real.sqrt 3 := by {
    rw [(by { ring } : 2 - primSixthRoot = 1 + (1 - primSixthRoot)), ← hconj,
      ← map_one (starRingEnd ℂ), ← map_add, Complex.norm_conj, hn2]
  }
  have hn5 : ‖1 - primSixthRoot‖ = 1 := by { rw [← hconj, Complex.norm_conj, hnorm] }
  exact ⟨hnorm, hn2, by { norm_num }, hn4, hn5⟩
}

/-- **Vanishing of `6 ∣ d` Gaps**: at any root of `z^2 - z + 1 = 0`, every gap fiber divisible
by `6` has spectral contribution `0`, and the `0 mod 6` return-link sum vanishes identically. -/
theorem cyclotomic_six_dvd_vanishes (g : ℕ → ℕ) (M_0 A N d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hd : 6 ∣ d)
    {z : ℂ} (hz : z ^ 2 - z + 1 = 0) :
    (1 - z⁻¹ ^ d) * fromGapPoly g A N d z = 0 ∧
      ∑ m ∈ fromModGapFiber g A N 6 0, (z ^ m - z ^ (m - g (m + 1))) = 0 := by {
  have hz6 : z ^ 6 = 1 := (cyclotomic_six_powers hz).2.2.2
  have hz_ne : z ≠ 0 := ne_zero_of_pow_eq_one_pos (by { omega } : 1 ≤ 6) hz6
  refine ⟨?_, Finset.sum_eq_zero (fun m hm => ?_)⟩
  · rw [inv_pow_eq_of_pow_eq_one (by { omega } : 1 ≤ 6) hz6 (by { omega } : 0 < 6)
      (Nat.mod_eq_zero_of_dvd hd), if_pos rfl, sub_self, zero_mul]
  · have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
    rw [← zpow_diff_eq_one_sub_inv_pow_curr z hz_ne (isVanEckFrom_succ_le g M_0 m h_rec
      (by { omega })), inv_pow_eq_of_pow_eq_one (by { omega } : 1 ≤ 6) hz6 (by { omega } : 0 < 6)
      hmf.2, if_pos rfl, sub_self, zero_mul]
}

/-- **Mod-6 Primitive 6th-Root Spectral Sieve**: at any root of `z^2 - z + 1 = 0`, multiples of `6`
annihilate and `fromSpectralRHS` decomposes across `r = 1..5` with weights `z, 1+z, 2, 2-z, 1-z`. -/
theorem isVanEckFrom_sixth_root_mod_six_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz : z ^ 2 - z + 1 = 0) :
    z * fromModGapPoly g A N 6 1 z + (1 + z) * fromModGapPoly g A N 6 2 z +
        2 * fromModGapPoly g A N 6 3 z + (2 - z) * fromModGapPoly g A N 6 4 z +
        (1 - z) * fromModGapPoly g A N 6 5 z =
      fromSpectralRHS g A N z := by {
  have h_cyc := isVanEckFrom_cyclotomic_mod_identity g M_0 A N 6 h_rec hA (by { omega }) z
    (cyclotomic_six_powers hz).2.2.2
  have h_ico : Finset.Ico 1 6 = insert 1 (insert 2 (insert 3 (insert 4 {5}))) := by { decide }
  rw [h_ico, Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_singleton] at h_cyc
  rcases cyclotomic_six_residue_weights hz with ⟨hw1, hw2, hw3, hw4, hw5⟩
  rw [← h_cyc, hw1, hw2, hw3, hw4, hw5]
  ring
}

/-- **Mod-6 Missing-`2` Skew (`r = 2 → d ≥ 8`) & Circulation Norm Bound**: on a `2`-free window
`[A, N)`, `fromModGapFiber g A N 6 2` contains only gaps `d ≥ 8`, and the weighted 5-class sum at
`primSixthRoot` has norm at most `2 * #seenValues`. -/
theorem two_free_sixth_root_mod_six_skew (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    fromModGapFiber g A N 6 2 =
        (Finset.Ico A N).filter (fun m => 8 ≤ g (m + 1) ∧ g (m + 1) % 6 = 2) ∧
      ‖primSixthRoot * fromModGapPoly g A N 6 1 primSixthRoot +
          (1 + primSixthRoot) * fromModGapPoly g A N 6 2 primSixthRoot +
          2 * fromModGapPoly g A N 6 3 primSixthRoot +
          (2 - primSixthRoot) * fromModGapPoly g A N 6 4 primSixthRoot +
          (1 - primSixthRoot) * fromModGapPoly g A N 6 5 primSixthRoot‖ ≤
        2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  rcases primSixthRoot_spec with ⟨hcyc, _, hnorm, _, _⟩
  refine ⟨?_, ?_⟩
  · ext m
    simp only [fromModGapFiber, fromPosIdx, Finset.mem_filter]
    constructor
    · intro hm
      have hne2 := h_no2 m hm.1.1
      have hpos := hm.1.2
      exact ⟨hm.1.1, by { omega }, hm.2⟩
    · rintro ⟨hm_ico, hge8, hmod⟩
      exact ⟨⟨hm_ico, by { omega }⟩, hmod⟩
  · rw [isVanEckFrom_sixth_root_mod_six_identity g M_0 A N h_rec hA primSixthRoot hcyc]
    exact fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA primSixthRoot (le_of_eq hnorm)
}

/-- **Mod-6 Boundary Residue Circulation DFT & Sharp `5 / 3` Bound**: for `s < 6`, `6` times
`fromModSixCirculation` equals the 5-root nontrivial DFT over `j = 1..5`, bounding its magnitude
by both `1/6` of the nontrivial 6th-root `L^1` spectral sum and `(5 / 3) * #seenValues`. -/
theorem mod_six_circulation_dft_and_bounds (g : ℕ → ℕ) (M_0 A N s : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hs : s < 6) :
    (6 : ℂ) * (fromModSixCirculation g A N s : ℂ) =
        ∑ j ∈ Finset.Ico 1 6,
          (starRingEnd ℂ (primSixthRoot ^ j)) ^ s * fromSpectralLHS g A N (primSixthRoot ^ j) ∧
      6 * |(fromModSixCirculation g A N s : ℝ)| ≤
        ∑ j ∈ Finset.Ico 1 6, ‖fromSpectralLHS g A N (primSixthRoot ^ j)‖ ∧
      3 * |(fromModSixCirculation g A N s : ℝ)| ≤ 5 * (((Finset.Ico A N).image g).card : ℝ) := by {
  rcases primSixthRoot_spec with ⟨_, _, hnorm, _, hprim⟩
  have hdft := dft_spectralLHS_eq_mod_residue_balance g M_0 A N 6 s h_rec hA hs hprim
  have hj0 : (starRingEnd ℂ (primSixthRoot ^ 0)) ^ s *
      fromSpectralLHS g A N (primSixthRoot ^ 0) = 0 := by {
    rw [pow_zero]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun d _ => ?_))
    rw [inv_one, one_pow, sub_self, zero_mul]
  }
  rw [(by { decide } : Finset.range 6 = insert 0 (Finset.Ico 1 6)),
    Finset.sum_insert (by { decide }), hj0, zero_add] at hdft
  have heq : (6 : ℂ) * (fromModSixCirculation g A N s : ℂ) = ∑ j ∈ Finset.Ico 1 6,
      (starRingEnd ℂ (primSixthRoot ^ j)) ^ s * fromSpectralLHS g A N (primSixthRoot ^ j) := by {
    unfold fromModSixCirculation
    push_cast
    exact hdft.symm
  }
  have hl1 : 6 * |(fromModSixCirculation g A N s : ℝ)| ≤
      ∑ j ∈ Finset.Ico 1 6, ‖fromSpectralLHS g A N (primSixthRoot ^ j)‖ := by {
    rw [← Complex.norm_intCast, ← (by { norm_num } : ‖(6 : ℂ)‖ = 6), ← norm_mul, heq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul, norm_pow, Complex.norm_conj, norm_pow, hnorm, one_pow, one_pow, one_mul]
  }
  have heach : ∑ j ∈ Finset.Ico 1 6, ‖fromSpectralLHS g A N (primSixthRoot ^ j)‖ ≤
      ∑ _j ∈ Finset.Ico 1 6, 2 * (((Finset.Ico A N).image g).card : ℝ) :=
    Finset.sum_le_sum (fun j _ => isVanEckFrom_spectral_norm_le_two_mul_seen g M_0 A N
      h_rec hA _ (by { rw [norm_pow, hnorm, one_pow] }))
  rw [Finset.sum_const, (by { decide } : (Finset.Ico 1 6).card = 5), nsmul_eq_mul] at heach
  push_cast at heach
  exact ⟨heq, hl1, by { linarith [hl1, heach] }⟩
}

/-- **Primitive 6th-Root (`M = 6`) Missing-`2` Skew Criterion for `InfiniteTwos`**: if arbitrarily
late windows `[A, N)` violate the `2 * #seenValues` mod-6 norm bound when `2 mod 6` gaps are
restricted to `d ≥ 8` (`6 ∣ d` deleted), then `vanEckNthTerm` hits `2` infinitely often. -/
theorem infinite_twos_of_sixth_root_mod_six_excess
    (h_hex : ∀ K : ℕ, ∃ A N : ℕ, K ≤ A ∧
      2 * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ) <
        ‖primSixthRoot * fromModGapPoly vanEckNthTerm A N 6 1 primSixthRoot +
          (1 + primSixthRoot) * (∑ m ∈ (Finset.Ico A N).filter
              (fun m => 8 ≤ vanEckNthTerm (m + 1) ∧ vanEckNthTerm (m + 1) % 6 = 2),
            primSixthRoot ^ m) +
          2 * fromModGapPoly vanEckNthTerm A N 6 3 primSixthRoot +
          (2 - primSixthRoot) * fromModGapPoly vanEckNthTerm A N 6 4 primSixthRoot +
          (1 - primSixthRoot) * fromModGapPoly vanEckNthTerm A N 6 5 primSixthRoot‖) :
    InfiniteTwos := by {
  intro K
  rcases h_hex K with ⟨A, N, hKA, h_gt⟩
  by_contra h_none
  push Not at h_none
  have h_no2 : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) ≠ 2 := by {
    intro m hm
    have hmi := Finset.mem_Ico.mp hm
    exact h_none (m + 1) (by { omega })
  }
  have h_skew := two_free_sixth_root_mod_six_skew vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) h_no2
  have h_g2 : fromModGapPoly vanEckNthTerm A N 6 2 primSixthRoot =
      ∑ m ∈ (Finset.Ico A N).filter
        (fun m => 8 ≤ vanEckNthTerm (m + 1) ∧ vanEckNthTerm (m + 1) % 6 = 2),
        primSixthRoot ^ m := congrArg (fun S => ∑ m ∈ S, primSixthRoot ^ m) h_skew.1
  rw [← h_g2] at h_gt
  linarith [h_skew.2]
}

end R04Sub01
