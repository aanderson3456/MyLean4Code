/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 04.04: Formal Polynomial `ℤ[X]` Mirsky–Newman Identity & Taylor Moment Extraction. -/
import Roads.Road04_SpectralMirskyNewman

namespace R04Sub04

/-- Formal `ℤ[X]` return-chain difference polynomial `∑_{m ∈ [A, N)} (X^m - X^(m - g(m+1)))`. -/
noncomputable def fromChainDiffPolyZ (g : ℕ → ℕ) (A N : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.Ico A N, (Polynomial.X ^ m - Polynomial.X ^ (m - g (m + 1)))

/-- Formal `ℤ[X]` pre-step anchor polynomial `∑_{m ∈ fromGapFiber g A N d} X^(m - d)`. -/
noncomputable def fromAnchorFiberPolyZ (g : ℕ → ℕ) (A N d : ℕ) : Polynomial ℤ :=
  ∑ m ∈ fromGapFiber g A N d, Polynomial.X ^ (m - d)

/-- Formal `ℤ[X]` boundary polynomial of the return-gap forest on `[A, N)`. -/
noncomputable def fromBoundaryPolyZ (g : ℕ → ℕ) (A N : ℕ) : Polynomial ℤ :=
  (∑ p ∈ fromLastIdx g A N, Polynomial.X ^ p) - (∑ m ∈ fromZeroIdx g A N, Polynomial.X ^ m) -
    (∑ p ∈ fromPreAnchorIdx g A N, Polynomial.X ^ p)

/-- Formal `ℤ[X]` active-cutwidth quotient polynomial `Q(X) = ∑_{k < N} α(k) X^k`. -/
noncomputable def fromCutwidthPolyZ (g : ℕ → ℕ) (A N : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range N, Polynomial.C (fromActiveCutwidth g A N k : ℤ) * Polynomial.X ^ k

/-- **Formal Polynomial `ℤ[X]` Mirsky–Newman Identity** (chain, fiber & `2`-free forms). -/
theorem isVanEckFrom_polyZ_mirsky_newman_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    fromChainDiffPolyZ g A N = fromBoundaryPolyZ g A N ∧
      ∑ d ∈ Finset.Icc 1 N, (Polynomial.X ^ d - 1) * fromAnchorFiberPolyZ g A N d =
        fromBoundaryPolyZ g A N ∧
      ((∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) → fromAnchorFiberPolyZ g A N 2 = 0) := by {
  have h_chain : fromChainDiffPolyZ g A N = fromBoundaryPolyZ g A N :=
    isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => Polynomial.X ^ k)
  refine ⟨h_chain, ?_, fun h_no2 => ?_⟩
  · rw [← h_chain]
    unfold fromChainDiffPolyZ fromAnchorFiberPolyZ
    rw [sum_chain_diff_eq_sum_fromPosIdx g A N (fun k => (Polynomial.X : Polynomial ℤ) ^ k),
      fromPosIdx_eq_biUnion_fromGapFiber g M_0 A N h_rec hA,
      Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 1 N : Set ℕ))]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    have hle : d ≤ m := hmf.2 ▸ isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    rw [hmf.2, sub_mul, one_mul, ← pow_add, Nat.add_sub_of_le hle]
  · unfold fromAnchorFiberPolyZ
    rw [fromGapFiber_two_eq_empty_of_two_free g A N h_no2, Finset.sum_empty]
}

/-- **Universal `ℂ`-Evaluation Lift (`Polynomial.aeval`)** to Road 04's spectral functions. -/
theorem polyZ_aeval_lifts_complex_spectral (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) :
    Polynomial.aeval z (fromBoundaryPolyZ g A N) = fromSpectralRHS g A N z ∧
      Polynomial.aeval z (fromCutwidthPolyZ g A N) = fromCutwidthPoly g A N z ∧
      (z ≠ 0 → Polynomial.aeval z (fromChainDiffPolyZ g A N) = fromSpectralLHS g A N z) := by {
  have hB : Polynomial.aeval z (fromBoundaryPolyZ g A N) = fromSpectralRHS g A N z := by {
    unfold fromBoundaryPolyZ fromSpectralRHS
    simp only [map_sub, map_sum, map_pow, Polynomial.aeval_X]
  }
  refine ⟨hB, ?_, fun hz => ?_⟩
  · unfold fromCutwidthPolyZ fromCutwidthPoly
    simp only [map_sum, map_mul, map_pow, map_natCast, Polynomial.aeval_X]
  · rw [(isVanEckFrom_polyZ_mirsky_newman_identity g M_0 A N h_rec hA).1, hB,
      isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA z hz]
}

/-- Reindexing `fromCutwidthPolyZ` as the sum over all `m ∈ [A, N)` of geometric link intervals. -/
lemma fromCutwidthPolyZ_eq_sum_link_Ico (g : ℕ → ℕ) (A N : ℕ) :
    fromCutwidthPolyZ g A N = ∑ m ∈ Finset.Ico A N,
      ∑ k ∈ Finset.Ico (m - g (m + 1)) m, (Polynomial.X : Polynomial ℤ) ^ k := by {
  unfold fromCutwidthPolyZ fromActiveCutwidth
  have h_card : ∀ k ∈ Finset.range N,
      Polynomial.C (((fromPosIdx g A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m)).card : ℤ) *
          Polynomial.X ^ k = ∑ m ∈ Finset.Ico A N,
        if m - g (m + 1) ≤ k ∧ k < m then (Polynomial.X : Polynomial ℤ) ^ k else 0 := by {
    intro k _
    have h_f : (fromPosIdx g A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m) =
        (Finset.Ico A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m) := by {
      rw [fromPosIdx, Finset.filter_filter]
      exact Finset.filter_congr (fun _ _ => by { omega })
    }
    rw [h_f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, map_natCast]
  }
  rw [Finset.sum_congr rfl h_card, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmN := (Finset.mem_Ico.mp hm).2
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega
}

/-- **Exact `(X - 1)` Factorization, Divisibility & Quotient Uniqueness in `ℤ[X]`**. -/
theorem mul_X_sub_one_fromCutwidthPolyZ_and_dvd (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (Polynomial.X - 1) * fromCutwidthPolyZ g A N = fromChainDiffPolyZ g A N ∧
      (Polynomial.X - 1) * fromCutwidthPolyZ g A N = fromBoundaryPolyZ g A N ∧
      (Polynomial.X - 1 : Polynomial ℤ) ∣ fromBoundaryPolyZ g A N ∧
      (∀ P : Polynomial ℤ, (Polynomial.X - 1) * P = fromBoundaryPolyZ g A N →
        P = fromCutwidthPolyZ g A N) := by {
  have h_tel : ∀ p d : ℕ, (Polynomial.X - 1 : Polynomial ℤ) *
        (∑ j ∈ Finset.range d, Polynomial.X ^ (p + j)) =
      Polynomial.X ^ (p + d) - Polynomial.X ^ p := fun p d => by {
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.add_succ, pow_succ Polynomial.X (p + n)]
      ring
  }
  have h_chain : (Polynomial.X - 1) * fromCutwidthPolyZ g A N = fromChainDiffPolyZ g A N := by {
    rw [fromCutwidthPolyZ_eq_sum_link_Ico, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_Ico_eq_sum_range, h_tel (m - g (m + 1)) (m - (m - g (m + 1))),
      Nat.add_sub_of_le (Nat.sub_le m (g (m + 1)))]
  }
  have h_bnd := h_chain.trans (isVanEckFrom_polyZ_mirsky_newman_identity g M_0 A N h_rec hA).1
  refine ⟨h_chain, h_bnd, ⟨fromCutwidthPolyZ g A N, h_bnd.symm⟩, fun P hP => ?_⟩
  exact mul_left_cancel₀ (by { simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ) })
    (hP.trans h_bnd.symm)
}

/-- Formal Taylor derivative relations `S'(1) = Q(1)` and `S''(1) = 2 Q'(1)` for `(X - 1) Q = S`. -/
lemma polyZ_taylor_derivatives_at_one (Q S : Polynomial ℤ) (h_fac : (Polynomial.X - 1) * Q = S) :
    Polynomial.eval 1 (Polynomial.derivative S) = Polynomial.eval 1 Q ∧
      Polynomial.eval 1 (Polynomial.derivative (Polynomial.derivative S)) =
        2 * Polynomial.eval 1 (Polynomial.derivative Q) := by {
  have hdX1 : Polynomial.derivative (Polynomial.X - 1 : Polynomial ℤ) = 1 := by { simp }
  have hd1 : Polynomial.derivative S = Q + (Polynomial.X - 1) * Polynomial.derivative Q := by {
    rw [← h_fac, Polynomial.derivative_mul, hdX1, one_mul]
  }
  have hd2 : Polynomial.derivative (Polynomial.derivative S) =
      2 * Polynomial.derivative Q + (Polynomial.X - 1) * Polynomial.derivative Q.derivative := by {
    rw [hd1, map_add, Polynomial.derivative_mul, hdX1, one_mul]
    ring
  }
  refine ⟨?_, ?_⟩
  · rw [hd1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul, add_zero]
  · rw [hd2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    ring
}

/-- First and second formal derivatives of `∑_{p ∈ T} X^p` in `ℤ[X]` evaluated at `X = 1`. -/
lemma sum_X_pow_deriv_eval_one (T : Finset ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (∑ p ∈ T, (Polynomial.X : Polynomial ℤ) ^ p)) =
        ∑ p ∈ T, (p : ℤ) ∧
      Polynomial.eval 1 (Polynomial.derivative (Polynomial.derivative
          (∑ p ∈ T, (Polynomial.X : Polynomial ℤ) ^ p))) =
        ∑ p ∈ T, (p : ℤ) * ((p : ℤ) - 1) := by {
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun _ _ => by { simp [Polynomial.derivative_X_pow] })
  · rw [Polynomial.derivative_sum, Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    cases p with
    | zero => simp
    | succ _ =>
      push_cast
      ring
}

/-- **Taylor 1st Moment Extraction at `X = 1`**: `Q(1)` recovers the **1st Return-Forest Law**. -/
theorem fromCutwidthPolyZ_eval_one_recovers_first_moment (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    Polynomial.eval 1 (fromCutwidthPolyZ g A N) =
        ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℤ) ∧
      Polynomial.eval 1 (fromCutwidthPolyZ g A N) = ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) ∧
      ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) = (∑ p ∈ fromLastIdx g A N, (p : ℤ)) -
        (∑ m ∈ fromZeroIdx g A N, (m : ℤ)) - (∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ)) := by {
  have hQ_gap : Polynomial.eval 1 (fromCutwidthPolyZ g A N) =
      ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) := by {
    rw [fromCutwidthPolyZ_eq_sum_link_Ico, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmi := Finset.mem_Ico.mp hm
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    rw [Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.card_Ico]
    omega
  }
  have h_tay := polyZ_taylor_derivatives_at_one (fromCutwidthPolyZ g A N) (fromBoundaryPolyZ g A N)
    (mul_X_sub_one_fromCutwidthPolyZ_and_dvd g M_0 A N h_rec hA).2.1
  refine ⟨?_, hQ_gap, hQ_gap.symm.trans (h_tay.1.symm.trans ?_)⟩
  · unfold fromCutwidthPolyZ
    rw [Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun _ _ => by { simp })
  · unfold fromBoundaryPolyZ
    rw [map_sub, map_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      (sum_X_pow_deriv_eval_one _).1, (sum_X_pow_deriv_eval_one _).1,
      (sum_X_pow_deriv_eval_one _).1]
}

/-- Formal derivative `Q'(1)`: equals `∑ k * α(k)`, half the link moment, and half `S''(1)`. -/
lemma fromCutwidthPolyZ_deriv_eval_one_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    Polynomial.eval 1 (Polynomial.derivative (fromCutwidthPolyZ g A N)) =
        ∑ k ∈ Finset.range N, (k : ℤ) * (fromActiveCutwidth g A N k : ℤ) ∧
      2 * Polynomial.eval 1 (Polynomial.derivative (fromCutwidthPolyZ g A N)) =
        ∑ m ∈ Finset.Ico A N,
          (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2 - (g (m + 1) : ℤ)) ∧
      2 * Polynomial.eval 1 (Polynomial.derivative (fromCutwidthPolyZ g A N)) =
        (∑ p ∈ fromLastIdx g A N, (p : ℤ) * ((p : ℤ) - 1)) -
          (∑ m ∈ fromZeroIdx g A N, (m : ℤ) * ((m : ℤ) - 1)) -
          (∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * ((p : ℤ) - 1)) := by {
  have h_arith : ∀ p d : ℕ, 2 * (∑ j ∈ Finset.range d, ((p + j : ℕ) : ℤ)) =
      2 * (p : ℤ) * (d : ℤ) + (d : ℤ) * ((d : ℤ) - 1) := fun p d => by {
    induction d with
    | zero => simp
    | succ _ ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  }
  have h_tay := polyZ_taylor_derivatives_at_one (fromCutwidthPolyZ g A N) (fromBoundaryPolyZ g A N)
    (mul_X_sub_one_fromCutwidthPolyZ_and_dvd g M_0 A N h_rec hA).2.1
  refine ⟨?_, ?_, h_tay.2.symm.trans ?_⟩
  · unfold fromCutwidthPolyZ
    rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun _ _ => by { simp [Polynomial.derivative_X_pow, mul_comm] })
  · rw [fromCutwidthPolyZ_eq_sum_link_Ico, Polynomial.derivative_sum, Polynomial.eval_finset_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmi := Finset.mem_Ico.mp hm
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    rw [(sum_X_pow_deriv_eval_one (Finset.Ico (m - g (m + 1)) m)).1, Finset.sum_Ico_eq_sum_range,
      h_arith (m - g (m + 1)) (m - (m - g (m + 1))),
      (by { omega } : m - (m - g (m + 1)) = g (m + 1)), Int.ofNat_sub hle]
    ring
  · unfold fromBoundaryPolyZ
    rw [map_sub, map_sub, map_sub, map_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      (sum_X_pow_deriv_eval_one _).2, (sum_X_pow_deriv_eval_one _).2,
      (sum_X_pow_deriv_eval_one _).2]
}

/-- **Taylor 2nd Moment Extraction at `X = 1`**: `2 Q'(1) + Q(1)` recovers **Road 03's Quadratic
Return-Forest Law** (`ℤ` & `ℕ`) and the `ℕ` active-cutwidth moment conservation law. -/
theorem fromCutwidthPolyZ_taylor_recovers_second_moment (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) =
        (∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2) - (∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 2) -
          (∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2) ∧
      2 * ∑ m ∈ Finset.Ico A N, m * g (m + 1) + ∑ m ∈ fromZeroIdx g A N, m ^ 2 +
          ∑ p ∈ fromPreAnchorIdx g A N, p ^ 2 =
        ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 + ∑ p ∈ fromLastIdx g A N, p ^ 2 ∧
      2 * ∑ k ∈ Finset.range N, k * fromActiveCutwidth g A N k + ∑ m ∈ Finset.Ico A N, g (m + 1) +
          ∑ m ∈ fromZeroIdx g A N, m ^ 2 + ∑ p ∈ fromPreAnchorIdx g A N, p ^ 2 =
        ∑ p ∈ fromLastIdx g A N, p ^ 2 := by {
  have h1 := fromCutwidthPolyZ_eval_one_recovers_first_moment g M_0 A N h_rec hA
  have hdQ := fromCutwidthPolyZ_deriv_eval_one_eq g M_0 A N h_rec hA
  have h_sq : ∀ T : Finset ℕ,
      (∑ p ∈ T, (p : ℤ) * ((p : ℤ) - 1)) + (∑ p ∈ T, (p : ℤ)) = ∑ p ∈ T, (p : ℤ) ^ 2 :=
    fun _ => Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl (fun _ _ => by { ring }))
  have h_l : (∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2 -
      (g (m + 1) : ℤ))) + ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) =
      ∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) :=
    Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl (fun _ _ => by { ring }))
  have h_quad : ∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) =
      (∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2) - (∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 2) -
        (∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2) := by {
    linarith [hdQ.2.1, hdQ.2.2, h1.2.2, h_l, h_sq (fromLastIdx g A N), h_sq (fromZeroIdx g A N),
      h_sq (fromPreAnchorIdx g A N)]
  }
  refine ⟨h_quad, ?_, ?_⟩
  · have hq := h_quad
    simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hq
    zify
    linarith
  · zify
    linarith [hdQ.1, hdQ.2.2, h1.2.2, h_sq (fromLastIdx g A N), h_sq (fromZeroIdx g A N),
      h_sq (fromPreAnchorIdx g A N)]
}

end R04Sub04
