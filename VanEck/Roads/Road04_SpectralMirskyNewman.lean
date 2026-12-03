/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 04 — Aperiodic Mirsky–Newman Spectral Sieve, Cyclotomic Roots & Trigonometric Positivity.

This file develops the complex-analytic and discrete-Fourier theory of the return-gap forest
for arbitrary `IsVanEckFrom g M_0` tails on post-cut windows `[A, N)` (`M_0 ≤ A`) as well as
for `vanEckNthTerm`:
1. Windowed Aperiodic Mirsky–Newman Spectral Identity and `2 * #seenValues` unit-circle bound.
2. Cyclotomic root-of-unity sieves (`z^M = 1`), mod-4 Gaussian balance (`z = i`), mod-3
   Eisenstein balance (`z^3 = 1`), and missing-`2` gap skew on `2`-free windows.
3. Exact periodic boundary collapse on `[A + P, A + 2P)` at `P`-th roots of unity.
4. Divided active-cutwidth polynomial `Q(z)` (`(z - 1) Q(z) = S(z)`) and reversed-time Abel
   unit-disk generating identities (`‖w‖ < 1`) with real positivity squeeze (`r ∈ [0, 1)`).
5. Discrete Fourier congruence filters and exact linear-`L^2` Parseval / Fejér identities
   (sharpening the naive `4 * #seen^2` bound to `2 * (#seen - #singletons)`).
6. Sharp `2`-deleted spectral and Parseval excess criteria forcing `InfiniteTwos`.
7. Cutwidth Parseval, exact zero-cancellation `1`-fiber `L^2` energy, and quarter-turn bridges.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom
import MirskyNewman

/-!
## Section 1: Windowed Aperiodic Mirsky–Newman Identity for `IsVanEckFrom`
-/

/-- Windowed gap fiber: indices `m ∈ [A, N)` whose emitted gap `g (m + 1)` equals `d`. -/
def fromGapFiber (g : ℕ → ℕ) (A N d : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => g (m + 1) = d)

/-- Generating polynomial of the windowed gap fiber `d`: `∑_{m ∈ fromGapFiber g A N d} z^m`. -/
noncomputable def fromGapPoly (g : ℕ → ℕ) (A N d : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ fromGapFiber g A N d, z ^ m

/-- Left-hand side of the windowed aperiodic Mirsky–Newman spectral identity on `[A, N)`. -/
noncomputable def fromSpectralLHS (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, (1 - z⁻¹ ^ d) * fromGapPoly g A N d z

/-- Right-hand side (boundary chain endpoints) of the windowed spectral identity on `[A, N)`. -/
noncomputable def fromSpectralRHS (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ fromLastIdx g A N, z ^ p - ∑ m ∈ fromZeroIdx g A N, z ^ m -
    ∑ p ∈ fromPreAnchorIdx g A N, z ^ p

/-- Positive window indices partition into disjoint `fromGapFiber g A N d` over `d ∈ [1, N]`. -/
lemma fromPosIdx_eq_biUnion_fromGapFiber (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    fromPosIdx g A N = (Finset.Icc 1 N).biUnion (fromGapFiber g A N) := by {
  ext m
  simp only [fromPosIdx, fromGapFiber, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hAm, hmN⟩, hpos⟩
    have hle : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    exact ⟨g (m + 1), ⟨by { omega }, by { omega }⟩, ⟨hAm, hmN⟩, rfl⟩
  · rintro ⟨d, ⟨hd1, _⟩, ⟨hAm, hmN⟩, hgd⟩
    exact ⟨⟨hAm, hmN⟩, by { omega }⟩
}

/-- Distinct gap values have disjoint windowed gap fibers. -/
lemma fromGapFiber_pairwiseDisjoint (g : ℕ → ℕ) (A N : ℕ) (S : Set ℕ) :
    Set.PairwiseDisjoint S (fromGapFiber g A N) := by {
  intro d1 _ d2 _ hne
  refine Finset.disjoint_left.mpr (fun m hm1 hm2 => ?_)
  have hv1 : g (m + 1) = d1 := (Finset.mem_filter.mp hm1).2
  have hv2 : g (m + 1) = d2 := (Finset.mem_filter.mp hm2).2
  exact hne (hv1.symm.trans hv2)
}

/-- Algebraic link-factorization `(1 - z⁻ᵈ) * z^m = z^m - z^(m - d)` for `d ≤ m` and `z ≠ 0`. -/
lemma zpow_diff_eq_one_sub_inv_pow_curr (z : ℂ) (hz : z ≠ 0) {m d : ℕ} (h_le : d ≤ m) :
    (1 - z⁻¹ ^ d) * z ^ m = z ^ m - z ^ (m - d) := by {
  have h_split : m = (m - d) + d := (Nat.sub_add_cancel h_le).symm
  have h_pow : z ^ m = z ^ (m - d) * z ^ d := by {
    conv_lhs => rw [h_split]
    exact pow_add z (m - d) d
  }
  have h_inv : z⁻¹ ^ d * z ^ d = 1 := by {
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  }
  calc (1 - z⁻¹ ^ d) * z ^ m
    _ = z ^ m - z ^ (m - d) * (z⁻¹ ^ d * z ^ d) := by {
      rw [h_pow]
      ring
    }
    _ = z ^ m - z ^ (m - d) := by { rw [h_inv, mul_one] }
}

/-- **Windowed Aperiodic Mirsky–Newman Identity**: for every `z ∈ ℂ \ {0}` and `IsVanEckFrom g M_0`
with `M_0 ≤ A`, the `(1 - z⁻ᵈ)`-weighted gap fiber polynomials sum to the frontier minus window
birth minus pre-cut anchor powers. -/
theorem isVanEckFrom_aperiodic_mirsky_newman_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz : z ≠ 0) :
    fromSpectralLHS g A N z = fromSpectralRHS g A N z := by {
  unfold fromSpectralLHS fromSpectralRHS fromGapPoly
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => z ^ k)]
  rw [sum_chain_diff_eq_sum_fromPosIdx g A N (fun k => z ^ k)]
  rw [fromPosIdx_eq_biUnion_fromGapFiber g M_0 A N h_rec hA]
  rw [Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 1 N : Set ℕ))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm_f := Finset.mem_filter.mp hm
  have hm_ico := Finset.mem_Ico.mp hm_f.1
  have h_le : d ≤ m := by {
    rw [← hm_f.2]
    exact isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  }
  rw [hm_f.2]
  exact zpow_diff_eq_one_sub_inv_pow_curr z hz h_le
}

/-- Helper: norm of `∑_{x ∈ S} z^x` on the closed unit disk `‖z‖ ≤ 1` is at most `S.card`. -/
lemma norm_sum_pow_le_card (S : Finset ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ x ∈ S, z ^ x‖ ≤ (S.card : ℝ) := by {
  have h_tri := norm_sum_le S (fun x => z ^ x)
  have h_each : ∑ x ∈ S, ‖z ^ x‖ ≤ ∑ _x ∈ S, (1 : ℝ) := by {
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  }
  have h_const : ∑ _x ∈ S, (1 : ℝ) = (S.card : ℝ) := by {
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  }
  exact (h_tri.trans h_each).trans_eq h_const
}

/-- Triangle inequality on `fromSpectralRHS` for `‖z‖ ≤ 1`: norm is at most `2 * #seenValues`,
using `#fromLastIdx = #fromZeroIdx + #fromPreAnchorIdx`. -/
lemma fromSpectralRHS_norm_le_two_mul_seen (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖fromSpectralRHS g A N z‖ ≤ 2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  unfold fromSpectralRHS
  have h1 := norm_sub_le (∑ p ∈ fromLastIdx g A N, z ^ p - ∑ m ∈ fromZeroIdx g A N, z ^ m)
    (∑ p ∈ fromPreAnchorIdx g A N, z ^ p)
  have h2 := norm_sub_le (∑ p ∈ fromLastIdx g A N, z ^ p) (∑ m ∈ fromZeroIdx g A N, z ^ m)
  have hbL := norm_sum_pow_le_card (fromLastIdx g A N) z hz
  have hbZ := norm_sum_pow_le_card (fromZeroIdx g A N) z hz
  have hbP := norm_sum_pow_le_card (fromPreAnchorIdx g A N) z hz
  have h_card : ((fromLastIdx g A N).card : ℝ) =
      ((fromZeroIdx g A N).card : ℝ) + ((fromPreAnchorIdx g A N).card : ℝ) := by {
    exact_mod_cast isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  }
  have h_img : ((fromLastIdx g A N).card : ℝ) = (((Finset.Ico A N).image g).card : ℝ) := by {
    exact_mod_cast fromLastIdx_card_eq_image_card g A N
  }
  linarith
}

/-- **Windowed Unit-Circle Spectral Defect Bound**: at every `z ∈ ℂ` with `‖z‖ = 1`, the
windowed spectral return-gap sum has norm at most `2 * #((Finset.Ico A N).image g)`. -/
theorem isVanEckFrom_spectral_norm_le_two_mul_seen (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖fromSpectralLHS g A N z‖ ≤ 2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  have hz_ne : z ≠ 0 := by {
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  }
  rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA z hz_ne]
  exact fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA z (le_of_eq hz)
}

/-- In a `2`-free window (`∀ m ∈ [A, N), g (m + 1) ≠ 2`), the `d = 2` fiber is empty. -/
lemma fromGapFiber_two_eq_empty_of_two_free (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    fromGapFiber g A N 2 = ∅ := by {
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  exact h_no2 m hmf.1 hmf.2
}

/-- In a `2`-free window, the `d = 2` fiber polynomial `fromGapPoly g A N 2 z` vanishes. -/
theorem fromGapPoly_two_eq_zero_of_two_free (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (z : ℂ) :
    fromGapPoly g A N 2 z = 0 := by {
  unfold fromGapPoly
  rw [fromGapFiber_two_eq_empty_of_two_free g A N h_no2, Finset.sum_empty]
}

/-- Under `∀ m > N_0, vanEckNthTerm m ≠ 2`, `gapFiber N 2 ⊆ Finset.Icc 1 N_0` and its generating
polynomial `F_2(z)` has norm uniformly bounded by `N_0` on the entire unit disk `‖z‖ ≤ 1`. -/
theorem two_free_gapPoly_two_norm_le (N_0 N : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ n ∈ gapFiber N 2, z ^ (n - 1)‖ ≤ (N_0 : ℝ) := by {
  have h_sub : gapFiber N 2 ⊆ Finset.Icc 1 N_0 := by {
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hni := Finset.mem_Icc.mp hnf.1
    refine Finset.mem_Icc.mpr ⟨hni.1, ?_⟩
    by_contra hgt
    exact h_no_twos n (by { omega }) hnf.2
  }
  have h_tri := norm_sum_le (gapFiber N 2) (fun n => z ^ (n - 1))
  have h_each : ∑ n ∈ gapFiber N 2, ‖z ^ (n - 1)‖ ≤ ∑ _n ∈ gapFiber N 2, (1 : ℝ) := by {
    refine Finset.sum_le_sum (fun n _ => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  }
  have h_card : ((gapFiber N 2).card : ℝ) ≤ (N_0 : ℝ) := by {
    have hc := Finset.card_le_card h_sub
    have hc0 : (Finset.Icc 1 N_0).card = N_0 := by { simp }
    rw [hc0] at hc
    exact_mod_cast hc
  }
  have h_const : ∑ _n ∈ gapFiber N 2, (1 : ℝ) = ((gapFiber N 2).card : ℝ) := by {
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  }
  linarith
}

/-!
## Section 2: Cyclotomic Root-of-Unity Sieves & Missing-`2` Gap Skew
-/

/-- Positive window indices in `[A, N)` whose gap `g (m + 1)` lies in residue class `r` mod `M`. -/
def fromModGapFiber (g : ℕ → ℕ) (A N M r : ℕ) : Finset ℕ :=
  (fromPosIdx g A N).filter (fun m => g (m + 1) % M = r)

/-- Generating polynomial of the congruence-class gap fiber `g (m + 1) % M = r` on `[A, N)`. -/
noncomputable def fromModGapPoly (g : ℕ → ℕ) (A N M r : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ fromModGapFiber g A N M r, z ^ m

/-- Partition of `fromPosIdx g A N` into congruence fibers modulo `M ≥ 1`. -/
lemma fromPosIdx_eq_biUnion_fromModGapFiber (g : ℕ → ℕ) (A N M : ℕ) (hM : 1 ≤ M) :
    fromPosIdx g A N = (Finset.range M).biUnion (fromModGapFiber g A N M) := by {
  ext m
  simp only [fromModGapFiber, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · intro hm
    exact ⟨g (m + 1) % M, Nat.mod_lt _ (by { omega }), hm, rfl⟩
  · rintro ⟨_, _, hm, _⟩
    exact hm
}

/-- Congruence-class gap fibers modulo `M` are pairwise disjoint. -/
lemma fromModGapFiber_pairwiseDisjoint (g : ℕ → ℕ) (A N M : ℕ) (S : Set ℕ) :
    Set.PairwiseDisjoint S (fromModGapFiber g A N M) := by {
  intro r1 _ r2 _ hne
  refine Finset.disjoint_left.mpr (fun m hm1 hm2 => ?_)
  have hv1 := (Finset.mem_filter.mp hm1).2
  have hv2 := (Finset.mem_filter.mp hm2).2
  exact hne (hv1.symm.trans hv2)
}

/-- Any `M`-th root of unity (`M ≥ 1`, `z ^ M = 1`) in `ℂ` is nonzero. -/
lemma ne_zero_of_pow_eq_one_pos {z : ℂ} {M : ℕ} (hM : 1 ≤ M) (hzM : z ^ M = 1) : z ≠ 0 := by {
  intro h0
  rw [h0, zero_pow (by { omega })] at hzM
  exact zero_ne_one hzM
}

/-- At an `M`-th root of unity `z ^ M = 1`, `z⁻¹ ^ d = 1` when `d % M = 0`, and
`z⁻¹ ^ d = z ^ (M - r)` when `d % M = r` (`1 ≤ r < M`). -/
lemma inv_pow_eq_of_pow_eq_one {z : ℂ} {M d r : ℕ} (hM : 1 ≤ M) (hzM : z ^ M = 1)
    (hr : r < M) (hd : d % M = r) :
    z⁻¹ ^ d = if r = 0 then 1 else z ^ (M - r) := by {
  have hz : z ≠ 0 := ne_zero_of_pow_eq_one_pos hM hzM
  have hzd : z ^ d = z ^ r := by {
    rw [← hd]
    exact (pow_mod_eq_of_pow_eq_one z M d hzM).symm
  }
  have hzr_ne : z ^ r ≠ 0 := pow_ne_zero r hz
  have h_lhs : z⁻¹ ^ d * z ^ r = 1 := by {
    rw [← hzd, ← mul_pow, inv_mul_cancel₀ hz, one_pow]
  }
  split_ifs with hr0
  · subst hr0
    rw [pow_zero, mul_one] at h_lhs
    exact h_lhs
  · have h_rhs : z ^ (M - r) * z ^ r = 1 := by {
      rw [← pow_add, Nat.sub_add_cancel (by { omega }), hzM]
    }
    exact mul_right_cancel₀ hzr_ne (h_lhs.trans h_rhs.symm)
}

/-- **Windowed Cyclotomic Mod-`M` Sieve**: at any `z ∈ ℂ` with `z ^ M = 1` (`M ≥ 1`), all gaps
divisible by `M` annihilate and the spectral identity collapses to the `M - 1` nonzero classes. -/
theorem isVanEckFrom_cyclotomic_mod_identity (g : ℕ → ℕ) (M_0 A N M : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (z : ℂ) (hzM : z ^ M = 1) :
    ∑ r ∈ Finset.Ico 1 M, (1 - z ^ (M - r)) * fromModGapPoly g A N M r z =
      fromSpectralRHS g A N z := by {
  have hz : z ≠ 0 := ne_zero_of_pow_eq_one_pos hM hzM
  unfold fromSpectralRHS fromModGapPoly
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => z ^ k)]
  rw [sum_chain_diff_eq_sum_fromPosIdx g A N (fun k => z ^ k)]
  rw [fromPosIdx_eq_biUnion_fromModGapFiber g A N M hM]
  rw [Finset.sum_biUnion (fromModGapFiber_pairwiseDisjoint g A N M (Finset.range M : Set ℕ))]
  have h_split : Finset.range M = insert 0 (Finset.Ico 1 M) := by {
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  }
  rw [h_split, Finset.sum_insert (by { simp })]
  have h_zero_class : ∑ m ∈ fromModGapFiber g A N M 0, (z ^ m - z ^ (m - g (m + 1))) = 0 := by {
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    rw [← zpow_diff_eq_one_sub_inv_pow_curr z hz hle]
    rw [inv_pow_eq_of_pow_eq_one hM hzM (by { omega }) hmf.2, if_pos rfl, sub_self, zero_mul]
  }
  rw [h_zero_class, zero_add]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hri := Finset.mem_Ico.mp hr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  rw [← zpow_diff_eq_one_sub_inv_pow_curr z hz hle]
  rw [inv_pow_eq_of_pow_eq_one hM hzM hri.2 hmf.2, if_neg (by { omega })]
}

/-- **Windowed Odd-Gap Parity Balance (`z = -1`)**: even gaps annihilate, leaving twice the
alternating sum over odd-gap indices equal to `fromSpectralRHS g A N (-1)`. -/
theorem isVanEckFrom_parity_balance_neg_one (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    2 * fromModGapPoly g A N 2 1 (-1) = fromSpectralRHS g A N (-1) := by {
  have h2 : (-1 : ℂ) ^ 2 = 1 := by { norm_num }
  have h_cyc := isVanEckFrom_cyclotomic_mod_identity g M_0 A N 2 h_rec hA (by { omega }) (-1) h2
  have h_ico : Finset.Ico 1 2 = {1} := by { decide }
  rw [h_ico, Finset.sum_singleton] at h_cyc
  have h_coef : (1 - (-1 : ℂ) ^ (2 - 1)) = 2 := by { norm_num }
  rw [h_coef] at h_cyc
  exact h_cyc
}

/-- **Mod-4 Quarter-Turn Balance (`z = Complex.I`)**: gaps divisible by `4` vanish, `2 mod 4`
gaps carry real weight `2`, and odd gaps carry Gaussian weights `1 ± i`. -/
theorem isVanEckFrom_quarter_turn_mod_four_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (1 + Complex.I) * fromModGapPoly g A N 4 1 Complex.I +
        2 * fromModGapPoly g A N 4 2 Complex.I +
        (1 - Complex.I) * fromModGapPoly g A N 4 3 Complex.I =
      fromSpectralRHS g A N Complex.I := by {
  have hI4 : Complex.I ^ 4 = 1 := by {
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by { ring }
      _ = 1 := by {
        rw [Complex.I_sq]
        norm_num
      }
  }
  have h_cyc := isVanEckFrom_cyclotomic_mod_identity g M_0 A N 4 h_rec hA (by { omega })
    Complex.I hI4
  have h_ico : Finset.Ico 1 4 = insert 1 (insert 2 {3}) := by { decide }
  rw [h_ico, Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_singleton] at h_cyc
  have hc1 : 1 - Complex.I ^ (4 - 1) = 1 + Complex.I := by {
    change 1 - Complex.I ^ 2 * Complex.I = 1 + Complex.I
    rw [Complex.I_sq]
    ring
  }
  have hc2 : 1 - Complex.I ^ (4 - 2) = (2 : ℂ) := by {
    change 1 - Complex.I ^ 2 = 2
    rw [Complex.I_sq]
    norm_num
  }
  have hc3 : 1 - Complex.I ^ (4 - 3) = 1 - Complex.I := by { simp }
  rw [hc1, hc2, hc3, ← add_assoc] at h_cyc
  exact h_cyc
}

/-- In a `2`-free window `[A, N)`, every `m ∈ fromModGapFiber g A N 4 2` has `6 ≤ g (m + 1)`. -/
lemma fromModGapFiber_four_two_ge_six_of_two_free (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    ∀ m ∈ fromModGapFiber g A N 4 2, 6 ≤ g (m + 1) := by {
  intro m hm
  have hmf := Finset.mem_filter.mp hm
  have hmp := Finset.mem_filter.mp hmf.1
  have hne2 := h_no2 m hmp.1
  have hpos := hmp.2
  have hmod := hmf.2
  omega
}

/-- **Mod-4 Quarter-Turn Missing-`2` Skew**: in a `2`-free window `[A, N)`, `fromModGapFiber` for
`4, 2` equals `{m ∈ [A, N) | 6 ≤ g(m+1) ∧ g(m+1) % 4 = 2}` and the quarter-turn sum has norm
at most `2 * #seenValues`. -/
theorem two_free_quarter_turn_skew (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    fromModGapFiber g A N 4 2 =
        (Finset.Ico A N).filter (fun m => 6 ≤ g (m + 1) ∧ g (m + 1) % 4 = 2) ∧
      ‖(1 + Complex.I) * fromModGapPoly g A N 4 1 Complex.I +
          2 * fromModGapPoly g A N 4 2 Complex.I +
          (1 - Complex.I) * fromModGapPoly g A N 4 3 Complex.I‖ ≤
        2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  refine ⟨?_, ?_⟩
  · ext m
    simp only [fromModGapFiber, fromPosIdx, Finset.mem_filter]
    constructor
    · intro hm
      have hne2 := h_no2 m hm.1.1
      have hpos := hm.1.2
      have hmod := hm.2
      exact ⟨hm.1.1, by { omega }, hm.2⟩
    · rintro ⟨hm_ico, hge6, hmod⟩
      exact ⟨⟨hm_ico, by { omega }⟩, hmod⟩
  · rw [isVanEckFrom_quarter_turn_mod_four_identity g M_0 A N h_rec hA]
    exact fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA Complex.I
      (le_of_eq Complex.norm_I)
}

/-- **Mod-3 Eisenstein Balance (`z ^ 3 = 1`)**: all multiples of `3` (including `d = 3`!) vanish,
leaving only `1 mod 3` and `2 mod 3` gaps. -/
theorem isVanEckFrom_eisenstein_mod_three_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz3 : z ^ 3 = 1) :
    (1 - z ^ 2) * fromModGapPoly g A N 3 1 z +
        (1 - z) * fromModGapPoly g A N 3 2 z =
      fromSpectralRHS g A N z := by {
  have h_cyc := isVanEckFrom_cyclotomic_mod_identity g M_0 A N 3 h_rec hA (by { omega }) z hz3
  have h_ico : Finset.Ico 1 3 = insert 1 {2} := by { decide }
  rw [h_ico, Finset.sum_insert (by { decide }), Finset.sum_singleton] at h_cyc
  have hc1 : 3 - 1 = 2 := rfl
  have hc2 : 3 - 2 = 1 := rfl
  rw [hc1, hc2, pow_one] at h_cyc
  exact h_cyc
}

/-- The canonical primitive cube root of unity `ω_3 = exp(2πi / 3)`. -/
noncomputable def eisensteinOmega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

/-- `eisensteinOmega` is a primitive `3`rd root of unity with norm `1`. -/
lemma eisensteinOmega_spec : IsPrimitiveRoot eisensteinOmega 3 ∧ ‖eisensteinOmega‖ = 1 := by {
  have hprim : IsPrimitiveRoot eisensteinOmega 3 := root_of_unity_exists 3 (by { omega })
  refine ⟨hprim, ?_⟩
  exact hprim.norm'_eq_one (by { omega })
}

/-- **Mod-3 Eisenstein Missing-`2` & Vanishing-`3` Skew**: in a `2`-free window `[A, N)`, `d = 3`
vanishes and `fromModGapFiber g A N 3 2` contains only gaps `g (m + 1) ≥ 5` (`5, 8, 11, ...`),
with norm at `ω_3` bounded by `2 * #seenValues`. -/
theorem two_free_eisenstein_skew (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    (∀ m ∈ fromModGapFiber g A N 3 2, 5 ≤ g (m + 1)) ∧
      ‖(1 - eisensteinOmega ^ 2) * fromModGapPoly g A N 3 1 eisensteinOmega +
          (1 - eisensteinOmega) * fromModGapPoly g A N 3 2 eisensteinOmega‖ ≤
        2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  refine ⟨?_, ?_⟩
  · intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hmp := Finset.mem_filter.mp hmf.1
    have hne2 := h_no2 m hmp.1
    have hpos := hmp.2
    have hmod := hmf.2
    omega
  · have hsp := eisensteinOmega_spec
    rw [isVanEckFrom_eisenstein_mod_three_identity g M_0 A N h_rec hA eisensteinOmega
      hsp.1.pow_eq_one]
    exact fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA eisensteinOmega
      (le_of_eq hsp.2)
}

/-!
## Section 3: Exact Periodic Boundary Collapse (`[A + P, A + 2 * P)`)
-/

/-- Shift invariance of a `P`-periodic tail `∀ t, g (A + t) = g (A + P + t)` for `x ≥ A`. -/
lemma periodic_shift_eq {g : ℕ → ℕ} {A P x : ℕ}
    (h_per : ∀ t, g (A + t) = g (A + P + t)) (hx : A ≤ x) :
    g (x + P) = g x := by {
  have h1 : x = A + (x - A) := by { omega }
  have h2 : x + P = A + P + (x - A) := by { omega }
  rw [h2, ← h_per (x - A), ← h1]
}

/-- On the second period `[A + P, A + 2 * P)` of a `P`-periodic `IsVanEckFrom` tail, no new births
occur: `fromZeroIdx g (A + P) (A + 2 * P) = ∅`. -/
theorem periodic_window_fromZeroIdx_empty (g : ℕ → ℕ) (M_0 A P : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_per : ∀ t, g (A + t) = g (A + P + t)) :
    fromZeroIdx g (A + P) (A + 2 * P) = ∅ := by {
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp hmf.1
  have hqA : A ≤ m - P := by { omega }
  have hq_lt : m - P < m := by { omega }
  have hq_eq : g (m - P) = g m := by {
    have h_add : m - P + P = m := by { omega }
    have hs := periodic_shift_eq h_per hqA
    rw [h_add] at hs
    exact hs.symm
  }
  have hpos := (isVanEckFrom_pos_iff_seen g M_0 m h_rec (by { omega })).mpr ⟨m - P, hq_lt, hq_eq⟩
  omega
}

/-- Every pre-cut anchor of `[A + P, A + 2 * P)` for a `P`-periodic tail lies in `[A, A + P)`. -/
lemma periodic_preAnchor_ge_cut {g : ℕ → ℕ} {A P q : ℕ}
    (h_per : ∀ t, g (A + t) = g (A + P + t))
    (hq : q ∈ fromPreAnchorIdx g (A + P) (A + 2 * P)) :
    A ≤ q := by {
  have hqf := Finset.mem_filter.mp hq
  rcases hqf.2.2 with ⟨m, hm_ico, hm_eq⟩
  have hmi := Finset.mem_Ico.mp hm_ico
  by_contra hlt
  have hr_ioo : m - P ∈ Finset.Ioo q (A + P) := Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩
  have hr_eq : g (m - P) = g q := by {
    have hs := periodic_shift_eq h_per (show A ≤ m - P by { omega })
    have h_add : m - P + P = m := by { omega }
    rw [h_add] at hs
    exact hs.symm.trans hm_eq
  }
  exact hqf.2.1 (m - P) hr_ioo hr_eq
}

/-- The `+ P` shift bijects `fromPreAnchorIdx g (A + P) (A + 2 * P)` onto
`fromLastIdx g (A + P) (A + 2 * P)` on a `P`-periodic tail. -/
lemma periodic_sum_lastIdx_eq_shift_preAnchor {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ)
    (A P : ℕ) (h_per : ∀ t, g (A + t) = g (A + P + t)) (h : ℕ → M) :
    ∑ p ∈ fromLastIdx g (A + P) (A + 2 * P), h p =
      ∑ q ∈ fromPreAnchorIdx g (A + P) (A + 2 * P), h (q + P) := by {
  symm
  refine Finset.sum_nbij (fun q => q + P) ?_ ?_ ?_ ?_
  · intro q hq
    change q + P ∈ fromLastIdx g (A + P) (A + 2 * P)
    have hqf := Finset.mem_filter.mp hq
    have hq_lt := Finset.mem_range.mp hqf.1
    have hqA := periodic_preAnchor_ge_cut h_per hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, ?_⟩
    intro s hs hs_eq
    have hsi := Finset.mem_Ioo.mp hs
    have hs' : s - P ∈ Finset.Ioo q (A + P) := Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩
    have heq1 := periodic_shift_eq h_per (show A ≤ s - P by { omega })
    have heq2 := periodic_shift_eq h_per hqA
    have h_add : s - P + P = s := by { omega }
    rw [h_add] at heq1
    exact hqf.2.1 (s - P) hs' (heq1.symm.trans (hs_eq.trans heq2))
  · intro q1 _ q2 _ heq
    change q1 + P = q2 + P at heq
    omega
  · intro p hp
    have hpf := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hpi := Finset.mem_Ico.mp hpf.1
    have h_add : p - P + P = p := by { omega }
    have hp_eq := periodic_shift_eq h_per (show A ≤ p - P by { omega })
    rw [h_add] at hp_eq
    refine ⟨p - P, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by { omega }), ?_, ⟨p, hpf.1, hp_eq⟩⟩), h_add⟩
    intro r hr hr_eq
    have hri := Finset.mem_Ioo.mp hr
    have hrP : r + P ∈ Finset.Ioo p (A + 2 * P) :=
      Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩
    have hr_sh := periodic_shift_eq h_per (show A ≤ r by { omega })
    exact hpf.2 (r + P) hrP (hr_sh.trans (hr_eq.trans hp_eq.symm))
  · intro _ _
    rfl
}

/-- **Periodic Spectral Boundary Factorization**: on `[A + P, A + 2 * P)`, the boundary defect
equals `(z ^ P - 1) * ∑_{q ∈ fromPreAnchorIdx} z ^ q`. -/
theorem periodic_window_spectral_rhs_eq (g : ℕ → ℕ) (M_0 A P : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_per : ∀ t, g (A + t) = g (A + P + t)) (z : ℂ) :
    fromSpectralRHS g (A + P) (A + 2 * P) z =
      (z ^ P - 1) * ∑ q ∈ fromPreAnchorIdx g (A + P) (A + 2 * P), z ^ q := by {
  unfold fromSpectralRHS
  rw [periodic_window_fromZeroIdx_empty g M_0 A P h_rec hA h_per, Finset.sum_empty, sub_zero]
  rw [periodic_sum_lastIdx_eq_shift_preAnchor g A P h_per (fun k => z ^ k)]
  rw [sub_mul, one_mul, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl (fun q _ => ?_)) rfl
  rw [pow_add, mul_comm]
}

/-- **Exact Collapse to Periodic Mirsky–Newman**: on `[A + P, A + 2 * P)` for any `P`-periodic
`IsVanEckFrom` tail (`P ≥ 1`), the spectral sum `fromSpectralLHS` vanishes identically at every
`P`-th root of unity `z ^ P = 1`. -/
theorem periodic_window_mirsky_newman_vanishing (g : ℕ → ℕ) (M_0 A P : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP : 1 ≤ P)
    (h_per : ∀ t, g (A + t) = g (A + P + t)) (z : ℂ) (hzP : z ^ P = 1) :
    fromSpectralLHS g (A + P) (A + 2 * P) z = 0 := by {
  have hz : z ≠ 0 := ne_zero_of_pow_eq_one_pos hP hzP
  rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 (A + P) (A + 2 * P) h_rec
    (by { omega }) z hz]
  rw [periodic_window_spectral_rhs_eq g M_0 A P h_rec hA h_per z]
  rw [hzP, sub_self, zero_mul]
}

/-!
## Section 4: Discrete Fourier Congruence Filters & Exact Linear-`L^2` Parseval
-/

/-- Discrete orthogonality of powers over `M`-th roots of unity (`IsPrimitiveRoot ζ M`). -/
lemma sum_pow_root_of_unity_eq {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (k : ℕ) :
    ∑ j ∈ Finset.range M, (ζ ^ j) ^ k = if M ∣ k then (M : ℂ) else 0 := by {
  have h_comm : ∀ j ∈ Finset.range M, (ζ ^ j) ^ k = (ζ ^ k) ^ j := by {
    intro j _
    rw [← pow_mul, mul_comm, pow_mul]
  }
  rw [Finset.sum_congr rfl h_comm]
  split_ifs with hdvd
  · rcases hdvd with ⟨c, rfl⟩
    have h1 : ∀ j ∈ Finset.range M, (ζ ^ (M * c)) ^ j = 1 := by {
      intro j _
      rw [pow_mul, hζ.pow_eq_one, one_pow, one_pow]
    }
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one]
  · have hxM : (ζ ^ k) ^ M = 1 := by {
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    }
    have hx1 : ζ ^ k ≠ 1 := fun hk1 => hdvd (hζ.dvd_of_pow_eq_one k hk1)
    exact geom_sum_zero_of_pow_eq_one (ζ ^ k) M hxM hx1
}

/-- Modular divisibility bridge: `M ∣ a + (M * (b + 1) - b) ↔ a % M = b % M` for `M ≥ 1`. -/
lemma dvd_add_mul_sub_iff_mod_eq {M a b : ℕ} (hM : 1 ≤ M) :
    M ∣ a + (M * (b + 1) - b) ↔ a % M = b % M := by {
  haveI : NeZero M := ⟨by { omega }⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have h_le : b ≤ M * (b + 1) := by { nlinarith }
  have h_cast : ((a + (M * (b + 1) - b) : ℕ) : ZMod M) = (a : ZMod M) - (b : ZMod M) := by {
    rw [Nat.cast_add, Nat.cast_sub h_le, Nat.cast_mul, ZMod.natCast_self M, zero_mul]
    ring
  }
  rw [h_cast, sub_eq_zero]
  exact zmod_eq M a b
}

/-- A primitive `M`-th root of unity (`M ≥ 1`) satisfies `ζ * starRingEnd ℂ ζ = 1`. -/
lemma primRoot_mul_conj_eq_one {M : ℕ} {ζ : ℂ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ζ * starRingEnd ℂ ζ = 1 := by {
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (by { omega })
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
}

/-- Discrete Fourier orthogonality of `(ζ ^ j) ^ a * conj(ζ ^ j) ^ b` modulo `M`. -/
theorem sum_root_unity_mul_conj_pow_eq {M : ℕ} {ζ : ℂ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (a b : ℕ) :
    ∑ j ∈ Finset.range M, (ζ ^ j) ^ a * (starRingEnd ℂ (ζ ^ j)) ^ b =
      if a % M = b % M then (M : ℂ) else 0 := by {
  let K := M * (b + 1)
  have h_le : b ≤ K := by {
    change b ≤ M * (b + 1)
    nlinarith
  }
  have h_mc : ζ * starRingEnd ℂ ζ = 1 := primRoot_mul_conj_eq_one hM hζ
  have h_term : ∀ j ∈ Finset.range M,
      (ζ ^ j) ^ a * (starRingEnd ℂ (ζ ^ j)) ^ b = (ζ ^ j) ^ (a + (K - b)) := by {
    intro j _
    have hK1 : (ζ ^ j) ^ K = 1 := by {
      change (ζ ^ j) ^ (M * (b + 1)) = 1
      rw [← pow_mul, mul_left_comm, pow_mul, hζ.pow_eq_one, one_pow]
    }
    have hKb : (ζ ^ j) ^ K = (ζ ^ j) ^ (K - b) * (ζ ^ j) ^ b := by {
      conv_lhs => rw [← Nat.sub_add_cancel h_le]
      exact pow_add (ζ ^ j) (K - b) b
    }
    have hcb : (ζ ^ j) ^ b * (starRingEnd ℂ (ζ ^ j)) ^ b = 1 := by {
      rw [map_pow, ← mul_pow, ← mul_pow, h_mc, one_pow, one_pow]
    }
    calc (ζ ^ j) ^ a * (starRingEnd ℂ (ζ ^ j)) ^ b
      _ = (ζ ^ j) ^ a * (1 * (starRingEnd ℂ (ζ ^ j)) ^ b) := by { rw [one_mul] }
      _ = (ζ ^ j) ^ a * (((ζ ^ j) ^ (K - b) * (ζ ^ j) ^ b) * (starRingEnd ℂ (ζ ^ j)) ^ b) := by {
        rw [← hKb, hK1]
      }
      _ = (ζ ^ j) ^ a * ((ζ ^ j) ^ (K - b) * ((ζ ^ j) ^ b * (starRingEnd ℂ (ζ ^ j)) ^ b)) := by {
        ring
      }
      _ = (ζ ^ j) ^ (a + (K - b)) := by { rw [hcb, mul_one, ← pow_add] }
  }
  rw [Finset.sum_congr rfl h_term, sum_pow_root_of_unity_eq hζ (a + (K - b))]
  by_cases hmod : a % M = b % M
  · rw [if_pos ((dvd_add_mul_sub_iff_mod_eq hM).mpr hmod), if_pos hmod]
  · rw [if_neg (fun hd => hmod ((dvd_add_mul_sub_iff_mod_eq hM).mp hd)), if_neg hmod]
}

/-- Reindexing identity: summing `fromGapPoly g A N d z` over `d ∈ [1, N]` with `d % M = r`
(`1 ≤ r < M`) gives `fromModGapPoly g A N M r z`. -/
lemma sum_filter_mod_fromGapPoly_eq (g : ℕ → ℕ) (M_0 A N M r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d % M = r), fromGapPoly g A N d z =
      fromModGapPoly g A N M r z := by {
  unfold fromGapPoly fromModGapPoly
  rw [← Finset.sum_biUnion
    (fromGapFiber_pairwiseDisjoint g A N ((Finset.Icc 1 N).filter (fun d => d % M = r) : Set ℕ))]
  have h_set : ((Finset.Icc 1 N).filter (fun d => d % M = r)).biUnion (fromGapFiber g A N) =
      fromModGapFiber g A N M r := by {
    ext m
    simp only [fromModGapFiber, fromPosIdx, fromGapFiber, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨d, ⟨⟨hd1, _⟩, hd_mod⟩, ⟨hAm, hmN⟩, hgd⟩
      refine ⟨⟨⟨hAm, hmN⟩, by { omega }⟩, ?_⟩
      rw [hgd]
      exact hd_mod
    · rintro ⟨⟨⟨hAm, hmN⟩, hpos⟩, hm_mod⟩
      have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
      exact ⟨g (m + 1), ⟨⟨by { omega }, by { omega }⟩, hm_mod⟩, ⟨hAm, hmN⟩, rfl⟩
  }
  rw [h_set]
}

/-- **Discrete Fourier Congruence Filter**: averaging the root-twisted spectral weights against
`(ζ ^ j) ^ r` (`1 ≤ r < M`) isolates `-(M : ℂ) * fromModGapPoly g A N M r z` for class `r`. -/
theorem fourier_filter_modGapPoly (g : ℕ → ℕ) (M_0 A N M r : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hr1 : 1 ≤ r) (hrM : r < M)
    (hζ : IsPrimitiveRoot ζ M) (z : ℂ) :
    ∑ j ∈ Finset.range M, (ζ ^ j) ^ r *
        (∑ d ∈ Finset.Icc 1 N, (1 - (starRingEnd ℂ (ζ ^ j)) ^ d) * fromGapPoly g A N d z) =
      -(M : ℂ) * fromModGapPoly g A N M r z := by {
  have hM : 1 ≤ M := by { omega }
  have hr_mod : r % M = r := Nat.mod_eq_of_lt hrM
  have hr_ndvd : ¬ M ∣ r := fun hd => by {
    have hle := Nat.le_of_dvd (by { omega }) hd
    omega
  }
  have h_swap : ∑ j ∈ Finset.range M, (ζ ^ j) ^ r *
        (∑ d ∈ Finset.Icc 1 N, (1 - (starRingEnd ℂ (ζ ^ j)) ^ d) * fromGapPoly g A N d z) =
      ∑ d ∈ Finset.Icc 1 N,
        (∑ j ∈ Finset.range M, ((ζ ^ j) ^ r - (ζ ^ j) ^ r * (starRingEnd ℂ (ζ ^ j)) ^ d)) *
          fromGapPoly g A N d z := by {
    conv_lhs =>
      arg 2
      ext j
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by { ring })
  }
  rw [h_swap]
  have h_eval : ∀ d ∈ Finset.Icc 1 N,
      (∑ j ∈ Finset.range M, ((ζ ^ j) ^ r - (ζ ^ j) ^ r * (starRingEnd ℂ (ζ ^ j)) ^ d)) *
        fromGapPoly g A N d z =
      if d % M = r then -(M : ℂ) * fromGapPoly g A N d z else 0 := by {
    intro d _
    rw [Finset.sum_sub_distrib, sum_pow_root_of_unity_eq hζ r, if_neg hr_ndvd,
      sum_root_unity_mul_conj_pow_eq hM hζ r d, hr_mod]
    by_cases hd_eq : d % M = r
    · rw [if_pos hd_eq.symm, if_pos hd_eq]
      ring
    · rw [if_neg (Ne.symm hd_eq), if_neg hd_eq]
      ring
  }
  rw [Finset.sum_congr rfl h_eval, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_filter_mod_fromGapPoly_eq g M_0 A N M r h_rec hA z]
}

/-- Inverse DFT helper for a single `S : Finset ℕ` modulo `M`. -/
lemma dft_sum_pow_finset_eq {M : ℕ} {ζ : ℂ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (S : Finset ℕ) (s : ℕ) (hs : s < M) :
    ∑ j ∈ Finset.range M, (starRingEnd ℂ (ζ ^ j)) ^ s * (∑ p ∈ S, (ζ ^ j) ^ p) =
      (M : ℂ) * ((S.filter (fun p => p % M = s)).card : ℂ) := by {
  have hs_mod : s % M = s := Nat.mod_eq_of_lt hs
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_term : ∀ p ∈ S,
      ∑ j ∈ Finset.range M, (starRingEnd ℂ (ζ ^ j)) ^ s * (ζ ^ j) ^ p =
        if p % M = s then (M : ℂ) else 0 := by {
    intro p _
    have h_comm : ∀ j ∈ Finset.range M,
        (starRingEnd ℂ (ζ ^ j)) ^ s * (ζ ^ j) ^ p =
          (ζ ^ j) ^ p * (starRingEnd ℂ (ζ ^ j)) ^ s := fun _ _ => mul_comm _ _
    rw [Finset.sum_congr rfl h_comm, sum_root_unity_mul_conj_pow_eq hM hζ p s, hs_mod]
  }
  rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
}

/-- **Inverse DFT Residue Circulation Law**: averaging `fromSpectralLHS g A N (ζ ^ j)` against
`conj(ζ ^ j) ^ s` (`s < M`) recovers `M` times the exact mod-`M` boundary chain balance. -/
theorem dft_spectralLHS_eq_mod_residue_balance (g : ℕ → ℕ) (M_0 A N M s : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hs : s < M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, (starRingEnd ℂ (ζ ^ j)) ^ s * fromSpectralLHS g A N (ζ ^ j) =
      (M : ℂ) * ((((fromLastIdx g A N).filter (fun p => p % M = s)).card : ℂ) -
        (((fromZeroIdx g A N).filter (fun m => m % M = s)).card : ℂ) -
        (((fromPreAnchorIdx g A N).filter (fun p => p % M = s)).card : ℂ)) := by {
  have hM : 1 ≤ M := by { omega }
  have hz_ne : ∀ j, ζ ^ j ≠ 0 := by {
    intro j
    have hjM : (ζ ^ j) ^ M = 1 := by {
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    }
    exact ne_zero_of_pow_eq_one_pos hM hjM
  }
  have h_id : ∀ j ∈ Finset.range M,
      (starRingEnd ℂ (ζ ^ j)) ^ s * fromSpectralLHS g A N (ζ ^ j) =
        (starRingEnd ℂ (ζ ^ j)) ^ s * fromSpectralRHS g A N (ζ ^ j) := by {
    intro j _
    rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA (ζ ^ j) (hz_ne j)]
  }
  rw [Finset.sum_congr rfl h_id]
  unfold fromSpectralRHS
  have h_dist : ∀ j ∈ Finset.range M,
      (starRingEnd ℂ (ζ ^ j)) ^ s *
        (∑ p ∈ fromLastIdx g A N, (ζ ^ j) ^ p - ∑ m ∈ fromZeroIdx g A N, (ζ ^ j) ^ m -
          ∑ p ∈ fromPreAnchorIdx g A N, (ζ ^ j) ^ p) =
      (starRingEnd ℂ (ζ ^ j)) ^ s * (∑ p ∈ fromLastIdx g A N, (ζ ^ j) ^ p) -
        (starRingEnd ℂ (ζ ^ j)) ^ s * (∑ m ∈ fromZeroIdx g A N, (ζ ^ j) ^ m) -
        (starRingEnd ℂ (ζ ^ j)) ^ s * (∑ p ∈ fromPreAnchorIdx g A N, (ζ ^ j) ^ p) :=
    fun _ _ => by { ring }
  rw [Finset.sum_congr rfl h_dist, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    dft_sum_pow_finset_eq hM hζ (fromLastIdx g A N) s hs,
    dft_sum_pow_finset_eq hM hζ (fromZeroIdx g A N) s hs,
    dft_sum_pow_finset_eq hM hζ (fromPreAnchorIdx g A N) s hs]
  ring
}

/-- Inner orthogonality collapse for Discrete Parseval when `N ≤ M`. -/
lemma inner_parseval_ortho {N M : ℕ} {ζ : ℂ} (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) (f : ℕ → ℂ) {k1 : ℕ} (hk1 : k1 ∈ Finset.range N) :
    ∑ k2 ∈ Finset.range N, f k1 * starRingEnd ℂ (f k2) *
        (∑ j ∈ Finset.range M, (ζ ^ j) ^ k1 * (starRingEnd ℂ (ζ ^ j)) ^ k2) =
      (M : ℂ) * (f k1 * starRingEnd ℂ (f k1)) := by {
  have hk1M : k1 < M := lt_of_lt_of_le (Finset.mem_range.mp hk1) hNM
  have h_term : ∀ k2 ∈ Finset.range N,
      f k1 * starRingEnd ℂ (f k2) *
        (∑ j ∈ Finset.range M, (ζ ^ j) ^ k1 * (starRingEnd ℂ (ζ ^ j)) ^ k2) =
      if k2 = k1 then (M : ℂ) * (f k1 * starRingEnd ℂ (f k1)) else 0 := by {
    intro k2 hk2
    have hk2M : k2 < M := lt_of_lt_of_le (Finset.mem_range.mp hk2) hNM
    rw [sum_root_unity_mul_conj_pow_eq hM hζ k1 k2,
      Nat.mod_eq_of_lt hk1M, Nat.mod_eq_of_lt hk2M]
    by_cases heq : k2 = k1
    · rw [if_pos heq.symm, if_pos heq, heq]
      ring
    · rw [if_neg (Ne.symm heq), if_neg heq, mul_zero]
  }
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq', if_pos hk1]
}

/-- Complex conjugate form of Discrete Parseval for degree `< N` polynomials (`N ≤ M`). -/
lemma discrete_parseval_complex {N M : ℕ} {ζ : ℂ} (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range M, (∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k) *
        starRingEnd ℂ (∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k) =
      (M : ℂ) * ∑ k ∈ Finset.range N, f k * starRingEnd ℂ (f k) := by {
  have h_exp : ∀ j ∈ Finset.range M,
      (∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k) *
        starRingEnd ℂ (∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k) =
      ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
        f k1 * starRingEnd ℂ (f k2) * ((ζ ^ j) ^ k1 * (starRingEnd ℂ (ζ ^ j)) ^ k2) := by {
    intro j _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k1 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k2 _ => ?_)
    rw [map_mul, map_pow, map_pow]
    ring
  }
  rw [Finset.sum_congr rfl h_exp, Finset.sum_comm]
  have h_step : ∀ k1 ∈ Finset.range N,
      ∑ j ∈ Finset.range M, ∑ k2 ∈ Finset.range N,
        f k1 * starRingEnd ℂ (f k2) * ((ζ ^ j) ^ k1 * (starRingEnd ℂ (ζ ^ j)) ^ k2) =
      (M : ℂ) * (f k1 * starRingEnd ℂ (f k1)) := by {
    intro k1 hk1
    rw [Finset.sum_comm]
    have h_fac : ∀ k2 ∈ Finset.range N,
        ∑ j ∈ Finset.range M,
          f k1 * starRingEnd ℂ (f k2) * ((ζ ^ j) ^ k1 * (starRingEnd ℂ (ζ ^ j)) ^ k2) =
        f k1 * starRingEnd ℂ (f k2) *
          ∑ j ∈ Finset.range M, (ζ ^ j) ^ k1 * (starRingEnd ℂ (ζ ^ j)) ^ k2 :=
      fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl h_fac]
    exact inner_parseval_ortho hM hNM hζ f hk1
  }
  rw [Finset.sum_congr rfl h_step, ← Finset.mul_sum]
}

/-- **General Discrete `L^2` Parseval Theorem** over `M`-th roots of unity (`N ≤ M`). -/
theorem discrete_parseval_sum_range {N M : ℕ} {ζ : ℂ} (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range M, ‖∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ Finset.range N, ‖f k‖ ^ 2 := by {
  apply Complex.ofReal_inj.mp
  push_cast
  have h_norm : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := by {
    intro w
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  }
  have h_lhs : ∑ j ∈ Finset.range M,
      (‖∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k‖ : ℂ) ^ 2 =
    ∑ j ∈ Finset.range M, (∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k) *
      starRingEnd ℂ (∑ k ∈ Finset.range N, f k * (ζ ^ j) ^ k) :=
    Finset.sum_congr rfl (fun j _ => h_norm _)
  have h_rhs : ∑ k ∈ Finset.range N, (‖f k‖ : ℂ) ^ 2 =
      ∑ k ∈ Finset.range N, f k * starRingEnd ℂ (f k) :=
    Finset.sum_congr rfl (fun k _ => h_norm _)
  rw [h_lhs, h_rhs]
  exact discrete_parseval_complex hM hNM hζ f
}

/-- Signed indicator coefficient `c(k) ∈ {-1, 0, +1}` of `fromSpectralRHS g A N z` at `z^k`. -/
def fromBoundaryCoeff (g : ℕ → ℕ) (A N k : ℕ) : ℤ :=
  (if k ∈ fromLastIdx g A N then 1 else 0) -
    (if k ∈ fromZeroIdx g A N then 1 else 0) -
    (if k ∈ fromPreAnchorIdx g A N then 1 else 0)

/-- All three boundary index sets of `[A, N)` lie inside `Finset.range N`. -/
lemma fromBoundarySets_subset_range (g : ℕ → ℕ) (A N : ℕ) :
    fromLastIdx g A N ⊆ Finset.range N ∧
      fromZeroIdx g A N ⊆ Finset.range N ∧
      fromPreAnchorIdx g A N ⊆ Finset.range N := by {
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
  · intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpA := Finset.mem_range.mp hpf.1
    rcases hpf.2.2 with ⟨q, hq_ico, _⟩
    have hqi := Finset.mem_Ico.mp hq_ico
    exact Finset.mem_range.mpr (by { omega })
}

/-- Helper converting an indicator sum over `Finset.range N` to `∑_{p ∈ S}`. -/
lemma sum_ite_mem_range_eq {M : Type*} [AddCommMonoid M] (S : Finset ℕ) {N : ℕ}
    (hS : S ⊆ Finset.range N) (f : ℕ → M) :
    ∑ k ∈ Finset.range N, (if k ∈ S then f k else 0) = ∑ p ∈ S, f p := by {
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
}

/-- Polynomial expansion of `fromSpectralRHS g A N z` with coefficients `fromBoundaryCoeff`. -/
lemma fromSpectralRHS_eq_sum_boundaryCoeff (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) :
    fromSpectralRHS g A N z =
      ∑ k ∈ Finset.range N, (fromBoundaryCoeff g A N k : ℂ) * z ^ k := by {
  have hsub := fromBoundarySets_subset_range g A N
  unfold fromSpectralRHS fromBoundaryCoeff
  have h_step : ∀ k ∈ Finset.range N,
      (((if k ∈ fromLastIdx g A N then (1 : ℤ) else 0) -
        (if k ∈ fromZeroIdx g A N then 1 else 0) -
        (if k ∈ fromPreAnchorIdx g A N then 1 else 0) : ℤ) : ℂ) * z ^ k =
      (if k ∈ fromLastIdx g A N then z ^ k else 0) -
        (if k ∈ fromZeroIdx g A N then z ^ k else 0) -
        (if k ∈ fromPreAnchorIdx g A N then z ^ k else 0) := by {
    intro k _
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, ite_mul, one_mul, zero_mul]
  }
  rw [Finset.sum_congr rfl h_step, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_ite_mem_range_eq (fromLastIdx g A N) hsub.1,
    sum_ite_mem_range_eq (fromZeroIdx g A N) hsub.2.1,
    sum_ite_mem_range_eq (fromPreAnchorIdx g A N) hsub.2.2]
}

/-- Helper: square of indicator difference `(1_S - 1_T) ^ 2 = 1_{S \ T} + 1_{T \ S}`. -/
lemma ite_sub_ite_sq_eq (S T : Finset ℕ) (k : ℕ) :
    ((if k ∈ S then (1 : ℤ) else 0) - (if k ∈ T then 1 else 0)) ^ 2 =
      (if k ∈ S \ T then 1 else 0) + (if k ∈ T \ S then 1 else 0) := by {
  by_cases hS : k ∈ S
  · by_cases hT : k ∈ T
    · have h1 : k ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 hT
      have h2 : k ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hS
      rw [if_pos hS, if_pos hT, if_neg h1, if_neg h2]
      norm_num
    · have h1 : k ∈ S \ T := Finset.mem_sdiff.mpr ⟨hS, hT⟩
      have h2 : k ∉ T \ S := fun h => hT (Finset.mem_sdiff.mp h).1
      rw [if_pos hS, if_neg hT, if_pos h1, if_neg h2]
      norm_num
  · by_cases hT : k ∈ T
    · have h1 : k ∉ S \ T := fun h => hS (Finset.mem_sdiff.mp h).1
      have h2 : k ∈ T \ S := Finset.mem_sdiff.mpr ⟨hT, hS⟩
      rw [if_neg hS, if_pos hT, if_neg h1, if_pos h2]
      norm_num
    · have h1 : k ∉ S \ T := fun h => hS (Finset.mem_sdiff.mp h).1
      have h2 : k ∉ T \ S := fun h => hT (Finset.mem_sdiff.mp h).1
      rw [if_neg hS, if_neg hT, if_neg h1, if_neg h2]
      norm_num
}

/-- Pointwise square of `fromBoundaryCoeff`: singletons `L ∩ Z` cancel (`0`), while `L \ Z`,
`Z \ L`, and `P` each contribute `1`. -/
lemma fromBoundaryCoeff_sq_eq (g : ℕ → ℕ) (A N k : ℕ) :
    (fromBoundaryCoeff g A N k) ^ 2 =
      (if k ∈ fromLastIdx g A N \ fromZeroIdx g A N then 1 else 0) +
        (if k ∈ fromZeroIdx g A N \ fromLastIdx g A N then 1 else 0) +
        (if k ∈ fromPreAnchorIdx g A N then 1 else 0) := by {
  unfold fromBoundaryCoeff
  by_cases hkP : k ∈ fromPreAnchorIdx g A N
  · have hk_lt : k < A := Finset.mem_range.mp (Finset.mem_filter.mp hkP).1
    have hnotL : k ∉ fromLastIdx g A N := fun h => by {
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
      omega
    }
    have hnotZ : k ∉ fromZeroIdx g A N := fun h => by {
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
      omega
    }
    have hnotLZ : k ∉ fromLastIdx g A N \ fromZeroIdx g A N :=
      fun h => hnotL (Finset.mem_sdiff.mp h).1
    have hnotZL : k ∉ fromZeroIdx g A N \ fromLastIdx g A N :=
      fun h => hnotZ (Finset.mem_sdiff.mp h).1
    rw [if_pos hkP, if_neg hnotL, if_neg hnotZ, if_neg hnotLZ, if_neg hnotZL]
    norm_num
  · rw [if_neg hkP, sub_zero, add_zero]
    exact ite_sub_ite_sq_eq (fromLastIdx g A N) (fromZeroIdx g A N) k
}

/-- Exact `ℓ^2` norm squared of `fromBoundaryCoeff`: equals `2 * (#fromLastIdx - #(L ∩ Z))`. -/
lemma sum_norm_sq_fromBoundaryCoeff_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ k ∈ Finset.range N, ‖(fromBoundaryCoeff g A N k : ℂ)‖ ^ 2 =
      2 * (((fromLastIdx g A N).card : ℝ) -
        ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ)) := by {
  have hsub := fromBoundarySets_subset_range g A N
  have hLZ_sub : fromLastIdx g A N \ fromZeroIdx g A N ⊆ Finset.range N :=
    Finset.sdiff_subset.trans hsub.1
  have hZL_sub : fromZeroIdx g A N \ fromLastIdx g A N ⊆ Finset.range N :=
    Finset.sdiff_subset.trans hsub.2.1
  have h_norm : ∀ k ∈ Finset.range N,
      ‖(fromBoundaryCoeff g A N k : ℂ)‖ ^ 2 = ((fromBoundaryCoeff g A N k ^ 2 : ℤ) : ℝ) := by {
    intro k _
    rw [Complex.norm_intCast, sq_abs]
    push_cast
    rfl
  }
  rw [Finset.sum_congr rfl h_norm, ← Int.cast_sum]
  have h_sum_z : ∑ k ∈ Finset.range N, fromBoundaryCoeff g A N k ^ 2 =
      ((fromLastIdx g A N \ fromZeroIdx g A N).card : ℤ) +
        ((fromZeroIdx g A N \ fromLastIdx g A N).card : ℤ) +
        ((fromPreAnchorIdx g A N).card : ℤ) := by {
    have h_sq : ∀ k ∈ Finset.range N, fromBoundaryCoeff g A N k ^ 2 =
        (if k ∈ fromLastIdx g A N \ fromZeroIdx g A N then (1 : ℤ) else 0) +
          (if k ∈ fromZeroIdx g A N \ fromLastIdx g A N then 1 else 0) +
          (if k ∈ fromPreAnchorIdx g A N then 1 else 0) :=
      fun k _ => fromBoundaryCoeff_sq_eq g A N k
    rw [Finset.sum_congr rfl h_sq, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_ite_mem_range_eq _ hLZ_sub, sum_ite_mem_range_eq _ hZL_sub,
      sum_ite_mem_range_eq _ hsub.2.2]
    simp
  }
  rw [h_sum_z]
  have hc1 := Finset.card_sdiff_add_card_inter (fromLastIdx g A N) (fromZeroIdx g A N)
  have hc2 := Finset.card_sdiff_add_card_inter (fromZeroIdx g A N) (fromLastIdx g A N)
  rw [Finset.inter_comm] at hc2
  have hc3 := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  have h_nat : (fromLastIdx g A N ∩ fromZeroIdx g A N).card ≤ (fromLastIdx g A N).card :=
    Finset.card_le_card Finset.inter_subset_left
  have h_z : ((fromLastIdx g A N \ fromZeroIdx g A N).card : ℤ) +
      ((fromZeroIdx g A N \ fromLastIdx g A N).card : ℤ) +
      ((fromPreAnchorIdx g A N).card : ℤ) =
    2 * (((fromLastIdx g A N).card : ℤ) -
      ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℤ)) := by { omega }
  rw [h_z]
  push_cast
  ring
}

/-- **Exact Windowed Discrete `L^2` Parseval Identity**: for any primitive `M`-th root of unity `ζ`
with `N ≤ M` (`M ≥ 1`), averaging `‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2` over `j ∈ [0, M)` yields
`2 * M * (#fromLastIdx - #(fromLastIdx ∩ fromZeroIdx))` (linear in `#seenValues`). -/
theorem isVanEckFrom_discrete_parseval_exact (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
      2 * (M : ℝ) * (((fromLastIdx g A N).card : ℝ) -
        ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ)) := by {
  have h_id : ∀ j ∈ Finset.range M,
      ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
        ‖∑ k ∈ Finset.range N, (fromBoundaryCoeff g A N k : ℂ) * (ζ ^ j) ^ k‖ ^ 2 := by {
    intro j _
    have hjM : (ζ ^ j) ^ M = 1 := by {
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    }
    have hz_ne := ne_zero_of_pow_eq_one_pos hM hjM
    rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA (ζ ^ j) hz_ne,
      fromSpectralRHS_eq_sum_boundaryCoeff g A N (ζ ^ j)]
  }
  rw [Finset.sum_congr rfl h_id,
    discrete_parseval_sum_range hM hNM hζ (fun k => (fromBoundaryCoeff g A N k : ℂ)),
    sum_norm_sq_fromBoundaryCoeff_eq g M_0 A N h_rec hA]
  ring
}

/-- **Windowed Linear-`L^2` Spectral Energy Bound**: the root-of-unity `L^2` sum of
`fromSpectralLHS` is at most `2 * M * #seenValues` (beating `4 * M * #seenValues ^ 2`!). -/
theorem isVanEckFrom_discrete_parseval_le_two_mul_seen (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 ≤
      2 * (M : ℝ) * (((Finset.Ico A N).image g).card : ℝ) := by {
  rw [isVanEckFrom_discrete_parseval_exact g M_0 A N M h_rec hA hM hNM hζ]
  have h_img : ((fromLastIdx g A N).card : ℝ) = (((Finset.Ico A N).image g).card : ℝ) := by {
    exact_mod_cast fromLastIdx_card_eq_image_card g A N
  }
  have h_nonneg : (0 : ℝ) ≤ ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ) :=
    Nat.cast_nonneg _
  have hM_pos : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith
}

/-- Fejér / non-negative trigonometric kernel weight `‖∑_{t < W} z ^ t‖ ^ 2 ≥ 0`. -/
noncomputable def fejerWeight (W : ℕ) (z : ℂ) : ℝ :=
  ‖∑ t ∈ Finset.range W, z ^ t‖ ^ 2

/-- Non-negativity of the Fejér trigonometric kernel `fejerWeight W z ≥ 0` for all `z ∈ ℂ`. -/
lemma fejerWeight_nonneg (W : ℕ) (z : ℂ) : 0 ≤ fejerWeight W z := by {
  unfold fejerWeight
  exact sq_nonneg _
}

/-- **Fejér-Kernel Weighted Spectral Positivity & Bound**: integrating `‖fromSpectralLHS‖ ^ 2`
against any non-negative Fejér kernel `fejerWeight W (ζ ^ j)` over `M`-th roots of unity (`N ≤ M`)
is non-negative and bounded by `2 * M * W ^ 2 * #seenValues`. -/
theorem isVanEckFrom_fejer_weighted_parseval_bound (g : ℕ → ℕ) (M_0 A N M W : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    0 ≤ ∑ j ∈ Finset.range M, fejerWeight W (ζ ^ j) * ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 ∧
      ∑ j ∈ Finset.range M, fejerWeight W (ζ ^ j) * ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 ≤
        2 * (M : ℝ) * (W : ℝ) ^ 2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (fejerWeight_nonneg W _) (sq_nonneg _)), ?_⟩
  have h_fej_le : ∀ j ∈ Finset.range M, fejerWeight W (ζ ^ j) ≤ (W : ℝ) ^ 2 := by {
    intro j _
    unfold fejerWeight
    have hnorm : ‖ζ ^ j‖ ≤ 1 := by {
      rw [norm_pow, hζ.norm'_eq_one (by { omega }), one_pow]
    }
    have hb := norm_sum_pow_le_card (Finset.range W) (ζ ^ j) hnorm
    rw [Finset.card_range] at hb
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  }
  have h_step : ∑ j ∈ Finset.range M,
      fejerWeight W (ζ ^ j) * ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 ≤
    ∑ j ∈ Finset.range M, (W : ℝ) ^ 2 * ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (h_fej_le j hj) (sq_nonneg _))
  rw [← Finset.mul_sum] at h_step
  have h_pars := isVanEckFrom_discrete_parseval_le_two_mul_seen g M_0 A N M h_rec hA hM hNM hζ
  have hW_nn : (0 : ℝ) ≤ (W : ℝ) ^ 2 := sq_nonneg _
  have h_mul := mul_le_mul_of_nonneg_left h_pars hW_nn
  linarith
}

/-!
## Section 5: Divided Cutwidth Polynomial & Reversed-Time Abel Disk Identities (`‖w‖ < 1`)
-/

/-- Active return-link cutwidth at `k`: number of positive window links `[m - g(m+1), m)`
straddling `k`. -/
def fromActiveCutwidth (g : ℕ → ℕ) (A N k : ℕ) : ℕ :=
  ((fromPosIdx g A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m)).card

/-- Divided spectral (cutwidth) polynomial `Q(z) = ∑_{k < N} fromActiveCutwidth(k) * z^k`. -/
noncomputable def fromCutwidthPoly (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℂ) * z ^ k

/-- Reindexing `fromCutwidthPoly` as the sum over positive links of `∑_{k ∈ [m - d, m)} z^k`. -/
lemma fromCutwidthPoly_eq_sum_posIdx (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) :
    fromCutwidthPoly g A N z =
      ∑ m ∈ fromPosIdx g A N, ∑ k ∈ Finset.Ico (m - g (m + 1)) m, z ^ k := by {
  unfold fromCutwidthPoly fromActiveCutwidth
  have h_card : ∀ k ∈ Finset.range N,
      (((fromPosIdx g A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m)).card : ℂ) * z ^ k =
        ∑ m ∈ fromPosIdx g A N, if m - g (m + 1) ≤ k ∧ k < m then z ^ k else 0 := by {
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  }
  rw [Finset.sum_congr rfl h_card, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmN : m < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  rw [← Finset.sum_filter]
  have h_set : (Finset.range N).filter (fun k => m - g (m + 1) ≤ k ∧ k < m) =
      Finset.Ico (m - g (m + 1)) m := by {
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  }
  rw [h_set]
}

/-- Geometric telescoping identity `(z - 1) * ∑_{k ∈ [p, m)} z^k = z^m - z^p` for `p ≤ m`. -/
lemma mul_sub_one_sum_Ico_pow (z : ℂ) {p m : ℕ} (hpm : p ≤ m) :
    (z - 1) * ∑ k ∈ Finset.Ico p m, z ^ k = z ^ m - z ^ p := by {
  rw [Finset.sum_Ico_eq_sum_range]
  have h_pow : ∀ j ∈ Finset.range (m - p), z ^ (p + j) = z ^ p * z ^ j :=
    fun j _ => pow_add z p j
  rw [Finset.sum_congr rfl h_pow, ← Finset.mul_sum]
  calc (z - 1) * (z ^ p * ∑ j ∈ Finset.range (m - p), z ^ j)
    _ = z ^ p * ((∑ j ∈ Finset.range (m - p), z ^ j) * (z - 1)) := by { ring }
    _ = z ^ p * (z ^ (m - p) - 1) := by { rw [geom_sum_mul z (m - p)] }
    _ = z ^ p * z ^ (m - p) - z ^ p := by { ring }
    _ = z ^ m - z ^ p := by { rw [← pow_add, Nat.add_sub_of_le hpm] }
}

/-- **Exact Polynomial Factorization `(z - 1) * Q(z) = S(z)`**: holds on ALL of `ℂ` (including
`z = 0` and `z = 1` without singularities). -/
theorem mul_sub_one_fromCutwidthPoly_eq_spectralRHS (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) :
    (z - 1) * fromCutwidthPoly g A N z = fromSpectralRHS g A N z := by {
  unfold fromSpectralRHS
  rw [fromCutwidthPoly_eq_sum_posIdx, Finset.mul_sum]
  have h_step : ∀ m ∈ fromPosIdx g A N,
      (z - 1) * ∑ k ∈ Finset.Ico (m - g (m + 1)) m, z ^ k =
        z ^ m - z ^ (m - g (m + 1)) :=
    fun m _ => mul_sub_one_sum_Ico_pow z (Nat.sub_le m (g (m + 1)))
  rw [Finset.sum_congr rfl h_step, ← sum_chain_diff_eq_sum_fromPosIdx,
    isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => z ^ k)]
}

/-- At `z = 1`, `fromCutwidthPoly` evaluates to the total window gap sum `∑_{m ∈ [A, N)} g(m+1)`,
and achieves its maximum modulus over the closed unit disk `‖z‖ ≤ 1`. -/
theorem fromCutwidthPoly_eval_one_and_disk_max (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    fromCutwidthPoly g A N 1 = (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℂ)) ∧
      ‖fromCutwidthPoly g A N z‖ ≤ ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ) := by {
  have h_sum_nat : ∑ k ∈ Finset.range N, fromActiveCutwidth g A N k =
      ∑ m ∈ Finset.Ico A N, g (m + 1) := by {
    have h1 := fromCutwidthPoly_eq_sum_posIdx g A N 1
    unfold fromCutwidthPoly at h1
    simp only [one_pow, mul_one, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at h1
    have h_sub : ∀ m ∈ fromPosIdx g A N, m - (m - g (m + 1)) = g (m + 1) := by {
      intro m hm
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
      omega
    }
    have h_pos_all : ∑ m ∈ fromPosIdx g A N, g (m + 1) = ∑ m ∈ Finset.Ico A N, g (m + 1) := by {
      rw [← sum_fromPosIdx_add_fromZeroIdx g A N (fun m => g (m + 1))]
      have hz0 : ∑ m ∈ fromZeroIdx g A N, g (m + 1) = 0 :=
        Finset.sum_eq_zero (fun m hm => (Finset.mem_filter.mp hm).2)
      rw [hz0, add_zero]
    }
    rw [← h_pos_all, ← Nat.cast_inj (R := ℂ)]
    push_cast
    rw [h1]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    exact_mod_cast h_sub m hm
  }
  refine ⟨?_, ?_⟩
  · unfold fromCutwidthPoly
    simp only [one_pow, mul_one]
    exact_mod_cast h_sum_nat
  · unfold fromCutwidthPoly
    have h_tri := norm_sum_le (Finset.range N) (fun k => (fromActiveCutwidth g A N k : ℂ) * z ^ k)
    have h_each : ∑ k ∈ Finset.range N, ‖(fromActiveCutwidth g A N k : ℂ) * z ^ k‖ ≤
        ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) := by {
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    }
    have h_eq_r : ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) =
        ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ) := by { exact_mod_cast h_sum_nat }
    exact (h_tri.trans h_each).trans_eq h_eq_r
}

/-- Reversed-time Abel fiber polynomial from `N - 1`: non-negative powers `w ^ (N - 1 - m)`. -/
noncomputable def fromAbelGapPoly (g : ℕ → ℕ) (A N d : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ fromGapFiber g A N d, w ^ (N - 1 - m)

/-- Left-hand side of the reversed-time Abel disk identity. -/
noncomputable def fromAbelLHS (g : ℕ → ℕ) (A N : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, (1 - w ^ d) * fromAbelGapPoly g A N d w

/-- Right-hand side of the reversed-time Abel disk identity. -/
noncomputable def fromAbelRHS (g : ℕ → ℕ) (A N : ℕ) (w : ℂ) : ℂ :=
  ∑ p ∈ fromLastIdx g A N, w ^ (N - 1 - p) -
    ∑ m ∈ fromZeroIdx g A N, w ^ (N - 1 - m) -
    ∑ p ∈ fromPreAnchorIdx g A N, w ^ (N - 1 - p)

/-- **Reversed-Time Abel Disk Generating Identity**: holds for ALL `w ∈ ℂ` (in particular on the
open unit disk `‖w‖ < 1` and at `w = 0`, with zero negative-power singularities). -/
theorem isVanEckFrom_abel_disk_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (w : ℂ) :
    fromAbelLHS g A N w = fromAbelRHS g A N w := by {
  unfold fromAbelLHS fromAbelRHS fromAbelGapPoly
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => w ^ (N - 1 - k))]
  rw [sum_chain_diff_eq_sum_fromPosIdx g A N (fun k => w ^ (N - 1 - k))]
  rw [fromPosIdx_eq_biUnion_fromGapFiber g M_0 A N h_rec hA]
  rw [Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 1 N : Set ℕ))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp hmf.1
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  have h_exp : N - 1 - (m - g (m + 1)) = (N - 1 - m) + d := by { omega }
  rw [h_exp, pow_add]
  ring
}

/-- **Uniform Open-Disk Fiber Norm Bound**: for every `w ∈ ℂ` with `‖w‖ < 1`, the sum of norms of
all reversed-time gap fiber polynomials is bounded by `(1 - ‖w‖)⁻¹` uniformly in `N`. -/
theorem isVanEckFrom_abel_fiber_sum_norm_le (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (w : ℂ) (hw : ‖w‖ < 1) :
    ∑ d ∈ Finset.Icc 1 N, ‖fromAbelGapPoly g A N d w‖ ≤ (1 - ‖w‖)⁻¹ := by {
  have h_tri : ∑ d ∈ Finset.Icc 1 N, ‖fromAbelGapPoly g A N d w‖ ≤
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ fromGapFiber g A N d, ‖w‖ ^ (N - 1 - m) := by {
    refine Finset.sum_le_sum (fun d _ => ?_)
    unfold fromAbelGapPoly
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
    rw [norm_pow]
  }
  rw [← Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 1 N : Set ℕ)),
    ← fromPosIdx_eq_biUnion_fromGapFiber g M_0 A N h_rec hA] at h_tri
  have h_sub : fromPosIdx g A N ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  have h_le_range : ∑ m ∈ fromPosIdx g A N, ‖w‖ ^ (N - 1 - m) ≤
      ∑ m ∈ Finset.range N, ‖w‖ ^ (N - 1 - m) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => pow_nonneg (norm_nonneg w) _)
  rw [Finset.sum_range_reflect (fun j => ‖w‖ ^ j) N] at h_le_range
  have h_geom : ∑ j ∈ Finset.range N, ‖w‖ ^ j ≤ (1 - ‖w‖)⁻¹ := by {
    have hpos : 0 < 1 - ‖w‖ := by { linarith }
    have hg := geom_sum_mul ‖w‖ N
    have hwnn : 0 ≤ ‖w‖ ^ N := pow_nonneg (norm_nonneg w) N
    have h_mul : (∑ j ∈ Finset.range N, ‖w‖ ^ j) * (1 - ‖w‖) ≤ 1 := by { linarith }
    calc ∑ j ∈ Finset.range N, ‖w‖ ^ j
      _ = ((∑ j ∈ Finset.range N, ‖w‖ ^ j) * (1 - ‖w‖)) * (1 - ‖w‖)⁻¹ := by {
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
      }
      _ ≤ 1 * (1 - ‖w‖)⁻¹ :=
        mul_le_mul_of_nonneg_right h_mul (inv_nonneg.mpr (le_of_lt hpos))
      _ = (1 - ‖w‖)⁻¹ := one_mul _
  }
  exact (h_tri.trans h_le_range).trans h_geom
}

/-- Partition of `fromPosIdx` on a `2`-free window `[A, N)` into `fromGapFiber 1` and `≥ 3`-gaps. -/
lemma fromPosIdx_two_free_partition (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    fromPosIdx g A N =
        fromGapFiber g A N 1 ∪ (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1)) ∧
      Disjoint (fromGapFiber g A N 1) ((Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))) := by {
  refine ⟨?_, ?_⟩
  · ext m
    simp only [fromPosIdx, fromGapFiber, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hmi, hpos⟩
      have hne2 := h_no2 m hmi
      by_cases h1 : g (m + 1) = 1
      · exact Or.inl ⟨hmi, h1⟩
      · exact Or.inr ⟨hmi, by { omega }⟩
    · rintro (⟨hmi, h1⟩ | ⟨hmi, h3⟩)
      · exact ⟨hmi, by { omega }⟩
      · exact ⟨hmi, by { omega }⟩
  · refine Finset.disjoint_left.mpr (fun m hm1 hm3 => ?_)
    have hv1 := (Finset.mem_filter.mp hm1).2
    have hv3 := (Finset.mem_filter.mp hm3).2
    omega
}

/-- **Real Abel-Tauberian `2`-Free Positivity Squeeze (`r ∈ [0, 1)`)**: in a `2`-free window
`[A, N)`, every gap `≥ 3` carries weight `1 - r^d ≥ 1 - r^3 ≥ 0`, yielding an exact positive
generating inequality between `1`s, `≥ 3`-gaps, zeros, pre-cut anchors, and frontier terms. -/
theorem isVanEckFrom_real_abel_two_free_positivity_squeeze (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) * (∑ m ∈ fromGapFiber g A N 1, r ^ (N - 1 - m)) +
        (1 - r ^ 3) *
          (∑ m ∈ (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1)), r ^ (N - 1 - m)) +
        (∑ m ∈ fromZeroIdx g A N, r ^ (N - 1 - m)) +
        (∑ p ∈ fromPreAnchorIdx g A N, r ^ (N - 1 - p)) ≤
      ∑ p ∈ fromLastIdx g A N, r ^ (N - 1 - p) := by {
  let S3 := (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))
  have h_cons := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA
    (fun k => r ^ (N - 1 - k))
  have hp := fromPosIdx_two_free_partition g A N h_no2
  rw [sum_chain_diff_eq_sum_fromPosIdx, hp.1, Finset.sum_union hp.2] at h_cons
  have h_f1 : ∑ m ∈ fromGapFiber g A N 1, (r ^ (N - 1 - m) - r ^ (N - 1 - (m - g (m + 1)))) =
      (1 - r) * ∑ m ∈ fromGapFiber g A N 1, r ^ (N - 1 - m) := by {
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    have hexp : N - 1 - (m - g (m + 1)) = (N - 1 - m) + 1 := by { omega }
    rw [hexp, pow_add, pow_one]
    ring
  }
  have h_s3 : (1 - r ^ 3) * ∑ m ∈ S3, r ^ (N - 1 - m) ≤
      ∑ m ∈ S3, (r ^ (N - 1 - m) - r ^ (N - 1 - (m - g (m + 1)))) := by {
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    have hexp : N - 1 - (m - g (m + 1)) = (N - 1 - m) + g (m + 1) := by { omega }
    have hpow : r ^ g (m + 1) ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 hmf.2
    have hrnn : 0 ≤ r ^ (N - 1 - m) := pow_nonneg hr0 _
    rw [hexp, pow_add]
    nlinarith
  }
  linarith
}

/-!
## Section 6: Sharp `2`-Deleted Spectral & Parseval Criteria Forcing `InfiniteTwos`
-/

/-- Global `2`-deleted spectral sum on `[1, N]` for `vanEckNthTerm`. -/
noncomputable def deletedSpectralSum (N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ (Finset.Icc 1 N).erase 2, (1 - z⁻¹ ^ d) * ∑ n ∈ gapFiber N d, z ^ (n - 1)

/-- Windowed `2`-deleted spectral sum on `[A, N)` for general `g : ℕ → ℕ`. -/
noncomputable def fromDeletedSpectralLHS (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ (Finset.Icc 1 N).erase 2, (1 - z⁻¹ ^ d) * fromGapPoly g A N d z

/-- On any `2`-free window `[A, N)`, `fromDeletedSpectralLHS` equals the full `fromSpectralLHS`. -/
lemma fromDeletedSpectralLHS_eq_of_two_free (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (z : ℂ) :
    fromDeletedSpectralLHS g A N z = fromSpectralLHS g A N z := by {
  unfold fromDeletedSpectralLHS fromSpectralLHS
  by_cases h2 : 2 ∈ Finset.Icc 1 N
  · have h_add := Finset.add_sum_erase (Finset.Icc 1 N)
      (fun d => (1 - z⁻¹ ^ d) * fromGapPoly g A N d z) h2
    dsimp only at h_add
    rw [fromGapPoly_two_eq_zero_of_two_free g A N h_no2 z, mul_zero, zero_add] at h_add
    exact h_add
  · rw [Finset.erase_eq_of_notMem h2]
}

/-- Under `∀ m > N_0, vanEckNthTerm m ≠ 2`, the `2`-deleted spectral sum is uniformly bounded
on the unit circle `‖z‖ = 1` by `2 * #(posZeroIndices N) + 2 * N_0`. -/
theorem deletedSpectralSum_norm_bound_of_no_twos_after (N_0 N : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖deletedSpectralSum N z‖ ≤ 2 * ((posZeroIndices N).card : ℝ) + 2 * (N_0 : ℝ) := by {
  have h_full := aperiodic_mirsky_newman_norm_le_two_mul_zeros z hz N
  unfold deletedSpectralSum
  by_cases h2 : 2 ∈ Finset.Icc 1 N
  · have h_split := (Finset.add_sum_erase (Finset.Icc 1 N)
      (fun d => (1 - z⁻¹ ^ d) * ∑ n ∈ gapFiber N d, z ^ (n - 1)) h2).symm
    have h_eq_sub : ∑ d ∈ (Finset.Icc 1 N).erase 2,
        (1 - z⁻¹ ^ d) * ∑ n ∈ gapFiber N d, z ^ (n - 1) =
      (∑ d ∈ Finset.Icc 1 N, (1 - z⁻¹ ^ d) * ∑ n ∈ gapFiber N d, z ^ (n - 1)) -
        (1 - z⁻¹ ^ 2) * ∑ n ∈ gapFiber N 2, z ^ (n - 1) := by {
      rw [h_split]
      ring
    }
    rw [h_eq_sub]
    have h_sub_norm := norm_sub_le
      (∑ d ∈ Finset.Icc 1 N, (1 - z⁻¹ ^ d) * ∑ n ∈ gapFiber N d, z ^ (n - 1))
      ((1 - z⁻¹ ^ 2) * ∑ n ∈ gapFiber N 2, z ^ (n - 1))
    have h_coef : ‖1 - z⁻¹ ^ 2‖ ≤ 2 := by {
      have h1 := norm_sub_le (1 : ℂ) (z⁻¹ ^ 2)
      rw [norm_one, norm_pow, norm_inv, hz, inv_one, one_pow] at h1
      linarith
    }
    have h_f2 := two_free_gapPoly_two_norm_le N_0 N h_no_twos z (le_of_eq hz)
    have h_prod : ‖(1 - z⁻¹ ^ 2) * ∑ n ∈ gapFiber N 2, z ^ (n - 1)‖ ≤ 2 * (N_0 : ℝ) := by {
      rw [norm_mul]
      exact mul_le_mul h_coef h_f2 (norm_nonneg _) (by { norm_num })
    }
    linarith
  · rw [Finset.erase_eq_of_notMem h2]
    have hN0 : (0 : ℝ) ≤ 2 * (N_0 : ℝ) := by { positivity }
    linarith
}

/-- **Global Spectral Excess Criterion for `InfiniteTwos`**: if `‖deletedSpectralSum N z‖ - 2 Z_N`
is unbounded along `‖z‖ = 1`, then `2` appears infinitely often in the Van Eck sequence. -/
theorem infinite_twos_of_unbounded_deleted_spectral_excess
    (h_excess : ∀ C : ℝ, ∃ N : ℕ, ∃ z : ℂ,
      ‖z‖ = 1 ∧ 2 * ((posZeroIndices N).card : ℝ) + C < ‖deletedSpectralSum N z‖) :
    InfiniteTwos := by {
  by_contra h_fin
  unfold InfiniteTwos at h_fin
  push Not at h_fin
  rcases h_fin with ⟨N_0, h_no_twos⟩
  rcases h_excess (2 * (N_0 : ℝ)) with ⟨N, z, hz, h_gt⟩
  have h_le := deletedSpectralSum_norm_bound_of_no_twos_after N_0 N h_no_twos z hz
  linarith
}

/-- **Windowed Pointwise Spectral Certificate for a `2`**: if `‖fromDeletedSpectralLHS‖` at some
`‖z‖ = 1` exceeds `2 * #seenValues` on `[A, N)`, then `vanEckNthTerm` hits `2` in `(A, N]`. -/
theorem exists_two_in_window_of_deleted_spectral_gt (A N : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (h_gt : 2 * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ) <
      ‖fromDeletedSpectralLHS vanEckNthTerm A N z‖) :
    ∃ n ∈ Finset.Ioc A N, vanEckNthTerm n = 2 := by {
  by_contra h_none
  push Not at h_none
  have h_no2 : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) ≠ 2 := by {
    intro m hm
    have hmi := Finset.mem_Ico.mp hm
    exact h_none (m + 1) (Finset.mem_Ioc.mpr ⟨by { omega }, by { omega }⟩)
  }
  rw [fromDeletedSpectralLHS_eq_of_two_free vanEckNthTerm A N h_no2 z] at h_gt
  have h_le := isVanEckFrom_spectral_norm_le_two_mul_seen vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) z hz
  linarith
}

/-- **Windowed Linear-`L^2` Parseval Certificate for a `2`**: if the `M`-th root-of-unity `L^2`
sum of `fromDeletedSpectralLHS` (`N ≤ M`) exceeds `2 * M * (#Last - #(Last ∩ Zero))`, then
`vanEckNthTerm` hits `2` inside `(A, N]`. -/
theorem exists_two_in_window_of_parseval_excess (A N M : ℕ) {ζ : ℂ}
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (h_gt : 2 * (M : ℝ) * (((fromLastIdx vanEckNthTerm A N).card : ℝ) -
        ((fromLastIdx vanEckNthTerm A N ∩ fromZeroIdx vanEckNthTerm A N).card : ℝ)) <
      ∑ j ∈ Finset.range M, ‖fromDeletedSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2) :
    ∃ n ∈ Finset.Ioc A N, vanEckNthTerm n = 2 := by {
  by_contra h_none
  push Not at h_none
  have h_no2 : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) ≠ 2 := by {
    intro m hm
    have hmi := Finset.mem_Ico.mp hm
    exact h_none (m + 1) (Finset.mem_Ioc.mpr ⟨by { omega }, by { omega }⟩)
  }
  have h_eq : ∑ j ∈ Finset.range M, ‖fromDeletedSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2 =
      ∑ j ∈ Finset.range M, ‖fromSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2 := by {
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fromDeletedSpectralLHS_eq_of_two_free vanEckNthTerm A N h_no2 (ζ ^ j)]
  }
  rw [h_eq, isVanEckFrom_discrete_parseval_exact vanEckNthTerm 0 A N M
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hM hNM hζ] at h_gt
  linarith
}

/-- **Asymptotic Parseval Excess Criterion for `InfiniteTwos`**: infinitely many windows `[A, N)`
exhibiting linear-`L^2` Parseval excess in `fromDeletedSpectralLHS` force `InfiniteTwos`. -/
theorem infinite_twos_of_window_parseval_excess
    (h_win : ∀ K : ℕ, ∃ A N M : ℕ, ∃ ζ : ℂ, K ≤ A ∧ 1 ≤ M ∧ N ≤ M ∧ IsPrimitiveRoot ζ M ∧
      2 * (M : ℝ) * (((fromLastIdx vanEckNthTerm A N).card : ℝ) -
          ((fromLastIdx vanEckNthTerm A N ∩ fromZeroIdx vanEckNthTerm A N).card : ℝ)) <
        ∑ j ∈ Finset.range M, ‖fromDeletedSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2) :
    InfiniteTwos := by {
  intro K
  rcases h_win K with ⟨A, N, M, ζ, hKA, hM, hNM, hζ, h_gt⟩
  rcases exists_two_in_window_of_parseval_excess A N M hM hNM hζ h_gt with ⟨n, hn_ioc, hn2⟩
  have hni := Finset.mem_Ioc.mp hn_ioc
  exact ⟨n, by { omega }, hn2⟩
}

/-- **Post-Cut Tail Spectral Obstruction Bridge to `InfiniteTwos` & Zero-Cut Refutation**:
via `infinite_twos_of_no_post_cut_two_free_tail`, refuting unbounded `(1, 1)`-free `2`-free
`IsVanEckFrom` tails by either a pointwise unit-circle violation or a linear-`L^2` Parseval
violation yields both `refuteNoTwosZ0Fast` termination for all `z_0 ≥ 3` and `InfiniteTwos`. -/
theorem infinite_twos_of_tail_spectral_obstruction
    (h_obs : ∀ (g : ℕ → ℕ) (M_0 : ℕ),
      g 0 = 0 →
      (∀ j ≥ 1, g j ≠ 2) →
      (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) →
      IsVanEckFrom g M_0 →
      ∃ A N : ℕ, M_0 ≤ A ∧
        ((∃ z : ℂ, ‖z‖ = 1 ∧
            2 * (((Finset.Ico A N).image g).card : ℝ) < ‖fromDeletedSpectralLHS g A N z‖) ∨
          (∃ M : ℕ, ∃ ζ : ℂ, 1 ≤ M ∧ N ≤ M ∧ IsPrimitiveRoot ζ M ∧
            2 * (M : ℝ) * (((fromLastIdx g A N).card : ℝ) -
                ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ)) <
              ∑ j ∈ Finset.range M, ‖fromDeletedSpectralLHS g A N (ζ ^ j)‖ ^ 2))) :
    (∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) ∧ InfiniteTwos := by {
  refine infinite_twos_of_no_post_cut_two_free_tail
    (fun g M_0 hg0 hg_no2 hg11 hzeros hunb hrec => ?_)
  rcases h_obs g M_0 hg0 hg_no2 hg11 hzeros hunb hrec with ⟨A, N, hA, h_case⟩
  have h_win_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2 :=
    fun m _ => hg_no2 (m + 1) (by { omega })
  rcases h_case with ⟨z, hz, h_gt⟩ | ⟨M, ζ, hM, hNM, hζ, h_gt⟩
  · rw [fromDeletedSpectralLHS_eq_of_two_free g A N h_win_no2 z] at h_gt
    have h_le := isVanEckFrom_spectral_norm_le_two_mul_seen g M_0 A N hrec hA z hz
    linarith
  · have h_eq : ∑ j ∈ Finset.range M, ‖fromDeletedSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
        ∑ j ∈ Finset.range M, ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 := by {
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [fromDeletedSpectralLHS_eq_of_two_free g A N h_win_no2 (ζ ^ j)]
    }
    rw [h_eq, isVanEckFrom_discrete_parseval_exact g M_0 A N M hrec hA hM hNM hζ] at h_gt
    linarith
}

/-!
## Section 7: Cutwidth Parseval, `1`-Fiber Exact `L^2` Energy & Quarter-Turn Bridges
-/

/-- **Cutwidth Polynomial Discrete Parseval Identity**: over `M`-th roots of unity (`N ≤ M`),
the `L^2` energy of `fromCutwidthPoly` equals `M` times the sum of squared active cutwidths. -/
theorem fromCutwidthPoly_discrete_parseval_exact (g : ℕ → ℕ) (A N M : ℕ) {ζ : ℂ}
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromCutwidthPoly g A N (ζ ^ j)‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) ^ 2 := by {
  unfold fromCutwidthPoly
  rw [discrete_parseval_sum_range hM hNM hζ (fun k => (fromActiveCutwidth g A N k : ℂ))]
  refine congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl (fun k _ => ?_))
  rw [Complex.norm_natCast]
}

/-- Under `(1, 1)`-freeness (`∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)`) and `1 ≤ A`, `fromGapFiber g A N 1`
is disjoint from its `- 1` shift `(fromGapFiber g A N 1).image (· - 1)`. -/
lemma fromGapFiber_one_disjoint_pred (g : ℕ → ℕ) (A N : ℕ) (hA1 : 1 ≤ A)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    Disjoint (fromGapFiber g A N 1) ((fromGapFiber g A N 1).image (fun m => m - 1)) ∧
      ((fromGapFiber g A N 1).image (fun m => m - 1)).card = (fromGapFiber g A N 1).card := by {
  refine ⟨?_, ?_⟩
  · refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
    have hk_v := (Finset.mem_filter.mp hk1).2
    rcases Finset.mem_image.mp hk2 with ⟨m, hm, hmk⟩
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    have hm_eq : m = k + 1 := by { omega }
    rw [hm_eq] at hmf
    exact h_no11 (k + 1) ⟨hk_v, hmf.2⟩
  · refine Finset.card_image_of_injOn (fun m1 hm1 m2 hm2 heq => ?_)
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1
    change m1 - 1 = m2 - 1 at heq
    omega
}

/-- Expansion of `(1 - z⁻¹) * fromGapPoly g A N 1 z` as a degree `< N` indicator difference. -/
lemma one_sub_inv_mul_fromGapPoly_one_eq (g : ℕ → ℕ) (A N : ℕ) (hA1 : 1 ≤ A)
    (z : ℂ) (hz : z ≠ 0) :
    (1 - z⁻¹) * fromGapPoly g A N 1 z =
      ∑ k ∈ Finset.range N,
        (((if k ∈ fromGapFiber g A N 1 then (1 : ℤ) else 0) -
          (if k ∈ (fromGapFiber g A N 1).image (fun m => m - 1) then 1 else 0) : ℤ) : ℂ) *
          z ^ k := by {
  let F1 := fromGapFiber g A N 1
  let F1p := F1.image (fun m => m - 1)
  have hF1_sub : F1 ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  have hF1p_sub : F1p ⊆ Finset.range N := by {
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    have hmN := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_range.mpr (by { omega })
  }
  have h_inj : Set.InjOn (fun m => m - 1) F1 := by {
    intro m1 hm1 m2 hm2 heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1
    change m1 - 1 = m2 - 1 at heq
    omega
  }
  have h_lhs : (1 - z⁻¹) * fromGapPoly g A N 1 z =
      ∑ m ∈ F1, z ^ m - ∑ p ∈ F1p, z ^ p := by {
    unfold fromGapPoly
    rw [Finset.mul_sum, Finset.sum_image h_inj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have h1 := zpow_diff_eq_one_sub_inv_pow_curr z hz (show 1 ≤ m by { omega })
    rw [pow_one] at h1
    exact h1
  }
  rw [h_lhs]
  have h_step : ∀ k ∈ Finset.range N,
      (((if k ∈ F1 then (1 : ℤ) else 0) - (if k ∈ F1p then 1 else 0) : ℤ) : ℂ) * z ^ k =
        (if k ∈ F1 then z ^ k else 0) - (if k ∈ F1p then z ^ k else 0) := by {
    intro k _
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, ite_mul, one_mul, zero_mul]
  }
  rw [Finset.sum_congr rfl h_step, Finset.sum_sub_distrib,
    sum_ite_mem_range_eq F1 hF1_sub, sum_ite_mem_range_eq F1p hF1p_sub]
}

/-- Helper: `ℓ^2` norm squared of `1_S - 1_T` over `range N` for disjoint `S, T ⊆ range N`. -/
lemma sum_norm_sq_disjoint_ite_sub {S T : Finset ℕ} {N : ℕ}
    (hS : S ⊆ Finset.range N) (hT : T ⊆ Finset.range N) (hdisj : Disjoint S T) :
    ∑ k ∈ Finset.range N,
        ‖(((if k ∈ S then (1 : ℤ) else 0) - (if k ∈ T then 1 else 0) : ℤ) : ℂ)‖ ^ 2 =
      (S.card : ℝ) + (T.card : ℝ) := by {
  have hn : ∀ k ∈ Finset.range N,
      ‖(((if k ∈ S then (1 : ℤ) else 0) - (if k ∈ T then 1 else 0) : ℤ) : ℂ)‖ ^ 2 =
        (if k ∈ S then (1 : ℝ) else 0) + (if k ∈ T then 1 else 0) := by {
    intro k _
    have hs := ite_sub_ite_sq_eq S T k
    rw [Finset.sdiff_eq_self_of_disjoint hdisj,
      Finset.sdiff_eq_self_of_disjoint hdisj.symm] at hs
    rw [Complex.norm_intCast, sq_abs]
    have hcast : ((((if k ∈ S then (1 : ℤ) else 0) - (if k ∈ T then 1 else 0)) ^ 2 : ℤ) : ℝ) =
        (if k ∈ S then (1 : ℝ) else 0) + (if k ∈ T then 1 else 0) := by {
      rw [hs]
      simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
    }
    simpa only [Int.cast_pow] using hcast
  }
  rw [Finset.sum_congr rfl hn, Finset.sum_add_distrib,
    sum_ite_mem_range_eq S hS, sum_ite_mem_range_eq T hT]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
}

/-- **Exact Zero-Cancellation `1`-Fiber Parseval Identity**: because `(1, 1)` stutters cannot
occur, `(1 - (ζ ^ j)⁻¹) * fromGapPoly g A N 1 (ζ ^ j)` has exact `L^2` sum `2 * M * |F_1|`. -/
theorem fromGapOne_diff_parseval_exact (g : ℕ → ℕ) (A N M : ℕ) {ζ : ℂ}
    (hA1 : 1 ≤ A) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹) * fromGapPoly g A N 1 (ζ ^ j)‖ ^ 2 =
      2 * (M : ℝ) * ((fromGapFiber g A N 1).card : ℝ) := by {
  let F1 := fromGapFiber g A N 1
  let F1p := F1.image (fun m => m - 1)
  have h_id : ∀ j ∈ Finset.range M,
      ‖(1 - (ζ ^ j)⁻¹) * fromGapPoly g A N 1 (ζ ^ j)‖ ^ 2 =
        ‖∑ k ∈ Finset.range N,
          (((if k ∈ F1 then (1 : ℤ) else 0) - (if k ∈ F1p then 1 else 0) : ℤ) : ℂ) *
            (ζ ^ j) ^ k‖ ^ 2 := by {
    intro j _
    have hjM : (ζ ^ j) ^ M = 1 := by {
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    }
    rw [one_sub_inv_mul_fromGapPoly_one_eq g A N hA1 (ζ ^ j) (ne_zero_of_pow_eq_one_pos hM hjM)]
  }
  rw [Finset.sum_congr rfl h_id, discrete_parseval_sum_range hM hNM hζ]
  have hdp := fromGapFiber_one_disjoint_pred g A N hA1 h_no11
  have hF1_sub : F1 ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  have hF1p_sub : F1p ⊆ Finset.range N := by {
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    have hmN := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_range.mpr (by { omega })
  }
  rw [sum_norm_sq_disjoint_ite_sub hF1_sub hF1p_sub hdp.1]
  have hc_eq : (F1p.card : ℝ) = (F1.card : ℝ) := by { exact_mod_cast hdp.2 }
  rw [hc_eq]
  ring
}

/-- **Windowed Pointwise Spectral Criterion for `InfiniteTwos`**: infinitely many windows `[A, N)`
where `‖fromDeletedSpectralLHS‖ > 2 * #seenValues` on `‖z‖ = 1` force `InfiniteTwos`. -/
theorem infinite_twos_of_window_spectral_excess
    (h_win : ∀ K : ℕ, ∃ A N : ℕ, ∃ z : ℂ, K ≤ A ∧ ‖z‖ = 1 ∧
      2 * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ) <
        ‖fromDeletedSpectralLHS vanEckNthTerm A N z‖) :
    InfiniteTwos := by {
  intro K
  rcases h_win K with ⟨A, N, z, hKA, hz, h_gt⟩
  rcases exists_two_in_window_of_deleted_spectral_gt A N z hz h_gt with ⟨n, hn_ioc, hn2⟩
  have hni := Finset.mem_Ioc.mp hn_ioc
  exact ⟨n, by { omega }, hn2⟩
}

/-- **Quarter-Turn (`z = i`) Missing-`2` Skew Criterion for `InfiniteTwos`**: if arbitrarily late
windows `[A, N)` violate the `2 * #seenValues` Gaussian norm bound when `2 mod 4` gaps are
restricted to `d ≥ 6`, then `vanEckNthTerm` takes the value `2` infinitely often. -/
theorem infinite_twos_of_quarter_turn_mod_four_excess
    (h_i : ∀ K : ℕ, ∃ A N : ℕ, K ≤ A ∧
      2 * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ) <
        ‖(1 + Complex.I) * fromModGapPoly vanEckNthTerm A N 4 1 Complex.I +
          2 * (∑ m ∈ (Finset.Ico A N).filter
              (fun m => 6 ≤ vanEckNthTerm (m + 1) ∧ vanEckNthTerm (m + 1) % 4 = 2),
            Complex.I ^ m) +
          (1 - Complex.I) * fromModGapPoly vanEckNthTerm A N 4 3 Complex.I‖) :
    InfiniteTwos := by {
  intro K
  rcases h_i K with ⟨A, N, hKA, h_gt⟩
  by_contra h_none
  push Not at h_none
  have h_no2 : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) ≠ 2 := by {
    intro m hm
    have hmi := Finset.mem_Ico.mp hm
    exact h_none (m + 1) (by { omega })
  }
  have h_skew := two_free_quarter_turn_skew vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) h_no2
  have h_g2 : fromModGapPoly vanEckNthTerm A N 4 2 Complex.I =
      ∑ m ∈ (Finset.Ico A N).filter
          (fun m => 6 ≤ vanEckNthTerm (m + 1) ∧ vanEckNthTerm (m + 1) % 4 = 2),
        Complex.I ^ m := by {
    unfold fromModGapPoly
    rw [h_skew.1]
  }
  rw [← h_g2] at h_gt
  linarith [h_skew.2]
}
