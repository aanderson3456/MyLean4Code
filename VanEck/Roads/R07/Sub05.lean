/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 07.05: Quadratic Signed Parity-Weighted Return-Forest Identity (`h(k) = k^2 * (-1)^k`).
-/
import Roads.Road07_ParityCascadeAndEvens
import Roads.Road03_NonlinearForestPotentials

namespace R07Sub05

/-! ## Section 1: Pointwise Alternating Quadratic Differences & Windowed Forest Split -/

/-- Windowed quadratic alternating boundary `∑_Last - ∑_Zero - ∑_Pre` for `k^2 * (-1)^k`. -/
def quadParityBoundary (g : ℕ → ℕ) (A N : ℕ) : ℤ :=
  ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p - ∑ m ∈ fromZeroIdx g A N,
    (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p

/-- Shifted quadratic alternating differences along `d ≤ m` for center `c : ℤ` (even vs odd `d`). -/
lemma shifted_quad_neg_one_pow_sub_even_and_odd {m d : ℕ} (c : ℤ) (hd : d ≤ m) :
    (d % 2 = 0 → ((m : ℤ) - c) ^ 2 * (-1 : ℤ) ^ m - (((m - d : ℕ) : ℤ) - c) ^ 2 *
      (-1 : ℤ) ^ (m - d) = (2 * ((m : ℤ) - c) * (d : ℤ) - (d : ℤ) ^ 2) * (-1 : ℤ) ^ m) ∧
    (d % 2 = 1 → ((m : ℤ) - c) ^ 2 * (-1 : ℤ) ^ m - (((m - d : ℕ) : ℤ) - c) ^ 2 *
      (-1 : ℤ) ^ (m - d) = (((m : ℤ) - c) ^ 2 + ((m : ℤ) - (d : ℤ) - c) ^ 2) * (-1 : ℤ) ^ m) := by {
  refine ⟨fun hev => ?_, fun hodd => ?_⟩
  · rw [neg_one_pow_eq_of_even_sub hd hev, Nat.cast_sub hd]
    ring
  · rw [neg_one_pow_eq_neg_of_odd_sub hd hodd, Nat.cast_sub hd]
    ring
}

/-- **Shifted Quadratic Signed Parity-Weighted Return-Forest Identity** for center `c : ℤ`. -/
theorem isVanEckFrom_shifted_quadratic_parity_balance (g : ℕ → ℕ) (M_0 A N : ℕ) (c : ℤ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ fromOddGapIdx g A N, (((m : ℤ) - c) ^ 2 + ((m : ℤ) - (g (m + 1) : ℤ) - c) ^ 2) *
        (-1 : ℤ) ^ m + ∑ m ∈ fromPosEvenGapIdx g A N,
        (2 * ((m : ℤ) - c) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      ∑ p ∈ fromLastIdx g A N, ((p : ℤ) - c) ^ 2 * (-1 : ℤ) ^ p - ∑ m ∈ fromZeroIdx g A N,
        ((m : ℤ) - c) ^ 2 * (-1 : ℤ) ^ m - ∑ p ∈ fromPreAnchorIdx g A N,
        ((p : ℤ) - c) ^ 2 * (-1 : ℤ) ^ p := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA
    (fun k => ((k : ℤ) - c) ^ 2 * (-1 : ℤ) ^ k), sum_chain_diff_eq_sum_fromPosIdx,
    ← sum_fromOddGapIdx_add_fromPosEvenGapIdx g A N]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun m hm => ?_))
    (Finset.sum_congr rfl (fun m hm => ?_))
  · have hle := isVanEckFrom_succ_le g M_0 m h_rec
      (le_trans hA (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
    exact ((shifted_quad_neg_one_pow_sub_even_and_odd c hle).2 (Finset.mem_filter.mp hm).2).symm
  · have hle := isVanEckFrom_succ_le g M_0 m h_rec
      (le_trans hA (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
    exact ((shifted_quad_neg_one_pow_sub_even_and_odd c hle).1 (Finset.mem_filter.mp hm).2.2).symm
}

/-- **Windowed Quadratic Parity Conservation Law** (`h(k) = (k : ℤ)^2 * (-1 : ℤ)^k`). -/
theorem isVanEckFrom_quadratic_parity_balance (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ fromOddGapIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m +
      ∑ m ∈ fromPosEvenGapIdx g A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) *
        (-1 : ℤ) ^ m = ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 2 * (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p := by {
  have h0 := isVanEckFrom_shifted_quadratic_parity_balance g M_0 A N 0 h_rec hA
  simp only [sub_zero] at h0
  exact h0
}

/-! ## Section 2: Dual Even-Gap Deficit & `OnlyOddsAndZerosFrom` Specializations -/

/-- **Dual Quadratic Even-Gap Deficit Law**: isolates `fromPosEvenGapIdx` via `(m - g(m+1))^2`. -/
theorem isVanEckFrom_quadratic_even_gap_deficit (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    quadParityBoundary g A N - ∑ m ∈ fromPosIdx g A N,
        ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      -2 * ∑ m ∈ fromPosEvenGapIdx g A N, (m - g (m + 1) : ℤ) ^ 2 * (-1 : ℤ) ^ m ∧
    ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p + ∑ m ∈ fromZeroIdx g A N,
        (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p +
        ∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) ^ 2 * (-1 : ℤ) ^ m -
        2 * ∑ m ∈ fromPosEvenGapIdx g A N, (m - g (m + 1) : ℤ) ^ 2 * (-1 : ℤ) ^ m := by {
  have h_d1 : quadParityBoundary g A N - ∑ m ∈ fromPosIdx g A N,
      ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      -2 * ∑ m ∈ fromPosEvenGapIdx g A N, (m - g (m + 1) : ℤ) ^ 2 * (-1 : ℤ) ^ m := by {
    rw [quadParityBoundary, ← isVanEckFrom_quadratic_parity_balance g M_0 A N h_rec hA,
      ← sum_fromOddGapIdx_add_fromPosEvenGapIdx g A N, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by { ring }) }
  have h_alg : ∑ m ∈ fromPosIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ fromPosIdx g A N, (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ m ∈ fromPosIdx g A N,
        (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m := by {
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by { ring }) }
  have h_m := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (m : ℤ) ^ 2 * (-1 : ℤ) ^ m)
  have h_c := sum_fromPosIdx_add_fromZeroIdx g A N
    (fun m => (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m)
  rw [Finset.sum_eq_zero (s := fromZeroIdx g A N) (fun m hm => by {
    rw [(Finset.mem_filter.mp hm).2]
    simp }), add_zero] at h_c
  refine ⟨h_d1, ?_⟩
  rw [quadParityBoundary, h_alg, h_c] at h_d1
  linarith
}

/-- Exact closed form for `∑ m^2 * (-1)^m` on even-length windows `[A, A + 2 * L)`. -/
lemma sum_sq_neg_one_pow_Ico_even (A L : ℕ) :
    ∑ m ∈ Finset.Ico A (A + 2 * L), (m : ℤ) ^ 2 * (-1 : ℤ) ^ m =
      -(L : ℤ) * (2 * (A : ℤ) + 2 * (L : ℤ) - 1) * (-1 : ℤ) ^ A := by {
  induction L with
  | zero => simp
  | succ k ih =>
    have hp0 : (-1 : ℤ) ^ (A + 2 * k) = (-1 : ℤ) ^ A := by {
      rw [pow_add, pow_mul]
      norm_num }
    have hp1 : (-1 : ℤ) ^ (A + 2 * k + 1) = -(-1 : ℤ) ^ A := by {
      rw [pow_add, pow_one, hp0]
      ring }
    rw [(by { omega } : A + 2 * (k + 1) = A + 2 * k + 1 + 1),
      Finset.sum_Ico_succ_top (by { omega }), Finset.sum_Ico_succ_top (by { omega }), ih, hp0, hp1]
    push_cast
    ring
}

/-- **Quadratic Parity Specializations under `OnlyOddsAndZerosFrom`** (`max M_0 N_0 ≤ A`). -/
theorem onlyOddsFrom_quadratic_parity_balance (g : ℕ → ℕ) (M_0 N_0 A N L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0) (hA : max M_0 N_0 ≤ A) :
    ∑ m ∈ fromPosIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
        quadParityBoundary g A N ∧
    ∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ m ∈ fromZeroIdx g A N,
        (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p +
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p ∧
    ∑ m ∈ Finset.Ico A (A + 2 * L),
        (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m =
      -2 * (L : ℤ) * (2 * (A : ℤ) + 2 * (L : ℤ) - 1) * (-1 : ℤ) ^ A - ∑ m ∈ fromZeroIdx g A
        (A + 2 * L), (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ p ∈ fromLastIdx g A (A + 2 * L),
        (p : ℤ) ^ 2 * (-1 : ℤ) ^ p + ∑ p ∈ fromPreAnchorIdx g A (A + 2 * L),
        (p : ℤ) ^ 2 * (-1 : ℤ) ^ p := by {
  have hd_N := isVanEckFrom_quadratic_even_gap_deficit g M_0 A N h_rec (by { omega })
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A N h_odds (by { omega }),
    Finset.sum_empty] at hd_N
  have hd_L := (isVanEckFrom_quadratic_even_gap_deficit g M_0 A (A + 2 * L) h_rec (by { omega })).2
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A (A + 2 * L) h_odds (by { omega }),
    Finset.sum_empty, sum_sq_neg_one_pow_Ico_even A L] at hd_L
  exact ⟨by { linarith [hd_N.1] }, by { linarith [hd_N.2] }, by { linarith [hd_L] }⟩
}

/-! ## Section 3: Triangle-Inequality, Cauchy–Schwarz & `[C1]` Defect Theorems -/

/-- Alternating `Finset ℕ` toolkit over `ℤ`: sign-square invariance, triangle & Cauchy–Schwarz. -/
lemma abs_and_cauchy_schwarz_alt_int (S : Finset ℕ) (w a d : ℕ → ℤ) :
    (∀ (x : ℤ) (m : ℕ), (x * (-1 : ℤ) ^ m) ^ 2 = x ^ 2) ∧
    ((∀ m ∈ S, 0 ≤ w m) → |∑ m ∈ S, w m * (-1 : ℤ) ^ m| ≤ ∑ m ∈ S, w m) ∧
    (∑ m ∈ S, w m) ^ 2 ≤ (S.card : ℤ) * ∑ m ∈ S, w m ^ 2 ∧
    (∑ m ∈ S, (2 * a m * d m - d m ^ 2) * (-1 : ℤ) ^ m) ^ 2 ≤
      (∑ m ∈ S, d m ^ 2) * (∑ m ∈ S, (2 * a m - d m) ^ 2) := by {
  have h_sq : ∀ (x : ℤ) (m : ℕ), (x * (-1 : ℤ) ^ m) ^ 2 = x ^ 2 := fun x m => by {
    rcases neg_one_pow_eq_one_or_neg_one m with h1 | hm1
    · rw [h1, mul_one]
    · rw [hm1]
      ring }
  refine ⟨h_sq, fun hw => (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl
    (fun m hm => ?_)), ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (hw m hm)]
    rcases neg_one_pow_eq_one_or_neg_one m with h1 | hm1
    · rw [h1, abs_one, mul_one]
    · rw [hm1, abs_neg, abs_one, mul_one]
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq S w (fun _ => (1 : ℤ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hc
    linarith
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq S d (fun m => (2 * a m - d m) * (-1 : ℤ) ^ m)
    rw [Finset.sum_congr rfl (fun m _ => (by { ring } :
        d m * ((2 * a m - d m) * (-1 : ℤ) ^ m) = (2 * a m * d m - d m ^ 2) * (-1 : ℤ) ^ m)),
      Finset.sum_congr rfl (fun m _ => h_sq _ m)] at hc
    exact hc
}

/-- **Quadratic Parity Triangle-Inequality Bounds** (`|PosEven| * (N - 1)^2` defect cap). -/
theorem isVanEckFrom_quadratic_parity_triangle_bounds (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    |quadParityBoundary g A N| ≤ ∑ m ∈ fromOddGapIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2)
      + ∑ m ∈ fromPosEvenGapIdx g A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) ∧
    |quadParityBoundary g A N -
      ∑ m ∈ fromOddGapIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m| ≤
        ∑ m ∈ fromPosEvenGapIdx g A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) ∧
    ∑ m ∈ fromPosEvenGapIdx g A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) ≤
      ((fromPosEvenGapIdx g A N).card : ℤ) * ((N - 1 : ℕ) : ℤ) ^ 2 := by {
  have h_bal := isVanEckFrom_quadratic_parity_balance g M_0 A N h_rec hA
  have h_odd := (abs_and_cauchy_schwarz_alt_int (fromOddGapIdx g A N)
    (fun m => (m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) 0 0).2.1
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h_ev := (abs_and_cauchy_schwarz_alt_int (fromPosEvenGapIdx g A N)
    (fun m => 2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) 0 0).2.1 (fun m hm => by {
      have hle : (g (m + 1) : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr (isVanEckFrom_succ_le g M_0 m h_rec
        (le_trans hA (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1))
      have hnn : (0 : ℤ) ≤ (g (m + 1) : ℤ) := Nat.cast_nonneg _
      nlinarith })
  refine ⟨?_, ?_, (Finset.sum_le_sum (fun m hm => ?_)).trans_eq
    (by { rw [Finset.sum_const, nsmul_eq_mul] })⟩
  · rw [quadParityBoundary, ← h_bal]
    exact (abs_add_le _ _).trans (add_le_add h_odd h_ev)
  · rw [quadParityBoundary, ← h_bal, add_sub_cancel_left]
    exact h_ev
  · have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hm_le : (m : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := Nat.cast_le.mpr (by { omega })
    have hmn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((m : ℤ) - (g (m + 1) : ℤ))]
}

/-- **Unsigned Quadratic Sandwich under `OnlyOddsAndZerosFrom`**. -/
theorem onlyOddsFrom_quadratic_unsigned_sandwich (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0) (hA : max M_0 N_0 ≤ A) :
    ∑ m ∈ fromPosIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) =
      2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) ^ 2 - ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 2 + ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 ∧
    |quadParityBoundary g A N| ≤
      2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) ^ 2 - ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 2 + ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 := by {
  have h_q := isVanEckFrom_quadratic_forest_eq_int g M_0 A N h_rec (by { omega })
  have h_c := sum_fromPosIdx_add_fromZeroIdx g A N
    (fun m => 2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2)
  rw [Finset.sum_eq_zero (s := fromZeroIdx g A N) (fun m hm => by {
    rw [(Finset.mem_filter.mp hm).2]
    simp }), add_zero] at h_c
  have h_m := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (m : ℤ) ^ 2)
  have h_pos : ∑ m ∈ fromPosIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) =
      2 * ∑ m ∈ fromPosIdx g A N, (m : ℤ) ^ 2 -
        ∑ m ∈ fromPosIdx g A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) := by {
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by { ring }) }
  have h_tri := (isVanEckFrom_quadratic_parity_triangle_bounds g M_0 A N h_rec (by { omega })).1
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A N h_odds (by { omega }),
    Finset.sum_empty, add_zero,
    fromOddGapIdx_eq_fromPosIdx_of_onlyOddsFrom g N_0 A N h_odds (by { omega })] at h_tri
  exact ⟨by { linarith }, by { linarith }⟩
}

/-- **Cauchy–Schwarz Bounds on Quadratic Parity-Forest Sums & Second Gap Moments**. -/
theorem isVanEckFrom_quadratic_parity_cauchy_bounds (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (quadParityBoundary g A N) ^ 2 ≤ ((fromPosIdx g A N).card : ℤ) *
      (∑ m ∈ fromOddGapIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) ^ 2 +
        ∑ m ∈ fromPosEvenGapIdx g A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) ^ 2) ∧
    (quadParityBoundary g A N -
      ∑ m ∈ fromOddGapIdx g A N, ((m : ℤ) ^ 2 + (m - g (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m) ^ 2 ≤
        (∑ m ∈ fromPosEvenGapIdx g A N, (g (m + 1) : ℤ) ^ 2) *
          (∑ m ∈ fromPosEvenGapIdx g A N, (2 * (m : ℤ) - (g (m + 1) : ℤ)) ^ 2) ∧
    (OnlyOddsAndZerosFrom g N_0 → N_0 ≤ A →
      (2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ m ∈ fromZeroIdx g A N,
        (m : ℤ) ^ 2 * (-1 : ℤ) ^ m - ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p +
          ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 * (-1 : ℤ) ^ p) ^ 2 ≤
        (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) ^ 2) *
          (∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) - (g (m + 1) : ℤ)) ^ 2)) := by {
  have h_sq := (abs_and_cauchy_schwarz_alt_int ∅ 0 0 0).1
  let h : ℕ → ℤ := fun k => (k : ℤ) ^ 2 * (-1 : ℤ) ^ k
  have h_cs := (abs_and_cauchy_schwarz_alt_int (fromPosIdx g A N)
    (fun m => h m - h (m - g (m + 1))) 0 0).2.2.1
  rw [← sum_chain_diff_eq_sum_fromPosIdx g A N h,
    isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h, ← quadParityBoundary,
    ← sum_fromOddGapIdx_add_fromPosEvenGapIdx g A N (fun m => (h m - h (m - g (m + 1))) ^ 2),
    Finset.sum_congr (s₁ := fromOddGapIdx g A N) rfl (fun m hm => by {
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hs := (shifted_quad_neg_one_pow_sub_even_and_odd 0
        (isVanEckFrom_succ_le g M_0 m h_rec (by { omega }))).2 (Finset.mem_filter.mp hm).2
      simp only [sub_zero] at hs
      exact (congrArg (· ^ 2) hs).trans (h_sq _ m) }),
    Finset.sum_congr (s₁ := fromPosEvenGapIdx g A N) rfl (fun m hm => by {
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hs := (shifted_quad_neg_one_pow_sub_even_and_odd 0
        (isVanEckFrom_succ_le g M_0 m h_rec (by { omega }))).1 (Finset.mem_filter.mp hm).2.2
      simp only [sub_zero] at hs
      exact (congrArg (· ^ 2) hs).trans (h_sq _ m) })] at h_cs
  refine ⟨h_cs, ?_, fun h_odds hNA => ?_⟩
  · rw [quadParityBoundary, ← isVanEckFrom_quadratic_parity_balance g M_0 A N h_rec hA,
      add_sub_cancel_left]
    exact (abs_and_cauchy_schwarz_alt_int (fromPosEvenGapIdx g A N) 0
      (fun m => (m : ℤ)) (fun m => (g (m + 1) : ℤ))).2.2.2
  · rw [← (onlyOddsFrom_quadratic_parity_balance g M_0 N_0 A N 0 h_rec h_odds (by { omega })).2.1]
    exact (abs_and_cauchy_schwarz_alt_int (Finset.Ico A N) 0
      (fun m => (m : ℤ)) (fun m => (g (m + 1) : ℤ))).2.2.2
}

/-- **Exact Quadratic Parity-Forest Equivalence for `[C1]` (`InfinitePosEvens`)**. -/
theorem infinitePosEvens_iff_quad_parity_defect :
    InfinitePosEvens ↔ ∀ N_0, ∃ A ≥ N_0, quadParityBoundary vanEckNthTerm A (A + 2) ≠
      ∑ m ∈ fromPosIdx vanEckNthTerm A (A + 2),
        ((m : ℤ) ^ 2 + (m - vanEckNthTerm (m + 1) : ℤ) ^ 2) * (-1 : ℤ) ^ m := by {
  refine ⟨fun h_inf N_0 => ?_, fun h_ex => ?_⟩
  · rcases exists_last_pos_even_before_zero h_inf (max N_0 2) with ⟨n_last, hnl_gt, h_sing⟩
    let A := n_last - 1
    refine ⟨A, by { omega }, fun heq => ?_⟩
    have hd := (isVanEckFrom_quadratic_even_gap_deficit vanEckNthTerm 0 A (A + 2)
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A)).1
    rw [(by { omega } : A + 2 * 1 = A + 2)] at h_sing
    rw [heq, sub_self, h_sing, Finset.sum_singleton] at hd
    have hm : A ∈ fromPosEvenGapIdx vanEckNthTerm A (A + 2) :=
      h_sing.symm ▸ Finset.mem_singleton_self A
    have hl := isVanEckFrom_pos_link vanEckNthTerm 0 A (vanEckNthTerm_isVanEckFrom 0)
      (Nat.zero_le A) (Finset.mem_filter.mp hm).2.1
    have h_anc : 0 < A - vanEckNthTerm (A + 1) := by {
      by_contra h0
      rw [(by { omega } : A - vanEckNthTerm (A + 1) = 0)] at hl
      exact hl.2.2 1 (by { omega }) (by { omega }) ((rfl : vanEckNthTerm 1 = 0).trans hl.2.1) }
    have h_anc_z : (0 : ℤ) < ((A - vanEckNthTerm (A + 1) : ℕ) : ℤ) := Nat.cast_pos.mpr h_anc
    have h_pos : (0 : ℤ) < ((A : ℤ) - (vanEckNthTerm (A + 1) : ℤ)) ^ 2 := by {
      rw [← Int.ofNat_sub hl.1]
      exact pow_pos h_anc_z 2 }
    rcases neg_one_pow_eq_one_or_neg_one A with h1 | hm1
    · linarith [h1 ▸ hd]
    · linarith [hm1 ▸ hd]
  · rw [infinitePosEvens_iff_no_onlyOddsAndZerosAfter]
    intro N_0 h_odds
    rcases h_ex N_0 with ⟨A, hA_ge, hne⟩
    exact hne (onlyOddsFrom_quadratic_parity_balance vanEckNthTerm 0 N_0 A (A + 2) 0
      (vanEckNthTerm_isVanEckFrom 0) h_odds (by { omega })).1.symm
}

end R07Sub05
