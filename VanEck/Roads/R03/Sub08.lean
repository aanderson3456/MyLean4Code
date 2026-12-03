/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 03.08: Position-Gap Covariance (`2 ∑ (m - A) g(m+1)`) & Two-Half Window Centroid Shift.
-/
import Roads.Road03_NonlinearForestPotentials

namespace R03Sub08

/-! ## Section 1: Isolating Shifted Position-Gap Covariance `2 * ∑ (m - A) * g(m+1)` -/

/-- **Shifted Position-Gap Covariance Identity (`ℕ`)** on `[A, N)` at center `c = A`. -/
theorem isVanEckFrom_pos_gap_cov_eq_nat (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) :
    2 * ∑ m ∈ Finset.Ico A N, (m - A) * g (m + 1) + ∑ m ∈ fromZeroIdx g A N, (m - A) ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g A N, (A - p) ^ 2 =
      ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 + ∑ p ∈ fromLastIdx g A N, (p - A) ^ 2 := by {
  have h_sh := isVanEckFrom_shifted_quadratic_forest_eq_int g M_0 A N (A : ℤ) h_rec hA
  rw [Finset.sum_sub_distrib] at h_sh
  have h_cov : ∑ m ∈ Finset.Ico A N, 2 * ((m : ℤ) - (A : ℤ)) * (g (m + 1) : ℤ) =
      2 * ∑ m ∈ Finset.Ico A N, ((m - A : ℕ) : ℤ) * (g (m + 1) : ℤ) := by {
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => by {
      rw [Int.ofNat_sub (Finset.mem_Ico.mp hm).1]
      ring }) }
  have h_last : ∑ p ∈ fromLastIdx g A N, ((p : ℤ) - (A : ℤ)) ^ 2 =
      ∑ p ∈ fromLastIdx g A N, ((p - A : ℕ) : ℤ) ^ 2 :=
    Finset.sum_congr rfl (fun p hp => by {
      rw [Int.ofNat_sub (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1] })
  have h_zero : ∑ m ∈ fromZeroIdx g A N, ((m : ℤ) - (A : ℤ)) ^ 2 =
      ∑ m ∈ fromZeroIdx g A N, ((m - A : ℕ) : ℤ) ^ 2 :=
    Finset.sum_congr rfl (fun m hm => by {
      rw [Int.ofNat_sub (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1] })
  have h_pre : ∑ p ∈ fromPreAnchorIdx g A N, ((p : ℤ) - (A : ℤ)) ^ 2 =
      ∑ p ∈ fromPreAnchorIdx g A N, ((A - p : ℕ) : ℤ) ^ 2 :=
    Finset.sum_congr rfl (fun p hp => by {
      rw [Int.ofNat_sub (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))]
      ring })
  rw [h_cov, h_last, h_zero, h_pre] at h_sh
  exact Int.ofNat_inj.mp (by {
    push_cast
    linarith })
}

/-- **Shifted Position-Gap Covariance Isolation (`ℤ`)**: `2 * ∑ (m - A) * g(m+1) = M_2 + Δ_quad`. -/
theorem isVanEckFrom_pos_gap_cov_eq_int (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) :
    2 * ∑ m ∈ Finset.Ico A N, ((m - A : ℕ) : ℤ) * (g (m + 1) : ℤ) =
      ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) ^ 2 +
        (∑ p ∈ fromLastIdx g A N, ((p - A : ℕ) : ℤ) ^ 2 -
          ∑ m ∈ fromZeroIdx g A N, ((m - A : ℕ) : ℤ) ^ 2 -
          ∑ p ∈ fromPreAnchorIdx g A N, ((A - p : ℕ) : ℤ) ^ 2) := by {
  have h_nat := congrArg (Nat.cast (R := ℤ)) (isVanEckFrom_pos_gap_cov_eq_nat g M_0 A N h_rec hA)
  push_cast at h_nat
  linarith
}

/-! ## Section 2: Non-Negativity & Sharp Packing Bounds on the Boundary Quadratic Difference -/

/-- **Unconditional Frontier-Minus-Birth Quadratic Non-Negativity** via `k ↦ (k - A)^2` in `ℕ`. -/
theorem isVanEckFrom_zero_shift_sq_le_last_shift_sq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) : ∑ m ∈ fromZeroIdx g A N, (m - A) ^ 2 ≤
      ∑ p ∈ fromLastIdx g A N, (p - A) ^ 2 := by {
  let h : ℕ → ℤ := fun k => ((k - A : ℕ) : ℤ) ^ 2
  have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h
  have h_pre : ∑ p ∈ fromPreAnchorIdx g A N, h p = 0 :=
    Finset.sum_eq_zero (fun p hp => by {
      have hp0 : p - A = 0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))
      simp [h, hp0] })
  have h_nonneg : 0 ≤ ∑ m ∈ Finset.Ico A N, (h m - h (m - g (m + 1))) :=
    Finset.sum_nonneg (fun m _ => by {
      have h_cast : (((m - g (m + 1) - A) ^ 2 : ℕ) : ℤ) ≤ (((m - A) ^ 2 : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.pow_le_pow_left (by { omega }) 2)
      push_cast at h_cast
      dsimp only [h]
      linarith })
  rw [h_pre, sub_zero] at h_law
  dsimp only [h] at h_law
  exact Int.ofNat_le.mp (by {
    push_cast
    linarith })
}

/-- Sharp range-packing upper bound on `∑_{Last} (p - A)^2` against `∑_{Zero} (m - A)^2`. -/
lemma isVanEckFrom_last_shift_sq_le_zero_add_cap (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) : ∑ p ∈ fromLastIdx g A N, (p - A) ^ 2 ≤
      ∑ m ∈ fromZeroIdx g A N, (m - A) ^ 2 +
        (fromZeroIdx g A N).card * (N - A - 1) * (N - A - (fromZeroIdx g A N).card) +
        (fromPreAnchorIdx g A N).card * (N - A - 1 - (fromZeroIdx g A N).card) ^ 2 := by {
  let Z := (fromZeroIdx g A N).card
  let P := (fromPreAnchorIdx g A N).card
  let W := N - A
  have h_inj : ∀ S : Finset ℕ, S ⊆ Finset.Ico A N → Set.InjOn (fun x => x - A) S :=
    fun S hS x hx y hy h_eq => by {
      change x - A = y - A at h_eq
      have hxA := (Finset.mem_Ico.mp (hS hx)).1
      have hyA := (Finset.mem_Ico.mp (hS hy)).1
      omega }
  have hL_inj := h_inj (fromLastIdx g A N) (Finset.filter_subset _ _)
  have hZ_inj := h_inj (fromZeroIdx g A N) (Finset.filter_subset _ _)
  have hL'_sub : (fromLastIdx g A N).image (fun p => p - A) ⊆ Finset.range W := fun y hy => by {
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hpi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by { omega }) }
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  have hZW : Z + P ≤ W := by {
    have hc := (Finset.card_le_card hL'_sub).trans_eq (Finset.card_range W)
    rw [Finset.card_image_of_injOn hL_inj, h_card] at hc
    exact hc }
  have h_mono : Monotone (fun y : ℕ => y ^ 2) := fun a b hab => Nat.pow_le_pow_left hab 2
  have hL_hi := monotone_sum_le_sum_range_rev hL'_sub h_mono
  have hZ_lo := monotone_sum_range_le_sum ((fromZeroIdx g A N).image (fun m => m - A)) h_mono
  rw [Finset.card_image_of_injOn hL_inj, Finset.sum_image (f := fun y => y ^ 2) hL_inj,
    h_card] at hL_hi
  rw [Finset.card_image_of_injOn hZ_inj, Finset.sum_image (f := fun y => y ^ 2) hZ_inj] at hZ_lo
  have h_sp := Finset.sum_range_add (fun j => (W - 1 - j) ^ 2) Z P
  have h_rev := sum_range_rev_sq_eq (N := W) (Z := Z) (by { omega })
  have h_tail : ∑ j ∈ Finset.range P, (W - 1 - (Z + j)) ^ 2 ≤ P * (W - 1 - Z) ^ 2 :=
    (Finset.sum_le_sum (g := fun _ => (W - 1 - Z) ^ 2)
      (fun j _ => Nat.pow_le_pow_left (by { omega }) 2)).trans_eq
      (by { rw [Finset.sum_const, Finset.card_range, smul_eq_mul] })
  change ∑ p ∈ fromLastIdx g A N, (p - A) ^ 2 ≤ ∑ j ∈ Finset.range (Z + P), (W - 1 - j) ^ 2 at hL_hi
  change ∑ j ∈ Finset.range Z, j ^ 2 ≤ ∑ m ∈ fromZeroIdx g A N, (m - A) ^ 2 at hZ_lo
  change ∑ p ∈ fromLastIdx g A N, (p - A) ^ 2 ≤
    ∑ m ∈ fromZeroIdx g A N, (m - A) ^ 2 + Z * (W - 1) * (W - Z) + P * (W - 1 - Z) ^ 2
  linarith
}

/-- **Two-Sided Boundary Quadratic Difference Bounds (`ℤ`)** on `[A, N)`. -/
theorem isVanEckFrom_boundary_quad_diff_bounds (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    let Z := (fromZeroIdx g A N).card
    let P := (fromPreAnchorIdx g A N).card
    let W := N - A
    let P_sq := ∑ p ∈ fromPreAnchorIdx g A N, ((A - p : ℕ) : ℤ) ^ 2
    let Δ := ∑ p ∈ fromLastIdx g A N, ((p - A : ℕ) : ℤ) ^ 2 -
      ∑ m ∈ fromZeroIdx g A N, ((m - A : ℕ) : ℤ) ^ 2 - P_sq
    0 ≤ Δ + P_sq ∧ -P_sq ≤ Δ ∧ Δ ≤ ((Z * (W - 1) * (W - Z) + P * (W - 1 - Z) ^ 2 : ℕ) : ℤ) := by {
  have h_lo := Int.ofNat_le.mpr (isVanEckFrom_zero_shift_sq_le_last_shift_sq g M_0 A N h_rec hA)
  have h_hi := Int.ofNat_le.mpr (isVanEckFrom_last_shift_sq_le_zero_add_cap g M_0 A N h_rec hA)
  have h_pre : 0 ≤ ∑ p ∈ fromPreAnchorIdx g A N, ((A - p : ℕ) : ℤ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  push_cast at h_lo h_hi
  refine ⟨by { linarith }, by { linarith }, ?_⟩
  push_cast
  linarith
}

/-- **Post-Depletion Covariance Sandwich (`Pre = ∅`)**: `M_2 ≤ 2 C ≤ M_2 + Z(W - 1)(W - Z)`. -/
theorem isVanEckFrom_depletion_cov_sandwich (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A N = ∅) :
    let Z := (fromZeroIdx g A N).card
    let W := N - A
    ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 ≤ 2 * ∑ m ∈ Finset.Ico A N, (m - A) * g (m + 1) ∧
      2 * ∑ m ∈ Finset.Ico A N, (m - A) * g (m + 1) ≤
        ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 + Z * (W - 1) * (W - Z) := by {
  have h_eq := isVanEckFrom_pos_gap_cov_eq_nat g M_0 A N h_rec hA
  have h_lo := isVanEckFrom_zero_shift_sq_le_last_shift_sq g M_0 A N h_rec hA
  have h_hi := isVanEckFrom_last_shift_sq_le_zero_add_cap g M_0 A N h_rec hA
  rw [hP0, Finset.sum_empty, add_zero] at h_eq
  rw [hP0, Finset.card_empty, zero_mul, add_zero] at h_hi
  exact ⟨by { omega }, by { omega }⟩
}

/-! ## Section 3: Two-Half Window `[A, A + W)` & `[A + W, A + 2W)` Centroid Shift -/

/-- **Exact Two-Half Sum & Position-Weighted Decomposition** on `[A, A + 2 * W)`. -/
theorem sum_two_halves_cov_decomp (f : ℕ → ℕ) (A W : ℕ) :
    ∑ m ∈ Finset.Ico A (A + 2 * W), f m =
      ∑ m ∈ Finset.Ico A (A + W), f m + ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), f m ∧
    ∑ m ∈ Finset.Ico A (A + 2 * W), (m - A) * f m =
      W * ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), f m +
        ∑ m ∈ Finset.Ico A (A + W), (m - A) * f m +
        ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), (m - (A + W)) * f m := by {
  have h_tot := (Finset.sum_Ico_consecutive f (by { omega } : A ≤ A + W)
    (by { omega } : A + W ≤ A + 2 * W)).symm
  have h_cov := (Finset.sum_Ico_consecutive (fun m => (m - A) * f m)
    (by { omega } : A ≤ A + W) (by { omega } : A + W ≤ A + 2 * W)).symm
  have h_right : ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), (m - A) * f m =
      W * ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), f m +
        ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), (m - (A + W)) * f m := by {
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_lo := (Finset.mem_Ico.mp hm).1
    rw [(by { omega } : m - A = W + (m - (A + W))), add_mul] }
  exact ⟨h_tot, by {
    rw [h_cov, h_right]
    ring }⟩
}

/-- **Two-Half Gap-Sum & Four-Corner-Tight Centroid Shift Bounds** on `[A, A + 2 * W)`. -/
theorem two_halves_gap_sum_and_centroid_bounds (g : ℕ → ℕ) (A W : ℕ) :
    let S_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
    let S_2 := ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), g (m + 1)
    let C := ∑ m ∈ Finset.Ico A (A + 2 * W), (m - A) * g (m + 1)
    W * S_2 ≤ C ∧ C + S_1 + S_2 ≤ W * (S_1 + 2 * S_2) ∧
      2 * (C : ℤ) - (3 * (W : ℤ) - 2) * ((S_1 : ℤ) + (S_2 : ℤ)) ≤
        (W : ℤ) * ((S_2 : ℤ) - (S_1 : ℤ)) ∧
      (W : ℤ) * ((S_2 : ℤ) - (S_1 : ℤ)) ≤ 2 * (C : ℤ) - (W : ℤ) * ((S_1 : ℤ) + (S_2 : ℤ)) := by {
  intro S_1 S_2 C
  have h_half : ∀ a : ℕ, ∑ m ∈ Finset.Ico a (a + W), (m - a) * g (m + 1) +
      ∑ m ∈ Finset.Ico a (a + W), g (m + 1) ≤ W * ∑ m ∈ Finset.Ico a (a + W), g (m + 1) := by {
    intro a
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hmi := Finset.mem_Ico.mp hm
    calc (m - a) * g (m + 1) + g (m + 1) = (m - a + 1) * g (m + 1) := by { ring }
      _ ≤ W * g (m + 1) := Nat.mul_le_mul_right _ (by { omega }) }
  let C_1 := ∑ m ∈ Finset.Ico A (A + W), (m - A) * g (m + 1)
  let C_2 := ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), (m - (A + W)) * g (m + 1)
  have h_dec : C = W * S_2 + C_1 + C_2 := (sum_two_halves_cov_decomp (fun m => g (m + 1)) A W).2
  have h1 : C_1 + S_1 ≤ W * S_1 := h_half A
  have h2 : C_2 + S_2 ≤ W * S_2 := by {
    have h2' := h_half (A + W)
    rw [(by { omega } : A + W + W = A + 2 * W)] at h2'
    exact h2' }
  refine ⟨by { linarith }, by { linarith }, ?_, ?_⟩
  · zify at h_dec h1 h2
    linarith [Nat.cast_nonneg (α := ℤ) C_1, Nat.cast_nonneg (α := ℤ) C_2]
  · zify at h_dec
    linarith [Nat.cast_nonneg (α := ℤ) C_1, Nat.cast_nonneg (α := ℤ) C_2]
}

/-- **Post-Depletion Two-Half Quadratic Centroid Bridge**: large `M_2` forces `S_2 > S_1`! -/
theorem isVanEckFrom_depletion_two_halves_shift (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A (A + 2 * W) = ∅) :
    let S_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
    let S_2 := ∑ m ∈ Finset.Ico (A + W) (A + 2 * W), g (m + 1)
    let M_2 := ∑ m ∈ Finset.Ico A (A + 2 * W), g (m + 1) ^ 2
    let Z := (fromZeroIdx g A (A + 2 * W)).card
    2 * W * S_2 ≤ M_2 + Z * (2 * W - 1) * (2 * W - Z) ∧
      M_2 + 2 * (S_1 + S_2) ≤ 2 * W * (S_1 + 2 * S_2) ∧
      (M_2 : ℤ) - (3 * (W : ℤ) - 2) * ((S_1 : ℤ) + (S_2 : ℤ)) ≤
        (W : ℤ) * ((S_2 : ℤ) - (S_1 : ℤ)) := by {
  have h_cov := isVanEckFrom_depletion_cov_sandwich g M_0 A (A + 2 * W) h_rec hA hP0
  have h_th := two_halves_gap_sum_and_centroid_bounds g A W
  dsimp only at h_cov h_th
  rw [(by { omega } : A + 2 * W - A = 2 * W)] at h_cov
  have h_lo_z := Int.ofNat_le.mpr h_cov.1
  rw [Nat.cast_mul, Nat.cast_ofNat] at h_lo_z
  exact ⟨by { nlinarith [h_cov.2, h_th.1] }, by { nlinarith [h_cov.1, h_th.2.1] },
    by { linarith [h_lo_z, h_th.2.2.1] }⟩
}

/-- **Unconditional `23/24 · L(L - 1)` Position-Gap Covariance Floor** on `2`-free `[A, A + L)`. -/
theorem postAnchor_pos_gap_cov_floor {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    23 * L * (L - 1) ≤
      24 * ∑ m ∈ Finset.Ico A (A + L), (m - A) * g (m + 1) + 58 * (L - 1) := by {
  induction L generalizing A with
  | zero => simp
  | succ L' ih =>
    have h_step : ∑ m ∈ Finset.Ico A (A + (L' + 1)), (m - A) * g (m + 1) =
        ∑ m ∈ Finset.Ico (A + 1) (A + 1 + L'), g (m + 1) +
          ∑ m ∈ Finset.Ico (A + 1) (A + 1 + L'), (m - (A + 1)) * g (m + 1) := by {
      rw [← Finset.sum_Ico_consecutive _ (by { omega } : A ≤ A + 1)
        (by { omega } : A + 1 ≤ A + (L' + 1)), Nat.Ico_succ_singleton A, Finset.sum_singleton,
        Nat.sub_self, zero_mul, zero_add, (by { omega } : A + (L' + 1) = A + 1 + L'),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm_lo := (Finset.mem_Ico.mp hm).1
      rw [(by { omega } : m - A = 1 + (m - (A + 1))), add_mul, one_mul] }
    have h_pa1 := isPostAnchorTwoFree_mono (by { omega } : A ≤ A + 1) h
    have h_m1 := postAnchor_first_moment_floor (A + 1) L' h_pa1
    have h_ih := ih (A + 1) h_pa1
    rw [h_step]
    cases L' with
    | zero => simp
    | succ k =>
      change 23 * (k + 2) * (k + 1) ≤
        24 * (∑ m ∈ Finset.Ico (A + 1) (A + 1 + (k + 1)), g (m + 1) +
          ∑ m ∈ Finset.Ico (A + 1) (A + 1 + (k + 1)), (m - (A + 1)) * g (m + 1)) + 58 * (k + 1)
      change 23 * (k + 1) * k ≤
        24 * ∑ m ∈ Finset.Ico (A + 1) (A + 1 + (k + 1)), (m - (A + 1)) * g (m + 1) + 58 * k at h_ih
      nlinarith
}

end R03Sub08
