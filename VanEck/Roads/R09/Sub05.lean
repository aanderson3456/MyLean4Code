/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 09.05: Coupling H = 5 Second-Moment Floor With Road 03 Quadratic Forest Identities.
-/
import Roads.Road09_SymbolicAutomataAndEntropy
import Roads.Road03_NonlinearForestPotentials

namespace R09Sub05
open Road09

/-- Post-birth `2`-free, `(1, 1)`-free `IsVanEckFrom` hypotheses for `H = 5` on `[A, A + L)`. -/
def IsH5TwoFreeWindow (g : ℕ → ℕ) (M_0 A L : ℕ) : Prop :=
  IsVanEckFrom g M_0 ∧ M_0 ≤ A ∧ (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) ∧
    (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
    (∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0)

/-- Scaled empirical variance numerator `L * ∑ g(m+1)^2 - (∑ g(m+1))^2` on `[A, A + L)`. -/
def windowVarNum (g : ℕ → ℕ) (A L : ℕ) : ℕ :=
  L * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2) - (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) ^ 2

/-- **Horizon `H = 5` Pow-2 Moment Bridge (`161/11`, `2.58x` Road 03's `17/3`) & Realizability**. -/
theorem isH5TwoFreeWindow_moments_and_vanEck (g : ℕ → ℕ) (M_0 A_0 : ℕ) :
    (∀ A L, IsH5TwoFreeWindow g M_0 A L →
      3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 12 ∧
        161 * L ≤ 11 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2) + 1031 ∧
        11 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤ 4 * L + 34 ∧
        7 * (fromZeroIdx g A (A + L)).card ≤ 2 * L + 12) ∧
    (∀ A L, 66 ≤ A → (∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) →
      IsH5TwoFreeWindow vanEckNthTerm 0 A L) ∧
    (IsPostAnchorTwoFree g M_0 A_0 →
      ∃ A_5 ≥ A_0, ∀ A ≥ A_5, ∀ L, IsH5TwoFreeWindow g M_0 A L) := by {
  refine ⟨fun A L ⟨hrec, hA, hno2, hno11, hpost⟩ => ?_, fun A L hA66 hno2 => ?_, fun hpa => ?_⟩
  · have hm := horizon_H5_moment_and_density_bounds g M_0 A L hrec hA hno2 hno11 hpost
    have hsq : ∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1) =
        ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 :=
      Finset.sum_congr rfl (fun m _ => (sq (g (m + 1))).symm)
    rw [hsq] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  · refine ⟨vanEckNthTerm_isVanEckFrom 0, Nat.zero_le A, hno2,
      fun j _ _ => vanEck_no_consecutive_ones j, fun t _ _ =>
        vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega }) (by { omega })⟩
  · rcases hpa with ⟨_, hrec, hMA, hno2, hno11, _, _⟩
    rcases exists_post_small_births_cut g M_0 5 hrec with ⟨M_5, _, hM5⟩
    exact ⟨max A_0 M_5, Nat.le_max_left _ _, fun A hA L => ⟨hrec, by { omega },
      fun j hj1 _ => hno2 j (by { omega }), fun j hj1 _ => hno11 j (by { omega }),
      fun t _ hle => hM5 (A + t) (by { omega }) hle⟩⟩
}

/-- **Positive-Split Refinement of Road 03's Quadratic Forest Identity (`ℕ`)**. -/
lemma isVanEckFrom_quadratic_forest_pos_decomp (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    2 * ∑ m ∈ Finset.Ico A N, m * g (m + 1) = 2 * ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 +
        2 * ∑ m ∈ Finset.Ico A N, (m - g (m + 1)) * g (m + 1) ∧
      ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 + 2 * ∑ m ∈ Finset.Ico A N, (m - g (m + 1)) * g (m + 1) +
        ∑ m ∈ fromZeroIdx g A N, m ^ 2 + ∑ p ∈ fromPreAnchorIdx g A N, p ^ 2 =
          ∑ p ∈ fromLastIdx g A N, p ^ 2 ∧
      A * ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ ∑ m ∈ Finset.Ico A N, m * g (m + 1) := by {
  have h_pt : ∑ m ∈ Finset.Ico A N, m * g (m + 1) =
      ∑ m ∈ Finset.Ico A N, (g (m + 1) ^ 2 + (m - g (m + 1)) * g (m + 1)) :=
    Finset.sum_congr rfl (fun m hm => by {
      have hle := isVanEckFrom_succ_le g M_0 m h_rec (hA.trans (Finset.mem_Ico.mp hm).1)
      let d := g (m + 1)
      let u := m - d
      have hm_eq : m = d + u := (Nat.add_sub_of_le hle).symm
      change m * d = d ^ 2 + u * d
      rw [hm_eq]
      ring
    })
  have h_qf := isVanEckFrom_quadratic_forest_eq_nat g M_0 A N h_rec hA
  rw [Finset.sum_add_distrib] at h_pt
  have h_lo : A * ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ ∑ m ∈ Finset.Ico A N, m * g (m + 1) :=
    (Finset.mul_sum _ _ _).trans_le
      (Finset.sum_le_sum (fun m hm => Nat.mul_le_mul_right _ (Finset.mem_Ico.mp hm).1))
  exact ⟨by { omega }, by { omega }, h_lo⟩
}

/-- **Coupled `H = 5` + Left-Quadratic Forest Bounds on `2 * ∑ m * g(m + 1)` & Frontier**. -/
theorem h5_left_quadratic_forest_and_pos_cov_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (hw : IsH5TwoFreeWindow g M_0 A L) :
    161 * L + 11 * ∑ p ∈ fromLastIdx g A (A + L), p ^ 2 ≤
        11 * (2 * ∑ m ∈ Finset.Ico A (A + L), m * g (m + 1)) +
          11 * ∑ m ∈ fromZeroIdx g A (A + L), m ^ 2 +
          11 * ∑ p ∈ fromPreAnchorIdx g A (A + L), p ^ 2 + 1031 ∧
      161 * (L : ℤ) - 1031 + 11 * (∑ p ∈ fromLastIdx g A (A + L), (p : ℤ) ^ 2 -
          ∑ m ∈ fromZeroIdx g A (A + L), (m : ℤ) ^ 2 -
          ∑ p ∈ fromPreAnchorIdx g A (A + L), (p : ℤ) ^ 2) ≤
        11 * (2 * ∑ m ∈ Finset.Ico A (A + L), (m : ℤ) * (g (m + 1) : ℤ)) ∧
      161 * L + 22 * ∑ m ∈ Finset.Ico A (A + L), (m - g (m + 1)) * g (m + 1) +
          11 * ∑ m ∈ fromZeroIdx g A (A + L), m ^ 2 +
          11 * ∑ p ∈ fromPreAnchorIdx g A (A + L), p ^ 2 ≤
        11 * ∑ p ∈ fromLastIdx g A (A + L), p ^ 2 + 1031 ∧
      322 * L + 22 * ∑ m ∈ Finset.Ico A (A + L), (m - g (m + 1)) * g (m + 1) ≤
        11 * (2 * ∑ m ∈ Finset.Ico A (A + L), m * g (m + 1)) + 2062 ∧
      6 * A * L ≤ 2 * ∑ m ∈ Finset.Ico A (A + L), m * g (m + 1) + 24 * A := by {
  have hm := (isH5TwoFreeWindow_moments_and_vanEck g M_0 0).1 A L hw
  have hq := isVanEckFrom_quadratic_forest_eq_nat g M_0 A (A + L) hw.1 hw.2.1
  have hd := isVanEckFrom_quadratic_forest_pos_decomp g M_0 A (A + L) hw.1 hw.2.1
  have hb1 : 161 * L + 11 * ∑ p ∈ fromLastIdx g A (A + L), p ^ 2 ≤
      11 * (2 * ∑ m ∈ Finset.Ico A (A + L), m * g (m + 1)) +
        11 * ∑ m ∈ fromZeroIdx g A (A + L), m ^ 2 +
        11 * ∑ p ∈ fromPreAnchorIdx g A (A + L), p ^ 2 + 1031 := by { omega }
  have hb2 : 161 * (L : ℤ) - 1031 + 11 * (∑ p ∈ fromLastIdx g A (A + L), (p : ℤ) ^ 2 -
        ∑ m ∈ fromZeroIdx g A (A + L), (m : ℤ) ^ 2 -
        ∑ p ∈ fromPreAnchorIdx g A (A + L), (p : ℤ) ^ 2) ≤
      11 * (2 * ∑ m ∈ Finset.Ico A (A + L), (m : ℤ) * (g (m + 1) : ℤ)) := by {
    zify at hb1
    linarith
  }
  have hcut : 6 * A * L ≤ 2 * ∑ m ∈ Finset.Ico A (A + L), m * g (m + 1) + 24 * A := by {
    nlinarith [Nat.mul_le_mul_left A hm.1, hd.2.2]
  }
  exact ⟨hb1, hb2, by { omega }, by { omega }, hcut⟩
}

/-- **Coupled `H = 5` + Right-Quadratic Return-Forest Squeeze** (`isVanEckFrom_right_quadratic`). -/
theorem h5_right_quadratic_forest_squeeze (g : ℕ → ℕ) (M_0 A L : ℕ)
    (hw : IsH5TwoFreeWindow g M_0 A L) :
    161 * L + 22 * ∑ m ∈ Finset.Ico A (A + L), (A + L - 1 - m) * g (m + 1) +
        11 * ∑ p ∈ fromLastIdx g A (A + L), (A + L - 1 - p) ^ 2 ≤
      11 * ∑ m ∈ fromZeroIdx g A (A + L), (A + L - 1 - m) ^ 2 +
        11 * ∑ p ∈ fromPreAnchorIdx g A (A + L), (A + L - 1 - p) ^ 2 + 1031 ∧
    (fromPreAnchorIdx g A (A + L) = ∅ →
      161 * L + 22 * ∑ m ∈ Finset.Ico A (A + L), (A + L - 1 - m) * g (m + 1) +
          11 * ∑ p ∈ fromLastIdx g A (A + L), (A + L - 1 - p) ^ 2 ≤
        11 * (fromZeroIdx g A (A + L)).card * (L - 1) ^ 2 + 1031) := by {
  have hm2 := ((isH5TwoFreeWindow_moments_and_vanEck g M_0 0).1 A L hw).2.1
  have hrq := isVanEckFrom_right_quadratic_forest_eq g M_0 A (A + L) hw.1 hw.2.1
  have hcov : ∑ m ∈ Finset.Ico A (A + L), 2 * (A + L - 1 - m) * g (m + 1) =
      2 * ∑ m ∈ Finset.Ico A (A + L), (A + L - 1 - m) * g (m + 1) :=
    (Finset.sum_congr rfl (fun _ _ => by { ring })).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_add_distrib, hcov] at hrq
  have hmain : 161 * L + 22 * ∑ m ∈ Finset.Ico A (A + L), (A + L - 1 - m) * g (m + 1) +
      11 * ∑ p ∈ fromLastIdx g A (A + L), (A + L - 1 - p) ^ 2 ≤
      11 * ∑ m ∈ fromZeroIdx g A (A + L), (A + L - 1 - m) ^ 2 +
        11 * ∑ p ∈ fromPreAnchorIdx g A (A + L), (A + L - 1 - p) ^ 2 + 1031 := by { omega }
  refine ⟨hmain, fun hP0 => ?_⟩
  have hZ_ub : ∑ m ∈ fromZeroIdx g A (A + L), (A + L - 1 - m) ^ 2 ≤
      (fromZeroIdx g A (A + L)).card * (L - 1) ^ 2 := by {
    have hc : (fromZeroIdx g A (A + L)).card * (L - 1) ^ 2 =
        ∑ _m ∈ fromZeroIdx g A (A + L), (L - 1) ^ 2 := by { rw [Finset.sum_const, smul_eq_mul] }
    rw [hc]
    exact Finset.sum_le_sum (fun m hm => Nat.pow_le_pow_left (by {
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      omega }) 2)
  }
  rw [hP0, Finset.sum_empty, mul_zero, add_zero] at hmain
  nlinarith
}

/-- **Coupled `H = 5` + Lagrange Variance Bounds** (`≥ 62/11 = 5.64` at mean `3`). -/
theorem h5_lagrange_variance_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (hw : IsH5TwoFreeWindow g M_0 A L) :
    let S := Finset.Ico A (A + L)
    let M_1 := ∑ m ∈ S, g (m + 1)
    M_1 ^ 2 + windowVarNum g A L = L * ∑ m ∈ S, g (m + 1) ^ 2 ∧
      2 * (windowVarNum g A L : ℤ) =
        ∑ x ∈ S, ∑ y ∈ S, ((g (x + 1) : ℤ) - (g (y + 1) : ℤ)) ^ 2 ∧
      161 * L ^ 2 ≤ 11 * M_1 ^ 2 + 11 * windowVarNum g A L + 1031 * L ∧
      161 * (L : ℤ) ^ 2 - 11 * (M_1 : ℤ) ^ 2 - 1031 * (L : ℤ) ≤ 11 * (windowVarNum g A L : ℤ) ∧
      (M_1 ≤ 3 * L → 62 * L ^ 2 ≤ 11 * windowVarNum g A L + 1031 * L) ∧
      (5 * M_1 ≤ 19 * L → 54 * L ^ 2 ≤ 275 * windowVarNum g A L + 25775 * L) := by {
  dsimp only
  let S := Finset.Ico A (A + L)
  let M_1 := ∑ m ∈ S, g (m + 1)
  have hcard : S.card = L := (Nat.card_Ico A (A + L)).trans (by { omega })
  have hcs := finset_cauchy_schwarz_nat S (fun m => g (m + 1))
  rw [hcard] at hcs
  have hsplit : M_1 ^ 2 + windowVarNum g A L = L * ∑ m ∈ S, g (m + 1) ^ 2 := Nat.add_sub_of_le hcs
  have hlag := hcard ▸ finset_lagrange_variance_identity S (fun m => (g (m + 1) : ℤ))
  have hlag' : 2 * (windowVarNum g A L : ℤ) =
      ∑ x ∈ S, ∑ y ∈ S, ((g (x + 1) : ℤ) - (g (y + 1) : ℤ)) ^ 2 := by {
    have hsp_z := hsplit
    zify [M_1] at hsp_z
    linarith
  }
  have hm2 := ((isH5TwoFreeWindow_moments_and_vanEck g M_0 0).1 A L hw).2.1
  have hvar : 161 * L ^ 2 ≤ 11 * M_1 ^ 2 + 11 * windowVarNum g A L + 1031 * L := by {
    nlinarith [Nat.mul_le_mul_left L hm2, hsplit]
  }
  have hvar_z : 161 * (L : ℤ) ^ 2 - 11 * (M_1 : ℤ) ^ 2 - 1031 * (L : ℤ) ≤
      11 * (windowVarNum g A L : ℤ) := by {
    have hz := Int.ofNat_le.mpr hvar
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz
    linarith
  }
  exact ⟨hsplit, hlag', hvar, hvar_z, fun hm3 => by { nlinarith [Nat.mul_le_mul hm3 hm3] },
    fun hm38 => by { nlinarith [Nat.mul_le_mul hm38 hm38] }⟩
}

/-- Each `(1, 1)`-free triple in `[A, A + L)` contributes `≥ 1` to `∑_x (g(x+1) - v)^2`. -/
lemma triple_disp_sum_lb (g : ℕ → ℕ) (M_0 A L v : ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    ((L / 3 : ℕ) : ℤ) ≤ ∑ x ∈ Finset.Ico A (A + L), ((g (x + 1) : ℤ) - (v : ℤ)) ^ 2 := by {
  let fy : ℕ → ℤ := fun x => ((g (x + 1) : ℤ) - (v : ℤ)) ^ 2
  have hsq1 : ∀ a : ℕ, a ≠ v → (1 : ℤ) ≤ ((a : ℤ) - (v : ℤ)) ^ 2 := fun a hne => by {
    rcases (by { omega } : (a : ℤ) - (v : ℤ) ≤ -1 ∨ 1 ≤ (a : ℤ) - (v : ℤ)) with h | h
    · nlinarith
    · nlinarith }
  have hstep : ∀ b, A ≤ b → ∑ m ∈ Finset.Ico A (b + 1), fy m = ∑ m ∈ Finset.Ico A b, fy m + fy b :=
    fun b hb => by {
      rw [ico_succ_right A b hb,
        Finset.sum_insert (fun hm => lt_irrefl b (Finset.mem_Ico.mp hm).2), add_comm] }
  have h3q : ∀ q, ∑ k ∈ Finset.range q, (fy (A + 3 * k) + fy (A + 3 * k + 1) + fy (A + 3 * k + 2)) =
      ∑ m ∈ Finset.Ico A (A + 3 * q), fy m := fun q => by {
    induction q with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, (by { omega } : A + 3 * (n + 1) = A + 3 * n + 2 + 1),
        hstep _ (by { omega }), hstep _ (by { omega }), hstep _ (by { omega })]
      ring }
  have htri : ∀ k ∈ Finset.range (L / 3),
      (1 : ℤ) ≤ fy (A + 3 * k) + fy (A + 3 * k + 1) + fy (A + 3 * k + 2) := fun k hk => by {
    have hk_lt := Finset.mem_range.mp hk
    by_contra hlt1
    dsimp only [fy] at hlt1
    rw [(by { omega } : A + 3 * k + 1 + 1 = A + 3 * k + 2),
      (by { omega } : A + 3 * k + 2 + 1 = A + 3 * k + 3)] at hlt1
    have h0a := sq_nonneg ((g (A + 3 * k + 1) : ℤ) - (v : ℤ))
    have h0b := sq_nonneg ((g (A + 3 * k + 2) : ℤ) - (v : ℤ))
    have h0c := sq_nonneg ((g (A + 3 * k + 3) : ℤ) - (v : ℤ))
    have hv1 : g (A + 3 * k + 1) = v := by_contra (fun hne => by { linarith [hsq1 _ hne] })
    have hv2 : g (A + 3 * k + 2) = v := by_contra (fun hne => by { linarith [hsq1 _ hne] })
    have hv3 : g (A + 3 * k + 3) = v := by_contra (fun hne => by { linarith [hsq1 _ hne] })
    have hg3 := isVanEckFrom_eq_gap_of_consec g M_0 (A + 3 * k + 1) (A + 3 * k + 2) h_rec
      (by { omega }) (by { omega }) (hv1.trans hv2.symm) (fun _ h1 h2 => by { omega })
    rw [(by { omega } : A + 3 * k + 2 + 1 = A + 3 * k + 3)] at hg3
    have h12_eq : A + 3 * k + 1 + 1 = A + 3 * k + 2 := by { omega }
    exact hno11 (A + 3 * k + 1) (by { omega }) (by { omega })
      ⟨by { omega }, h12_eq.symm ▸ (by { omega } : g (A + 3 * k + 2) = 1)⟩
  }
  have h1 := Finset.sum_le_sum htri
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, h3q] at h1
  have hsub : Finset.Ico A (A + 3 * (L / 3)) ⊆ Finset.Ico A (A + L) := fun x hx =>
    Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.trans_le (by { omega })⟩
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
}

/-- **Unconditional Mean-Independent Dispersion Floor (`Var(g) ≥ 1/6`)** on `(1, 1)`-free walks. -/
theorem unconditional_two_free_dispersion_floor (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    (L / 3) * L ≤ 2 * windowVarNum g A L ∧ L ^ 2 ≤ 6 * windowVarNum g A L + 2 * L := by {
  let S := Finset.Ico A (A + L)
  let M_1 := ∑ m ∈ S, g (m + 1)
  have hcard : S.card = L := (Nat.card_Ico A (A + L)).trans (by { omega })
  have hcs := finset_cauchy_schwarz_nat S (fun m => g (m + 1))
  rw [hcard] at hcs
  have hsp : M_1 ^ 2 + windowVarNum g A L = L * ∑ m ∈ S, g (m + 1) ^ 2 := Nat.add_sub_of_le hcs
  have hlag := (hcard ▸ finset_lagrange_variance_identity S (fun m => (g (m + 1) : ℤ))).trans
    (Finset.sum_comm (s := S) (t := S) (f := fun x y => ((g (x + 1) : ℤ) - (g (y + 1) : ℤ)) ^ 2))
  have hlag' : 2 * (windowVarNum g A L : ℤ) =
      ∑ y ∈ S, ∑ x ∈ S, ((g (x + 1) : ℤ) - (g (y + 1) : ℤ)) ^ 2 := by {
    have hsp_z := hsp
    zify [M_1] at hsp_z
    linarith
  }
  have htot := Finset.sum_le_sum (s := S) (fun y _ =>
    triple_disp_sum_lb g M_0 A L (g (y + 1)) h_rec hA hno11)
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← hlag'] at htot
  have hdiv : (L / 3) * L ≤ 2 * windowVarNum g A L := by {
    have hmul : L * (L / 3) ≤ 2 * windowVarNum g A L := by { exact_mod_cast htot }
    nlinarith
  }
  exact ⟨hdiv, by { nlinarith [Nat.mul_le_mul_right L (by { omega } : L ≤ 3 * (L / 3) + 2)] }⟩
}

/-- Sharp zero/small-adjusted `prefixMaxFn` upper bounds on `∑_{m ∈ [A, A+L)} g(m + 1)^2`. -/
lemma window_sq_le_prefixMaxFn_sq (g : ℕ → ℕ) (A L : ℕ) :
    let Z := (fromZeroIdx g A (A + L)).card
    let C01 := ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card
    let M := prefixMaxFn g (A + L)
    ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 ≤ (C01 - Z) + (L - C01) * M ^ 2 ∧
      (C01 - Z) + (L - C01) * M ^ 2 ≤ (L - Z) * M ^ 2 := by {
  dsimp only
  set I := Finset.Ico A (A + L) with hI_def
  set Zs := fromZeroIdx g A (A + L) with hZs_def
  set C := I.filter (fun m => g (m + 1) ≤ 1) with hC_def
  set M := prefixMaxFn g (A + L)
  let S3 := I.filter (fun m => ¬ g (m + 1) ≤ 1)
  have hpm := le_prefixMaxFn_and_mono g
  have hZ_eq : C.filter (fun m => g (m + 1) = 0) = Zs := Finset.ext (fun m => by {
    rw [hC_def, hZs_def, fromZeroIdx, ← hI_def, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by { omega }⟩, h.2⟩⟩ })
  have hC_eq : ∑ m ∈ C, g (m + 1) ^ 2 + Zs.card = C.card := by {
    rw [← hZ_eq, Finset.card_filter, ← Finset.sum_add_distrib,
      (by { rw [Finset.sum_const, smul_eq_mul, mul_one] } : C.card = ∑ _m ∈ C, 1)]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hle1 := (Finset.mem_filter.mp hm).2
    split_ifs with hz
    · simp [hz]
    · simp [(by { omega } : g (m + 1) = 1)] }
  have hC_card : C.card + S3.card = L := (Finset.card_filter_add_card_filter_not
    (s := I) (fun m => g (m + 1) ≤ 1)).trans ((Nat.card_Ico A (A + L)).trans (by { omega }))
  have hS3_ub : ∑ m ∈ S3, g (m + 1) ^ 2 ≤ (L - C.card) * M ^ 2 := by {
    rw [(by { rw [Finset.sum_const, smul_eq_mul, (by { omega } : S3.card = L - C.card)] } :
      (L - C.card) * M ^ 2 = ∑ _m ∈ S3, M ^ 2)]
    exact Finset.sum_le_sum (fun m hm => Nat.pow_le_pow_left ((hpm.1 (m + 1)).trans
      (hpm.2 _ _ (Nat.succ_le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2))) 2) }
  have hsp_sum := Finset.sum_filter_add_sum_filter_not I (fun m => g (m + 1) ≤ 1)
    (fun m => g (m + 1) ^ 2)
  change ∑ m ∈ C, g (m + 1) ^ 2 + ∑ m ∈ S3, g (m + 1) ^ 2 = ∑ m ∈ I, g (m + 1) ^ 2 at hsp_sum
  refine ⟨by { omega }, ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
  · have hCZ : C ⊆ Zs := fun m hm => by {
      rw [hC_def] at hm
      rw [hZs_def, fromZeroIdx, ← hI_def]
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, ?_⟩
      have hmi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      exact Nat.eq_zero_of_le_zero (hM0 ▸ (hpm.1 (m + 1)).trans (hpm.2 _ _ (by { omega }))) }
    have hle_cz := Finset.card_le_card hCZ
    rw [← hM0]
    omega
  · rw [← (by { omega } : (C.card - Zs.card) + (L - C.card) = L - Zs.card), Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by { nlinarith })) _
}

/-- **Coupled `H = 5` Prefix-Max `L * prefixMaxFn^2` Bounds** (`4 ≤ prefixMaxFn` at `L ≥ 17`). -/
theorem h5_prefixMaxFn_sq_window_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (hw : IsH5TwoFreeWindow g M_0 A L) :
    let Z := (fromZeroIdx g A (A + L)).card
    let C01 := ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card
    let M := prefixMaxFn g (A + L)
    ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 ≤ (C01 - Z) + (L - C01) * M ^ 2 ∧
      (C01 - Z) + (L - C01) * M ^ 2 ≤ (L - Z) * M ^ 2 ∧
      161 * L ≤ 11 * (C01 - Z) + 11 * ((L - C01) * M ^ 2) + 1031 ∧
      161 * L + 11 * Z * M ^ 2 ≤ 11 * (L * M ^ 2) + 1031 ∧
      161 * L ≤ 11 * (L * M ^ 2) + 1031 ∧ (17 ≤ L → 4 ≤ M) := by {
  dsimp only
  have hub := window_sq_le_prefixMaxFn_sq g A L
  set Z := (fromZeroIdx g A (A + L)).card
  set C01 := ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card
  set M := prefixMaxFn g (A + L)
  have hm2 := ((isH5TwoFreeWindow_moments_and_vanEck g M_0 0).1 A L hw).2.1
  have hZL : Z ≤ L := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    ((Nat.card_Ico A (A + L)).trans (by { omega }))
  have hLZ : (L - Z) * M ^ 2 + Z * M ^ 2 = L * M ^ 2 := by {
    rw [← Nat.add_mul, Nat.sub_add_cancel hZL]
  }
  refine ⟨hub.1, hub.2, by { omega }, by { nlinarith [hub.1, hub.2] },
    by { nlinarith [hub.1, hub.2] }, fun hL17 => ?_⟩
  by_contra hlt4
  nlinarith [hub.1, hub.2, (by { nlinarith } : M ^ 2 ≤ 9)]
}

/-- **Unconditional `vanEckNthTerm` Synthesis**: `A ≥ 66` `2`-free second-moment, dispersion &
`prefixMaxFn^2` bounds, localized `161/11` `2`-witnesses, & global Right-Quadratic zero-packing. -/
theorem vanEck_h5_quadratic_and_two_witness (N_0 A L N : ℕ) :
    (66 ≤ A → (∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) →
      161 * L ≤ 11 * (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1) ^ 2) + 1031 ∧
        L ^ 2 ≤ 6 * windowVarNum vanEckNthTerm A L + 2 * L ∧
        161 * L ≤ 11 * (L * prefixMaxFn vanEckNthTerm (A + L) ^ 2) + 1031) ∧
    (66 ≤ A → 11 * (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1) ^ 2) + 1031 < 161 * L →
      ∃ j, A ≤ j ∧ j ≤ A + L + 1 ∧ vanEckNthTerm j = 2) ∧
    ((∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 66 + 1 ≤ N →
      161 * (N - (max N_0 66 + 1)) + 22 * ∑ n ∈ Finset.Icc 1 N, (N - n) * vanEckNthTerm n ≤
        11 * (posZeroIndices N).card * (N - 1) * (N - (posZeroIndices N).card) + 1031) := by {
  have hbr := isH5TwoFreeWindow_moments_and_vanEck vanEckNthTerm 0 0
  refine ⟨fun hA hno2 => ?_, fun hA hdef => ?_, fun hno2 hN => ?_⟩
  · have hw := hbr.2.1 A L hA hno2
    exact ⟨(hbr.1 A L hw).2.1, (unconditional_two_free_dispersion_floor vanEckNthTerm 0 A L
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hw.2.2.2.1).2,
      (h5_prefixMaxFn_sq_window_bounds vanEckNthTerm 0 A L hw).2.2.2.2.1⟩
  · by_contra hnone
    push Not at hnone
    have hm2 := (hbr.1 A L (hbr.2.1 A L hA hnone)).2.1
    omega
  · let A0 := max N_0 66 + 1
    let L0 := N - A0
    have hAL : A0 + L0 = N := by { omega }
    have hm2 := (hbr.1 A0 L0 (hbr.2.1 A0 L0 (by { omega })
      (fun j hj1 _ => hno2 j (by { omega })))).2.1
    have hsub := sum_ico_succ_le_sum_icc A0 L0 (fun n => vanEckNthTerm n ^ 2)
    rw [hAL] at hm2 hsub
    have hup := vanEck_second_moment_add_cov_le N
    have hcov : ∑ n ∈ Finset.Icc 1 N, (2 * (N - n) * vanEckNthTerm n + vanEckNthTerm n ^ 2) =
        2 * ∑ n ∈ Finset.Icc 1 N, (N - n) * vanEckNthTerm n +
          ∑ n ∈ Finset.Icc 1 N, vanEckNthTerm n ^ 2 := by {
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg (· + _) (Finset.sum_congr rfl (fun _ _ => by { ring }))
    }
    rw [hcov] at hup
    change 161 * L0 + _ ≤ _
    nlinarith
}

end R09Sub05

