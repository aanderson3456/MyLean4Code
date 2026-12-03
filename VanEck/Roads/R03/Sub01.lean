import Roads.Road03_NonlinearForestPotentials

/-!
# Sub-Road 03.01 — Right-Reflected Quartic Forest Potential & 4th-Moment Cap
Extends Road 03 (`p = 2, 3`) to `h(k) = -(N - 1 - k)^4`, proving exact `ℕ` quartic conservation,
`[0, N)` and uniform `3/16 · N^5` 4th-moment caps, and the `152/3 · L` `2`-free 4th-moment floor.
-/

namespace R03Sub01

/-- Pointwise right-reflected quartic difference (`h(k) = -(N - 1 - k)^4`) for `m < N`, `d ≤ m`. -/
lemma right_quartic_diff_backPtr_int {N m d : ℕ} (hm : m < N) (hle : d ≤ m) :
    (-(((N - 1 - m : ℕ) : ℤ) ^ 4)) - (-(((N - 1 - (m - d) : ℕ) : ℤ) ^ 4)) =
      (d : ℤ) ^ 4 + 4 * ((N - 1 - m : ℕ) : ℤ) * (d : ℤ) ^ 3 +
        6 * ((N - 1 - m : ℕ) : ℤ) ^ 2 * (d : ℤ) ^ 2 +
        4 * ((N - 1 - m : ℕ) : ℤ) ^ 3 * (d : ℤ) := by {
  have h_eq : N - 1 - (m - d) = (N - 1 - m) + d := by { omega }
  rw [h_eq]
  push_cast
  ring
}

/-- **Right-Reflected Quartic Return-Forest Conservation Law (`ℕ`)** on `[A, N)`. -/
theorem isVanEckFrom_right_quartic_forest_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (g (m + 1) ^ 4 + 4 * (N - 1 - m) * g (m + 1) ^ 3 +
        6 * (N - 1 - m) ^ 2 * g (m + 1) ^ 2 + 4 * (N - 1 - m) ^ 3 * g (m + 1)) +
        ∑ p ∈ fromLastIdx g A N, (N - 1 - p) ^ 4 =
      ∑ m ∈ fromZeroIdx g A N, (N - 1 - m) ^ 4 +
        ∑ p ∈ fromPreAnchorIdx g A N, (N - 1 - p) ^ 4 := by {
  let h : ℕ → ℤ := fun k => -(((N - 1 - k : ℕ) : ℤ) ^ 4)
  have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h
  have h_lhs : ∑ m ∈ Finset.Ico A N, (h m - h (m - g (m + 1))) =
      ∑ m ∈ Finset.Ico A N, ((g (m + 1) : ℤ) ^ 4 +
        4 * ((N - 1 - m : ℕ) : ℤ) * (g (m + 1) : ℤ) ^ 3 +
        6 * ((N - 1 - m : ℕ) : ℤ) ^ 2 * (g (m + 1) : ℤ) ^ 2 +
        4 * ((N - 1 - m : ℕ) : ℤ) ^ 3 * (g (m + 1) : ℤ)) := by {
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_i := Finset.mem_Ico.mp hm
    exact right_quartic_diff_backPtr_int hm_i.2 (isVanEckFrom_succ_le g M_0 m h_rec (by { omega }))
  }
  rw [h_lhs] at h_law
  dsimp only [h] at h_law
  simp only [Finset.sum_neg_distrib] at h_law
  zify
  linarith
}

/-- **Right-Reflected Quartic Return-Forest Identity for `vanEckNthTerm` (`ℕ`)** on `[1, N]`. -/
theorem vanEck_right_quartic_forest_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (vanEckNthTerm n ^ 4 + 4 * (N - n) * vanEckNthTerm n ^ 3 +
        6 * (N - n) ^ 2 * vanEckNthTerm n ^ 2 + 4 * (N - n) ^ 3 * vanEckNthTerm n) +
        ∑ p ∈ lastOccIndices N, (N - 1 - p) ^ 4 =
      ∑ m ∈ firstOccIndices N, (N - 1 - m) ^ 4 := by {
  have h := isVanEckFrom_right_quartic_forest_eq vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0)
  have hP : fromPreAnchorIdx vanEckNthTerm 0 N = ∅ := by { simp [fromPreAnchorIdx] }
  have hL : fromLastIdx vanEckNthTerm 0 N = lastOccIndices N := by {
    simp [fromLastIdx, lastOccIndices]
  }
  have hZ : fromZeroIdx vanEckNthTerm 0 N = firstOccIndices N := by {
    simp [fromZeroIdx, firstOccIndices]
  }
  rw [hP, hL, hZ, Finset.sum_empty, add_zero] at h
  let f : ℕ → ℕ := fun n => vanEckNthTerm n ^ 4 + 4 * (N - n) * vanEckNthTerm n ^ 3 +
    6 * (N - n) ^ 2 * vanEckNthTerm n ^ 2 + 4 * (N - n) ^ 3 * vanEckNthTerm n
  have h_shift := sum_ico_succ_eq_sum_ioc f 0 N
  rw [zero_add] at h_shift
  have h_ioc : Finset.Ioc 0 N = Finset.Icc 1 N := by {
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  }
  have h_lhs : ∑ m ∈ Finset.Ico 0 N, (vanEckNthTerm (m + 1) ^ 4 +
        4 * (N - 1 - m) * vanEckNthTerm (m + 1) ^ 3 +
        6 * (N - 1 - m) ^ 2 * vanEckNthTerm (m + 1) ^ 2 +
        4 * (N - 1 - m) ^ 3 * vanEckNthTerm (m + 1)) = ∑ m ∈ Finset.Ico 0 N, f (m + 1) :=
    Finset.sum_congr rfl (fun m _ => by {
      have hsub : N - (m + 1) = N - 1 - m := by { omega }
      dsimp only [f]
      rw [hsub]
    })
  rw [h_lhs, h_shift, h_ioc] at h
  exact h
}

/-- Reversing `S ⊆ Finset.Ico A N` via `x ↦ N - 1 - x` sandwiches any `r`-th power sum. -/
lemma sum_ico_rev_pow_bounds {S : Finset ℕ} {A N : ℕ} (hS : S ⊆ Finset.Ico A N) (r : ℕ) :
    ∑ j ∈ Finset.range S.card, j ^ r ≤ ∑ x ∈ S, (N - 1 - x) ^ r ∧
      ∑ x ∈ S, (N - 1 - x) ^ r ≤ ∑ j ∈ Finset.range S.card, (N - A - 1 - j) ^ r := by {
  let T := S.image (fun x => N - 1 - x)
  have h_inj : Set.InjOn (fun x => N - 1 - x) S := fun x hx y hy h_eq => by {
    change N - 1 - x = N - 1 - y at h_eq
    have hxN := (Finset.mem_Ico.mp (hS hx)).2
    have hyN := (Finset.mem_Ico.mp (hS hy)).2
    omega
  }
  have hT_sub : T ⊆ Finset.range (N - A) := fun y hy => by {
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxi := Finset.mem_Ico.mp (hS hx)
    exact Finset.mem_range.mpr (by { omega })
  }
  have h_mono : Monotone (fun y : ℕ => y ^ r) := fun _ _ hab => Nat.pow_le_pow_left hab r
  have h_lo := monotone_sum_range_le_sum T h_mono
  have h_hi := monotone_sum_le_sum_range_rev hT_sub h_mono
  rw [Finset.card_image_of_injOn h_inj, Finset.sum_image (f := fun y => y ^ r) h_inj] at h_lo h_hi
  exact ⟨h_lo, h_hi⟩
}

/-- **Exact Denominator-Free Quartic Range-Reversal Identity (`ℕ`)**. -/
lemma sum_range_rev_quartic_eq {N Z : ℕ} (hZ : Z ≤ N) :
    ∑ j ∈ Finset.range Z, (N - 1 - j) ^ 4 =
      ∑ j ∈ Finset.range Z, j ^ 4 +
        Z * (N - 1) * (N - Z) * (N * (N - 1) - Z * (N - Z)) := by {
  induction Z with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by { omega })]
    let u := N - 1 - k
    have hN1 : N - 1 = u + k := by { omega }
    have hNk : N - k = u + 1 := by { omega }
    have hNk1 : N - (k + 1) = u := by { omega }
    have hN : N = u + k + 1 := by { omega }
    have hsub1 : N * (N - 1) - k * (N - k) = u ^ 2 + u * k + k ^ 2 + u := by {
      rw [hN1, hNk, hN]
      exact Nat.sub_eq_of_eq_add (by { ring })
    }
    have hsub2 : N * (N - 1) - (k + 1) * (N - (k + 1)) = u ^ 2 + u * k + k ^ 2 + k := by {
      rw [hN1, hNk1, hN]
      exact Nat.sub_eq_of_eq_add (by { ring })
    }
    change ∑ j ∈ Finset.range k, j ^ 4 + k * (N - 1) * (N - k) * (N * (N - 1) - k * (N - k)) +
        u ^ 4 = ∑ j ∈ Finset.range k, j ^ 4 + k ^ 4 +
        (k + 1) * (N - 1) * (N - (k + 1)) * (N * (N - 1) - (k + 1) * (N - (k + 1)))
    rw [hsub1, hsub2, hN1, hNk, hNk1]
    ring
}

/-- **Windowed Post-Depletion Quartic Packing Upper Bound** (`fromPreAnchorIdx g A N = ∅`). -/
theorem isVanEckFrom_depletion_right_quartic_le (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A N = ∅) :
    ∑ m ∈ Finset.Ico A N, (g (m + 1) ^ 4 + 4 * (N - 1 - m) * g (m + 1) ^ 3 +
        6 * (N - 1 - m) ^ 2 * g (m + 1) ^ 2 + 4 * (N - 1 - m) ^ 3 * g (m + 1)) ≤
      (fromZeroIdx g A N).card * (N - A - 1) * (N - A - (fromZeroIdx g A N).card) *
        ((N - A) * (N - A - 1) -
          (fromZeroIdx g A N).card * (N - A - (fromZeroIdx g A N).card)) := by {
  have h_eq := isVanEckFrom_right_quartic_forest_eq g M_0 A N h_rec hA
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  rw [hP0, Finset.card_empty, add_zero] at h_card
  rw [hP0, Finset.sum_empty, add_zero] at h_eq
  have hZ_sub : fromZeroIdx g A N ⊆ Finset.Ico A N := Finset.filter_subset _ _
  have hL_sub : fromLastIdx g A N ⊆ Finset.Ico A N := Finset.filter_subset _ _
  have hZ_le : (fromZeroIdx g A N).card ≤ N - A :=
    (Finset.card_le_card hZ_sub).trans_eq (Nat.card_Ico A N)
  have hZ_hi := (sum_ico_rev_pow_bounds hZ_sub 4).2
  have hL_lo := (sum_ico_rev_pow_bounds hL_sub 4).1
  rw [h_card] at hL_lo
  have h_diff := sum_range_rev_quartic_eq hZ_le
  omega
}

/-- **Sharp `[0, N)` Range-Difference Quartic Packing Cap on `vanEckNthTerm`**. -/
theorem vanEck_fourth_moment_add_cov_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (vanEckNthTerm n ^ 4 + 4 * (N - n) * vanEckNthTerm n ^ 3 +
        6 * (N - n) ^ 2 * vanEckNthTerm n ^ 2 + 4 * (N - n) ^ 3 * vanEckNthTerm n) ≤
      (posZeroIndices N).card * (N - 1) * (N - (posZeroIndices N).card) *
        (N * (N - 1) - (posZeroIndices N).card * (N - (posZeroIndices N).card)) := by {
  have h_dep := isVanEckFrom_depletion_right_quartic_le vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0) (by { simp [fromPreAnchorIdx] })
  have h_ico := isVanEckFrom_right_quartic_forest_eq vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0)
  have h_icc := vanEck_right_quartic_forest_eq N
  have hP : fromPreAnchorIdx vanEckNthTerm 0 N = ∅ := by { simp [fromPreAnchorIdx] }
  have hL : fromLastIdx vanEckNthTerm 0 N = lastOccIndices N := by {
    simp [fromLastIdx, lastOccIndices]
  }
  have hZ : fromZeroIdx vanEckNthTerm 0 N = firstOccIndices N := by {
    simp [fromZeroIdx, firstOccIndices]
  }
  rw [hP, hL, hZ, Finset.sum_empty, add_zero] at h_ico
  have hZ_card : (fromZeroIdx vanEckNthTerm 0 N).card = (posZeroIndices N).card := by {
    have h_ioc : Finset.Ioc 0 N = Finset.Icc 1 N := by {
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    }
    rw [fromZeroIdx_card_eq, h_ioc]
    rfl
  }
  rw [hZ_card, Nat.sub_zero] at h_dep
  omega
}

/-- **Sharp Uniform `3/16` Quartic Packing Cap on `vanEckNthTerm`** (attained at `Z = N / 2`). -/
theorem vanEck_fourth_moment_uniform_le (N : ℕ) :
    16 * ∑ n ∈ Finset.Icc 1 N, (vanEckNthTerm n ^ 4 + 4 * (N - n) * vanEckNthTerm n ^ 3 +
        6 * (N - n) ^ 2 * vanEckNthTerm n ^ 2 + 4 * (N - n) ^ 3 * vanEckNthTerm n) ≤
      N ^ 3 * (N - 1) * (3 * N - 4) := by {
  have h_cap := vanEck_fourth_moment_add_cov_le N
  by_cases hN1 : N ≤ 1
  · rcases (by { omega } : N = 0 ∨ N = 1) with rfl | rfl
    · simp
    · omega
  · let Z := (posZeroIndices N).card
    have hZ_le : Z ≤ N := by {
      have hc := Finset.card_filter_le (Finset.Icc 1 N) (fun n => vanEckNthTerm n = 0)
      rw [Nat.card_Icc] at hc
      change Z ≤ N + 1 - 1 at hc
      omega
    }
    have h_prod : Z * (N - Z) ≤ N * (N - 1) := by {
      by_cases hZN : Z = N
      · rw [hZN, Nat.sub_self, mul_zero]
        exact Nat.zero_le _
      · exact (Nat.mul_le_mul (by { omega }) (Nat.sub_le N Z)).trans_eq (Nat.mul_comm _ _)
    }
    have hN_ge1 : 1 ≤ N := by { omega }
    have h3N : 4 ≤ 3 * N := by { omega }
    have h_step : 16 * (Z * (N - 1) * (N - Z) * (N * (N - 1) - Z * (N - Z))) ≤
        N ^ 3 * (N - 1) * (3 * N - 4) := by {
      zify [hN_ge1, hZ_le, h_prod, h3N]
      have h_sos : 0 ≤ ((N : ℤ) - 1) * (2 * (Z : ℤ) - (N : ℤ)) ^ 2 *
          (2 * (N : ℤ) * ((N : ℤ) - 2) + (2 * (Z : ℤ) - (N : ℤ)) ^ 2) :=
        mul_nonneg (mul_nonneg (by { omega }) (sq_nonneg _))
          (add_nonneg (mul_nonneg (by { omega }) (by { omega })) (sq_nonneg _))
      have h_id : (N : ℤ) ^ 3 * ((N : ℤ) - 1) * (3 * (N : ℤ) - 4) -
          16 * ((Z : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - (Z : ℤ)) *
            ((N : ℤ) * ((N : ℤ) - 1) - (Z : ℤ) * ((N : ℤ) - (Z : ℤ)))) =
          ((N : ℤ) - 1) * (2 * (Z : ℤ) - (N : ℤ)) ^ 2 *
            (2 * (N : ℤ) * ((N : ℤ) - 2) + (2 * (Z : ℤ) - (N : ℤ)) ^ 2) := by { ring }
      linarith [h_sos, h_id]
    }
    exact (Nat.mul_le_mul_left 16 h_cap).trans h_step
}

/-- **Unconditional Windowed Fourth-Moment Floor (`≥ 152/3 · L`)** on `2`-free `(A, A + L]`. -/
theorem postAnchor_fourth_moment_floor {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    152 * L ≤ 3 * ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 4 + 212 := by {
  have hm := (postAnchor_window_partition_and_moments (L := L) h).1
  have hZ := postAnchor_zeros_one_third_bound A L h
  have hC := postAnchor_small_three_eighths_bound A L h
  rcases h with ⟨_, _, hMA, hno2, _, _, _⟩
  let I := Finset.Ioc A (A + L)
  let Zs := I.filter (fun n => g n = 0)
  let C := I.filter (fun n => g n ≤ 1)
  let S3 := I.filter (fun n => ¬ g n ≤ 1)
  have hC_card : C.card + S3.card = L := by {
    have hu := Finset.card_filter_add_card_filter_not (s := I) (fun n => g n ≤ 1)
    rw [Nat.card_Ioc] at hu
    change C.card + S3.card = A + L - A at hu
    omega
  }
  have hC4 : C.card - Zs.card ≤ ∑ n ∈ C, g n ^ 4 :=
    (small_sdiff_zeros_le_sum g I).trans
      (Finset.sum_le_sum (fun n _ => Nat.le_self_pow (by { omega }) (g n)))
  have h3_4 : 81 * S3.card ≤ ∑ n ∈ S3, g n ^ 4 := by {
    have hc : 81 * S3.card = ∑ _n ∈ S3, 81 := by { rw [Finset.sum_const, smul_eq_mul, mul_comm] }
    rw [hc]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hni := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hnot := (Finset.mem_filter.mp hn).2
    have hne2 := hno2 n (by { omega })
    exact Nat.pow_le_pow_left (by { omega } : 3 ≤ g n) 4
  }
  rw [sum_ico_succ_eq_sum_ioc (fun n => g n ^ 4) A L,
    ← Finset.sum_filter_add_sum_filter_not I (fun n => g n ≤ 1) (fun n => g n ^ 4)]
  change Zs.card ≤ C.card at hm
  change 3 * Zs.card ≤ L + 2 at hZ
  change 8 * C.card ≤ 3 * L + 7 at hC
  change 152 * L ≤ 3 * (∑ x ∈ C, g x ^ 4 + ∑ x ∈ S3, g x ^ 4) + 212
  omega
}

end R03Sub01
