/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 03.02: Parametric Binomial & Falling-Factorial Forest Conservation Hierarchy.
-/
import Roads.Road03_NonlinearForestPotentials

namespace R03Sub02

/-- Chu-Vandermonde difference: `C(u + d, r) - C(u, r) = ∑_{j ∈ Icc 1 r} C(u, r - j) C(d, j)`. -/
lemma choose_add_sub_eq_sum_icc (u d r : ℕ) :
    Nat.choose (u + d) r - Nat.choose u r =
      ∑ j ∈ Finset.Icc 1 r, Nat.choose u (r - j) * Nat.choose d j := by {
  have h_van : (u + d).choose r =
      ∑ k ∈ Finset.range r, d.choose (k + 1) * u.choose (r - (k + 1)) + u.choose r := by {
    rw [add_comm u d, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => d.choose a * u.choose b) r,
      Finset.sum_range_succ']
    simp
  }
  have h_bij : ∑ k ∈ Finset.range r, d.choose (k + 1) * u.choose (r - (k + 1)) =
      ∑ j ∈ Finset.Icc 1 r, u.choose (r - j) * d.choose j := by {
    refine Finset.sum_nbij (fun k => k + 1)
      (fun k hk => Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h_eq => Nat.succ.inj h_eq) (fun j hj => ?_) (fun _ _ => mul_comm _ _)
    have hji := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by { omega })),
      Nat.sub_add_cancel hji.1⟩
  }
  rw [h_van, h_bij, Nat.add_sub_cancel]
}

/-- **Parametric Right-Endpoint Binomial Forest Conservation Law (`ℕ`)** for all `r : ℕ`
and `IsVanEckFrom g M_0` (`M_0 ≤ A`). -/
theorem isVanEckFrom_right_choose_forest_eq (g : ℕ → ℕ) (M_0 A N r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N,
        (Nat.choose (N - 1 - m + g (m + 1)) r - Nat.choose (N - 1 - m) r) +
      ∑ p ∈ fromLastIdx g A N, Nat.choose (N - 1 - p) r =
    ∑ m ∈ fromZeroIdx g A N, Nat.choose (N - 1 - m) r +
      ∑ p ∈ fromPreAnchorIdx g A N, Nat.choose (N - 1 - p) r := by {
  let h : ℕ → ℤ := fun k => -(((N - 1 - k).choose r : ℕ) : ℤ)
  have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h
  have h_lhs : ∑ m ∈ Finset.Ico A N, (h m - h (m - g (m + 1))) =
      ∑ m ∈ Finset.Ico A N,
        (((N - 1 - m + g (m + 1)).choose r - (N - 1 - m).choose r : ℕ) : ℤ) := by {
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_ico := Finset.mem_Ico.mp hm
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    have h_mono := Nat.choose_le_choose r (Nat.le_add_right (N - 1 - m) (g (m + 1)))
    dsimp only [h]
    rw [(by { omega } : N - 1 - (m - g (m + 1)) = N - 1 - m + g (m + 1)), Int.ofNat_sub h_mono]
    ring
  }
  rw [h_lhs] at h_law
  dsimp only [h] at h_law
  simp only [Finset.sum_neg_distrib] at h_law
  rw [← @Nat.cast_inj ℤ]
  push_cast
  linarith
}

/-- **Parametric Falling-Factorial (`Nat.descFactorial`) Forest Conservation Law (`ℕ`)**
for all `r : ℕ` and `IsVanEckFrom g M_0` (`M_0 ≤ A`). -/
theorem isVanEckFrom_right_descFactorial_forest_eq (g : ℕ → ℕ) (M_0 A N r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N,
        (Nat.descFactorial (N - 1 - m + g (m + 1)) r - Nat.descFactorial (N - 1 - m) r) +
      ∑ p ∈ fromLastIdx g A N, Nat.descFactorial (N - 1 - p) r =
    ∑ m ∈ fromZeroIdx g A N, Nat.descFactorial (N - 1 - m) r +
      ∑ p ∈ fromPreAnchorIdx g A N, Nat.descFactorial (N - 1 - p) r := by {
  simp only [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_sub, ← Finset.mul_sum, ← mul_add]
  exact congrArg (fun x => r.factorial * x)
    (isVanEckFrom_right_choose_forest_eq g M_0 A N r h_rec hA)
}

/-- **Vandermonde Lower-Moment Forest Conservation Hierarchy**: decomposes the `r`-th binomial
boundary into mixed position-gap binomial moments indexed by `j ∈ Icc 1 r`. -/
theorem isVanEckFrom_vandermonde_moment_forest_eq (g : ℕ → ℕ) (M_0 A N r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∑ j ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Ico A N,
        Nat.choose (N - 1 - m) (r - j) * Nat.choose (g (m + 1)) j) +
      ∑ p ∈ fromLastIdx g A N, Nat.choose (N - 1 - p) r =
    ∑ m ∈ fromZeroIdx g A N, Nat.choose (N - 1 - m) r +
      ∑ p ∈ fromPreAnchorIdx g A N, Nat.choose (N - 1 - p) r := by {
  rw [Finset.sum_comm]
  simp_rw [← choose_add_sub_eq_sum_icc]
  exact isVanEckFrom_right_choose_forest_eq g M_0 A N r h_rec hA
}

/-- **Pure Binomial Gap-Moment & Position-Weighted Covariance Bounds (`r ≥ 1`)**: isolates the
`j = r` pure binomial moment `C(g(m+1), r)` and `j = 1` covariance `C(N - 1 - m, r - 1) g(m+1)`. -/
theorem isVanEckFrom_choose_endpoint_moments_le (g : ℕ → ℕ) (M_0 A N r : ℕ) (hr : 1 ≤ r)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∑ m ∈ Finset.Ico A N, Nat.choose (g (m + 1)) r +
        ∑ p ∈ fromLastIdx g A N, Nat.choose (N - 1 - p) r ≤
      ∑ m ∈ fromZeroIdx g A N, Nat.choose (N - 1 - m) r +
        ∑ p ∈ fromPreAnchorIdx g A N, Nat.choose (N - 1 - p) r) ∧
    (∑ m ∈ Finset.Ico A N, Nat.choose (N - 1 - m) (r - 1) * g (m + 1) +
        ∑ p ∈ fromLastIdx g A N, Nat.choose (N - 1 - p) r ≤
      ∑ m ∈ fromZeroIdx g A N, Nat.choose (N - 1 - m) r +
        ∑ p ∈ fromPreAnchorIdx g A N, Nat.choose (N - 1 - p) r) := by {
  have h_van := isVanEckFrom_vandermonde_moment_forest_eq g M_0 A N r h_rec hA
  let F : ℕ → ℕ := fun j => ∑ m ∈ Finset.Ico A N, (N - 1 - m).choose (r - j) * (g (m + 1)).choose j
  have h_r : ∑ m ∈ Finset.Ico A N, (g (m + 1)).choose r ≤ ∑ j ∈ Finset.Icc 1 r, F j := by {
    simpa [F] using Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
  }
  have h_1 : ∑ m ∈ Finset.Ico A N, (N - 1 - m).choose (r - 1) * g (m + 1) ≤
      ∑ j ∈ Finset.Icc 1 r, F j := by {
    simpa [F] using Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
  }
  change ∑ j ∈ Finset.Icc 1 r, F j + _ = _ at h_van
  exact ⟨by { omega }, by { omega }⟩
}

/-- **Monotone Gap-Threshold Binomial & Markov Squeeze (`r ≥ 1`)**: lower-bounds the binomial
conservation law over `{m ∈ Ico A N | c ≤ g(m+1)}` monotonically in `g(m+1)`. -/
theorem isVanEckFrom_right_choose_threshold_squeeze (g : ℕ → ℕ) (M_0 A N r c : ℕ) (hr : 1 ≤ r)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    let Sc := (Finset.Ico A N).filter (fun m => c ≤ g (m + 1))
    Nat.choose c r * Sc.card ≤
        ∑ m ∈ Sc, (Nat.choose (N - 1 - m + c) r - Nat.choose (N - 1 - m) r) ∧
      ∑ m ∈ Sc, (Nat.choose (N - 1 - m + c) r - Nat.choose (N - 1 - m) r) +
          ∑ p ∈ fromLastIdx g A N, Nat.choose (N - 1 - p) r ≤
        ∑ m ∈ fromZeroIdx g A N, Nat.choose (N - 1 - m) r +
          ∑ p ∈ fromPreAnchorIdx g A N, Nat.choose (N - 1 - p) r := by {
  dsimp only
  let Sc := (Finset.Ico A N).filter (fun m => c ≤ g (m + 1))
  have h_mk : c.choose r * Sc.card ≤
      ∑ m ∈ Sc, ((N - 1 - m + c).choose r - (N - 1 - m).choose r) := by {
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun m _ => ?_)
    rw [choose_add_sub_eq_sum_icc]
    simpa using Finset.single_le_sum (f := fun j => (N - 1 - m).choose (r - j) * c.choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
  }
  have h_step : ∑ m ∈ Sc, ((N - 1 - m + c).choose r - (N - 1 - m).choose r) ≤
      ∑ m ∈ Finset.Ico A N, ((N - 1 - m + g (m + 1)).choose r - (N - 1 - m).choose r) := by {
    refine (Finset.sum_le_sum (fun m hm => ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    exact Nat.sub_le_sub_right
      (Nat.choose_le_choose r (Nat.add_le_add_left (Finset.mem_filter.mp hm).2 _)) _
  }
  have h_law := isVanEckFrom_right_choose_forest_eq g M_0 A N r h_rec hA
  change _ ∧ ∑ m ∈ Sc, _ + _ ≤ _
  exact ⟨h_mk, by { omega }⟩
}

/-- **Post-Anchor `2`-Free Binomial Floor (`r ≥ 1`)**: splits positive links into `g(m+1) = 1`
(`C(N - 1 - m, r - 1)`) and `g(m+1) ≥ 3` (`≥ C(N - 1 - m + 3, r) - C(N - 1 - m, r)`). -/
theorem postAnchor_right_choose_two_free_floor {g : ℕ → ℕ} {M_0 A N : ℕ} (r : ℕ) (hr : 1 ≤ r)
    (h : IsPostAnchorTwoFree g M_0 A) :
    ∑ m ∈ (Finset.Ico A N).filter (fun m => g (m + 1) = 1), Nat.choose (N - 1 - m) (r - 1) +
        ∑ m ∈ (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1)),
          (Nat.choose (N - 1 - m + 3) r - Nat.choose (N - 1 - m) r) +
        ∑ p ∈ fromLastIdx g A N, Nat.choose (N - 1 - p) r ≤
      ∑ m ∈ fromZeroIdx g A N, Nat.choose (N - 1 - m) r +
        ∑ p ∈ fromPreAnchorIdx g A N, Nat.choose (N - 1 - p) r := by {
  rcases h with ⟨_, hrec, hMA, _, _, _, _⟩
  let F1 := (Finset.Ico A N).filter (fun m => g (m + 1) = 1)
  let F3 := (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))
  let D : ℕ → ℕ := fun m => (N - 1 - m + g (m + 1)).choose r - (N - 1 - m).choose r
  have h_disj : Disjoint F1 F3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by { omega })
  have h_sub : F1 ∪ F3 ⊆ Finset.Ico A N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h1_eq : ∑ m ∈ F1, (N - 1 - m).choose (r - 1) = ∑ m ∈ F1, D m := by {
    refine Finset.sum_congr rfl (fun m hm => ?_)
    dsimp only [D]
    rw [(Finset.mem_filter.mp hm).2]
    cases r with
    | zero => omega
    | succ r' =>
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ (N - 1 - m) r']
      exact (Nat.add_sub_cancel ((N - 1 - m).choose r') ((N - 1 - m).choose (r' + 1))).symm
  }
  have h3_le : ∑ m ∈ F3, ((N - 1 - m + 3).choose r - (N - 1 - m).choose r) ≤ ∑ m ∈ F3, D m :=
    Finset.sum_le_sum (fun m hm => Nat.sub_le_sub_right
      (Nat.choose_le_choose r (Nat.add_le_add_left (Finset.mem_filter.mp hm).2 _)) _)
  have h_un := Finset.sum_le_sum_of_subset_of_nonneg h_sub (f := D) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union h_disj] at h_un
  have h_law := isVanEckFrom_right_choose_forest_eq g M_0 A N r hrec (by { omega })
  change ∑ m ∈ Finset.Ico A N, D m + _ = _ at h_law
  change ∑ m ∈ F1, (N - 1 - m).choose (r - 1) + ∑ m ∈ F3, _ + _ ≤ _
  omega
}

/-- Hockey-Stick range identities for `[0, Z)` and reversed `[N - Z, N)` (`Z ≤ N`). -/
lemma hockey_stick_range_and_rev {N Z : ℕ} (r : ℕ) (hZ : Z ≤ N) :
    ∑ j ∈ Finset.range Z, Nat.choose j r = Nat.choose Z (r + 1) ∧
      ∑ j ∈ Finset.range Z, Nat.choose (N - 1 - j) r + Nat.choose (N - Z) (r + 1) =
        Nat.choose N (r + 1) := by {
  refine ⟨?_, ?_⟩
  · induction Z with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by { omega }), Nat.choose_succ_succ k r, add_comm]
  · induction Z with
    | zero => simp
    | succ k ih =>
      have h_ih := ih (by { omega })
      have h_pas := Nat.choose_succ_succ (N - (k + 1)) r
      rw [Finset.sum_range_succ, (by { omega } : N - 1 - k = N - (k + 1))]
      rw [(by { omega } : N - k = (N - (k + 1)).succ), h_pas] at h_ih
      change _ + _ + (N - (k + 1)).choose (r + 1) = N.choose (r + 1)
      change _ + ((N - (k + 1)).choose r + (N - (k + 1)).choose (r + 1)) = N.choose (r + 1) at h_ih
      omega
}

/-- Exact Hockey-Stick packing bounds for `∑_{x ∈ S} C(N - 1 - x, r)` on any `S ⊆ range N`. -/
lemma sum_rev_image_choose_bounds {S : Finset ℕ} {N : ℕ} (r : ℕ) (hS : S ⊆ Finset.range N) :
    Nat.choose S.card (r + 1) ≤ ∑ x ∈ S, Nat.choose (N - 1 - x) r ∧
      ∑ x ∈ S, Nat.choose (N - 1 - x) r + (N - S.card).choose (r + 1) ≤ N.choose (r + 1) := by {
  let T := S.image (fun x => N - 1 - x)
  have h_inj : Set.InjOn (fun x => N - 1 - x) S := fun x hx y hy h_eq => by {
    change N - 1 - x = N - 1 - y at h_eq
    have _ := Finset.mem_range.mp (hS hx)
    have _ := Finset.mem_range.mp (hS hy)
    omega
  }
  have hT_sub : T ⊆ Finset.range N := fun y hy => by {
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have _ := Finset.mem_range.mp (hS hx)
    exact Finset.mem_range.mpr (by { omega })
  }
  have h_mono : Monotone (fun y : ℕ => y.choose r) := fun _ _ hab => Nat.choose_le_choose r hab
  have h_lo := monotone_sum_range_le_sum T h_mono
  have h_hi := monotone_sum_le_sum_range_rev hT_sub h_mono
  rw [Finset.card_image_of_injOn h_inj, Finset.sum_image (f := fun y => y.choose r) h_inj]
    at h_lo h_hi
  have h_hs := hockey_stick_range_and_rev r (by { simpa using Finset.card_le_card hS })
  omega
}

/-- **Closed-Form Hockey-Stick Binomial Packing Cap** for `vanEckNthTerm` across all `r, N : ℕ`
(recovering `∑ a_n ≤ Z(N - Z)` at `r = 1` via `C(N, 2) - C(Z, 2) - C(N - Z, 2) = Z(N - Z)`). -/
theorem vanEck_right_choose_hockey_stick_le (N r : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose (N - n + vanEckNthTerm n) r - Nat.choose (N - n) r) +
      Nat.choose (posZeroIndices N).card (r + 1) +
      Nat.choose (N - (posZeroIndices N).card) (r + 1) ≤ Nat.choose N (r + 1) := by {
  let g0 := vanEckNthTerm
  have h := isVanEckFrom_right_choose_forest_eq g0 0 0 N r (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le 0)
  have hP : fromPreAnchorIdx g0 0 N = ∅ := by { simp [fromPreAnchorIdx] }
  have hL : fromLastIdx g0 0 N = lastOccIndices N := by { simp [g0, fromLastIdx, lastOccIndices] }
  have hZ : fromZeroIdx g0 0 N = firstOccIndices N := by { simp [g0, fromZeroIdx, firstOccIndices] }
  rw [hP, hL, hZ, Finset.sum_empty, add_zero] at h
  have h_ico : ∑ m ∈ Finset.Ico 0 N, ((N - 1 - m + g0 (m + 1)).choose r - (N - 1 - m).choose r) =
      ∑ m ∈ Finset.Ico 0 (0 + N),
        ((N - (m + 1) + g0 (m + 1)).choose r - (N - (m + 1)).choose r) := by {
    rw [zero_add]
    exact Finset.sum_congr rfl (fun m _ => by { rw [Nat.sub_sub, add_comm 1 m] })
  }
  have h_ioc : Finset.Ioc 0 (0 + N) = Finset.Icc 1 N := by {
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc, zero_add]
    omega
  }
  rw [h_ico, sum_ico_succ_eq_sum_ioc (fun n => (N - n + g0 n).choose r - (N - n).choose r) 0 N,
    h_ioc] at h
  dsimp only [g0] at h
  have hFc : (firstOccIndices N).card = (posZeroIndices N).card := by {
    simpa [seenValues_card_eq_posZeroIndices_card] using
      (sum_seenValues_firstOcc_eq (fun _ => (1 : ℕ)) N).symm
  }
  have hLc : (lastOccIndices N).card = (posZeroIndices N).card := by {
    simpa [seenValues_card_eq_posZeroIndices_card] using
      (sum_seenValues_lastOcc_eq (fun _ => (1 : ℕ)) N).symm
  }
  have hF := (sum_rev_image_choose_bounds (S := firstOccIndices N) r (Finset.filter_subset _ _)).2
  have hL' := (sum_rev_image_choose_bounds (S := lastOccIndices N) r (Finset.filter_subset _ _)).1
  rw [hFc] at hF
  rw [hLc] at hL'
  omega
}

end R03Sub02
