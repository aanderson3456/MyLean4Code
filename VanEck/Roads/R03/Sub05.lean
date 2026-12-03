/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 03.05: Sharpened Frontier Sum Bound (`fromLastIdx` Non-Adjacency of Stutters & Zeros).
-/
import Roads.Road03_NonlinearForestPotentials
import Roads.Road06_OnesZerosTwosTriad

namespace R03Sub05

/-- Internal stutter indices `m ∈ [A, N - 1)` where `g m = g (m + 1)`. -/
def fromStutterIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A (N - 1)).filter (fun m => g m = g (m + 1))

/-- Internal stutters lying inside the packed right-frontier interval `[N - L, N)`. -/
def topStutterIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (fromStutterIdx g A N).filter (fun m => N - (fromLastIdx g A N).card ≤ m)

/-- Non-final window zeros `z ∈ [A, N)` having a strictly later zero in `(z, N)`. -/
def fromNonFinalZero (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun z => g z = 0 ∧ ∃ z' ∈ Finset.Ioo z N, g z' = 0)

/-- **Hole-Exchange Packing Deficit**: avoiding `M ⊆ Ico (N - |S|) N` lowers `∑_{p ∈ S} p`. -/
lemma top_ico_hole_exchange_deficit {S M : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N)
    (hM : M ⊆ Finset.Ico (N - S.card) N) (h_disj : Disjoint M S) :
    2 * ∑ p ∈ S, p + 2 * ∑ m ∈ M, (m + 1 - (N - S.card)) + M.card * (M.card - 1) ≤
      2 * ∑ p ∈ Finset.Ico (N - S.card) N, p := by {
  let B := N - S.card
  let Top := Finset.Ico B N
  have hL_le : S.card ≤ N := (Finset.card_le_card hS).trans_eq (Finset.card_range N)
  have h_card_eq : (S \ Top).card = (Top \ S).card := by {
    have hTop : Top.card = S.card := (Nat.card_Ico B N).trans (by { omega })
    have hc1 := Finset.inter_comm S Top ▸ Finset.card_sdiff_add_card_inter S Top
    have hc2 := Finset.card_sdiff_add_card_inter Top S
    omega
  }
  have hS_out : S \ Top ⊆ Finset.range B := fun x hx => Finset.mem_range.mpr (by {
    have hxN := Finset.mem_range.mp (hS (Finset.mem_sdiff.mp hx).1)
    have hxB : ¬ (B ≤ x ∧ x < N) := fun hb => (Finset.mem_sdiff.mp hx).2 (Finset.mem_Ico.mpr hb)
    omega
  })
  have h_lo := h_card_eq ▸ two_mul_sum_le_of_subset_range hS_out
  have hH_sp : ∑ h ∈ Top \ S, (h + 1 - B) + (Top \ S).card * (B - 1) = ∑ h ∈ Top \ S, h := by {
    have hc : (Top \ S).card * (B - 1) = ∑ _h ∈ Top \ S, (B - 1) := by { simp }
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    have hhB : B ≤ h := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hh).1).1
    rcases Finset.card_pos.mp (h_card_eq.symm ▸ Finset.card_pos.mpr ⟨h, hh⟩) with ⟨x, hx⟩
    have hxB := Finset.mem_range.mp (hS_out hx)
    omega
  }
  have hMH : M ⊆ Top \ S := Finset.subset_sdiff.mpr ⟨hM, h_disj⟩
  have hM_sum := Finset.sum_le_sum_of_subset_of_nonneg hMH (fun m _ _ => Nat.zero_le (m + 1 - B))
  have hM_quad := Nat.mul_le_mul (Finset.card_le_card hMH)
    (Nat.sub_le_sub_right (Finset.card_le_card hMH) 1)
  have hS_sum : ∑ p ∈ S \ Top, p + ∑ p ∈ Top ∩ S, p = ∑ p ∈ S, p := by {
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S Top),
      Finset.sdiff_union_inter]
  }
  have hT_sum : ∑ p ∈ Top \ S, p + ∑ p ∈ Top ∩ S, p = ∑ p ∈ Top, p := by {
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Top S), Finset.sdiff_union_inter]
  }
  change 2 * ∑ p ∈ S, p + 2 * ∑ m ∈ M, (m + 1 - B) + M.card * (M.card - 1) ≤ 2 * ∑ p ∈ Top, p
  omega
}

/-- Every internal stutter `g m = g (m + 1)` (`m ∈ [A, N - 1)`) forces `m ∉ fromLastIdx g A N`,
and under `IsVanEckFrom g M_0` (`M_0 ≤ A`) coincides with `g (m + 2) = 1`. -/
theorem fromStutterIdx_disjoint_lastIdx_and_eq_one_iff (g : ℕ → ℕ) (M_0 A N : ℕ) :
    Disjoint (fromStutterIdx g A N) (fromLastIdx g A N) ∧
      (IsVanEckFrom g M_0 → M_0 ≤ A →
        ∀ m, m ∈ fromStutterIdx g A N ↔ m ∈ Finset.Ico A (N - 1) ∧ g (m + 2) = 1) := by {
  refine ⟨Finset.disjoint_left.mpr (fun m hm1 hm2 => ?_), fun h_rec hA m => ?_⟩
  · have h1 := Finset.mem_filter.mp hm1
    have h1i := Finset.mem_Ico.mp h1.1
    exact (Finset.mem_filter.mp hm2).2 (m + 1)
      (Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩) h1.2.symm
  · simp only [fromStutterIdx, Finset.mem_filter, Finset.mem_Ico]
    refine and_congr_right (fun hm_i => ?_)
    have h_iff := isVanEckFrom_succ_eq_one_iff g M_0 (m + 1) h_rec (by { omega }) (by { omega })
    rw [Nat.add_sub_cancel] at h_iff
    exact ((by { omega } : m + 1 + 1 = m + 2) ▸ h_iff).symm
}

/-- **Non-Adjacency of Stutters & Zeros**: `fromNonFinalZero` avoids `fromLastIdx` and
`fromStutterIdx`, while `fromZeroIdx` avoids `{m - 1, m, m + 1}` (and `m + 2` once `1` seen). -/
theorem fromStutterIdx_zero_nonadjacency (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0) (hA : max M_0 1 ≤ A) :
    Disjoint (fromNonFinalZero g A N) (fromLastIdx g A N) ∧
      Disjoint (fromStutterIdx g A N) (fromNonFinalZero g A N) ∧
      ∀ m ∈ fromStutterIdx g A N, ∀ u ∈ fromZeroIdx g A N,
        u ≠ m - 1 ∧ u ≠ m ∧ u ≠ m + 1 ∧ ((∃ i < m + 2, g i = 1) → u ≠ m + 2) := by {
  have h_pos : ∀ m ∈ fromStutterIdx g A N, 0 < g m ∧ g (m + 2) = 1 := fun m hm => by {
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hg1 := ((fromStutterIdx_disjoint_lastIdx_and_eq_one_iff g M_0 A N).2 h_rec
      (by { omega }) m).mp hm
    have hnz : g m ≠ 0 := fun hz => absurd (Finset.mem_filter.mp hm).2 (by {
      have hp := isVanEckFrom_zero_next_pos g M_0 m h_rec hg0 (by { omega }) hz
      omega
    })
    exact ⟨by { omega }, hg1.2⟩
  }
  refine ⟨Finset.disjoint_left.mpr (fun z hz hl => ?_),
    Finset.disjoint_left.mpr (fun m hm hz => ?_), fun m hm u hu => ?_⟩
  · rcases (Finset.mem_filter.mp hz).2 with ⟨hgz, z', hz', hgz'⟩
    exact (Finset.mem_filter.mp hl).2 z' hz' (hgz'.trans hgz.symm)
  · have hp := (h_pos m hm).1
    exact absurd (Finset.mem_filter.mp hz).2.1 (by { omega })
  · have hms := h_pos m hm
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    have huf := (Finset.mem_filter.mp hu).2
    refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun ⟨i, hi, hgi⟩ hr => ?_⟩
    · rw [hr, Nat.sub_add_cancel (by { omega })] at huf
      omega
    · exact absurd (hmf.2.trans (hr ▸ huf)) (by { omega })
    · exact absurd (hms.2.symm.trans (hr ▸ huf)) (by { omega })
    · have hp := (isVanEckFrom_pos_iff_seen g M_0 (m + 2) h_rec (by { omega })).mpr
        ⟨i, hi, hgi.trans hms.2.symm⟩
      exact absurd (hr ▸ huf) (by { omega })
}

/-- **Quantified Frontier Sum Deficit from Stutters**: bounds `∑_{Ico (N - L) N} p - ∑_Last p`. -/
theorem fromLastIdx_frontier_deficit_of_stutters (g : ℕ → ℕ) (A N : ℕ) :
    2 * ∑ p ∈ fromLastIdx g A N, p +
        2 * ∑ m ∈ topStutterIdx g A N, (m + 1 - (N - (fromLastIdx g A N).card)) +
        (topStutterIdx g A N).card * ((topStutterIdx g A N).card - 1) ≤
      2 * ∑ p ∈ Finset.Ico (N - (fromLastIdx g A N).card) N, p ∧
    ∑ m ∈ topStutterIdx g A N, (m + 1 - (N - (fromLastIdx g A N).card)) +
        (topStutterIdx g A N).card * ((topStutterIdx g A N).card - 1) / 2 ≤
      ∑ p ∈ Finset.Ico (N - (fromLastIdx g A N).card) N, p - ∑ p ∈ fromLastIdx g A N, p := by {
  have hS1_top : topStutterIdx g A N ⊆ Finset.Ico (N - (fromLastIdx g A N).card) N :=
    fun m hm => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, by {
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      omega
    }⟩
  have h_def := top_ico_hole_exchange_deficit (S := fromLastIdx g A N)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2) hS1_top
    (Disjoint.mono_left (Finset.filter_subset _ _)
      (fromStutterIdx_disjoint_lastIdx_and_eq_one_iff g 0 A N).1)
  have h_div := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (topStutterIdx g A N).card)
  exact ⟨h_def, by { omega }⟩
}

/-- **Joint Stutter + Non-Final Zero Frontier Deficit** with quadratic cross-interaction. -/
theorem fromLastIdx_joint_stutter_zero_deficit (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0) (hA : max M_0 1 ≤ A) :
    let L := (fromLastIdx g A N).card
    let S_1 := topStutterIdx g A N
    let Z_0 := (fromNonFinalZero g A N).filter (fun z => N - L ≤ z)
    ∑ m ∈ S_1, (m + 1 - (N - L)) + ∑ z ∈ Z_0, (z + 1 - (N - L)) +
        (S_1.card + Z_0.card) * (S_1.card + Z_0.card - 1) / 2 ≤
      ∑ p ∈ Finset.Ico (N - L) N, p - ∑ p ∈ fromLastIdx g A N, p := by {
  dsimp only
  set Last := fromLastIdx g A N
  set L := Last.card
  set S_1 := topStutterIdx g A N
  set Z_0 := (fromNonFinalZero g A N).filter (fun z => N - L ≤ z)
  have h_na := fromStutterIdx_zero_nonadjacency g M_0 A N h_rec hg0 hA
  have h_disj_SZ : Disjoint S_1 Z_0 :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h_na.2.1
  have h_disj_ML : Disjoint (S_1 ∪ Z_0) Last := Finset.disjoint_union_left.mpr
    ⟨Disjoint.mono_left (Finset.filter_subset _ _)
      (fromStutterIdx_disjoint_lastIdx_and_eq_one_iff g M_0 A N).1,
     Disjoint.mono_left (Finset.filter_subset _ _) h_na.1⟩
  have hM_top : S_1 ∪ Z_0 ⊆ Finset.Ico (N - L) N := fun x hx => by {
    rcases Finset.mem_union.mp hx with hs | hz
    · have hsi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, by { omega }⟩
    · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hz).2,
        (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2⟩
  }
  have h_def := top_ico_hole_exchange_deficit (S := Last)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2)
    hM_top h_disj_ML
  rw [Finset.sum_union h_disj_SZ, Finset.card_union_of_disjoint h_disj_SZ] at h_def
  have h_div := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (S_1.card + Z_0.card))
  dsimp only [Last, L, S_1, Z_0] at *
  omega
}

/-- In any `(1, 1)`-free `IsVanEckFrom g M_0` window (`M_0 ≤ A`), `fromStutterIdx` is `3`-spaced. -/
lemma isVanEckFrom_stutterIdx_three_spaced (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no11 : ∀ j ≥ A + 1, ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    ∀ x ∈ fromStutterIdx g A N, ∀ y ∈ fromStutterIdx g A N, x < y → 3 ≤ y - x := by {
  have h_iff := (fromStutterIdx_disjoint_lastIdx_and_eq_one_iff g M_0 A N).2 h_rec hA
  intro x hx y hy hxy
  have hx1 := (h_iff x).mp hx
  have hy1 := (h_iff y).mp hy
  have hxi := Finset.mem_Ico.mp hx1.1
  by_contra hlt3
  rcases (by { omega } : y = x + 1 ∨ y = x + 2) with rfl | rfl
  · exact h_no11 (x + 2) (by { omega }) ⟨hx1.2, (by { omega } : x + 1 + 2 = x + 2 + 1) ▸ hy1.2⟩
  · exact h_no11 (x + 2) (by { omega }) ⟨hx1.2, hx1.2 ▸ (Finset.mem_filter.mp hy).2.symm⟩
}

/-- **Sharp Hexagonal `r * (2 * r - 1)` Frontier Deficit** on `(1, 1)`-free windows. -/
theorem isVanEckFrom_hexagonal_frontier_deficit (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no11 : ∀ j ≥ A + 1, ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    let L := (fromLastIdx g A N).card
    let S_1 := topStutterIdx g A N
    S_1.card * (2 * S_1.card - 1) ≤
        ∑ m ∈ S_1, (m + 1 - (N - L)) + S_1.card * (S_1.card - 1) / 2 ∧
      S_1.card * (2 * S_1.card - 1) ≤
        ∑ p ∈ Finset.Ico (N - L) N, p - ∑ p ∈ fromLastIdx g A N, p := by {
  dsimp only
  have h_fdef := (fromLastIdx_frontier_deficit_of_stutters g A N).2
  set L := (fromLastIdx g A N).card
  set S_1 := topStutterIdx g A N
  set r := S_1.card
  have hsp := isVanEckFrom_stutterIdx_three_spaced g M_0 A N h_rec hA h_no11
  have hB : ∀ m ∈ S_1, N - L ≤ m := fun m hm => (Finset.mem_filter.mp hm).2
  have h3_lo := mul_assoc 3 r (r - 1) ▸ three_spaced_sum_sub_ge S_1 (N - L) hB
    (fun x hx y hy => hsp x (Finset.filter_subset _ _ hx) y (Finset.filter_subset _ _ hy))
  have h_sh : ∑ m ∈ S_1, (m - (N - L)) + r = ∑ m ∈ S_1, (m + 1 - (N - L)) := by {
    have hc : r = ∑ _m ∈ S_1, 1 := by { simp [r] }
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m hm => by {
      have hm_ge := hB m hm
      omega
    })
  }
  have h_div := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self r)
  have h_hex : 2 * (r * (2 * r - 1)) = 3 * (r * (r - 1)) + 2 * r + r * (r - 1) := by {
    cases r with
    | zero => rfl
    | succ k =>
      change 2 * ((k + 1) * (2 * k + 1)) = 3 * ((k + 1) * k) + 2 * (k + 1) + (k + 1) * k
      ring
  }
  dsimp only [L, S_1, r] at *
  exact ⟨by { omega }, by { omega }⟩
}

/-- Depletion return-forest sum coupled with the exact top-frontier deficit (`P = 0`). -/
lemma isVanEckFrom_depletion_frontier_master {g : ℕ → ℕ} {M_0 A N : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A N = ∅) :
    let Z := (fromZeroIdx g A N).card
    (fromLastIdx g A N).card = Z ∧
      2 * ∑ m ∈ Finset.Ico A N, g (m + 1) +
          2 * (∑ p ∈ Finset.Ico (N - Z) N, p - ∑ p ∈ fromLastIdx g A N, p) +
          2 * ∑ m ∈ fromZeroIdx g A N, m + Z * (Z - 1) ≤
        2 * (Z * (N - 1)) := by {
  dsimp only
  have h_sum := isVanEckFrom_sum_succ_eq g M_0 A N h_rec hA
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  rw [hP0, Finset.card_empty, add_zero] at h_card
  rw [hP0, Finset.sum_empty, add_zero] at h_sum
  have h_le_top := h_card ▸ (fromLastIdx_frontier_deficit_of_stutters g A N).1
  set Z := (fromZeroIdx g A N).card
  have hZ_le : Z ≤ N := by {
    have hc : Z ≤ N - A := h_card ▸
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Nat.card_Ico A N)
    omega
  }
  have h_hi := two_mul_sum_le_of_subset_range (N := N) (S := Finset.Ico (N - Z) N)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_Ico.mp hp).2)
  rw [Nat.card_Ico, Nat.sub_sub_self hZ_le] at h_hi
  dsimp only [Z] at *
  exact ⟨h_card, by { omega }⟩
}

/-- **Sharpened Post-Anchor Depletion Cap** (`Z * (N - A + 1 - 2 * Z)` minus frontier deficit). -/
theorem postAnchor_depletion_sum_stutter_sharpened {g : ℕ → ℕ} {M_0 A N : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hP0 : fromPreAnchorIdx g A N = ∅) :
    let Z := (fromZeroIdx g A N).card
    let S_1 := topStutterIdx g A N
    ∑ m ∈ Finset.Ico A N, g (m + 1) +
        (∑ p ∈ Finset.Ico (N - Z) N, p - ∑ p ∈ fromLastIdx g A N, p) ≤
      Z * (N - A + 1 - 2 * Z) ∧
    ∑ m ∈ Finset.Ico A N, g (m + 1) + S_1.card * (2 * S_1.card - 1) ≤
      Z * (N - A + 1 - 2 * Z) := by {
  dsimp only
  have hsp0 := postAnchor_fromZeroIdx_three_spaced (N := N) h
  rcases h with ⟨_, hrec, hMA, _, hno11, _, _⟩
  rcases isVanEckFrom_depletion_frontier_master hrec (by { omega }) hP0 with ⟨h_card, h_mas⟩
  have h_hex := h_card ▸ (isVanEckFrom_hexagonal_frontier_deficit g M_0 A N hrec (by { omega })
    (fun j hj => hno11 j (by { omega }))).2
  set Z := (fromZeroIdx g A N).card
  have hZ_A : ∀ x ∈ fromZeroIdx g A N, A ≤ x :=
    fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
  have hZ_lo := three_spaced_sum_sub_ge (fromZeroIdx g A N) A hZ_A hsp0
  have hZ_sh : ∑ x ∈ fromZeroIdx g A N, (x - A) + Z * A = ∑ x ∈ fromZeroIdx g A N, x := by {
    have hc : Z * A = ∑ _x ∈ fromZeroIdx g A N, A := by { simp [Z] }
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hZ_A x hx))
  }
  by_cases hZ0 : Z = 0
  · rw [hZ0] at h_mas h_hex ⊢
    omega
  · have hne : (fromZeroIdx g A N).Nonempty := Finset.card_pos.mp (by { omega })
    have hm_i := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
    have h2Z : 2 * Z ≤ N - A + 1 := by {
      by_cases hZ1 : Z = 1
      · omega
      · have hmx := three_spaced_max_ge hne hZ_A hsp0
        omega
    }
    have h_alg : 2 * (Z * (N - 1)) =
        2 * (Z * (N - A + 1 - 2 * Z)) + 3 * Z * (Z - 1) + Z * (Z - 1) + 2 * (Z * A) := by {
      have hw : N - 1 = (N - A + 1 - 2 * Z) + 2 * (Z - 1) + A := by { omega }
      rw [hw]
      ring
    }
    dsimp only [Z] at *
    exact ⟨by { omega }, by { omega }⟩
}

/-- **Unconditional Sharpening of `sum_vanEck_le_zeros_mul_complement`** (`∀ N : ℕ`). -/
theorem vanEck_sum_stutter_deficit_le (N : ℕ) :
    let Z := (posZeroIndices N).card
    let S_1 := topStutterIdx vanEckNthTerm 0 N
    ∑ n ∈ Finset.Icc 1 N, vanEckNthTerm n +
        (∑ p ∈ Finset.Ico (N - Z) N, p - ∑ p ∈ fromLastIdx vanEckNthTerm 0 N, p) ≤
      Z * (N - Z) ∧
    ∑ n ∈ Finset.Icc 1 N, vanEckNthTerm n + S_1.card * (2 * S_1.card - 1) ≤ Z * (N - Z) := by {
  dsimp only
  have hP : fromPreAnchorIdx vanEckNthTerm 0 N = ∅ := by { simp [fromPreAnchorIdx] }
  have h_ioc : Finset.Ioc 0 N = Finset.Icc 1 N := by {
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  }
  have hZ_eq : (fromZeroIdx vanEckNthTerm 0 N).card = (posZeroIndices N).card := by {
    rw [fromZeroIdx_card_eq, h_ioc, posZeroIndices]
  }
  rcases isVanEckFrom_depletion_frontier_master (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le 0) hP with ⟨h_card, h_mas⟩
  have hL_card : (fromLastIdx vanEckNthTerm 0 N).card = (posZeroIndices N).card :=
    h_card.trans hZ_eq
  have h_bij := sum_ico_succ_eq_sum_ioc vanEckNthTerm 0 N
  rw [zero_add, h_ioc] at h_bij
  rw [h_bij, hZ_eq] at h_mas
  have h_hex := hL_card ▸ (isVanEckFrom_hexagonal_frontier_deficit vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0) (fun j _ => vanEck_no_consecutive_ones j)).2
  have h_f0 := hZ_eq ▸ card_mul_pred_le_two_mul_sum (fromZeroIdx vanEckNthTerm 0 N)
  set Z := (posZeroIndices N).card
  by_cases hZ0 : Z = 0
  · rw [hZ0] at h_mas h_hex ⊢
    omega
  · have hZ_le : Z ≤ N := hL_card ▸ (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      ((Nat.card_Ico 0 N).trans (Nat.sub_zero N))
    have h_id : Z * (N - 1) = Z * (N - Z) + Z * (Z - 1) := by {
      have h1 : N - 1 = (N - Z) + (Z - 1) := by { omega }
      rw [h1, mul_add]
    }
    rw [h_id] at h_mas
    dsimp only [Z] at *
    exact ⟨by { omega }, by { omega }⟩
}

end R03Sub05
