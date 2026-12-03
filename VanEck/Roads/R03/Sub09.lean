/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 03.09: Adjacent-Window Additivity & Cross-Cut Anchor Transfer Identity
(`[A, B)` + `[B, C)` gluing and multi-epoch quadratic return-forest telescoping).
-/
import Roads.Road03_NonlinearForestPotentials

namespace R03Sub09

/-- Adjacent-window disjoint split for `fromZeroIdx` and `fromPosIdx` across `A ≤ B ≤ C`. -/
theorem fromZeroIdx_and_fromPosIdx_split (g : ℕ → ℕ) {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    Disjoint (fromZeroIdx g A B) (fromZeroIdx g B C) ∧
      fromZeroIdx g A C = fromZeroIdx g A B ∪ fromZeroIdx g B C ∧
      Disjoint (fromPosIdx g A B) (fromPosIdx g B C) ∧
      fromPosIdx g A C = fromPosIdx g A B ∪ fromPosIdx g B C := by {
  have hd : Disjoint (Finset.Ico A B) (Finset.Ico B C) := Finset.Ico_disjoint_Ico_consecutive A B C
  have hu : Finset.Ico A C = Finset.Ico A B ∪ Finset.Ico B C :=
    (Finset.Ico_union_Ico_eq_Ico hAB hBC).symm
  refine ⟨Finset.disjoint_filter_filter hd, ?_, Finset.disjoint_filter_filter hd, ?_⟩
  · simp only [fromZeroIdx, hu, Finset.filter_union]
  · simp only [fromPosIdx, hu, Finset.filter_union]
}

/-- Frontier gluing across `A ≤ B ≤ C`: `fromLastIdx g A C` partitions into dormant `[A, B)`
frontiers `fromLastIdx g A B \ fromPreAnchorIdx g B C` and `fromLastIdx g B C`. -/
theorem fromLastIdx_split_disjoint (g : ℕ → ℕ) {A B C : ℕ} (hAB : A ≤ B) (_hBC : B ≤ C) :
    fromLastIdx g B C ⊆ fromLastIdx g A C ∧
      Disjoint (fromLastIdx g A B \ fromPreAnchorIdx g B C) (fromLastIdx g B C) ∧
      fromLastIdx g A B \ fromPreAnchorIdx g B C = fromLastIdx g A B ∩ fromLastIdx g A C ∧
      fromLastIdx g A C = (fromLastIdx g A B \ fromPreAnchorIdx g B C) ∪ fromLastIdx g B C := by {
  have h_sub : fromLastIdx g B C ⊆ fromLastIdx g A C := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hAB.trans
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2⟩, (Finset.mem_filter.mp hp).2⟩
  have h_disj : Disjoint (fromLastIdx g A B \ fromPreAnchorIdx g B C) (fromLastIdx g B C) :=
    Finset.disjoint_left.mpr (fun p hp1 hp2 => by {
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
      omega
    })
  have h_inter : fromLastIdx g A B \ fromPreAnchorIdx g B C =
      fromLastIdx g A B ∩ fromLastIdx g A C := by {
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter, fromLastIdx, fromPreAnchorIdx,
      Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Finset.mem_Ioo]
    exact ⟨fun ⟨⟨⟨hAp, hpB⟩, hnoB⟩, hnP⟩ => ⟨⟨⟨hAp, hpB⟩, hnoB⟩, ⟨hAp, by { omega }⟩,
      fun q ⟨hpq, hqC⟩ hgq => if hqB : q < B then hnoB q ⟨hpq, hqB⟩ hgq
        else hnP ⟨hpB, hnoB, q, ⟨by { omega }, hqC⟩, hgq⟩⟩, fun ⟨hABp, _, hnoC⟩ =>
      ⟨hABp, fun ⟨_, _, q, ⟨hBq, hqC⟩, hgq⟩ => hnoC q ⟨by { omega }, hqC⟩ hgq⟩⟩
  }
  refine ⟨h_sub, h_disj, h_inter, ?_⟩
  rw [h_inter]
  ext p
  simp only [Finset.mem_union, Finset.mem_inter, fromLastIdx, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_Ioo]
  exact ⟨fun ⟨⟨hAp, hpC⟩, hnoC⟩ => if hpB : p < B
    then Or.inl ⟨⟨⟨hAp, hpB⟩, fun q ⟨hpq, hqB⟩ => hnoC q ⟨hpq, by { omega }⟩⟩, ⟨hAp, hpC⟩, hnoC⟩
    else Or.inr ⟨⟨by { omega }, hpC⟩, hnoC⟩, fun h => h.elim (fun ⟨_, hAC⟩ => hAC)
    (fun ⟨⟨hBp, hpC⟩, hnoC⟩ => ⟨⟨by { omega }, hpC⟩, hnoC⟩)⟩
}

/-- Cross-cut anchor transfer (`A ≤ B ≤ C`): `fromPreAnchorIdx g B C` partitions into
`fromPreAnchorIdx g A C \ fromPreAnchorIdx g A B` and `fromLastIdx g A B \ fromLastIdx g A C`. -/
theorem fromPreAnchorIdx_transfer_eq (g : ℕ → ℕ) {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    fromPreAnchorIdx g A B ⊆ fromPreAnchorIdx g A C ∧
      Disjoint (fromPreAnchorIdx g A C \ fromPreAnchorIdx g A B)
        (fromLastIdx g A B \ fromLastIdx g A C) ∧
      fromPreAnchorIdx g B C = (fromPreAnchorIdx g A C \ fromPreAnchorIdx g A B) ∪
        (fromLastIdx g A B \ fromLastIdx g A C) := by {
  have h_sub : fromPreAnchorIdx g A B ⊆ fromPreAnchorIdx g A C := fun p hp => by {
    rcases Finset.mem_filter.mp hp with ⟨hpA, hnoA, q, hq, hgq⟩
    exact Finset.mem_filter.mpr ⟨hpA, hnoA, q,
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq).1, (Finset.mem_Ico.mp hq).2.trans_le hBC⟩, hgq⟩
  }
  refine ⟨h_sub, Finset.disjoint_left.mpr (fun p hp1 hp2 => by {
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).1
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).1).1
    omega
  }), ?_⟩
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff, fromPreAnchorIdx, fromLastIdx, Finset.mem_filter,
    Finset.mem_range, Finset.mem_Ico, Finset.mem_Ioo]
  by_cases hpA : p < A
  · refine ⟨fun ⟨_, hnoB, q, ⟨hBq, hqC⟩, hgq⟩ => Or.inl ⟨⟨hpA,
      fun r ⟨hpr, hrA⟩ => hnoB r ⟨hpr, by { omega }⟩, q, ⟨by { omega }, hqC⟩, hgq⟩,
      fun ⟨_, _, r, ⟨hrA, hrB⟩, hgr⟩ => hnoB r ⟨by { omega }, hrB⟩ hgr⟩, ?_⟩
    rintro (⟨⟨_, hnoA, q, ⟨hAq, hqC⟩, hgq⟩, hnAB⟩ | ⟨⟨⟨hAp, _⟩, _⟩, _⟩)
    · have hBq : B ≤ q := by_contra (fun hlt => hnAB ⟨hpA, hnoA, q, ⟨hAq, by { omega }⟩, hgq⟩)
      exact ⟨by { omega }, fun r ⟨hpr, hrB⟩ hgr => if hrA : r < A then hnoA r ⟨hpr, hrA⟩ hgr
        else hnAB ⟨hpA, hnoA, r, ⟨by { omega }, hrB⟩, hgr⟩, q, ⟨hBq, hqC⟩, hgq⟩
    · omega
  · refine ⟨fun ⟨hpB, hnoB, q, ⟨hBq, hqC⟩, hgq⟩ => Or.inr ⟨⟨⟨by { omega }, hpB⟩, hnoB⟩,
      fun ⟨_, hnoC⟩ => hnoC q ⟨by { omega }, hqC⟩ hgq⟩, ?_⟩
    rintro (⟨⟨hpA', _⟩, _⟩ | ⟨⟨⟨_, hpB⟩, hnoB⟩, hnAC⟩)
    · exact False.elim (hpA hpA')
    · refine ⟨hpB, hnoB, by_contra (fun hnone => hnAC ⟨⟨by { omega }, by { omega }⟩, ?_⟩)⟩
      exact fun q ⟨hpq, hqC⟩ hgq => if hqB : q < B then hnoB q ⟨hpq, hqB⟩ hgq
        else hnone ⟨q, ⟨by { omega }, hqC⟩, hgq⟩
}

/-- Exact filter & cardinality formulas for `#fromPreAnchorIdx g B C` via `fromPreAnchorIdx g A C`
and `fromLastIdx g A B`. -/
theorem fromPreAnchorIdx_card_transfer_eq (g : ℕ → ℕ) {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    (fromPreAnchorIdx g B C).card =
      ((fromPreAnchorIdx g A C).filter (fun p => ∀ q ∈ Finset.Ico A B, g q ≠ g p)).card +
        ((fromLastIdx g A B).filter (fun p => ∃ q ∈ Finset.Ico B C, g q = g p)).card ∧
    (fromPreAnchorIdx g B C).card ≤ (fromPreAnchorIdx g A C).card + (fromLastIdx g A B).card := by {
  have htr := fromPreAnchorIdx_transfer_eq g hAB hBC
  have he1 : fromPreAnchorIdx g A C \ fromPreAnchorIdx g A B =
      (fromPreAnchorIdx g A C).filter (fun p => ∀ q ∈ Finset.Ico A B, g q ≠ g p) := by {
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, fromPreAnchorIdx]
    exact ⟨fun ⟨hAC, hnAB⟩ => ⟨hAC, fun q hq hgq => hnAB ⟨hAC.1, hAC.2.1, q, hq, hgq⟩⟩,
      fun ⟨hAC, hno⟩ => ⟨hAC, fun ⟨_, _, q, hq, hgq⟩ => hno q hq hgq⟩⟩
  }
  have he2 : fromLastIdx g A B \ fromLastIdx g A C =
      (fromLastIdx g A B).filter (fun p => ∃ q ∈ Finset.Ico B C, g q = g p) := by {
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, fromLastIdx, Finset.mem_Ico, Finset.mem_Ioo]
    refine ⟨fun ⟨⟨⟨hAp, hpB⟩, hnoB⟩, hnAC⟩ => ⟨⟨⟨hAp, hpB⟩, hnoB⟩, by_contra (fun hn => ?_)⟩,
      fun ⟨hABp, q, ⟨hBq, hqC⟩, hgq⟩ => ⟨hABp, fun ⟨_, hnoC⟩ => hnoC q ⟨by { omega }, hqC⟩ hgq⟩⟩
    exact hnAC ⟨⟨hAp, by { omega }⟩, fun q ⟨hpq, hqC⟩ hgq =>
      if hqB : q < B then hnoB q ⟨hpq, hqB⟩ hgq else hn ⟨q, ⟨by { omega }, hqC⟩, hgq⟩⟩
  }
  rw [htr.2.2, Finset.card_union_of_disjoint htr.2.1, he1, he2]
  exact ⟨rfl, Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)⟩
}

/-- Master `AddCommMonoid` cross-cut sum balance across `A ≤ B ≤ C`. -/
theorem crossCut_anchor_last_sum_balance {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ) (h : ℕ → M) {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    ∑ p ∈ fromPreAnchorIdx g B C, h p + ∑ p ∈ fromPreAnchorIdx g A B, h p +
        ∑ p ∈ fromLastIdx g A C, h p =
      ∑ p ∈ fromPreAnchorIdx g A C, h p + ∑ p ∈ fromLastIdx g A B, h p +
        ∑ p ∈ fromLastIdx g B C, h p := by {
  have hL := fromLastIdx_split_disjoint g hAB hBC
  have hP := fromPreAnchorIdx_transfer_eq g hAB hBC
  have hsP : ∑ p ∈ fromPreAnchorIdx g B C, h p =
      ∑ p ∈ fromPreAnchorIdx g A C \ fromPreAnchorIdx g A B, h p +
        ∑ p ∈ fromLastIdx g A B \ fromLastIdx g A C, h p := by {
    rw [hP.2.2, Finset.sum_union hP.2.1]
  }
  have hsL : ∑ p ∈ fromLastIdx g A C, h p =
      ∑ p ∈ fromLastIdx g A B ∩ fromLastIdx g A C, h p + ∑ p ∈ fromLastIdx g B C, h p := by {
    conv_lhs => rw [hL.2.2.2]
    rw [Finset.sum_union hL.2.1, hL.2.2.1]
  }
  have hsAB : ∑ p ∈ fromLastIdx g A B \ fromLastIdx g A C, h p +
      ∑ p ∈ fromLastIdx g A B ∩ fromLastIdx g A C, h p = ∑ p ∈ fromLastIdx g A B, h p := by {
    rw [← Finset.sdiff_inter_self_left (fromLastIdx g A B) (fromLastIdx g A C)]
    exact Finset.sum_sdiff Finset.inter_subset_left
  }
  rw [hsP, hsL, ← Finset.sum_sdiff (f := h) hP.1, ← hsAB]
  abel
}

/-- Cross-cut cardinality conservation under `IsVanEckFrom g M_0` (`M_0 ≤ A ≤ B ≤ C`). -/
theorem isVanEckFrom_crossCut_card_eq (g : ℕ → ℕ) {M_0 A B C : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) :
    (fromPreAnchorIdx g B C).card + (fromPreAnchorIdx g A B).card + (fromLastIdx g A C).card =
      (fromPreAnchorIdx g A C).card + (fromLastIdx g A B).card + (fromLastIdx g B C).card ∧
    (fromPreAnchorIdx g B C).card + (fromLastIdx g A C).card =
      (fromPreAnchorIdx g A C).card + (fromZeroIdx g A B).card + (fromLastIdx g B C).card := by {
  have h1 := crossCut_anchor_last_sum_balance g (fun _ => (1 : ℕ)) hAB hBC
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
  have h2 := isVanEckFrom_lastIdx_card_eq g M_0 A B h_rec hA
  exact ⟨h1, by { omega }⟩
}

/-- Monotonicity and `Ico` sum additivity along a partition `pts 0 ≤ pts 1 ≤ ... ≤ pts K`. -/
lemma mono_pts_le_and_sum_ico {pts : ℕ → ℕ} {K : ℕ} (h_step : ∀ i < K, pts i ≤ pts (i + 1)) :
    (∀ i j, i ≤ j → j ≤ K → pts i ≤ pts j) ∧
      ∀ f : ℕ → ℕ, ∑ m ∈ Finset.Ico (pts 0) (pts K), f m =
        ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Ico (pts i) (pts (i + 1)), f m := by {
  have h_le : ∀ i j, i ≤ j → j ≤ K → pts i ≤ pts j := fun i j hij hjK => by {
    induction hij with
    | refl => exact le_rfl
    | @step r _ ihr => exact (ihr (Nat.le_of_succ_le hjK)).trans (h_step r (Nat.lt_of_succ_le hjK))
  }
  refine ⟨h_le, fun f => ?_⟩
  induction K with
  | zero => simp
  | succ k ih =>
    have h_st' : ∀ i < k, pts i ≤ pts (i + 1) := fun i hi => h_step i (Nat.lt_succ_of_lt hi)
    rw [← Finset.sum_Ico_consecutive f (h_le 0 k (Nat.zero_le k) (Nat.le_succ k))
      (h_step k (Nat.lt_succ_self k)), Finset.sum_range_succ,
      ih h_st' (fun i j hij hj => h_le i j hij (Nat.le_succ_of_le hj))]
}

/-- Multi-epoch anchor-frontier telescoping across `pts 0 ≤ pts 1 ≤ ... ≤ pts K`. -/
theorem multiEpoch_anchor_last_sum_telescope {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    (g : ℕ → ℕ) (h : ℕ → M) (pts : ℕ → ℕ) (K : ℕ) (h_step : ∀ i < K, pts i ≤ pts (i + 1)) :
    ∑ i ∈ Finset.range K, ∑ p ∈ fromPreAnchorIdx g (pts i) (pts (i + 1)), h p +
        ∑ p ∈ fromLastIdx g (pts 0) (pts K), h p =
      ∑ p ∈ fromPreAnchorIdx g (pts 0) (pts K), h p +
        ∑ i ∈ Finset.range K, ∑ p ∈ fromLastIdx g (pts i) (pts (i + 1)), h p := by {
  induction K with
  | zero => simp [fromLastIdx, fromPreAnchorIdx]
  | succ k ih =>
    have h_ih := ih (fun i hi => h_step i (Nat.lt_succ_of_lt hi))
    have h0k := (mono_pts_le_and_sum_ico h_step).1 0 k (Nat.zero_le k) (Nat.le_succ k)
    have h_bal := crossCut_anchor_last_sum_balance g h h0k (h_step k (Nat.lt_succ_self k))
    let SP := ∑ x ∈ Finset.range k, ∑ p ∈ fromPreAnchorIdx g (pts x) (pts (x + 1)), h p
    let SL := ∑ x ∈ Finset.range k, ∑ p ∈ fromLastIdx g (pts x) (pts (x + 1)), h p
    let Pk := ∑ p ∈ fromPreAnchorIdx g (pts 0) (pts k), h p
    let Lk := ∑ p ∈ fromLastIdx g (pts 0) (pts k), h p
    let Ps := ∑ p ∈ fromPreAnchorIdx g (pts k) (pts (k + 1)), h p
    let Ls := ∑ p ∈ fromLastIdx g (pts k) (pts (k + 1)), h p
    let Pn := ∑ p ∈ fromPreAnchorIdx g (pts 0) (pts (k + 1)), h p
    let Ln := ∑ p ∈ fromLastIdx g (pts 0) (pts (k + 1)), h p
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine add_right_cancel (b := Lk + Pk) ?_
    calc (SP + Ps + Ln) + (Lk + Pk) = (SP + Lk) + (Ps + Pk + Ln) := by { abel }
      _ = (Pk + SL) + (Pn + Lk + Ls) := by { rw [h_ih, h_bal] }
      _ = (Pn + (SL + Ls)) + (Lk + Pk) := by { abel }
}

/-- Multi-epoch telescoping of Road 03's quadratic return-forest law (`ℕ`). -/
theorem multiEpoch_quadratic_forest_telescope_nat (g : ℕ → ℕ) (M_0 : ℕ) (pts : ℕ → ℕ) (K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h0 : M_0 ≤ pts 0) (h_step : ∀ i < K, pts i ≤ pts (i + 1)) :
    2 * ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Ico (pts i) (pts (i + 1)), m * g (m + 1) +
        ∑ i ∈ Finset.range K, ∑ m ∈ fromZeroIdx g (pts i) (pts (i + 1)), m ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g (pts 0) (pts K), p ^ 2 =
      ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Ico (pts i) (pts (i + 1)), g (m + 1) ^ 2 +
        ∑ p ∈ fromLastIdx g (pts 0) (pts K), p ^ 2 := by {
  have h_le := (mono_pts_le_and_sum_ico h_step).1
  have h_ep : ∑ i ∈ Finset.range K, (2 * ∑ m ∈ Finset.Ico (pts i) (pts (i + 1)), m * g (m + 1) +
        ∑ m ∈ fromZeroIdx g (pts i) (pts (i + 1)), m ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g (pts i) (pts (i + 1)), p ^ 2) =
      ∑ i ∈ Finset.range K, (∑ m ∈ Finset.Ico (pts i) (pts (i + 1)), g (m + 1) ^ 2 +
        ∑ p ∈ fromLastIdx g (pts i) (pts (i + 1)), p ^ 2) :=
    Finset.sum_congr rfl (fun i hi => isVanEckFrom_quadratic_forest_eq_nat g M_0 (pts i)
      (pts (i + 1)) h_rec
      (h0.trans (h_le 0 i (Nat.zero_le i) (Nat.le_of_lt (Finset.mem_range.mp hi)))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h_ep
  have h_tel := multiEpoch_anchor_last_sum_telescope g (fun p => p ^ 2) pts K h_step
  dsimp only at h_tel
  omega
}

/-- Window first moment `∑_{m ∈ [A, N)} g(m + 1)`. -/
def windowFirstMoment (g : ℕ → ℕ) (A N : ℕ) : ℕ := ∑ m ∈ Finset.Ico A N, g (m + 1)

/-- Right-reflected quadratic potential window functional (`h(k) = -(N - 1 - k)^2`). -/
def rightQuadWindow (g : ℕ → ℕ) (A N : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico A N, (2 * (N - 1 - m) * g (m + 1) + g (m + 1) ^ 2)

/-- Multi-epoch right-reflected quadratic superadditivity across `pts 0 ≤ pts 1 ≤ ... ≤ pts K`. -/
theorem multiEpoch_rightQuadWindow_split (g : ℕ → ℕ) (pts : ℕ → ℕ) (K : ℕ)
    (h_step : ∀ i < K, pts i ≤ pts (i + 1)) :
    rightQuadWindow g (pts 0) (pts K) =
      ∑ i ∈ Finset.range K, rightQuadWindow g (pts i) (pts (i + 1)) +
        2 * ∑ i ∈ Finset.range K,
          (pts K - pts (i + 1)) * windowFirstMoment g (pts i) (pts (i + 1)) := by {
  have h_ms := mono_pts_le_and_sum_ico h_step
  rw [rightQuadWindow, h_ms.2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hiK : pts (i + 1) ≤ pts K := h_ms.1 (i + 1) K (Finset.mem_range.mp hi) le_rfl
  unfold rightQuadWindow windowFirstMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hd : pts K - 1 - m = (pts (i + 1) - 1 - m) + (pts K - pts (i + 1)) := by {
    have hlt := (Finset.mem_Ico.mp hm).2
    omega
  }
  rw [hd]
  ring
}

/-- Multi-epoch right-reflected quadratic boundary conservation under `IsVanEckFrom g M_0`. -/
theorem multiEpoch_rightQuadWindow_telescope (g : ℕ → ℕ) (M_0 : ℕ) (pts : ℕ → ℕ) (K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h0 : M_0 ≤ pts 0) (h_step : ∀ i < K, pts i ≤ pts (i + 1)) :
    ∑ i ∈ Finset.range K, (∑ m ∈ fromZeroIdx g (pts i) (pts (i + 1)), (pts (i + 1) - 1 - m) ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g (pts i) (pts (i + 1)), (pts (i + 1) - 1 - p) ^ 2) +
      2 * ∑ i ∈ Finset.range K, (pts K - pts (i + 1)) * windowFirstMoment g (pts i) (pts (i + 1)) =
    rightQuadWindow g (pts 0) (pts K) +
      ∑ i ∈ Finset.range K,
        ∑ p ∈ fromLastIdx g (pts i) (pts (i + 1)), (pts (i + 1) - 1 - p) ^ 2 := by {
  have h_sp := multiEpoch_rightQuadWindow_split g pts K h_step
  have h_le := (mono_pts_le_and_sum_ico h_step).1
  have h_ep : ∑ i ∈ Finset.range K, (rightQuadWindow g (pts i) (pts (i + 1)) +
        ∑ p ∈ fromLastIdx g (pts i) (pts (i + 1)), (pts (i + 1) - 1 - p) ^ 2) =
      ∑ i ∈ Finset.range K, (∑ m ∈ fromZeroIdx g (pts i) (pts (i + 1)), (pts (i + 1) - 1 - m) ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g (pts i) (pts (i + 1)), (pts (i + 1) - 1 - p) ^ 2) :=
    Finset.sum_congr rfl (fun i hi => isVanEckFrom_right_quadratic_forest_eq g M_0 (pts i)
      (pts (i + 1)) h_rec
      (h0.trans (h_le 0 i (Nat.zero_le i) (Nat.le_of_lt (Finset.mem_range.mp hi)))))
  rw [Finset.sum_add_distrib] at h_ep
  omega
}

/-- Multi-epoch `2`-free quadratic growth floor across `K` equal epochs `[A, A + L * K)`. -/
theorem postAnchor_multiEpoch_rightQuad_floor {g : ℕ → ℕ} {M_0 A : ℕ} (K L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    23 * K * (K - 1) * L ^ 2 + 68 * K * L ≤
      12 * rightQuadWindow g A (A + L * K) + 29 * K * (K - 1) * L + 92 * K := by {
  have h_step : ∀ i < K, A + L * i ≤ A + L * (i + 1) := fun i _ => by {
    change A + L * i ≤ A + (L * i + L)
    omega
  }
  have h_tel := multiEpoch_rightQuadWindow_split g (fun i => A + L * i) K h_step
  have h_diag : ∑ _i ∈ Finset.range K, 68 * L ≤
      ∑ i ∈ Finset.range K, (12 * rightQuadWindow g (A + L * i) (A + L * (i + 1)) + 92) :=
    Finset.sum_le_sum (fun i _ => by {
      have h_fl := postAnchor_second_moment_floor (A + L * i) L
        (isPostAnchorTwoFree_mono (Nat.le_add_right A (L * i)) h)
      have h_rq : ∑ m ∈ Finset.Ico (A + L * i) (A + L * i + L), g (m + 1) ^ 2 ≤
          rightQuadWindow g (A + L * i) (A + L * (i + 1)) := by {
        rw [Nat.add_assoc A (L * i) L]
        exact Finset.sum_le_sum (fun m _ => Nat.le_add_left _ _)
      }
      omega
    })
  have h_dr : ∑ i ∈ Finset.range K, 23 * (K - 1 - i) * L ^ 2 ≤
      ∑ i ∈ Finset.range K, (12 * ((A + L * K - (A + L * (i + 1))) *
        windowFirstMoment g (A + L * i) (A + L * (i + 1))) + 29 * (K - 1 - i) * L) :=
    Finset.sum_le_sum (fun i hi => by {
      have hiK := Finset.mem_range.mp hi
      have h_fl := postAnchor_first_moment_floor (A + L * i) L
        (isPostAnchorTwoFree_mono (Nat.le_add_right A (L * i)) h)
      have h_d : A + L * K - (A + L * (i + 1)) = (K - 1 - i) * L := by {
        have hk : K = (K - 1 - i) + (i + 1) := by { omega }
        conv_lhs => rw [hk]
        rw [mul_add, mul_comm L (K - 1 - i)]
        omega
      }
      rw [Nat.add_assoc A (L * i) L, ← Nat.mul_succ L i] at h_fl
      unfold windowFirstMoment
      rw [h_d]
      nlinarith
    })
  have h_tri : 2 * ∑ i ∈ Finset.range K, (K - 1 - i) = K * (K - 1) := by {
    rw [Finset.sum_range_reflect (fun i => i) K, mul_comm, Finset.sum_range_id_mul_two]
  }
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at h_diag h_dr
  change rightQuadWindow g A (A + L * K) = _ at h_tel
  nlinarith
}

end R03Sub09
