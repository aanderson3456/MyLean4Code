/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 10.04: Anchor-Depleted Zero-Forcing & Sharp Small-`B` Zero-Free Window Caps.
-/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road03_NonlinearForestPotentials
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R10Sub04

/-- Anchor-depleted prefix disjointness, `1 ≤ Z` (`W ≥ 1`), and no prior `0` (`W ≥ 2`). -/
theorem anchorDepleted_first_zero_and_prefix_disjoint (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    (∀ k ∈ Finset.Ico A (A + W), ∀ i < A, g i ≠ g k) ∧
      (1 ≤ W → g (A + 1) = 0 ∧ A ∈ fromZeroIdx g A (A + W) ∧
        1 ≤ (fromZeroIdx g A (A + W)).card) ∧
      (2 ≤ W → ∀ i < A, g i ≠ 0) := by {
  have hdisj : ∀ k ∈ Finset.Ico A (A + W), ∀ i < A, g i ≠ g k := fun k hk i hi heq => by {
    classical
    let S := (Finset.range A).filter (fun j => g j = g k)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq⟩⟩
    have hpf := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hp_in : S.max' hSne ∈ fromPreAnchorIdx g A (A + W) :=
      Finset.mem_filter.mpr ⟨hpf.1, fun q hq hqp => by {
        have hle := Finset.le_max' S q (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Finset.mem_Ioo.mp hq).2, hqp.trans hpf.2⟩)
        have hgt := (Finset.mem_Ioo.mp hq).1
        omega
      }, ⟨k, hk, hpf.2.symm⟩⟩
    exact Finset.notMem_empty _ (hP0 ▸ hp_in)
  }
  have hz1 : 1 ≤ W → g (A + 1) = 0 ∧ A ∈ fromZeroIdx g A (A + W) ∧
      1 ≤ (fromZeroIdx g A (A + W)).card := fun hW1 => by {
    have hA_in : A ∈ Finset.Ico A (A + W) := Finset.mem_Ico.mpr ⟨le_rfl, by { omega }⟩
    have hgA1 := (isVanEckFrom_zero_iff_first_occ g M_0 A h_rec hA).mpr (hdisj A hA_in)
    have hmem : A ∈ fromZeroIdx g A (A + W) := Finset.mem_filter.mpr ⟨hA_in, hgA1⟩
    exact ⟨hgA1, hmem, Finset.card_pos.mpr ⟨A, hmem⟩⟩
  }
  exact ⟨hdisj, hz1, fun hW2 i hi => (hz1 (by { omega })).1 ▸
    hdisj (A + 1) (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩) i hi⟩
}

/-- Anchor-depleted windows of length `W ≥ 3` satisfy `2 ≤ Z` (sharp at `W = 2` with `Z = 1`). -/
theorem anchorDepleted_two_zeros_of_ge_three (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hW3 : 3 ≤ W)
    (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    2 ≤ (fromZeroIdx g A (A + W)).card ∧
      fromPreAnchorIdx vanEckNthTerm 0 2 = ∅ ∧ (fromZeroIdx vanEckNthTerm 0 2).card = 1 := by {
  have hb := anchorDepleted_first_zero_and_prefix_disjoint g M_0 A W h_rec hA hP0
  rcases hb.2.1 (by { omega }) with ⟨hgA1, hA_mem, _⟩
  refine ⟨?_, by { decide }, by { decide }⟩
  by_cases hgA : g A = 0
  · have hgA2 : g (A + 2) = 1 := by {
      have hg := isVanEckFrom_eq_gap_of_consec g M_0 A (A + 1) h_rec (by { omega })
        (by { omega }) (hgA.trans hgA1.symm) (fun _ h1 h2 => by { omega })
      have ha : A + 1 + 1 = A + 2 := by { omega }
      rw [ha] at hg
      omega
    }
    have hA2_in : A + 2 ∈ Finset.Ico A (A + W) := Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
    have hgA3 : g (A + 3) = 0 := (isVanEckFrom_zero_iff_first_occ g M_0 (A + 2) h_rec
      (by { omega })).mpr (fun i hi => by {
        by_cases hiA : i < A
        · exact hb.1 (A + 2) hA2_in i hiA
        · rcases (by { omega } : i = A ∨ i = A + 1) with rfl | rfl
          · omega
          · omega
      })
    exact Finset.one_lt_card.mpr ⟨A, hA_mem, A + 2, Finset.mem_filter.mpr ⟨hA2_in, hgA3⟩,
      by { omega }⟩
  · have hgA2 : g (A + 2) = 0 := (isVanEckFrom_zero_iff_first_occ g M_0 (A + 1) h_rec
      (by { omega })).mpr (fun i hi => by {
        rw [hgA1]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hiA | rfl
        · exact hb.2.2 (by { omega }) i hiA
        · exact hgA
      })
    exact Finset.one_lt_card.mpr ⟨A, hA_mem, A + 1,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hgA2⟩, by { omega }⟩
}

/-- Unspaced anchor-depleted quadratic cap `∑ g(m+1) ≤ Z * (W - Z)` and `4 * ∑ g(m+1) ≤ W^2`. -/
theorem isVanEckFrom_depletion_sum_le_quad_cap (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ≤
        (fromZeroIdx g A (A + W)).card * (W - (fromZeroIdx g A (A + W)).card) ∧
      4 * ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ≤ W ^ 2 := by {
  have hsum := isVanEckFrom_sum_succ_eq g M_0 A (A + W) h_rec hA
  have hcard := isVanEckFrom_lastIdx_card_eq g M_0 A (A + W) h_rec hA
  rw [hP0, Finset.sum_empty, add_zero] at hsum
  rw [hP0, Finset.card_empty, add_zero] at hcard
  let Z := (fromZeroIdx g A (A + W)).card
  have hZ_le : Z ≤ W := (Nat.card_Ico A (A + W) ▸ Finset.card_le_card
    (Finset.filter_subset (fun m => g (m + 1) = 0) (Finset.Ico A (A + W)))).trans_eq (by { omega })
  have hZ_inj : Set.InjOn (fun x => x - A) (fromZeroIdx g A (A + W)) := fun x hx y hy heq => by {
    have hxA := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
    have hyA := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
    change x - A = y - A at heq
    omega
  }
  have hZ_lo := card_mul_pred_le_two_mul_sum ((fromZeroIdx g A (A + W)).image (fun x => x - A))
  rw [Finset.card_image_of_injOn hZ_inj, Finset.sum_image hZ_inj] at hZ_lo
  have hL_hi := hcard ▸ Nat.add_sub_cancel_left A W ▸ fromLastIdx_two_mul_sum_sub_le g A (A + W)
  have hsh : ∀ S : Finset ℕ, (∀ x ∈ S, A ≤ x) → ∑ x ∈ S, (x - A) + S.card * A = ∑ x ∈ S, x :=
    fun S hS => by {
      rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hS x hx))
    }
  have hZs := hsh (fromZeroIdx g A (A + W))
    (fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1)
  have hLs := hcard ▸ hsh (fromLastIdx g A (A + W))
    (fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have hcap : ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ≤ Z * (W - Z) := by {
    change Z * (Z - 1) ≤ _ at hZ_lo
    change 2 * _ + Z * (Z - 1) ≤ 2 * (Z * (W - 1)) at hL_hi
    change _ + Z * A = _ at hZs hLs
    by_cases hZ0 : Z = 0
    · simp only [hZ0, Nat.zero_mul, mul_zero] at hL_hi hZs hLs ⊢
      omega
    · have halg : 2 * (Z * (W - 1)) = 2 * (Z * (W - Z)) + 2 * (Z * (Z - 1)) := by {
        rw [(by { omega } : W - 1 = (W - Z) + (Z - 1))]
        ring
      }
      omega
  }
  refine ⟨hcap, le_trans (Nat.mul_le_mul_left 4 hcap) ?_⟩
  have hsq : 0 ≤ (2 * (Z : ℤ) - (W : ℤ)) ^ 2 := sq_nonneg _
  zify [hZ_le]
  linarith
}

/-- Combining `∑ g(m+1) ≤ Z * (W - Z)` (and the `3`-spaced halved cap) with `3 * W ≤ ∑ g(m+1) + C`
forces `3 ≤ Z` (`W ≥ max 3 (C - 3)`) and `4 ≤ Z` (`W ≥ max 5 (C - 5)`, `C ≤ 14`). -/
theorem depletion_gap_floor_forces_three_and_four_zeros (g : ℕ → ℕ) (M_0 A W C : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hP0 : fromPreAnchorIdx g A (A + W) = ∅)
    (hfloor : 3 * W ≤ ∑ m ∈ Finset.Ico A (A + W), g (m + 1) + C) :
    (max 3 (C - 3) ≤ W → 3 ≤ (fromZeroIdx g A (A + W)).card) ∧
      ((∀ x ∈ fromZeroIdx g A (A + W), ∀ y ∈ fromZeroIdx g A (A + W), x < y → 3 ≤ y - x) →
        C ≤ 14 → max 5 (C - 5) ≤ W → 4 ≤ (fromZeroIdx g A (A + W)).card) := by {
  let Z := (fromZeroIdx g A (A + W)).card
  refine ⟨fun hW3 => ?_, fun hsp hC14 hW5 => ?_⟩
  · have hcap := (isVanEckFrom_depletion_sum_le_quad_cap g M_0 A W h_rec hA hP0).1
    change _ ≤ Z * (W - Z) at hcap
    change 3 ≤ Z
    by_contra hlt3
    have hbounds : 3 ≤ W ∧ C - 3 ≤ W := ⟨(le_max_left _ _).trans hW3, (le_max_right _ _).trans hW3⟩
    interval_cases Z
    · omega
    · omega
    · omega
  · have hcap2 := Nat.add_sub_cancel_left A W ▸
      isVanEckFrom_depletion_sum_le_halved_cap g M_0 A (A + W) h_rec hA (by { omega }) hsp hP0
    change _ ≤ Z * (W + 1 - 2 * Z) at hcap2
    change 4 ≤ Z
    by_contra hlt4
    have hbounds : 5 ≤ W ∧ C - 5 ≤ W := ⟨(le_max_left _ _).trans hW5, (le_max_right _ _).trans hW5⟩
    interval_cases Z
    · omega
    · omega
    · omega
    · omega
}

/-- Specialization to Road 09's `H = 5` floor (`C = 12`) and `PostCutTwoFree` (`W ≤ 1`). -/
theorem postCutTwoFree_and_H5_depletion_zeros (g : ℕ → ℕ) (M_0 A W : ℕ) :
    (IsVanEckFrom g M_0 → M_0 ≤ A → fromPreAnchorIdx g A (A + W) = ∅ →
      (∀ j, A ≤ j → j ≤ A + W + 1 → g j ≠ 2) →
      (∀ j, A ≤ j → j < A + W → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ t < W, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) →
      (9 ≤ W → 3 ≤ (fromZeroIdx g A (A + W)).card) ∧
        ((∀ x ∈ fromZeroIdx g A (A + W), ∀ y ∈ fromZeroIdx g A (A + W), x < y → 3 ≤ y - x) →
          7 ≤ W → 4 ≤ (fromZeroIdx g A (A + W)).card)) ∧
    (∀ a ≥ A, PostCutTwoFree g M_0 A → fromPreAnchorIdx g a (a + W) = ∅ →
      W ≤ 1 ∧ (2 ≤ W → 3 ≤ (fromZeroIdx g a (a + W)).card ∧
        4 ≤ (fromZeroIdx g a (a + W)).card)) := by {
  refine ⟨fun h_rec hA hP0 hno2 hno11 hpost => ?_, fun a ha hT hP0 => ?_⟩
  · have hfl := (Road09.horizon_H5_moment_and_density_bounds g M_0 A W
      h_rec hA hno2 hno11 hpost).1
    have hsq := depletion_gap_floor_forces_three_and_four_zeros g M_0 A W 12 h_rec hA hP0 hfl
    exact ⟨fun hW9 => hsq.1 (by { omega }),
      fun hsp hW7 => hsq.2 hsp (by { decide }) (by { omega })⟩
  · have h_cut := hT.cut_le
    have hb := anchorDepleted_first_zero_and_prefix_disjoint g M_0 a W
      hT.rec_from (by { omega }) hP0
    have hW1 : W ≤ 1 := by_contra (fun hgt1 => by {
      rcases hT.zero_seen with ⟨z_0, hz0_lt, hz0⟩
      exact hb.2.2 (by { omega }) z_0 (by { omega }) hz0
    })
    exact ⟨hW1, fun hW2 => by { omega }⟩
}

/-- Constraint-propagated search refuting zero-free windows `(z*, z* + U]` with `prefixMax ≤ B`. -/
def zfSearch (B : ℕ) (twoFree : Bool) : ℕ → List ℕ → List ℕ → Bool
  | 0, w :: prev, _ =>
    match findDist w prev with
    | some d => twoFree && (d == 2)
    | none => false
  | 0, [], _ => true
  | rem + 1, w :: prev, used =>
    let k := prev.length
    match findDist w prev with
    | some d =>
      if d < 1 || B < d || (twoFree && (d == 2)) then true
      else zfSearch B twoFree rem (d :: w :: prev) used
    | none =>
      (List.range (B - k)).all (fun r =>
        let d := k + 1 + r
        if (twoFree && (d == 2)) || used.any (· == r + 1) then true
        else zfSearch B twoFree rem (d :: w :: prev) ((r + 1) :: used))
  | _ + 1, [], _ => true

/-- Check all initial values `c0 = g (z* - 1) ∈ [0, B]` for zero-free horizon `U ≥ 1`. -/
def checkZeroFreeCap (B U : ℕ) (twoFree : Bool) : Bool :=
  (List.range (B + 1)).all (fun c0 => zfSearch B twoFree (U - 1) [0, c0] [])

lemma revInit_len_and_step_findDist (g : ℕ → ℕ) (M_0 base k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hbase : M_0 ≤ base) (hpos : 1 ≤ g (base + k + 1)) :
    (revInit k (fun t => g (base + t))).length = k ∧
      (g (base + k + 1) ≤ k →
        findDist (g (base + k)) (revInit k (fun t => g (base + t))) = some (g (base + k + 1))) ∧
      (¬ g (base + k + 1) ≤ k → k + 1 ≤ g (base + k + 1) ∧
        (base + k) - g (base + k + 1) = base - (g (base + k + 1) - k) ∧
        findDist (g (base + k)) (revInit k (fun t => g (base + t))) = none) := by {
  have hlen : ∀ n, (revInit n (fun t => g (base + t))).length = n := fun n => by {
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg (· + 1) ih
  }
  have hl := isVanEckFrom_pos_link g M_0 (base + k) h_rec (by { omega }) hpos
  refine ⟨hlen k, fun hd_le => ?_, fun _ => ⟨by { omega }, by { omega }, ?_⟩⟩
  · refine findDist_revInit_eq_some_of_consec k (g (base + k)) (g (base + k + 1))
      (fun t => g (base + t)) hpos hd_le ?_ (fun j hj1 hj2 => hl.2.2 (base + j) (by { omega })
        (by { omega }))
    dsimp only
    rw [(by { omega } : base + (k - g (base + k + 1)) = base + k - g (base + k + 1))]
    exact hl.2.1
  · exact (findDist_revInit_none k (g (base + k)) (fun t => g (base + t))).mpr
      (fun j hj => hl.2.2 (base + j) (by { omega }) (by { omega }))
}

lemma zfSearch_step_succ (g : ℕ → ℕ) (M_0 base B k r : ℕ) (twoFree : Bool) (used : List ℕ)
    (h_rec : IsVanEckFrom g M_0) (hbase : M_0 ≤ base) (hk1 : 1 ≤ k)
    (hd1 : 1 ≤ g (base + k + 1)) (hdB : g (base + k + 1) ≤ B)
    (hpos_prev : ∀ j, 1 ≤ j → j < k → 1 ≤ g (base + j + 1))
    (hno2 : twoFree = true → g (base + k + 1) ≠ 2)
    (hused : ∀ u ∈ used, ∃ j, 1 ≤ j ∧ j < k ∧ (base + j) - g (base + j + 1) = base - u)
    (hok : zfSearch B twoFree (r + 1)
      (g (base + k) :: revInit k (fun t => g (base + t))) used = true) :
    ∃ used', (∀ u ∈ used', ∃ j, 1 ≤ j ∧ j < k + 1 ∧ (base + j) - g (base + j + 1) = base - u) ∧
      zfSearch B twoFree r
        (g (base + k + 1) :: g (base + k) :: revInit k (fun t => g (base + t))) used' = true := by {
  have hst := revInit_len_and_step_findDist g M_0 base k h_rec hbase hd1
  have htf_f : (twoFree && (g (base + k + 1) == 2)) = false := by {
    cases htf : twoFree
    · rfl
    · exact beq_eq_false_iff_ne.mpr (hno2 htf)
  }
  unfold zfSearch at hok
  dsimp only at hok
  rw [hst.1] at hok
  by_cases hd_le : g (base + k + 1) ≤ k
  · rw [hst.2.1 hd_le] at hok
    dsimp only at hok
    rw [decide_eq_false (by { omega }), decide_eq_false (by { omega }), htf_f] at hok
    refine ⟨used, fun u hu => ?_, hok⟩
    rcases hused u hu with ⟨j, hj1, hjk, hjp⟩
    exact ⟨j, hj1, Nat.lt_succ_of_lt hjk, hjp⟩
  · rcases hst.2.2 hd_le with ⟨hd_gt, hptr, hnone⟩
    rw [hnone] at hok
    let d := g (base + k + 1)
    have hinst := List.all_eq_true.mp hok (d - (k + 1)) (List.mem_range.mpr (by { omega }))
    rw [(by { omega } : k + 1 + (d - (k + 1)) = d), (by { omega } : d - (k + 1) + 1 = d - k),
      htf_f, Bool.false_or] at hinst
    have hany_f : used.any (· == d - k) = false := Bool.eq_false_iff.mpr (fun hany => by {
      rcases List.any_eq_true.mp hany with ⟨u, hu_mem, hu_eq⟩
      rcases hused (d - k) (beq_iff_eq.mp hu_eq ▸ hu_mem) with ⟨j, hj1, hjk, hj_ptr⟩
      have hinj := isVanEckFrom_backPtr_inj g M_0 (base + j) (base + k) h_rec
        (by { omega }) (by { omega }) (hpos_prev j hj1 hjk) hd1 (hj_ptr.trans hptr.symm)
      omega
    })
    rw [hany_f, if_neg (by { decide })] at hinst
    refine ⟨(d - k) :: used, fun u hu => (List.mem_cons.mp hu).elim
      (fun heq => heq ▸ ⟨k, hk1, Nat.lt_succ_self k, hptr⟩) (fun hu_old => ?_), hinst⟩
    rcases hused u hu_old with ⟨j, hj1, hjk, hjp⟩
    exact ⟨j, hj1, Nat.lt_succ_of_lt hjk, hjp⟩
}

lemma zfSearch_sound (g : ℕ → ℕ) (M_0 base B U : ℕ) (twoFree : Bool) (rem : ℕ) (used : List ℕ)
    (h_rec : IsVanEckFrom g M_0) (hbase : M_0 ≤ base) (hrem : rem < U)
    (hpos : ∀ k, 1 ≤ k → k ≤ U → 1 ≤ g (base + k + 1))
    (hbnd : ∀ k, 1 ≤ k → k < U → g (base + k + 1) ≤ B)
    (hno2 : twoFree = true → ∀ k, 1 ≤ k → k ≤ U → g (base + k + 1) ≠ 2)
    (hused : ∀ u ∈ used, ∃ j, 1 ≤ j ∧ j < U - rem ∧ (base + j) - g (base + j + 1) = base - u)
    (hok : zfSearch B twoFree rem (revInit (U - rem + 1) (fun t => g (base + t))) used = true) :
    False := by {
  induction rem generalizing used with
  | zero =>
    have hs : U - 0 + 1 = U + 1 := by { omega }
    rw [hs, revInit] at hok
    unfold zfSearch at hok
    have hst := revInit_len_and_step_findDist g M_0 base U h_rec hbase
      (hpos U (by { omega }) le_rfl)
    by_cases hd_le : g (base + U + 1) ≤ U
    · rw [hst.2.1 hd_le] at hok
      rcases Bool.and_eq_true_iff.mp hok with ⟨htf, hd2⟩
      exact hno2 htf U (by { omega }) le_rfl (beq_iff_eq.mp hd2)
    · rw [(hst.2.2 hd_le).2.2] at hok
      nomatch hok
  | succ r ih =>
    let k := U - (r + 1)
    have hrev : U - (r + 1) + 1 = k + 1 := by { omega }
    rw [hrev, revInit] at hok
    rcases zfSearch_step_succ g M_0 base B k r twoFree used h_rec hbase (by { omega })
      (hpos k (by { omega }) (by { omega })) (hbnd k (by { omega }) (by { omega }))
      (fun j hj1 hjk => hpos j hj1 (by { omega }))
      (fun htf => hno2 htf k (by { omega }) (by { omega })) hused hok with ⟨used', hused', hok'⟩
    have hnext : g (base + k + 1) :: g (base + k) :: revInit k (fun t => g (base + t)) =
        revInit (U - r + 1) (fun t => g (base + t)) := by {
      have ha1 : U - r + 1 = (k + 1) + 1 := by { omega }
      have ha2 : base + (k + 1) = base + k + 1 := by { omega }
      rw [ha1, revInit, revInit, ha2]
    }
    rw [hnext] at hok'
    exact ih used' (by { omega }) (fun u hu => by {
      rcases hused' u hu with ⟨j, hj1, hjk, hjp⟩
      exact ⟨j, hj1, by { omega }, hjp⟩
    }) hok'
}

/-- Soundness of `checkZeroFreeCap`: refutes zero-free windows `(A, A + W]` beyond `W_max`. -/
theorem isVanEckFrom_zero_free_cap_of_cert (g : ℕ → ℕ) (M_0 z_0 A W B W_max : ℕ)
    (twoFree : Bool) (h_rec : IsVanEckFrom g M_0) (hz_gt : M_0 < z_0) (hz0 : g z_0 = 0)
    (hzA : z_0 ≤ A) (hB : prefixMaxFn g A ≤ B) (h_zf : ∀ n, A < n → n ≤ A + W → g n ≠ 0)
    (h_no2 : twoFree = true → ∀ n, z_0 < n → n ≤ A + W → g n ≠ 2)
    (hcert : checkZeroFreeCap B (W_max + 1) twoFree = true) :
    W ≤ W_max := by {
  by_contra hgt
  classical
  let S := (Finset.Icc z_0 A).filter (fun n => g n = 0)
  have hSne : S.Nonempty := ⟨z_0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hzA⟩, hz0⟩⟩
  let zs := S.max' hSne
  have hzf := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hzi := Finset.mem_Icc.mp hzf.1
  have hzf_zs : ∀ n, zs < n → n ≤ zs + ((A - zs) + W) → g n ≠ 0 := fun n hn1 hn2 => by {
    by_cases hnA : n ≤ A
    · exact fun h0 => absurd (Finset.le_max' S n
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, hnA⟩, h0⟩)) (by { omega })
    · exact h_zf n (by { omega }) (by { omega })
  }
  have hbnd_zs := (isVanEckFrom_zero_free_window_bounds g M_0 zs ((A - zs) + W) h_rec
    (by { omega }) hzf_zs).1
  have hpm := le_prefixMaxFn_and_mono g
  have hc0_le : g (zs - 1) ≤ B :=
    ((hpm.1 (zs - 1)).trans (hpm.2 (zs - 1) A (by { omega }))).trans hB
  have hinit := List.all_eq_true.mp hcert (g (zs - 1)) (List.mem_range.mpr (by { omega }))
  have hrev2 : revInit ((W_max + 1) - W_max + 1) (fun t => g (zs - 1 + t)) =
      [0, g (zs - 1)] := by {
    have ha1 : (W_max + 1) - W_max + 1 = 2 := by { omega }
    have ha2 : zs - 1 + 1 = zs := by { omega }
    rw [ha1, revInit, revInit, revInit, ha2, Nat.add_zero, hzf.2]
  }
  rw [Nat.add_sub_cancel, ← hrev2] at hinit
  exact zfSearch_sound g M_0 (zs - 1) B (W_max + 1) twoFree W_max [] h_rec
    (by { omega }) (by { omega })
    (fun k hk1 hk2 => Nat.pos_of_ne_zero (hzf_zs (zs - 1 + k + 1) (by { omega }) (by { omega })))
    (fun k hk1 hk2 => (hbnd_zs (zs - 1 + k + 1) (by { omega }) (by { omega })).2.trans
      ((hpm.2 zs A hzi.2).trans hB))
    (fun htf k hk1 hk2 => h_no2 htf (zs - 1 + k + 1) (by { omega }) (by { omega }))
    (fun _ hu => by { nomatch hu }) hinit
}

/-- Sharp small-`B` (`B = 0..4`) zero-free caps: `W ≤ 1, 2, 4, 4, 7` (`2`-free `1, 2, 2, 4, 6`). -/
theorem sharp_small_B_zero_free_window_bounds (g : ℕ → ℕ) (M_0 z_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz_gt : M_0 < z_0) (hz0 : g z_0 = 0) (hzA : z_0 ≤ A)
    (h_zf : ∀ n, A < n → n ≤ A + W → g n ≠ 0) :
    (prefixMaxFn g A = 0 → W ≤ 1) ∧ (prefixMaxFn g A ≤ 1 → W ≤ 2) ∧
      (prefixMaxFn g A ≤ 2 → W ≤ 4) ∧
      (prefixMaxFn g A ≤ 2 → (∀ n, z_0 < n → n ≤ A + W → g n ≠ 2) → W ≤ 2) ∧
      (prefixMaxFn g A ≤ 3 → W ≤ 4) ∧ (prefixMaxFn g A ≤ 4 → W ≤ 7) ∧
      (prefixMaxFn g A ≤ 4 → (∀ n, z_0 < n → n ≤ A + W → g n ≠ 2) → W ≤ 6) ∧
      (prefixMaxFn vanEckNthTerm 5 = 2 ∧ ∀ n, 5 < n → n ≤ 5 + 4 → vanEckNthTerm n ≠ 0) := by {
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h2 hno2 => ?_,
    fun h3 => ?_, fun h4 => ?_, fun h4 hno2 => ?_, ⟨by { decide }, fun n hn1 hn2 => by {
      interval_cases n
      · decide
      · decide
      · decide
      · decide
    }⟩⟩
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 0 1 false h_rec hz_gt hz0 hzA
      (by { omega }) h_zf (fun h => by { nomatch h }) rfl
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 1 2 false h_rec hz_gt hz0 hzA
      h1 h_zf (fun h => by { nomatch h }) rfl
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 2 4 false h_rec hz_gt hz0 hzA
      h2 h_zf (fun h => by { nomatch h }) rfl
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 2 2 true h_rec hz_gt hz0 hzA
      h2 h_zf (fun _ => hno2) rfl
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 3 4 false h_rec hz_gt hz0 hzA
      h3 h_zf (fun h => by { nomatch h }) rfl
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 4 7 false h_rec hz_gt hz0 hzA
      h4 h_zf (fun h => by { nomatch h }) rfl
  · exact isVanEckFrom_zero_free_cap_of_cert g M_0 z_0 A W 4 6 true h_rec hz_gt hz0 hzA
      h4 h_zf (fun _ => hno2) rfl
}

end R10Sub04
