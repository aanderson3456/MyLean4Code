/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 08.10: Unconditional Unboundedness, `no_twos_implies_bounded` & `2`-Free Tail Anatomy.
-/
import Roads.Road08_DormancyAndGrowthJump
import Roads.Road02_SwapEchoDynamics

namespace R08Sub10

/-- Consecutive-zero `prefixMaxFn` jumps correspond bijectively to strict global records `z - 1`. -/
lemma isVanEckFrom_jump_iff_strictRecord_pred (g : ℕ → ℕ) (M_0 z_prev z : ℕ) (hg0 : g 0 = 0)
    (h_rec : IsVanEckFrom g M_0) (hzp_pos : 1 ≤ z_prev) (hzp_M : M_0 ≤ z_prev) (h_lt : z_prev < z)
    (hzp : g z_prev = 0) (hz : g z = 0) (h_gap : ∀ k, z_prev < k → k < z → g k ≠ 0) :
    prefixMaxFn g z_prev < prefixMaxFn g z ↔ IsStrictRecordAt g (z - 1) := by {
  have hzp1_pos : 0 < g (z_prev + 1) :=
    (isVanEckFrom_pos_iff_seen g M_0 z_prev h_rec hzp_M).mpr ⟨0, hzp_pos, hg0.trans hzp.symm⟩
  have h_ge2 : z_prev + 2 ≤ z := by_contra fun hlt2 =>
    absurd ((congrArg g (by { omega } : z_prev + 1 = z)).trans hz) (ne_of_gt hzp1_pos)
  have hblk := isVanEckFrom_raw_block_le_prefixMax g M_0 z_prev z h_rec hzp_M h_lt hz h_gap
  refine ⟨fun h_jump i hi => lt_of_le_of_lt (hblk.1 i hi) (by { omega }), fun h_strict => ?_⟩
  rcases exists_mem_eq_prefixMaxFn g z_prev with ⟨m, hm_le, hm_eq⟩
  have hm_lt : g m < g (z - 1) := h_strict m (by { omega })
  omega
}

/-- Pre-zero birth injectivity forces any `IsVanEckFrom` sequence with infinite zeros unbounded. -/
lemma isVanEckFrom_unbounded_of_infinite_zeros (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_zeros : ∀ K, ∃ z > K, g z = 0) (B : ℕ) : ∃ m, B < g m := by {
  by_contra h_not
  have h_bdd : ∀ m, g m ≤ B := fun m => Nat.le_of_not_lt (fun hgt => h_not ⟨m, hgt⟩)
  let zSeq : ℕ → ℕ := Nat.rec (Classical.choose (h_zeros (M_0 + 1)))
    (fun _ zk => Classical.choose (h_zeros zk))
  have hz_sp : ∀ k, M_0 + 1 < zSeq k ∧ g (zSeq k) = 0 ∧ zSeq k < zSeq (k + 1) := fun k => by {
    induction k with
    | zero => exact ⟨(Classical.choose_spec (h_zeros (M_0 + 1))).1,
        (Classical.choose_spec (h_zeros (M_0 + 1))).2, (Classical.choose_spec (h_zeros (zSeq 0))).1⟩
    | succ s ih => exact ⟨lt_trans ih.1 ih.2.2, (Classical.choose_spec (h_zeros (zSeq s))).2,
        (Classical.choose_spec (h_zeros (zSeq (s + 1)))).1⟩
  }
  have hz_mono : StrictMono zSeq := strictMono_nat_of_lt_succ (fun k => (hz_sp k).2.2)
  let valOf : Fin (B + 2) → Fin (B + 1) := fun k => ⟨g (zSeq k.1 - 1), Nat.lt_succ_of_le (h_bdd _)⟩
  have hinj : Function.Injective valOf := fun a b heq => by {
    have hval : g (zSeq a.val - 1) = g (zSeq b.val - 1) := congrArg Fin.val heq
    rcases lt_trichotomy a.val b.val with hlt | hval_eq | hgt
    · exact False.elim (isVanEckFrom_pre_zero_inj g M_0 _ _ h_rec
        (lt_trans (Nat.lt_succ_self M_0) (hz_sp a.val).1) (hz_mono hlt) (hz_sp b.val).2.1 hval)
    · exact Fin.ext hval_eq
    · exact False.elim (isVanEckFrom_pre_zero_inj g M_0 _ _ h_rec (lt_trans (Nat.lt_succ_self M_0)
        (hz_sp b.val).1) (hz_mono hgt) (hz_sp a.val).2.1 hval.symm)
  }
  have hcard := Fintype.card_le_of_injective valOf hinj
  simp only [Fintype.card_fin] at hcard
  omega
}

/-- 4-way unboundedness equivalence for `IsVanEckFrom g M_0` (global, tail, records, zeros). -/
theorem isVanEckFrom_unbounded_four_way_iff (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ((∀ B, ∃ m, B < g m) ↔ ∀ B K, ∃ m > K, B < g m) ∧
      ((∀ B, ∃ m, B < g m) ↔ ∀ K, ∃ m > K, IsStrictRecordAt g m ∧ g (m + 1) = 0) ∧
      ((∀ B, ∃ m, B < g m) ↔ ∀ K, ∃ z > K, g z = 0) := by {
  have hpm := le_prefixMaxFn_and_mono g
  refine ⟨⟨fun hunb B K => ?_, fun htail B => Exists.elim (htail B 0) (fun m hm => ⟨m, hm.2⟩)⟩,
    isVanEckFrom_unbounded_iff_infinite_strictRecords g M_0 h_rec,
    ⟨isVanEckFrom_infinite_zeros_of_unbounded g M_0 h_rec,
      isVanEckFrom_unbounded_of_infinite_zeros g M_0 h_rec⟩⟩
  rcases hunb (B + prefixMaxFn g K) with ⟨m, hm_gt⟩
  have hm_K : K < m := by_contra fun hle =>
    absurd (le_trans (hpm.1 m) (hpm.2 m K (Nat.le_of_not_lt hle))) (by { omega })
  exact ⟨m, hm_K, by { omega }⟩
}

/-- Unconditional global unboundedness of `vanEckNthTerm` via `infinite_zeros_vanEck`. -/
theorem vanEckNthTerm_unbounded (B : ℕ) : ∃ m, B < vanEckNthTerm m := by {
  exact (isVanEckFrom_unbounded_four_way_iff vanEckNthTerm 0
    (vanEckNthTerm_isVanEckFrom 0)).2.2.mpr infinite_zeros_vanEck B
}

/-- Unconditional tail unboundedness, strict records, and unbounded zero-return gaps of `a(n)`. -/
theorem vanEckNthTerm_unbounded_master :
    (∀ B, ∃ m, B < vanEckNthTerm m) ∧ (∀ B K, ∃ m > K, B < vanEckNthTerm m) ∧
      (∀ K V, ∃ m > K, V < vanEckNthTerm m ∧
        IsStrictRecordAt vanEckNthTerm m ∧ vanEckNthTerm (m + 1) = 0) ∧
      (∀ B, ∃ z_prev z, z_prev < z ∧ vanEckNthTerm z_prev = 0 ∧ vanEckNthTerm z = 0 ∧
        (∀ k, z_prev < k → k < z → vanEckNthTerm k ≠ 0) ∧ B < vanEckNthTerm (z + 1)) := by {
  have h4 := isVanEckFrom_unbounded_four_way_iff vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0)
  refine ⟨vanEckNthTerm_unbounded, h4.1.mp vanEckNthTerm_unbounded, fun K V => ?_, fun B => ?_⟩
  · rcases vanEckNthTerm_unbounded V with ⟨j, hj⟩
    rcases h4.2.1.mp vanEckNthTerm_unbounded (K + j) with ⟨m, hm_gt, hstrict, hz⟩
    exact ⟨m, by { omega }, lt_trans hj (hstrict j (by { omega })), hstrict, hz⟩
  · rcases vanEck_zero_gaps_unbounded B with ⟨z_prev, z, hzp, hz, hlt, hbet, hgt⟩
    have hdist := gap_between_zeros z z_prev hz (by { omega }) hzp hlt hbet
    exact ⟨z_prev, z, hlt, hzp, hz, hbet, hdist.symm ▸ hgt⟩
}

/-- Exact classical equivalence `InfiniteTwos ↔ no_twos_implies_bounded`. -/
theorem infiniteTwos_iff_no_twos_implies_bounded :
    InfiniteTwos ↔ (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) →
      ∃ M > 0, ∀ m, vanEckNthTerm m ≤ M) := by {
  refine ⟨fun h N h2 => Exists.elim (h N) fun m hm => False.elim (h2 m hm.1 hm.2), fun h N_0 => ?_⟩
  by_contra h_none
  rcases h N_0 (fun m hm heq => h_none ⟨m, hm, heq⟩) with ⟨M, _, hM⟩
  exact Exists.elim (vanEckNthTerm_unbounded M) fun m hm => absurd (hM m) (by { omega })
}

/-- 4-way architectural equivalence suite across `InfiniteTwos.lean` and `InfiniteEvens.lean`. -/
theorem infiniteTwos_architectural_equivalences :
    (InfiniteTwos ↔ ∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → ∃ M, ∀ m, vanEckNthTerm m ≤ M) ∧
      (InfiniteTwos ↔ ∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) →
        ∃ M K, ∀ m > K, vanEckNthTerm m ≤ M) ∧
      (InfiniteTwos ↔ ∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) →
        ∃ z_0 M, ∀ z ≥ z_0, vanEckNthTerm z = 0 → vanEckPrefixMax z ≤ M) ∧
      (InfiniteTwos ↔ ∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) →
        ∃ B > 0, DenseSmallNumbers B ((B + 1) ^ (B + 1) + (B + 1) + 5)) := by {
  have hvac (P : ℕ → Prop) (h_inf : InfiniteTwos) (N_0 : ℕ)
      (h_no2 : ∀ m > N_0, vanEckNthTerm m ≠ 2) : P N_0 :=
    Exists.elim (h_inf N_0) fun m hm => False.elim (h_no2 m hm.1 hm.2)
  refine ⟨⟨hvac _, fun h N_0 => by_contra fun hnone => ?_⟩,
    ⟨hvac _, fun h N_0 => by_contra fun hnone => ?_⟩,
    ⟨hvac _, fun h N_0 => by_contra fun hnone => ?_⟩,
    ⟨hvac _, fun h N_0 => by_contra fun hnone => ?_⟩⟩
  · rcases h N_0 (fun m hm heq => hnone ⟨m, hm, heq⟩) with ⟨M, hM⟩
    exact Exists.elim (vanEckNthTerm_unbounded M) fun m hm => absurd (hM m) (by { omega })
  · rcases h N_0 (fun m hm heq => hnone ⟨m, hm, heq⟩) with ⟨M, K, hMK⟩
    exact Exists.elim (vanEckNthTerm_unbounded_master.2.1 M K)
      fun m hm => absurd (hMK m hm.1) (by { omega })
  · rcases h N_0 (fun m hm heq => hnone ⟨m, hm, heq⟩) with ⟨z_0, M, hzM⟩
    rcases vanEckNthTerm_unbounded M with ⟨m, hm⟩
    rcases infinite_zeros_vanEck (z_0 + m) with ⟨z, hz_gt, hz0⟩
    have h1 := vanEckNthTerm_le_prefixMax z m (by { omega })
    have h2 := hzM z (by { omega }) hz0
    omega
  · rcases h N_0 (fun m hm heq => hnone ⟨m, hm, heq⟩) with ⟨B, hB, hdense⟩
    exact hnone (dense_collisions_force_twos B hB hdense N_0)
}

/-- Local `{1, 3, 4}` stutter-cascade step forcing `(g(q-2), g(q+1), g(q-3)) = (4, 3, 1)`. -/
lemma one_in_one_three_four_forces_four_stutter (g : ℕ → ℕ) (M_0 q : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hq : M_0 + 10 ≤ q) (hq1 : g q = 1) (h_seen : ∃ r < q, g r = 1)
    (hm1 : g (q - 1) = 1 ∨ g (q - 1) = 3 ∨ g (q - 1) = 4)
    (hp1 : g (q + 1) = 1 ∨ g (q + 1) = 3 ∨ g (q + 1) = 4)
    (h_no11 : ¬ (g (q - 2) = 1 ∧ g (q - 1) = 1)) :
    g (q - 2) = 4 ∧ g (q + 1) = 3 ∧ g (q - 3) = 1 := by {
  have hstut : g (q - 2) = g (q - 1) :=
    ((isVanEckFrom_eq_one_iff_consec_eq g M_0 (q - 2) h_rec (by { omega })).mp
      ((congrArg g (by { omega } : q - 2 + 2 = q)).trans hq1)).trans
      (congrArg g (by { omega } : q - 2 + 1 = q - 1))
  have hstut' : g (q - 2) = g (q - 2 + 1) :=
    hstut.trans (congrArg g (by { omega } : q - 1 = q - 2 + 1))
  have hne1 : g (q - 2) ≠ 1 := fun h1 => h_no11 ⟨h1, hstut.symm.trans h1⟩
  have hne3 : g (q - 2) ≠ 3 := fun h3 => by {
    rcases h_seen with ⟨r, hr_lt, hr1⟩
    have heq8 : g (q - 2 + 3) = g (q + 1) := congrArg g (by { omega })
    have h8 := isVanEckFrom_three_stutter_gap_ge_eight g M_0 (q - 2) h_rec (by { omega }) h3
      (hstut'.symm.trans h3) (fun h2 => by { omega }) ⟨r, by { omega }, hr1⟩
    omega
  }
  have hg4 : g (q - 2) = 4 := by { omega }
  have hw_ne1 := isVanEckFrom_stutter_step3_ne_one g M_0 (q - 2) h_rec (by { omega })
    (by { omega }) hstut'
  have hw_ne4 := isVanEckFrom_stutter_step3_ne_self g M_0 (q - 2) h_rec (by { omega })
    (by { omega }) hstut'
  have heq_p1 : g (q - 2 + 3) = g (q + 1) := congrArg g (by { omega })
  have hgnxt3 : g (q + 1) = 3 := by { omega }
  have hl := isVanEckFrom_pos_link g M_0 q h_rec (by { omega }) (by { omega })
  rw [hgnxt3, hq1] at hl
  exact ⟨hg4, hgnxt3, hl.2.1⟩
}

/-- Every `2`-free, `(1, 1)`-free `IsVanEckFrom` sequence emits values `≥ 5` infinitely often. -/
theorem isVanEckFrom_two_free_infinite_ge_five (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ m > N_0, g m ≠ 2)
    (h_no11 : ∀ m ≥ N_0, ¬ (g m = 1 ∧ g (m + 1) = 1)) (K : ℕ) : ∃ m > K, 5 ≤ g m := by {
  by_contra h_not
  have h_le4 : ∀ m > K, g m ≤ 4 := fun m hm => Nat.le_of_not_lt (fun h5 => h_not ⟨m, hm, h5⟩)
  have h_fin0 : ∃ Z, ∀ z > Z, g z ≠ 0 := by_contra fun h_inf0 => by {
    have hz_all : ∀ C, ∃ z > C, g z = 0 :=
      fun C => by_contra (fun hnone => h_inf0 ⟨C, fun z hz hz0 => hnone ⟨z, hz, hz0⟩⟩)
    rcases (isVanEckFrom_unbounded_four_way_iff g M_0 h_rec).1.mp
      (isVanEckFrom_unbounded_of_infinite_zeros g M_0 h_rec hz_all) 4 K with ⟨m, hmK, hm5⟩
    exact absurd (h_le4 m hmK) (by { omega })
  }
  rcases h_fin0 with ⟨Z, hZ⟩
  let T := M_0 + N_0 + K + Z + 10
  have h134 : ∀ n ≥ T - 5, g n = 1 ∨ g n = 3 ∨ g n = 4 := fun n hn => by {
    have h0 := hZ n (by { omega })
    have h2 := h_no2 n (by { omega })
    have h4 := h_le4 n (by { omega })
    omega
  }
  have hex1 : ∀ i ≥ T, ∃ q, i ≤ q ∧ q ≤ i + 3 ∧ g q = 1 := fun i hi => by_contra fun hno => by {
    have hb : ∀ d ≤ 3, 3 ≤ g (i + d) ∧ g (i + d) ≤ 4 := fun d hd => by {
      have hv := h134 (i + d) (by { omega })
      have hne1 : g (i + d) ≠ 1 := fun h1 => hno ⟨i + d, by { omega }, by { omega }, h1⟩
      omega
    }
    exact isVanEckFrom_no_four_in_three_four g M_0 i h_rec (by { omega })
      (h_no2 (i + 3) (by { omega }))
      ((congrArg (fun x => 3 ≤ g x ∧ g x ≤ 4) (Nat.add_zero i)).mp (hb 0 (by { omega })))
      (hb 1 (by { omega })) (hb 2 (by { omega })) (hb 3 (by { omega }))
  }
  rcases hex1 T le_rfl with ⟨q_1, hq1_lo, hq1_hi, hq1⟩
  rcases hex1 (T + 10) (by { omega }) with ⟨q_2, hq2_lo, hq2_hi, hq2⟩
  have hs1 := one_in_one_three_four_forces_four_stutter g M_0 q_2 h_rec (by { omega }) hq2
    ⟨q_1, by { omega }, hq1⟩ (h134 _ (by { omega })) (h134 _ (by { omega }))
    (fun h => h_no11 (q_2 - 2) (by { omega })
      ⟨h.1, (congrArg g (by { omega } : q_2 - 2 + 1 = q_2 - 1)).trans h.2⟩)
  have hs2 := one_in_one_three_four_forces_four_stutter g M_0 (q_2 - 3) h_rec (by { omega })
    hs1.2.2 ⟨q_1, by { omega }, hq1⟩ (h134 _ (by { omega })) (h134 _ (by { omega }))
    (fun h => h_no11 (q_2 - 3 - 2) (by { omega })
      ⟨h.1, (congrArg g (by { omega } : q_2 - 3 - 2 + 1 = q_2 - 3 - 1)).trans h.2⟩)
  have hidx : g ((q_2 - 3) + 1) = g (q_2 - 2) := congrArg g (by { omega })
  omega
}

/-- Bundled forced properties of an unbounded `2`-free Van Eck tail. -/
def ForcedTwoFreeTailAnatomy (g : ℕ → ℕ) : Prop :=
  (∀ K V, ∃ r > K, V + 4 < g r ∧ IsStrictRecordAt g r ∧ g (r + 1) = 0) ∧
    (∀ K, ∃ zp z, K < zp ∧ zp + 3 ≤ z ∧ g zp = 0 ∧ g z = 0 ∧ ∀ k, zp < k → k < z → g k ≠ 0) ∧
    ((∀ K, ∃ m > K, 5 ≤ g m) ∧ ∀ C, ∃ m > C, 5 ≤ g m ∧ ∀ i < m, g i ≠ g m) ∧
    ∀ B K D, ∃ p q, B ≤ p ∧ K < q ∧ p + D < q ∧ g p = g q ∧
      (∀ j, p < j → j < q → g j ≠ g q) ∧ IsStrictRecordAt g (q + 1) ∧ g (q + 2) = 0

/-- Forced-Anatomy Bundle for any unbounded `2`-free `IsVanEckFrom` tail (`g 0 = 0`). -/
theorem isVanEckFrom_unbounded_two_free_anatomy (g : ℕ → ℕ) (M_0 N_0 : ℕ) (hg0 : g 0 = 0)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ m > N_0, g m ≠ 2) (h_unb : ∀ B, ∃ j, B < g j) :
    ForcedTwoFreeTailAnatomy g := by {
  have h_rec1 : IsVanEckFrom g (M_0 + N_0) := fun m hm => h_rec m (by { omega })
  have h_no2' : ∀ j > M_0 + N_0, g j ≠ 2 := fun j hj => h_no2 j (by { omega })
  have hdorm : ∀ B K D, ∃ p q, B ≤ p ∧ K < q ∧ p + D < q ∧ D + 4 < g (q + 1) ∧ g p = g q ∧
      (∀ j, p < j → j < q → g j ≠ g q) ∧ IsStrictRecordAt g (q + 1) ∧ g (q + 2) = 0 :=
    fun B K D => by {
      rcases isVanEckFrom_two_free_infinite_depletion_jumps g (M_0 + N_0) B (K + 2) (D + 4)
        hg0 h_rec1 h_no2' h_unb with ⟨zp, z, h⟩
      let h2 := h.2.2.2.2
      let h3 := h2.2.2.2.2
      have hK := h.1
      have hzgap := (isVanEckFrom_zero_gap_eq_and_ge_three g (M_0 + N_0) zp z hg0 h_rec1 h_no2'
        (by { omega }) h.2.1 h.2.2.1 h.2.2.2.1 h2.1 h2.2.1).2
      have hst := (isVanEckFrom_jump_iff_strictRecord_pred g (M_0 + N_0) zp z hg0 h_rec1
        (by { omega }) h.2.1 h.2.2.1 h.2.2.2.1 h2.1 h2.2.1).mp h2.2.2.2.1
      have hdec := isVanEckFrom_strictRecord_generator_decomp g (M_0 + N_0) (z - 1) h_rec1
        (by { omega }) hst
      have hle2 := isVanEckFrom_succ_le g (M_0 + N_0) (z - 2) h_rec1 (by { omega })
      have hz1_eq : z - 1 = z - 2 + 1 := by { omega }
      have hgt : D + 4 < g (z - 1) := h3.1 ▸ lt_trans h2.2.2.1 h2.2.2.2.1
      rw [(by { omega } : z - 1 - 1 = z - 2)] at hdec
      rw [← hz1_eq] at hle2
      exact ⟨z - 2 - g (z - 1), z - 2, h3.2.1, by { omega }, by { omega }, hz1_eq ▸ hgt,
        h3.2.2.2, hdec.2.2.2.2, hz1_eq ▸ hst,
        (congrArg g (by { omega } : z - 2 + 2 = z)).trans h2.1⟩
    }
  have hrec (K V : ℕ) : ∃ r > K, V + 4 < g r ∧ IsStrictRecordAt g r ∧ g (r + 1) = 0 :=
    Exists.elim (hdorm 0 K V) fun _ hp => Exists.elim hp fun q hq =>
      ⟨q + 1, by { omega }, hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩
  refine ⟨hrec, fun K => ?_,
    ⟨fun K => Exists.elim (hrec K 0) fun r hr => ⟨r, hr.1, by { omega }⟩,
      fun C => Exists.elim (hrec C 0) fun r hr =>
        ⟨r, hr.1, by { omega }, fun i hi => ne_of_lt (hr.2.2.1 i hi)⟩⟩,
    fun B K D => Exists.elim (hdorm B K D) fun p hp => Exists.elim hp fun q hq =>
      ⟨p, q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩⟩
  rcases isVanEckFrom_two_free_infinite_depletion_jumps g (M_0 + N_0) 0 K 0 hg0 h_rec1 h_no2'
    h_unb with ⟨zp, z, h⟩
  have h3 := (isVanEckFrom_zero_gap_eq_and_ge_three g (M_0 + N_0) zp z hg0 h_rec1 h_no2'
    (by { omega }) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1).2
  exact ⟨zp, z, h.1, by { omega }, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
}

/-- Unconditional `vanEckNthTerm` `2`-free tail anatomy and post-cut `InfiniteTwos` reduction. -/
theorem vanEck_no_twos_tail_forced_anatomy :
    (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → ForcedTwoFreeTailAnatomy vanEckNthTerm) ∧
    ((∀ (g : ℕ → ℕ) (M_0 : ℕ), g 0 = 0 → (∀ j ≥ 1, g j ≠ 2) → (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      IsVanEckFrom g M_0 → ¬ ForcedTwoFreeTailAnatomy g) → InfiniteTwos) := by {
  refine ⟨fun N_0 h_no2 => isVanEckFrom_unbounded_two_free_anatomy vanEckNthTerm 0 N_0 rfl
    (vanEckNthTerm_isVanEckFrom 0) h_no2 vanEckNthTerm_unbounded, fun href => ?_⟩
  exact (infinite_twos_of_no_unbounded_two_free_tail fun g M_0 hg0 hno2 hno11 hunb hrec =>
    href g M_0 hg0 hno2 hno11 hrec (isVanEckFrom_unbounded_two_free_anatomy g M_0 0 hg0 hrec
      (fun m hm => hno2 m (by { omega })) hunb)).2
}

end R08Sub10
