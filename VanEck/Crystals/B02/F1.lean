/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B02 / Facet F1: Periodic Fiber Next-Gap Sum & Strict Max-Symbol Oversaturation. -/
import Roads.R10.Sub02
open R10Sub02

/-- The cyclic `Fin P`-fiber of a symbol `v` has cardinality `periodMult f k P v`. -/
lemma b02_f1_fiber_card_eq_periodMult (f : ℕ → ℕ) (k P v : ℕ) :
    (Finset.univ.filter (fun i : Fin P => f (k + i.val) = v)).card = periodMult f k P v := by {
  exact Finset.card_nbij Fin.val (fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ => Fin.ext)
    (fun j hj => let h := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      ⟨⟨j, Finset.mem_range.mp h.1⟩, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩), rfl⟩)
}

/-- Every `v ∈ periodAlphabet f k P` has a unique frontier index in `[k + P, k + 2 * P)`. -/
lemma b02_f1_frontier_unique_of_mem_alphabet (f : ℕ → ℕ) (k P v : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hv : v ∈ periodAlphabet f k P) :
    ∃ p_0, (fromLastIdx f (k + P) (k + 2 * P)).filter (fun p => f p = v) = {p_0} := by {
  rw [periodAlphabet, ← periodic_ico_image_eq_range f k P h_per] at hv
  rcases Finset.mem_image.mp hv with ⟨m0, hm0, hfm0⟩
  let T := (Finset.Ico (k + P) (k + 2 * P)).filter (fun m => f m = v)
  have hT : T.Nonempty := ⟨m0, Finset.mem_filter.mpr ⟨hm0, hfm0⟩⟩
  have hp0 := Finset.mem_filter.mp (Finset.max'_mem T hT)
  have hL0 : T.max' hT ∈ fromLastIdx f (k + P) (k + 2 * P) := Finset.mem_filter.mpr
    ⟨hp0.1, fun q hq hfq => let hi := Finset.mem_Ioo.mp hq
      Nat.not_lt_of_ge (Finset.le_max' T q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt (Finset.mem_Ico.mp hp0.1).1 hi.1), hi.2⟩,
        hfq.trans hp0.2⟩)) hi.1⟩
  refine ⟨T.max' hT, Finset.ext (fun p => by {
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hl, hf⟩ => le_antisymm
      (Finset.le_max' T p (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, hf⟩))
      (le_of_not_gt (fun h => (Finset.mem_filter.mp hl).2 _
        (Finset.mem_Ioo.mpr ⟨h, (Finset.mem_Ico.mp hp0.1).2⟩) (hp0.2.trans hf.symm))),
      fun h => h.symm ▸ ⟨hL0, hp0.2⟩⟩ })⟩
}

/-- For `v ∈ periodAlphabet f k P`, frontier minus pre-cut anchor indices at `v` sum to `P`. -/
lemma b02_f1_frontier_anchor_diff_eq_period (f : ℕ → ℕ) (k P v : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hv : v ∈ periodAlphabet f k P) :
    ∑ p ∈ fromLastIdx f (k + P) (k + 2 * P), (if f p = v then (p : ℤ) else 0) -
      ∑ q ∈ fromPreAnchorIdx f (k + P) (k + 2 * P),
        (if f q = v then (q : ℤ) else 0) = (P : ℤ) := by {
  have hP : ∀ p ∈ fromLastIdx f (k + P) (k + 2 * P), P ≤ p := fun _ hp =>
    Nat.le_trans (Nat.le_add_left P k) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  rw [← Finset.sum_nbij (· - P) (isVanEckFrom_periodic_last_sub_mem_pre f k P h_per)
    (fun p1 h1 p2 h2 e => (Nat.sub_add_cancel (hP p1 h1)).symm.trans ((congrArg (· + P) e).trans
      (Nat.sub_add_cancel (hP p2 h2)))) (fun q h => ⟨q + P, Finset.mem_coe.mpr
      (isVanEckFrom_periodic_pre_add_mem_last f k P h_per q (Finset.mem_coe.mp h)).2,
      Nat.add_sub_cancel q P⟩) (fun _ _ => rfl), ← Finset.sum_sub_distrib]
  rcases b02_f1_frontier_unique_of_mem_alphabet f k P v h_per hv with ⟨p0, hp0⟩
  trans ∑ p ∈ fromLastIdx f (k + P) (k + 2 * P), if f p = v then (P : ℤ) else 0
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    have hkp := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have h1 := (Nat.add_right_comm k (p - (k + P)) P).trans (Nat.add_sub_of_le hkp)
    rw [(congrArg f ((congrArg (· - P) h1.symm).trans (Nat.add_sub_cancel _ P))).trans
      ((h_per _).trans (congrArg f (Nat.add_sub_of_le hkp)))]
    split_ifs
    · rw [Nat.cast_sub (hP p hp), sub_sub_cancel]
    · exact sub_self 0
  · rw [← Finset.sum_filter, hp0, Finset.sum_singleton]
}

/-- Periodic Fiber Next-Gap Sum Law: for `v ∈ periodAlphabet f k P`, gaps after `v` sum to `P`. -/
theorem b02_f1_fiber_next_gap_sum_eq_period (f : ℕ → ℕ) (M_0 k P v : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hv : v ∈ periodAlphabet f k P) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin P => f (k + i.val) = v),
      f (k + (i.val + 1) % P) = P := by {
  have hcons := isVanEckFrom_sum_return_chain_diff_eq f M_0 (k + P) (k + 2 * P) h_rec
    (Nat.le_trans hk (Nat.le_add_right k P)) (fun n => if f n = v then (n : ℤ) else 0)
  rw [isVanEckFrom_periodic_zeroIdx_empty f M_0 k P h_rec hk hP h_per, Finset.sum_empty, sub_zero,
    b02_f1_frontier_anchor_diff_eq_period f k P v h_per hv, Nat.two_mul, ← Nat.add_assoc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range] at hcons
  refine Nat.cast_injective (R := ℤ) (Eq.trans ?_ hcons)
  rw [Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hm1 := (Nat.add_assoc (k + P) i.val 1).trans (Nat.add_assoc k P (i.val + 1))
  have hl := isVanEckFrom_pos_link f M_0 (k + P + i.val) h_rec (Nat.le_trans hk (Nat.le_trans
    (Nat.le_add_right k P) (Nat.le_add_right _ _))) (hm1.symm ▸
      (isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per _).1)
  rw [hl.2.1, ← h_per i.val]
  split_ifs
  · rw [Nat.cast_sub hl.1, sub_sub_cancel, hm1,
      (periodic_mod_and_mult_one_iff f k P hP h_per).1 (P + (i.val + 1)), Nat.add_mod_left]
  · exact (sub_self 0).symm
}

/-- Max-Symbol Period Bound: for `M = (periodAlphabet f k P).max' hS`, `P ≤ mult(M) * M`. -/
theorem b02_f1_period_le_mult_max_mul_max (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty) :
    P ≤ periodMult f k P ((periodAlphabet f k P).max' hS) * (periodAlphabet f k P).max' hS := by {
  let M := (periodAlphabet f k P).max' hS
  let F := Finset.univ.filter (fun i : Fin P => f (k + i.val) = M)
  calc P = ∑ i ∈ F, f (k + (i.val + 1) % P) := (b02_f1_fiber_next_gap_sum_eq_period f M_0 k P M
        h_rec hk hP h_per (Finset.max'_mem _ hS)).symm
    _ ≤ ∑ _i ∈ F, M := Finset.sum_le_sum (fun i _ => Finset.le_max' (periodAlphabet f k P) _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt (i.val + 1) hP))))
    _ = periodMult f k P M * M := by {
        rw [Finset.sum_const, smul_eq_mul, b02_f1_fiber_card_eq_periodMult] }
}

/-- Max-Symbol Saturation Rigidity: `P = mult(M) * M` forces `f (k + t) = 1` for all `t`. -/
theorem b02_f1_max_saturation_forces_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hsat : P = periodMult f k P ((periodAlphabet f k P).max' hS) *
      (periodAlphabet f k P).max' hS) : ∀ t, f (k + t) = 1 := by {
  let M := (periodAlphabet f k P).max' hS
  have hle : ∀ j ∈ Finset.univ.filter (fun j : Fin P => f (k + j.val) = M),
      f (k + (j.val + 1) % P) ≤ M := fun j _ => Finset.le_max' (periodAlphabet f k P) _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt (j.val + 1) hP)))
  have hstep : ∀ i : Fin P, f (k + i.val) = M → f (k + (i.val + 1) % P) = M := fun i hi =>
    (Finset.sum_eq_sum_iff_of_le hle).mp (by {
      rw [b02_f1_fiber_next_gap_sum_eq_period f M_0 k P M h_rec hk hP h_per (Finset.max'_mem _ hS),
        Finset.sum_const, smul_eq_mul, b02_f1_fiber_card_eq_periodMult, ← hsat]
    }) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  rcases Finset.mem_image.mp (Finset.max'_mem _ hS) with ⟨i0, hi0_mem, hi0_eq⟩
  have hi0 := Finset.mem_range.mp hi0_mem
  have hshift : ∀ n, f (k + (i0 + n) % P) = M := Nat.rec
    ((congrArg (fun x => f (k + x)) (Nat.mod_eq_of_lt hi0)).trans hi0_eq) (fun n ih =>
    Nat.add_assoc i0 n 1 ▸ Nat.mod_add_mod (i0 + n) P 1 ▸ hstep ⟨_, Nat.mod_lt _ hP⟩ ih)
  exact isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk hP h_per (Nat.le_trans
    (Finset.card_le_card (t := {M}) (fun v hv => let ⟨i, hi, hfi⟩ := Finset.mem_image.mp hv
      Finset.mem_singleton.mpr (hfi ▸ (congrArg (fun x => f (k + x)) (by { rw [← Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt hi0), Nat.add_mod_left,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] })).symm.trans (hshift (P - i0 + i)))))
    (Finset.card_singleton M).le)
}

/-- Strict Max-Symbol Oversaturation: `2 ≤ |S|` forces `P + 1 ≤ mult(max S) * max S`. -/
theorem b02_f1_nonconst_strict_max_oversaturation (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hcard2 : 2 ≤ (periodAlphabet f k P).card) :
    P + 1 ≤ periodMult f k P ((periodAlphabet f k P).max' hS) *
      (periodAlphabet f k P).max' hS := by {
  refine Nat.lt_of_le_of_ne (b02_f1_period_le_mult_max_mul_max f M_0 k P h_rec hk hP h_per hS)
    (fun heq => Nat.not_succ_le_self 1 (Nat.le_trans hcard2 ((Finset.card_le_card (t := {1})
      (fun v hv => let ⟨i, _, hi⟩ := Finset.mem_image.mp hv
        Finset.mem_singleton.mpr (hi ▸ b02_f1_max_saturation_forces_const_one f M_0 k P
          h_rec hk hP h_per hS heq i))).trans (Finset.card_singleton 1).le)))
}
