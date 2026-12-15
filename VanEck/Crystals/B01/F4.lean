/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Crystals.B01.F1
import Crystals.B01.F2

/-! # Crystal B01 / Facet F4: Quantitative Multiplicity Threshold & Zero-Density Tradeoff -/

/-- Bounded positive tail multiplicity `≤ r` on `(N_0, N]` forces zero density `≥ 1 / (r + 1)`. -/
theorem b01_f4_zero_density_lower_of_bounded_mult (g : ℕ → ℕ) (M_0 N_0 N r : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_mult : ∀ v > 0, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r) :
    N - N_0 ≤ (r + 1) * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) ∧
    N ≤ (r + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card +
      (r + 1) * (M_0 + 1) + N_0 := by {
  have h_pig := b01_f1_tail_mult_pigeonhole g M_0 N_0 N r h_rec h_mult
  refine ⟨h_pig, ?_⟩
  calc N
      ≤ (r + 1) * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) + N_0 :=
        Nat.sub_le_iff_le_add.mp h_pig
    _ = (r + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card +
          (r + 1) * (M_0 + 1) + N_0 := by { ring }
}

/-- Multiplicity-vs-zero-density tradeoff combining `F1` pigeonhole and `F2` small-avoidance. -/
theorem b01_f4_mult_small_avoid_ceiling (g : ℕ → ℕ) (M_0 N_0 A N K r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hMA : M_0 ≤ A)
    (h_avoid : ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j)
    (h_mult : ∀ v > 0, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r) :
    (K + 1) * N ≤ (r + 1) * N + (K + 1) * N_0 + (r + 1) * (K + 1) * (A + M_0 + 3) := by {
  let Z := ((Finset.Icc 0 N).filter (fun m => g m = 0)).card
  have h_lo : N ≤ (r + 1) * Z + (r + 1) * (M_0 + 1) + N_0 :=
    (b01_f4_zero_density_lower_of_bounded_mult g M_0 N_0 N r h_rec h_mult).2
  have h_hi : (K + 1) * Z ≤ N + (K + 1) * (A + 2) :=
    le_trans (b01_f2_small_avoid_zeros_upper_bound g M_0 A K N h_rec hMA h_avoid)
      (Nat.add_le_add_right (Nat.sub_le N A) _)
  calc (K + 1) * N
      ≤ (K + 1) * ((r + 1) * Z + (r + 1) * (M_0 + 1) + N_0) := Nat.mul_le_mul_left (K + 1) h_lo
    _ = (r + 1) * ((K + 1) * Z) + (K + 1) * N_0 + (r + 1) * (K + 1) * (M_0 + 1) := by { ring }
    _ ≤ (r + 1) * (N + (K + 1) * (A + 2)) + (K + 1) * N_0 + (r + 1) * (K + 1) * (M_0 + 1) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) h_hi) _) _
    _ = (r + 1) * N + (K + 1) * N_0 + (r + 1) * (K + 1) * (A + M_0 + 3) := by { ring }
}

/-- Avoiding `{1..(r+1)}` past `A ≥ M_0` forces a positive value `> r` times by `N_hit`. -/
theorem b01_f4_explicit_hit_threshold (g : ℕ → ℕ) (M_0 N_0 A r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hMA : M_0 ≤ A)
    (h_avoid : ∀ m > A, ∀ j, 1 ≤ j → j ≤ r + 1 → g m ≠ j) :
    ∃ v > 0, r < ((Finset.Ioc N_0
      ((r + 2) * N_0 + (r + 1) * (r + 2) * (A + M_0 + 3) + 1)).filter
        (fun m => g m = v)).card := by {
  let C := (r + 2) * N_0 + (r + 1) * (r + 2) * (A + M_0 + 3)
  let N_hit := C + 1
  by_contra h_none
  have h_mult : ∀ v > 0, ((Finset.Ioc N_0 N_hit).filter (fun m => g m = v)).card ≤ r :=
    fun v hv => Nat.le_of_not_lt (fun hgt => h_none ⟨v, hv, hgt⟩)
  have h_le : (r + 1) * N_hit + N_hit ≤
      (r + 1) * N_hit + ((r + 2) * N_0 + (r + 1) * (r + 2) * (A + M_0 + 3)) :=
    calc (r + 1) * N_hit + N_hit
        = (r + 1 + 1) * N_hit := by { ring }
      _ ≤ (r + 1) * N_hit + (r + 1 + 1) * N_0 + (r + 1) * (r + 1 + 1) * (A + M_0 + 3) :=
          b01_f4_mult_small_avoid_ceiling g M_0 N_0 A N_hit (r + 1) r h_rec hMA h_avoid h_mult
      _ = (r + 1) * N_hit + ((r + 2) * N_0 + (r + 1) * (r + 2) * (A + M_0 + 3)) := by { ring }
  exact Nat.not_succ_le_self C (Nat.le_of_add_le_add_left h_le)
}

/-- Unconditionally, after any `N_0`, some block `(N_0, M]` has a positive value `> r` times. -/
theorem b01_f4_exists_high_mult_window (g : ℕ → ℕ) (M_0 N_0 r : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ∃ M > N_0, ∃ v > 0, r < ((Finset.Ioc N_0 M).filter (fun m => g m = v)).card := by {
  by_cases h_small : ∀ j ∈ Finset.Icc 1 (r + 1),
      ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = j)).card ≤ r
  · rcases b01_f2_uniform_small_range_cutoff g N_0 (r + 1) r h_small with ⟨A_0, _, h_av0⟩
    have h_av : ∀ m > max M_0 A_0, ∀ j, 1 ≤ j → j ≤ r + 1 → g m ≠ j :=
      fun m hm => h_av0 m (lt_of_le_of_lt (le_max_right M_0 A_0) hm)
    let N_hit := (r + 2) * N_0 + (r + 1) * (r + 2) * (max M_0 A_0 + M_0 + 3) + 1
    have hN0_lt : N_0 < N_hit := Nat.lt_succ_of_le
      (le_trans (Nat.le_mul_of_pos_left N_0 (Nat.succ_pos (r + 1))) (Nat.le_add_right _ _))
    exact ⟨N_hit, hN0_lt,
      b01_f4_explicit_hit_threshold g M_0 N_0 (max M_0 A_0) r h_rec (le_max_left M_0 A_0) h_av⟩
  · rcases Classical.not_forall.mp h_small with ⟨j, hj⟩
    rcases Classical.not_forall.mp hj with ⟨hj_mem, hj_not⟩
    rcases Classical.not_forall.mp hj_not with ⟨N, hN_not⟩
    have h_gt : r < ((Finset.Ioc N_0 N).filter (fun m => g m = j)).card := Nat.lt_of_not_ge hN_not
    rcases Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le r) h_gt) with ⟨m, hm⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1 with ⟨hN0_m, hm_N⟩
    exact ⟨N, lt_of_lt_of_le hN0_m hm_N, j,
      lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj_mem).1, h_gt⟩
}

/-- A strictly chained sequence `a k < b k < a (k + 1)` yields pairwise disjoint `(a k, b k]`. -/
lemma b01_f4_chain_disjoint_Ioc (a b : ℕ → ℕ)
    (h_chain : ∀ k, a k < b k ∧ b k < a (k + 1)) :
    ∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k)) := by {
  have h_lt : ∀ j k, j < k → b j < a k := by {
    intro j k hjk
    induction k with
    | zero => exact False.elim (Nat.not_lt_zero j hjk)
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | rfl
      · exact lt_trans (lt_trans (ih hlt) (h_chain k).1) (h_chain k).2
      · exact (h_chain j).2
  }
  intro j k hne
  refine Finset.disjoint_left.mpr (fun x hxj hxk => ?_)
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact lt_irrefl x (lt_trans (lt_of_le_of_lt (Finset.mem_Ioc.mp hxj).2 (h_lt j k hjk))
      (Finset.mem_Ioc.mp hxk).1)
  · exact lt_irrefl x (lt_trans (lt_of_le_of_lt (Finset.mem_Ioc.mp hxk).2 (h_lt k j hkj))
      (Finset.mem_Ioc.mp hxj).1)
}

/-- Infinitely many disjoint blocks `(a k, b k]` past `N_0` each hit a positive value `> r + k`. -/
theorem b01_f4_infinitely_many_high_mult_windows (g : ℕ → ℕ) (M_0 N_0 r : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ∃ (a b : ℕ → ℕ), N_0 < a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, r + k < b k - a k) ∧
      (∀ k, ∃ v > 0, r + k < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v)).card) := by {
  let step (n m : ℕ) := Classical.choose (b01_f4_exists_high_mult_window g M_0 n m h_rec)
  have h_step (n m : ℕ) : n < step n m ∧
      ∃ v > 0, m < ((Finset.Ioc n (step n m)).filter (fun i => g i = v)).card :=
    Classical.choose_spec (b01_f4_exists_high_mult_window g M_0 n m h_rec)
  let blk : ℕ → ℕ × ℕ := Nat.rec (N_0 + 1, step (N_0 + 1) r)
    (fun k prev => (prev.2 + 1, step (prev.2 + 1) (r + (k + 1))))
  let a : ℕ → ℕ := fun k => (blk k).1
  let b : ℕ → ℕ := fun k => (blk k).2
  have hb : ∀ k, b k = step (a k) (r + k) := fun k => Nat.casesOn k rfl (fun _ => rfl)
  have h_chain : ∀ k, a k < b k ∧ b k < a (k + 1) :=
    fun k => ⟨hb k ▸ (h_step (a k) (r + k)).1, Nat.lt_succ_self (b k)⟩
  have h_mult : ∀ k, ∃ v > 0, r + k < ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v)).card :=
    fun k => hb k ▸ (h_step (a k) (r + k)).2
  refine ⟨a, b, Nat.lt_succ_self N_0, h_chain, b01_f4_chain_disjoint_Ioc a b h_chain, ?_, h_mult⟩
  intro k
  rcases h_mult k with ⟨v, _, hv⟩
  exact lt_of_lt_of_le hv ((Finset.card_filter_le _ _).trans_eq (Nat.card_Ioc (a k) (b k)))
}

/-- Specialization to `vanEckNthTerm`: infinitely many disjoint high-multiplicity blocks. -/
theorem b01_f4_vanEck_infinitely_many_high_mult_windows (N_0 r : ℕ) :
    ∃ (a b : ℕ → ℕ), N_0 < a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, r + k < b k - a k) ∧
      (∀ k, ∃ v > 0, r + k <
        ((Finset.Ioc (a k) (b k)).filter (fun m => vanEckNthTerm m = v)).card) := by {
  exact b01_f4_infinitely_many_high_mult_windows vanEckNthTerm 0 N_0 r
    (vanEckNthTerm_isVanEckFrom 0)
}
