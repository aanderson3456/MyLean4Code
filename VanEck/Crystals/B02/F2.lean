/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B02 / F2: Non-Adjacency of `P`-Occurrences, `gap_after_P` Bounds & Strict Half-Period Law.
-/
import Roads.R10.Sub02

open R10Sub02

/-- `Fin P` fiber cardinality, `+1 mod P` injectivity, and periodic shift reduction. -/
lemma b02_f2_periodic_fin_helpers (f : ℕ → ℕ) (k P : ℕ) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    (∀ v, (Finset.univ.filter (fun i : Fin P => f (k + i.val) = v)).card = periodMult f k P v) ∧
      Function.Injective (fun i : Fin P => (⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩ : Fin P)) ∧
      (∀ i r, f (k + P + i + r) = f (k + (i + r) % P)) := by {
  have h_aux := periodic_mod_and_mult_one_iff f k P hP h_per
  have hinv := h_aux.2.2.1
  exact ⟨fun v => Finset.card_nbij Fin.val
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2⟩), rfl⟩),
    fun i1 i2 h => Fin.ext ((hinv i1.val i1.isLt).symm.trans
      ((congrArg (fun x => (x + (P - 1)) % P) (congrArg Fin.val h)).trans (hinv i2.val i2.isLt))),
    fun i r => by {
      rw [Nat.add_assoc k P i, Nat.add_assoc k (P + i) r, Nat.add_assoc P i r,
        h_aux.1 (P + (i + r)), Nat.add_mod_left] }⟩
}

/-- In any `P`-periodic tail (`2 ≤ P`), no two cyclically adjacent positions both equal `P`. -/
theorem b02_f2_period_occ_not_adjacent (f : ℕ → ℕ) (M_0 k P : ℕ) (h_rec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ i : Fin P, f (k + i.val) = P → f (k + (i.val + 1) % P) ≠ P := by {
  intro i hi hnext
  have h1 := ((isVanEckFrom_periodic_next_eq_period_iff_mult_one f M_0 k P
    h_rec hk (Nat.le_of_succ_le hP) h_per).1 i).mp hnext
  rw [hi] at h1
  exact (isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP h_per).1 h1
}

/-- Emitting `1` after offset `i` in a `P`-periodic tail forces the cyclic predecessor to match. -/
lemma b02_f2_prev_eq_of_next_eq_one (f : ℕ → ℕ) (M_0 k P : ℕ) (h_rec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 1 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t)) (i : Fin P)
    (h1 : f (k + (i.val + 1) % P) = 1) : f (k + (i.val + P - 1) % P) = f (k + i.val) := by {
  have hfm1 := ((b02_f2_periodic_fin_helpers f k P hP h_per).2.2 i.val 1).trans h1
  have hlink := (isVanEckFrom_pos_link f M_0 (k + P + i.val) h_rec
    (Nat.le_trans hk (Nat.le_trans (Nat.le_add_right k P) (Nat.le_add_right (k + P) i.val)))
    (hfm1.symm ▸ Nat.zero_lt_one)).2.1
  have hsub : k + P + i.val - 1 = k + (i.val + P - 1) :=
    (congrArg (· - 1) ((Nat.add_assoc k P i.val).trans (congrArg (k + ·) (Nat.add_comm P i.val))))
      |>.trans (Nat.add_sub_assoc (Nat.le_trans hP (Nat.le_add_left P i.val)) k)
  rw [hfm1, hsub] at hlink
  exact ((periodic_mod_and_mult_one_iff f k P hP h_per).1 _).symm.trans (hlink.trans (h_per _).symm)
}

/-- Every term immediately following `P` in a `P`-periodic tail (`2 ≤ P`) lies in `[2, P - 1]`. -/
theorem b02_f2_gap_after_period_bounds (f : ℕ → ℕ) (M_0 k P : ℕ) (h_rec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t))
    (i : Fin P) (hi : f (k + i.val) = P) :
    2 ≤ f (k + (i.val + 1) % P) ∧ f (k + (i.val + 1) % P) ≤ P - 1 := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have hb := isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP1 h_per ((i.val + 1) % P)
  exact ⟨Nat.lt_of_le_of_ne hb.1 (fun h1 => b02_f2_period_occ_not_adjacent f M_0 k P h_rec hk hP
      h_per ⟨(i.val + P - 1) % P, Nat.mod_lt _ hP1⟩
      ((b02_f2_prev_eq_of_next_eq_one f M_0 k P h_rec hk hP1 h_per i h1.symm).trans hi)
      (((periodic_mod_and_mult_one_iff f k P hP1 h_per).2.1 i.val i.isLt).symm ▸ hi)),
    Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hb.2
      (b02_f2_period_occ_not_adjacent f M_0 k P h_rec hk hP h_per i hi))⟩
}

/-- When `2 * mult(P) = P` (`2 ≤ P`), `P`-occurrences alternate with step `2` around `Fin P`. -/
lemma b02_f2_half_period_step_two (f : ℕ → ℕ) (M_0 k P : ℕ) (h_rec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t))
    (heq : 2 * periodMult f k P P = P) :
    ∀ i : Fin P, f (k + i.val) = P → f (k + (i.val + 2) % P) = P := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have h_fh := b02_f2_periodic_fin_helpers f k P hP1 h_per
  let σ : Fin P → Fin P := fun i => ⟨(i.val + 1) % P, Nat.mod_lt _ hP1⟩
  let A : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => f (k + i.val) = P)
  have hdisj : Disjoint A (A.image σ) := Finset.disjoint_left.mpr (fun x hxA hxB => by {
    rcases Finset.mem_image.mp hxB with ⟨i, hiA, rfl⟩
    exact b02_f2_period_occ_not_adjacent f M_0 k P h_rec hk hP h_per i
      (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hxA).2 })
  intro i hi
  rcases Finset.mem_union.mp ((Finset.eq_univ_of_card (A ∪ A.image σ) (by {
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A h_fh.2.1, ← two_mul,
      h_fh.1 P, heq, Fintype.card_fin] })).symm ▸ Finset.mem_univ (σ (σ i))) with hA | hB
  · exact (congrArg (fun x => f (k + x)) (Nat.mod_add_mod (i.val + 1) P 1)).symm.trans
      (Finset.mem_filter.mp hA).2
  · rcases Finset.mem_image.mp hB with ⟨u, huA, hu_eq⟩
    exact (Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem σ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) (h_fh.2.1 hu_eq ▸ huA)).elim
}

/-- Occurrences of `P` at `i` and `(i + 2) % P` (`2 ≤ P`) are consecutive and emit `2`. -/
lemma b02_f2_emit_two_of_step_two_period (f : ℕ → ℕ) (M_0 k P : ℕ) (h_rec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t))
    (i : Fin P) (hi : f (k + i.val) = P) (hi2 : f (k + (i.val + 2) % P) = P) :
    f (k + (i.val + 3) % P) = 2 := by {
  have h_sh := (b02_f2_periodic_fin_helpers f k P (Nat.le_of_succ_le hP) h_per).2.2 i.val
  have hgap := isVanEckFrom_eq_gap_of_consec f M_0 (k + P + i.val) (k + P + i.val + 2) h_rec
    (Nat.le_trans hk (Nat.le_trans (Nat.le_add_right k P)
      (Nat.le_trans (Nat.le_add_right (k + P) i.val) (Nat.le_add_right (k + P + i.val) 2))))
    (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    (((h_per i.val).symm.trans hi).trans ((h_sh 2).trans hi2).symm)
    (fun x hpx hx2 => by {
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hx2) hpx, h_sh 1, h_sh 2, hi2]
      exact b02_f2_period_occ_not_adjacent f M_0 k P h_rec hk hP h_per i hi })
  exact (h_sh 3).symm.trans (hgap.trans (Nat.add_sub_cancel_left (k + P + i.val) 2))
}

/-- **Strict Half-Period Law**: every `P`-periodic tail (`2 ≤ P`) satisfies `2 * mult(P) < P`. -/
theorem b02_f2_two_mul_mult_period_lt (f : ℕ → ℕ) (M_0 k P : ℕ) (h_rec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    2 * periodMult f k P P < P := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have h_dich := isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP h_per
  refine Nat.lt_of_le_of_ne h_dich.2.2.2.1 (fun heq => ?_)
  have h_step2 := b02_f2_half_period_step_two f M_0 k P h_rec hk hP h_per heq
  have h_fh := b02_f2_periodic_fin_helpers f k P hP1 h_per
  let σ : Fin P → Fin P := fun i => ⟨(i.val + 1) % P, Nat.mod_lt _ hP1⟩
  have h_le : periodMult f k P P ≤ periodMult f k P 2 := by {
    rw [← h_fh.1 P, ← h_fh.1 2]
    refine Finset.card_le_card_of_injOn (fun i => σ (σ (σ i))) (fun i hiA =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by {
        change f (k + (((i.val + 1) % P + 1) % P + 1) % P) = 2
        rw [Nat.mod_add_mod, Nat.add_assoc ((i.val + 1) % P) 1 1, Nat.mod_add_mod, Nat.add_assoc]
        exact b02_f2_emit_two_of_step_two_period f M_0 k P h_rec hk hP h_per i
          (Finset.mem_filter.mp hiA).2 (h_step2 i (Finset.mem_filter.mp hiA).2) }⟩)
      (fun _ _ _ _ h => h_fh.2.1 (h_fh.2.1 (h_fh.2.1 h))) }
  have h_pos : 0 < periodMult f k P P := Nat.pos_of_ne_zero (fun h0 =>
    Nat.ne_of_gt hP1 (heq.symm.trans ((congrArg (2 * ·) h0).trans (mul_zero 2))))
  rcases Finset.card_pos.mp ((h_fh.1 P).symm ▸ h_pos) with ⟨i0, hi0A⟩
  have hi2 := h_step2 i0 (Finset.mem_filter.mp hi0A).2
  have hm2 : periodMult f k P 2 = 1 :=
    (b02_f2_emit_two_of_step_two_period f M_0 k P h_rec hk hP h_per i0
      (Finset.mem_filter.mp hi0A).2 hi2) ▸
      ((isVanEckFrom_periodic_next_eq_period_iff_mult_one f M_0 k P h_rec hk hP1 h_per).1
        ⟨(i0.val + 3) % P, Nat.mod_lt _ hP1⟩).mp
        ((congrArg (fun x => f (k + x)) (Nat.mod_add_mod (i0.val + 3) P 1)).trans
          ((congrArg (fun x => f (k + x)) (Nat.mod_add_mod (i0.val + 2) P 2)).symm.trans
            (h_step2 ⟨(i0.val + 2) % P, Nat.mod_lt _ hP1⟩ hi2)))
  exact h_dich.1 (Nat.le_antisymm (hm2 ▸ h_le) h_pos)
}
