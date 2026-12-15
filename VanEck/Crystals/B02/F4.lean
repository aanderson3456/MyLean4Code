/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B02 / Facet F4: Search-Free Period-4 Rigidity & `P ∈ S → 4 ≤ |S| ∧ 6 ≤ P` Dichotomy. -/
import Crystals.B02.F1
import Crystals.B02.F2
open R10Sub02

/-- **Strict Max-Symbol Alphabet Lower Bound**: `2 ≤ |S|` forces `|S| < max S`. -/
theorem b02_f4_card_lt_max_of_two_le_card (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hcard2 : 2 ≤ (periodAlphabet f k P).card) :
    (periodAlphabet f k P).card < (periodAlphabet f k P).max' hS := by {
  let S := periodAlphabet f k P
  let M := S.max' hS
  have hM_mem : M ∈ S := Finset.max'_mem S hS
  have h_each : ∀ v ∈ S, P ≤ periodMult f k P v * M := fun v hv => by {
    let F := Finset.univ.filter (fun i : Fin P => f (k + i.val) = v)
    calc P = ∑ i ∈ F, f (k + (i.val + 1) % P) :=
          (b02_f1_fiber_next_gap_sum_eq_period f M_0 k P v h_rec hk hP h_per hv).symm
      _ ≤ ∑ _i ∈ F, M := Finset.sum_le_sum (fun i _ => Finset.le_max' S _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt (i.val + 1) hP))))
      _ = periodMult f k P v * M := by {
          rw [Finset.sum_const, smul_eq_mul, b02_f1_fiber_card_eq_periodMult] }
  }
  have h_strict := b02_f1_nonconst_strict_max_oversaturation f M_0 k P h_rec hk hP h_per hS hcard2
  have h_er := Finset.sum_le_sum (s := S.erase M)
    (fun v hv => h_each v (Finset.mem_of_mem_erase hv))
  rw [Finset.sum_const, smul_eq_mul] at h_er
  have h_tot := Nat.add_le_add h_strict h_er
  have h_lhs : P + 1 + (S.erase M).card * P = S.card * P + 1 := by {
    rw [← Finset.card_erase_add_one hM_mem]
    ring
  }
  have h_rhs : periodMult f k P M * M + ∑ v ∈ S.erase M, periodMult f k P v * M = M * P := by {
    rw [Finset.add_sum_erase S (fun v => periodMult f k P v * M) hM_mem, ← Finset.sum_mul,
      (periodAlphabet_partition_and_sum_mult f k P).2.2.2.2.2, Nat.mul_comm]
  }
  rw [h_lhs, h_rhs] at h_tot
  exact Nat.lt_of_mul_lt_mul_right h_tot
}

/-- **Period-Membership Structural Dichotomy**: if `P ∈ periodAlphabet f k P` (`2 ≤ P`), then
`repeatedSymbols f k P` contains another symbol besides `P`, `4 ≤ |S|`, and `6 ≤ P`. -/
theorem b02_f4_period_in_S_forces_extra_repeated (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hP_mem : P ∈ periodAlphabet f k P) :
    ((repeatedSymbols f k P).erase P).Nonempty ∧
      4 ≤ (periodAlphabet f k P).card ∧ 6 ≤ P := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have h_part := periodAlphabet_partition_and_sum_mult f k P
  have h_sing := (isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P
    h_rec hk hP1 h_per).1
  have h_caps := isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P h_rec hk hP1 h_per
  have h_mP : 2 ≤ periodMult f k P P :=
    (isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP h_per).2.2.1 hP_mem
  have h_lt := b02_f2_two_mul_mult_period_lt f M_0 k P h_rec hk hP h_per
  have h_P_s2 : P ∈ repeatedSymbols f k P := Finset.mem_filter.mpr ⟨hP_mem, h_mP⟩
  have h_er_add := Finset.card_erase_add_one h_P_s2
  have h_ne : ((repeatedSymbols f k P).erase P).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun hemp => by {
      have hb2 := h_caps.2.1 h_mP
      rw [hemp, Finset.sum_empty, Nat.add_zero] at hb2
      have h_s2 : (repeatedSymbols f k P).card = 1 := by {
        rw [← h_er_add, hemp, Finset.card_empty]
      }
      have h_card : (periodAlphabet f k P).card = periodMult f k P P + 1 := by {
        rw [h_part.2.2.2.1, h_sing, h_s2]
      }
      rw [h_card, Nat.mul_add, Nat.mul_one] at hb2
      exact Nat.ne_of_gt h_lt (Nat.add_right_cancel hb2)
    })
  have h_s2_ge2 : 2 ≤ (repeatedSymbols f k P).card :=
    h_er_add ▸ Nat.succ_le_succ (Finset.card_pos.mpr h_ne)
  have h_card4 : 4 ≤ (periodAlphabet f k P).card :=
    h_part.2.2.2.1.symm ▸ Nat.add_le_add (h_sing.symm ▸ h_mP) h_s2_ge2
  have h_P6 : 6 ≤ P := Nat.le_of_add_le_add_right
    (Nat.le_trans (Nat.mul_le_mul_left 2 h_card4) h_caps.2.2.1 : 6 + 2 ≤ P + 2)
  exact ⟨h_ne, h_card4, h_P6⟩
}

/-- **Three-Symbol Singleton-Free Rigidity**: if `|S| = 3` (`2 ≤ P`), then `P ∉ S`, `S₁ = ∅`,
every `v ∈ S` has `2 ≤ mult(v)`, `6 ≤ P`, and `4 ≤ max S`. -/
theorem b02_f4_card_three_singleton_free (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hcard3 : (periodAlphabet f k P).card = 3) :
    P ∉ periodAlphabet f k P ∧ singletonSymbols f k P = ∅ ∧
      (∀ v ∈ periodAlphabet f k P, 2 ≤ periodMult f k P v) ∧ 6 ≤ P ∧
      4 ≤ (periodAlphabet f k P).max' hS := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have hP_not : P ∉ periodAlphabet f k P := fun hP_mem => by {
    have h4 := (b02_f4_period_in_S_forces_extra_repeated f M_0 k P h_rec hk hP h_per hP_mem).2.1
    rw [hcard3] at h4
    exact Nat.not_succ_le_self 3 h4
  }
  have h_sing := isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P h_rec hk hP1 h_per
  have h_caps := isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P h_rec hk hP1 h_per
  have h_P6 : 6 ≤ P := by {
    have h2 := (h_caps.2.2.2.2.1 hP_not).1
    rw [hcard3] at h2
    exact h2
  }
  have h_max4 : 4 ≤ (periodAlphabet f k P).max' hS := by {
    have hlt := b02_f4_card_lt_max_of_two_le_card f M_0 k P h_rec hk hP1 h_per hS
      (hcard3.symm ▸ Nat.le_succ 2)
    rw [hcard3] at hlt
    exact hlt
  }
  exact ⟨hP_not, h_sing.2.1.mp hP_not, h_sing.2.2.mp hP_not, h_P6, h_max4⟩
}

/-- **Non-Constant Period Lower Bound (`6 ≤ P`)**: every non-constant `P`-periodic tail (`1 ≤ P`)
of `IsVanEckFrom` satisfies `6 ≤ P` (purely algebraic, unifying `P = 1, 2, 3, 4, 5`). -/
theorem b02_f4_nonconst_period_ge_six (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (h_nonconst : ∃ t, f (k + t) ≠ 1) :
    6 ≤ P := by {
  rcases eq_or_lt_of_le hP with rfl | hP2
  · rcases h_nonconst with ⟨t, ht⟩
    have hb := isVanEckFrom_periodic_pos_and_le f M_0 k 1 h_rec hk (Nat.le_refl 1) h_per t
    exact False.elim (ht (Nat.le_antisymm hb.2 hb.1))
  · by_cases hP_mem : P ∈ periodAlphabet f k P
    · exact (b02_f4_period_in_S_forces_extra_repeated f M_0 k P h_rec hk hP2 h_per hP_mem).2.2
    · exact ((isVanEckFrom_periodic_nonconst_half_period_cap f M_0 k P h_rec hk hP2 h_per
        h_nonconst).2.2.2.2.1 hP_mem).2.2
}

/-- **Purely Algebraic Small-Period Rigidity (`1 ≤ P ≤ 5`)**: every `P`-periodic tail with
`1 ≤ P ≤ 5` is identically `1`. -/
theorem b02_f4_period_le_five_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP5 : P ≤ 5)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  intro t
  by_contra ht
  exact Nat.not_succ_le_self 5
    (Nat.le_trans (b02_f4_nonconst_period_ge_six f M_0 k P h_rec hk hP1 h_per ⟨t, ht⟩) hP5)
}

/-- **Purely Algebraic (Search-Free!) Period-`4` Rigidity**: every `4`-periodic tail of
`IsVanEckFrom` is identically `1`. -/
theorem b02_f4_period_four_const_one_algebraic (f : ℕ → ℕ) (M_0 k : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (h_per : ∀ t, f (k + t) = f (k + 4 + t)) :
    ∀ t, f (k + t) = 1 := by {
  exact b02_f4_period_le_five_const_one f M_0 k 4 h_rec hk (Nat.succ_le_succ (Nat.zero_le 3))
    (Nat.le_succ 4) h_per
}
