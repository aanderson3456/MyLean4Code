/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B02 / Facet F7: All-`P` Algebraic Periodic Rigidity Hub (`|S| = 3` & `2 * |S| = P + 2`). -/
import Crystals.B02.F3
import Crystals.B02.F4
import Crystals.B02.F5
open R10Sub02

/-- **All-`P` Non-Constant Period Floor (`7 ≤ P`)**: fusing `F4` (`6 ≤ P`) and `F5` (`P ≠ 6`). -/
lemma b02_f7_nonconst_period_ge_seven (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (h_nonconst : ∃ t, f (k + t) ≠ 1) : 7 ≤ P := by {
  rcases eq_or_lt_of_le (b02_f4_nonconst_period_ge_six f M_0 k P h_rec hk hP h_per h_nonconst)
    with rfl | h7
  · rcases h_nonconst with ⟨t, ht⟩
    exact False.elim (ht (b02_f5_period_six_const_one_algebraic f M_0 k h_rec hk h_per t))
  · exact h7
}

/-- **Purely Algebraic Small-Period Rigidity (`1 ≤ P ≤ 6`)**: every `P`-periodic tail with
`1 ≤ P ≤ 6` is identically `1`. -/
theorem b02_f7_period_le_six_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP6 : P ≤ 6)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) : ∀ t, f (k + t) = 1 := by {
  intro t
  by_contra ht
  exact Nat.not_succ_le_self 6
    (Nat.le_trans (b02_f7_nonconst_period_ge_seven f M_0 k P h_rec hk hP1 h_per ⟨t, ht⟩) hP6)
}

/-- **All-`P` Non-Constant Algebraic Energy Hub**: every non-constant `P`-periodic tail (`1 ≤ P`)
satisfies `7 ≤ P`, `3 ≤ |S|`, `min S < |S| < max S`, exact energy `∑ v * mult(v) = |S| * P`,
strict max-symbol oversaturation `P + 1 ≤ mult(max S) * max S`, and `2 * mult(P) < P`. -/
theorem b02_f7_nonconst_period_ge_seven_and_energy (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (h_nonconst : ∃ t, f (k + t) ≠ 1) :
    7 ≤ P ∧ 3 ≤ (periodAlphabet f k P).card ∧
      (periodAlphabet f k P).min' hS < (periodAlphabet f k P).card ∧
      (periodAlphabet f k P).card < (periodAlphabet f k P).max' hS ∧
      ∑ v ∈ periodAlphabet f k P, v * periodMult f k P v = (periodAlphabet f k P).card * P ∧
      P + 1 ≤ periodMult f k P ((periodAlphabet f k P).max' hS) *
        (periodAlphabet f k P).max' hS ∧
      2 * periodMult f k P P < P := by {
  have h7 := b02_f7_nonconst_period_ge_seven f M_0 k P h_rec hk hP h_per h_nonconst
  have h_ext := b02_f3_nonconst_symbol_extremes f M_0 k P h_rec hk hP h_per hS h_nonconst
  have hcard2 : 2 ≤ (periodAlphabet f k P).card := Nat.le_of_succ_le h_ext.1
  have hP2 : 2 ≤ P := Nat.le_trans (Nat.le_add_left 2 5) h7
  exact ⟨h7, h_ext.1, h_ext.2.1,
    b02_f3_nonconst_card_lt_max_symbol f M_0 k P h_rec hk hP h_per hS hcard2,
    b02_f3_weighted_mult_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per,
    b02_f1_nonconst_strict_max_oversaturation f M_0 k P h_rec hk hP h_per hS hcard2,
    b02_f2_two_mul_mult_period_lt f M_0 k P h_rec hk hP2 h_per⟩
}

/-- Singleton/repeated weighted energy decomposition isolating `P ∈ repeatedSymbols f k P`. -/
lemma b02_f7_weighted_sum_partition (f : ℕ → ℕ) (k P : ℕ)
    (hP_rep : P ∈ repeatedSymbols f k P) :
    ∑ v ∈ periodAlphabet f k P, v * periodMult f k P v =
      periodMult f k P P * P +
        ∑ v ∈ (repeatedSymbols f k P).erase P, v * periodMult f k P v +
        ∑ s ∈ singletonSymbols f k P, s := by {
  have h_part := periodAlphabet_partition_and_sum_mult f k P
  have h_s1 : ∑ s ∈ singletonSymbols f k P, s * periodMult f k P s =
      ∑ s ∈ singletonSymbols f k P, s :=
    Finset.sum_congr rfl (fun s hs => by { rw [(Finset.mem_filter.mp hs).2, Nat.mul_one] })
  rw [h_part.2.1, Finset.sum_union h_part.2.2.1, h_s1, ← Finset.add_sum_erase _ _ hP_rep]
  ring
}

/-- **Extremal `2 * |S| = P + 2` Anatomy**: whenever `2 * |S| = P + 2` (`2 ≤ P`), `P` is even
with `8 ≤ P`, `P ∈ S`, `2 ≤ mult(P)`, `2 * mult(P) < P`, every repeated symbol besides `P` has
multiplicity `2`, and `mult(P) * P + 2 * ∑_{v ∈ rep \ {P}} v + ∑_{s ∈ sing} s = (P / 2 + 1) * P`. -/
theorem b02_f7_extremal_half_plus_two_anatomy (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hext : 2 * (periodAlphabet f k P).card = P + 2) :
    P % 2 = 0 ∧ 8 ≤ P ∧ P ∈ periodAlphabet f k P ∧ 2 ≤ periodMult f k P P ∧
      2 * periodMult f k P P < P ∧
      (∀ v ∈ (repeatedSymbols f k P).erase P, periodMult f k P v = 2) ∧
      periodMult f k P P * P + 2 * ∑ v ∈ (repeatedSymbols f k P).erase P, v +
        ∑ s ∈ singletonSymbols f k P, s = (P / 2 + 1) * P := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have h_caps := isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P h_rec hk hP1 h_per
  rcases Nat.exists_eq_succ_of_ne_zero (fun h0 =>
    Nat.succ_ne_zero (P + 1) (hext.symm.trans (h0 ▸ Nat.mul_zero 2))) with ⟨q, hq⟩
  have hP_eq : P = 2 * q :=
    (Nat.add_right_cancel ((Nat.mul_succ 2 q).symm.trans (hq ▸ hext))).symm
  have h_even : P % 2 = 0 := hP_eq.symm ▸ Nat.mul_mod_right 2 q
  have h_div : P / 2 + 1 = (periodAlphabet f k P).card :=
    (hP_eq.symm ▸ congrArg (· + 1) (Nat.mul_div_right q (Nat.succ_pos 1))).trans hq.symm
  have hP_mem : P ∈ periodAlphabet f k P := by_contra (fun hnot =>
    Nat.not_lt_of_ge (hext ▸ (h_caps.2.2.2.2.1 hnot).1) (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))
  have hmP2 : 2 ≤ periodMult f k P P :=
    (isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP h_per).2.2.1 hP_mem
  have hP6 := (b02_f4_period_in_S_forces_extra_repeated f M_0 k P h_rec hk hP h_per hP_mem).2.2
  have hP8 : 8 ≤ P := by {
    rcases eq_or_lt_of_le hP6 with rfl | hP7
    · exact False.elim (b02_f5_period_six_with_six_impossible f M_0 k h_rec hk h_per hP_mem)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP7) with rfl | hP8
      · cases h_even
      · exact hP8
  }
  have hsum0 : ∑ v ∈ (repeatedSymbols f k P).erase P, (periodMult f k P v - 2) = 0 :=
    Nat.add_left_cancel ((hext ▸ h_caps.2.1 hmP2).symm.trans (Nat.add_zero (P + 2)).symm)
  have h_er2 : ∀ v ∈ (repeatedSymbols f k P).erase P, periodMult f k P v = 2 := fun v hv =>
    Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp (Finset.sum_eq_zero_iff.mp hsum0 v hv))
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
  have h_en : periodMult f k P P * P + 2 * ∑ v ∈ (repeatedSymbols f k P).erase P, v +
      ∑ s ∈ singletonSymbols f k P, s = (P / 2 + 1) * P := by {
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun v hv =>
      (Nat.mul_comm 2 v).trans (congrArg (v * ·) (h_er2 v hv).symm)),
      ← b02_f7_weighted_sum_partition f k P (Finset.mem_filter.mpr ⟨hP_mem, hmP2⟩),
      b02_f3_weighted_mult_sum_eq_card_mul_period f M_0 k P h_rec hk hP1 h_per, h_div]
  }
  exact ⟨h_even, hP8, hP_mem, hmP2, b02_f2_two_mul_mult_period_lt f M_0 k P h_rec hk hP h_per,
    h_er2, h_en⟩
}

/-- **Three-Symbol All-Period Anatomy**: whenever `|S| = 3` (`2 ≤ P`), `7 ≤ P`, `P ∉ S`,
`singletonSymbols = ∅`, every symbol has `2 ≤ mult(v)`, `4 ≤ max S ≤ P - 1`, and
`∑ v ∈ S, v * mult(v) = 3 * P`. -/
theorem b02_f7_card_three_all_period_anatomy (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hcard3 : (periodAlphabet f k P).card = 3) :
    7 ≤ P ∧ P ∉ periodAlphabet f k P ∧ singletonSymbols f k P = ∅ ∧
      (∀ v ∈ periodAlphabet f k P, 2 ≤ periodMult f k P v) ∧
      4 ≤ (periodAlphabet f k P).max' hS ∧ (periodAlphabet f k P).max' hS ≤ P - 1 ∧
      ∑ v ∈ periodAlphabet f k P, v * periodMult f k P v = 3 * P := by {
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP
  have h_f4 := b02_f4_card_three_singleton_free f M_0 k P h_rec hk hP h_per hS hcard3
  rcases Finset.mem_image.mp (Finset.max'_mem (periodAlphabet f k P) hS) with ⟨i, _, hi⟩
  have h_nc : ∃ t, f (k + t) ≠ 1 := ⟨i, fun h1 =>
    Nat.not_lt_of_ge h_f4.2.2.2.2 (hi ▸ h1 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos 2))⟩
  have h_all := b02_f7_nonconst_period_ge_seven_and_energy f M_0 k P h_rec hk hP1 h_per hS h_nc
  have hmax_le : (periodAlphabet f k P).max' hS ≤ P - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne
      (hi ▸ (isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP1 h_per i).2)
      (fun heq => h_f4.1 (Eq.mp (congrArg (· ∈ periodAlphabet f k P) heq)
        (Finset.max'_mem (periodAlphabet f k P) hS))))
  exact ⟨h_all.1, h_f4.1, h_f4.2.1, h_f4.2.2.1, h_f4.2.2.2.2, hmax_le,
    hcard3 ▸ h_all.2.2.2.2.1⟩
}
