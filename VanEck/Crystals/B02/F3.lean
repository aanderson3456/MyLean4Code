/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B02 / Facet F3: Exact Periodic Energy Identity & Strict Max-Symbol Floor. -/
import Crystals.B02.F1
import Crystals.B02.F2
open R10Sub02

/-- Fiberwise grouping: the `Fin P` period sum equals `∑ v ∈ S, v * mult(v)`. -/
lemma b02_f3_period_sum_eq_weighted_mult_sum (f : ℕ → ℕ) (k P : ℕ) :
    ∑ i : Fin P, f (k + i.val) = ∑ v ∈ periodAlphabet f k P, v * periodMult f k P v := by {
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := periodAlphabet f k P)
    (g := fun i : Fin P => f (k + i.val))
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt))]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_congr rfl (fun _ hi => (Finset.mem_filter.mp hi).2),
    Finset.sum_const, smul_eq_mul, b02_f1_fiber_card_eq_periodMult, mul_comm]
}

/-- **Exact Period Sum Identity**: `∑ i : Fin P, f (k + i.val) = |S| * P` (`1 ≤ P`). -/
theorem b02_f3_period_sum_eq_card_mul_period (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∑ i : Fin P, f (k + i.val) = (periodAlphabet f k P).card * P := by {
  let σ : Fin P → Fin P := fun i => ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩
  have hshift := Fintype.sum_bijective σ
    (Finite.injective_iff_bijective.mp (b02_f2_periodic_fin_helpers f k P hP h_per).2.1)
    (fun i => f (k + (i.val + 1) % P)) (fun j => f (k + j.val)) (fun _ => rfl)
  rw [← hshift, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := periodAlphabet f k P)
    (g := fun i : Fin P => f (k + i.val))
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)),
    Finset.sum_congr rfl (fun v hv =>
      b02_f1_fiber_next_gap_sum_eq_period f M_0 k P v h_rec hk hP h_per hv),
    Finset.sum_const, smul_eq_mul]
}

/-- **Exact Periodic Energy Identity**: `∑ v ∈ S, v * mult(v) = |S| * P` (`1 ≤ P`). -/
theorem b02_f3_weighted_mult_sum_eq_card_mul_period (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∑ v ∈ periodAlphabet f k P, v * periodMult f k P v = (periodAlphabet f k P).card * P := by {
  exact (b02_f3_period_sum_eq_weighted_mult_sum f k P).symm.trans
    (b02_f3_period_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per)
}

/-- **Strict Max-Symbol Floor**: any `P`-periodic tail with `2 ≤ |S|` has `|S| < max S`. -/
theorem b02_f3_nonconst_card_lt_max_symbol (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hcard2 : 2 ≤ (periodAlphabet f k P).card) :
    (periodAlphabet f k P).card < (periodAlphabet f k P).max' hS := by {
  let S := periodAlphabet f k P
  let M := S.max' hS
  have hpart := periodAlphabet_partition_and_sum_mult f k P
  rcases Finset.exists_mem_ne hcard2 M with ⟨v0, hv0, hv0_ne⟩
  have hlt : S.card * P < M * P := by {
    calc S.card * P = ∑ v ∈ S, v * periodMult f k P v :=
          (b02_f3_weighted_mult_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per).symm
      _ < ∑ v ∈ S, M * periodMult f k P v := Finset.sum_lt_sum
          (fun v hv => Nat.mul_le_mul_right _ (Finset.le_max' S v hv))
          ⟨v0, hv0, Nat.mul_lt_mul_of_pos_right
            (Nat.lt_of_le_of_ne (Finset.le_max' S v0 hv0) hv0_ne) ((hpart.1 v0).mp hv0)⟩
      _ = M * P := by { rw [← Finset.mul_sum, hpart.2.2.2.2.2] }
  }
  exact Nat.lt_of_mul_lt_mul_right hlt
}

/-- **Non-Constant Symbol Extremes**: every non-constant `P`-periodic tail (`1 ≤ P`) satisfies
`3 ≤ |S|`, `min S < |S|`, and `4 ≤ max S`. -/
theorem b02_f3_nonconst_symbol_extremes (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (h_nonconst : ∃ t, f (k + t) ≠ 1) :
    3 ≤ (periodAlphabet f k P).card ∧
      (periodAlphabet f k P).min' hS < (periodAlphabet f k P).card ∧
      4 ≤ (periodAlphabet f k P).max' hS := by {
  let S := periodAlphabet f k P
  let m := S.min' hS
  have hpart := periodAlphabet_partition_and_sum_mult f k P
  have hcard2 : 2 ≤ S.card := Nat.lt_of_not_ge (fun hle1 =>
    let ⟨t, ht⟩ := h_nonconst
    ht (isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk hP h_per hle1 t))
  have hcard3 : 3 ≤ S.card := Nat.lt_of_le_of_ne hcard2
    (isVanEckFrom_periodic_two_values_impossible f M_0 k P h_rec hk hP h_per).symm
  rcases Finset.exists_mem_ne hcard2 m with ⟨v0, hv0, hv0_ne⟩
  have hmin : m * P < S.card * P := by {
    calc m * P = ∑ v ∈ S, m * periodMult f k P v := by { rw [← Finset.mul_sum, hpart.2.2.2.2.2] }
      _ < ∑ v ∈ S, v * periodMult f k P v := Finset.sum_lt_sum
          (fun v hv => Nat.mul_le_mul_right _ (Finset.min'_le S v hv))
          ⟨v0, hv0, Nat.mul_lt_mul_of_pos_right
            (Nat.lt_of_le_of_ne (Finset.min'_le S v0 hv0) hv0_ne.symm) ((hpart.1 v0).mp hv0)⟩
      _ = S.card * P := b02_f3_weighted_mult_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per
  }
  exact ⟨hcard3, Nat.lt_of_mul_lt_mul_right hmin,
    Nat.lt_of_le_of_lt hcard3
      (b02_f3_nonconst_card_lt_max_symbol f M_0 k P h_rec hk hP h_per hS hcard2)⟩
}

/-- **All-Multiplicity-Two Energy Law**: when every symbol in `S` has multiplicity `2`,
`P = 2 * |S|` and `∑ v ∈ S, v = |S| * |S|`. -/
theorem b02_f3_all_mult_two_sum_eq_sq (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hall2 : ∀ v ∈ periodAlphabet f k P, periodMult f k P v = 2) :
    P = 2 * (periodAlphabet f k P).card ∧
      ∑ v ∈ periodAlphabet f k P, v =
        (periodAlphabet f k P).card * (periodAlphabet f k P).card := by {
  let S := periodAlphabet f k P
  have hP_eq : P = 2 * S.card := by {
    calc P = ∑ v ∈ S, periodMult f k P v :=
          (periodAlphabet_partition_and_sum_mult f k P).2.2.2.2.2.symm
      _ = ∑ _v ∈ S, 2 := Finset.sum_congr rfl hall2
      _ = 2 * S.card := by { rw [Finset.sum_const, smul_eq_mul, mul_comm] }
  }
  have h2sum : (∑ v ∈ S, v) * 2 = (S.card * S.card) * 2 := by {
    calc (∑ v ∈ S, v) * 2 = ∑ v ∈ S, v * 2 := Finset.sum_mul S (fun v => v) 2
      _ = ∑ v ∈ S, v * periodMult f k P v :=
          Finset.sum_congr rfl (fun v hv => congrArg (v * ·) (hall2 v hv).symm)
      _ = S.card * P := b02_f3_weighted_mult_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per
      _ = S.card * (S.card * 2) := by { rw [hP_eq, mul_comm 2 S.card] }
      _ = (S.card * S.card) * 2 := (Nat.mul_assoc S.card S.card 2).symm
  }
  exact ⟨hP_eq, Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) h2sum⟩
}

/-- **Half-Period Saturation Energy Law**: if `P ∉ S` and `2 * |S| = P`, then every symbol in `S`
has multiplicity `2` and `∑ v ∈ S, v = |S| * |S|`. -/
theorem b02_f3_half_period_not_mem_all_mult_two (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hnot : P ∉ periodAlphabet f k P) (hcap : 2 * (periodAlphabet f k P).card = P) :
    (∀ v ∈ periodAlphabet f k P, periodMult f k P v = 2) ∧
      ∑ v ∈ periodAlphabet f k P, v =
        (periodAlphabet f k P).card * (periodAlphabet f k P).card := by {
  let S := periodAlphabet f k P
  have hge2 : ∀ v ∈ S, 2 ≤ periodMult f k P v :=
    ((isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P h_rec hk hP h_per).2.2).mp hnot
  have hsum : ∑ _v ∈ S, 2 = ∑ v ∈ S, periodMult f k P v := by {
    rw [Finset.sum_const, smul_eq_mul, mul_comm, hcap,
      (periodAlphabet_partition_and_sum_mult f k P).2.2.2.2.2]
  }
  have hall2 : ∀ v ∈ S, periodMult f k P v = 2 := fun v hv =>
    ((Finset.sum_eq_sum_iff_of_le hge2).mp hsum v hv).symm
  exact ⟨hall2, (b02_f3_all_mult_two_sum_eq_sq f M_0 k P h_rec hk hP h_per hall2).2⟩
}
