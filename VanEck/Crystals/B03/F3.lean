/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F3: Unconditional Refutation of ALL Fibonacci Stride Palettes (`d ≥ 5`),
Sublinear `F_d`-Divisibility Sublattices, and Cover-Free `ModOneTwoSet (F_d)` Dichotomy.
-/
import Crystals.B03.F1
import Crystals.B03.F2

/-! ## Section 1: Lucas `(1, 1)` Bridge & Sublinear Fibonacci-Divisibility Refutation -/

/-- Bridges `b03_f1_fibStrideSet d` (`d ≥ 5`) to `b03_f2_lucasU 1 1`, the divisibility hull
`{x | x ≤ 2 ∨ Nat.fib d ∣ x}`, and `FibonacciSet`. -/
theorem b03_f3_fibStride_lucasU_bridge (d : ℕ) (hd : 5 ≤ d) :
    5 ≤ b03_f2_lucasU 1 1 d ∧
      b03_f1_fibStrideSet d = {x | x ≤ 2 ∨ ∃ k, x = b03_f2_lucasU 1 1 (d * k)} ∧
      b03_f1_fibStrideSet d ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} ∧
      b03_f1_fibStrideSet d ⊆ FibonacciSet := by {
  have h11 : b03_f2_lucasU 1 1 d = Nat.fib d := b03_f2_lucasU_one_one_eq_fib d
  have hsub := b03_f1_fibStrideSet_sub_modOneTwoSet d
  refine ⟨?_, ?_, ?_, hsub.2⟩
  · rw [h11]
    exact b03_f1_fib_ge_five d hd
  · ext x
    constructor
    · intro hx
      exact hx.imp_right (fun ⟨k, hk⟩ => ⟨k, hk.trans (b03_f2_lucasU_one_one_eq_fib (d * k)).symm⟩)
    · intro hx
      exact hx.imp_right (fun ⟨k, hk⟩ => ⟨k, hk.trans (b03_f2_lucasU_one_one_eq_fib (d * k))⟩)
  · intro x hx
    rcases hsub.1 hx with hle | hmod
    · exact Or.inl hle
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hmod)
}

/-- **Sublinear Fibonacci-Divisibility Sublattice Exclusion (`d ≥ 5`)**: under `Road05`'s exact
linear-logarithmic cover condition, no `T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x}` contains a tail of `a`. -/
theorem b03_f3_fib_div_sublattice_refuted (d C D : ℕ) (T : Set ℕ) (P_fin : ℕ → Finset ℕ)
    (hd : 5 ≤ d) (hT : T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x})
    (h_cov : ∀ K x, x ∈ T → x ≤ 2 ^ K → x ∈ P_fin K)
    (h_card : ∀ K, (P_fin K).card ≤ C * K + D) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) := by {
  refine sublinear_modOneTwoSet_impossible T P_fin (Nat.fib d) C D
    (b03_f1_fib_ge_five d hd) ?_ h_cov h_card
  intro x hx
  rcases hT hx with hle | hdvd
  · exact Or.inl hle
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hdvd)
}

/-- **Cover-Free Fibonacci Divisibility-Sublattice Exclusion (`d ≥ 5`)**: every subset
`T ⊆ FibonacciSet ∩ {x | x ≤ 2 ∨ Nat.fib d ∣ x}` fails to contain any tail of `vanEckNthTerm`. -/
theorem b03_f3_fibSet_div_sublattice_refuted (d : ℕ) (T : Set ℕ) (hd : 5 ≤ d)
    (hT_fib : T ⊆ FibonacciSet) (hT_div : T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x}) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) := by {
  have hhull := b03_f1_fibStrideSet_sublinear_hull d hd
  refine b03_f3_fib_div_sublattice_refuted d 2 5 T fibFinset hd hT_div ?_ hhull.2.2.2.2.2
  intro K x hx hle
  exact (mem_fibFinset_and_card K x (hT_fib hx) hle).1
}

/-! ## Section 2: Fibonacci Stride Refutation, Infinitely-Often Escape & Unconditional Dichotomy -/

/-- **Unconditional Refutation of ALL Fibonacci Stride Palettes (`d ≥ 5`)**: `vanEckNthTerm`
cannot eventually stay inside `b03_f1_fibStrideSet d = {0, 1, 2} ∪ {F_{d * k}}`. -/
theorem b03_f3_fibStride_not_eventually_in (d : ℕ) (hd : 5 ≤ d) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) := by {
  have hbr := b03_f3_fibStride_lucasU_bridge d hd
  exact b03_f3_fibSet_div_sublattice_refuted d (b03_f1_fibStrideSet d) hd hbr.2.2.2 hbr.2.2.1
}

/-- **Infinitely-Often Escape from Fibonacci Stride Palettes (`d ≥ 5`)**: for every `d ≥ 5` and
`N_0`, there exists `m > N_0` with `vanEckNthTerm m ∉ b03_f1_fibStrideSet d`. -/
theorem b03_f3_vanEck_infinitely_outside_fibStride (d N_0 : ℕ) (hd : 5 ≤ d) :
    ∃ m > N_0, vanEckNthTerm m ∉ b03_f1_fibStrideSet d := by {
  by_contra hnot
  exact b03_f3_fibStride_not_eventually_in d hd
    ⟨N_0, fun m hm => by_contra (fun hout => hnot ⟨m, hm, hout⟩)⟩
}

/-- **Cover-Free `F_d`-Divisibility Dichotomy (`d ≥ 5`)**: staying in `T ⊆ {x | x ≤ 2 ∨ F_d ∣ x}`
forces `InfiniteTwos`, and `2 ∉ T` makes an eventual tail impossible without sparsity. -/
theorem b03_f3_fib_div_unconditional_dichotomy (d : ℕ) (T : Set ℕ) (hd : 5 ≤ d)
    (hT : T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x}) :
    (∀ N_0, (∀ m > N_0, vanEckNthTerm m ∈ T) → InfiniteTwos) ∧
      (2 ∉ T → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T)) := by {
  have hM5 : 5 ≤ Nat.fib d := b03_f1_fib_ge_five d hd
  have hM4 : 4 ≤ Nat.fib d := Nat.le_trans (Nat.le_succ 4) hM5
  refine ⟨?_, ?_⟩
  · intro N_0 h_in
    refine modOneTwoSet_forces_infinite_twos (Nat.fib d) N_0 hM4 ?_
    intro m hm
    rcases hT (h_in m hm) with hle | hdvd
    · exact Or.inl hle
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h2 ⟨N_0, h_in⟩
    have hM3 : 3 ≤ Nat.fib d := Nat.le_trans (Nat.le_succ 3) hM4
    have h1lt : 1 < Nat.fib d := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hM3)
    have h1mod : 1 % Nat.fib d ≠ 2 := by {
      rw [Nat.mod_eq_of_lt h1lt]
      exact (Nat.succ_ne_self 1).symm
    }
    have hcases : ∀ x ∈ T, x ≤ 2 → x ∈ SingleExceptModSet (Nat.fib d) 1 := by {
      intro x hx hle
      match x, hx, hle with
      | 0, _, _ => exact Or.inr (Nat.zero_mod (Nat.fib d))
      | 1, _, _ => exact Or.inl rfl
      | 2, h2x, _ => exact False.elim (h2 h2x)
      | n + 3, _, hge =>
        exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 n) hge))
    }
    refine vanEck_not_eventually_singleExceptMod (Nat.fib d) 1 hM3 h1mod ⟨N_0, fun m hm => ?_⟩
    rcases hT (h_in m hm) with hle | hdvd
    · exact hcases _ (h_in m hm) hle
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hdvd)
}

/-- **Layer-3 Fibonacci Stride Refutation Hub (`d ≥ 5`)**: packages unconditional refutations of
`b03_f1_fibStrideSet d` and its `(1, 1)`-Lucas form, escape witnesses, and `F_d`-sublattices. -/
theorem b03_f3_fibStride_master_hub (d : ℕ) (hd : 5 ≤ d) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) ∧
      ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = b03_f2_lucasU 1 1 (d * k)) ∧
      (∀ N_0, ∃ m > N_0,
        2 < vanEckNthTerm m ∧ ∀ k, vanEckNthTerm m ≠ Nat.fib (d * k)) ∧
      (∀ T, T ⊆ FibonacciSet → T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T)) ∧
      (∀ T, T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} →
        (∀ N_0, (∀ m > N_0, vanEckNthTerm m ∈ T) → InfiniteTwos) ∧
          (2 ∉ T → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T))) := by {
  have hbr := b03_f3_fibStride_lucasU_bridge d hd
  have href := b03_f3_fibStride_not_eventually_in d hd
  refine ⟨href, ?_, ?_, ?_, ?_⟩
  · rintro ⟨N_0, h_in⟩
    refine href ⟨N_0, fun m hm => ?_⟩
    rw [hbr.2.1]
    exact h_in m hm
  · intro N_0
    rcases b03_f3_vanEck_infinitely_outside_fibStride d N_0 hd with ⟨m, hm, hout⟩
    refine ⟨m, hm, Nat.lt_of_not_ge (fun hle => hout (Or.inl hle)), ?_⟩
    intro k hk
    exact hout (Or.inr ⟨k, hk⟩)
  · exact fun T hTf hTd => b03_f3_fibSet_div_sublattice_refuted d T hd hTf hTd
  · exact fun T hTd => b03_f3_fib_div_unconditional_dichotomy d T hd hTd
}
