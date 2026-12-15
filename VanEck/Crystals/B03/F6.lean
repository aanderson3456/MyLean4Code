/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F6: Universal Cover-Free `ModOneTwoSet M` (`M ≥ 5`), All-Prime Escapes,
and Unified Fibonacci / Pell / Jacobsthal / Generalized-Lucas Divisibility-Palette Exclusion.
-/
import Crystals.B03.F3
import Crystals.B03.F4
import Crystals.B03.F5

/-! ## Section 1: Universal Cover-Free Common-Divisor Refutation & All-Prime Escapes -/

/-- Exact identification of the divisibility hull `{x | x ≤ 2 ∨ M ∣ x}` with `ModOneTwoSet M`. -/
theorem b03_f6_divHull_eq_modOneTwoSet (M : ℕ) :
    {x : ℕ | x ≤ 2 ∨ M ∣ x} = ModOneTwoSet M := by {
  ext x
  exact ⟨fun h => h.imp_right Nat.mod_eq_zero_of_dvd,
    fun h => h.imp_right Nat.dvd_of_mod_eq_zero⟩
}

/-- Every prime `p` other than `2` and `3` satisfies `5 ≤ p`. -/
lemma b03_f6_prime_ge_five_of_ne_two_three (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    5 ≤ p := by {
  match p, hp, h2, h3 with
  | 0, hp, _, _ => exact False.elim (Nat.not_prime_zero hp)
  | 1, hp, _, _ => exact False.elim (Nat.not_prime_one hp)
  | 2, _, h2, _ => exact False.elim (h2 rfl)
  | 3, _, _, h3 => exact False.elim (h3 rfl)
  | 4, hp, _, _ =>
    rcases hp.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h | h
    · exact False.elim (Nat.succ_ne_self 1 h)
    · exact False.elim (Nat.not_succ_le_self 2 (le_trans (Nat.le_succ 3) (le_of_eq h.symm)))
  | n + 5, _, _, _ => exact Nat.le_add_left 5 n
}

/-- **Universal Cover-Free Common-Divisor Refutation**: for any set `T : Set ℕ` (with zero
sparsity or cover hypothesis), if `∃ M ≥ 5, ∀ x ∈ T, x ≤ 2 ∨ M ∣ x`, then `vanEckNthTerm` cannot
eventually remain in `T` and escapes `T` infinitely often. -/
theorem b03_f6_universal_common_divisor_refuted (T : Set ℕ)
    (hT : ∃ M ≥ 5, ∀ x ∈ T, x ≤ 2 ∨ M ∣ x) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧
      ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ T := by {
  rcases hT with ⟨M, hM, hdiv⟩
  have hnot : ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) := by {
    rintro ⟨N_0, htail⟩
    refine b03_f5_modOneTwoSet_impossible M hM ⟨N_0, fun m hm => ?_⟩
    rw [← b03_f6_divHull_eq_modOneTwoSet M]
    exact hdiv (vanEckNthTerm m) (htail m hm)
  }
  refine ⟨hnot, fun N_0 => by_contra (fun h => hnot ⟨N_0, fun m hm =>
    by_contra (fun hnm => h ⟨m, hm, hnm⟩)⟩)⟩
}

/-- **All-Modulus (`M ≥ 5`) and All-Prime (`p ≥ 5`) Infinitely-Often Escapes**: for every modulus
`M ≥ 5`, every prime `p ≥ 5` (and every prime `p ∉ {2, 3}`), and every `N_0`, there exists
`m > N_0` with `2 < vanEckNthTerm m` and `¬ (M ∣ vanEckNthTerm m)` (coprime to `p`). -/
theorem b03_f6_all_mod_ge_five_and_prime_escapes :
    (∀ M, 5 ≤ M → ∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (M ∣ vanEckNthTerm m)) ∧
      (∀ p, Nat.Prime p → 5 ≤ p → ∀ N_0,
        ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (p ∣ vanEckNthTerm m) ∧
          Nat.Coprime p (vanEckNthTerm m)) ∧
      (∀ p, Nat.Prime p → p ≠ 2 → p ≠ 3 → ∀ N_0,
        ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (p ∣ vanEckNthTerm m)) := by {
  have hmod : ∀ M, 5 ≤ M → ∀ N_0,
      ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (M ∣ vanEckNthTerm m) := by {
    intro M hM N_0
    rcases (b03_f6_universal_common_divisor_refuted {x | x ≤ 2 ∨ M ∣ x}
      ⟨M, hM, fun _ hx => hx⟩).2 N_0 with ⟨m, hm, hout⟩
    exact ⟨m, hm, Nat.lt_of_not_ge (fun hle => hout (Or.inl hle)), fun hdvd => hout (Or.inr hdvd)⟩
  }
  refine ⟨hmod, ?_, ?_⟩
  · intro p hp hp5 N_0
    rcases hmod p hp5 N_0 with ⟨m, hm, hgt, hndvd⟩
    exact ⟨m, hm, hgt, hndvd, hp.coprime_iff_not_dvd.mpr hndvd⟩
  · intro p hp h2 h3 N_0
    exact hmod p (b03_f6_prime_ge_five_of_ne_two_three p hp h2 h3) N_0
}

/-! ## Section 2: Unified Fibonacci, Pell, Jacobsthal & Generalized-Lucas Refutation Hub -/

/-- **Cover-Free Generalized Lucas Regime Refutation**: across all four modulus-`5` Lucas regimes
(Fibonacci `d ≥ 5`, Pell `d ≥ 3`, Jacobsthal `d ≥ 4`, and `5 ≤ a, 2 ≤ d`), every divisibility
palette `T ⊆ {x | x ≤ 2 ∨ U_d(a, b) ∣ x}` is refuted without sparsity, alongside stride escapes
and `IsVanEckFrom g 0` uniqueness. -/
theorem b03_f6_lucas_regime_div_hull_refuted (a b d : ℕ)
    (h : (1 ≤ a ∧ 1 ≤ b ∧ 5 ≤ d) ∨ (2 ≤ a ∧ 1 ≤ b ∧ 3 ≤ d) ∨
      (1 ≤ a ∧ 2 ≤ b ∧ 4 ≤ d) ∨ (5 ≤ a ∧ 2 ≤ d)) :
    5 ≤ b03_f2_lucasU a b d ∧
      (∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU a b d ∣ x} →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ T) ∧
      (∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (b03_f2_lucasU a b d ∣ vanEckNthTerm m)) ∧
      (∀ g : ℕ → ℕ, g 0 = 0 → IsVanEckFrom g 0 →
        ¬ (∃ N_0, ∀ m > N_0, g m ∈ b03_f4_lucasStrideSet a b d)) := by {
  have h5 : 5 ≤ b03_f2_lucasU a b d := b03_f4_lucasU_ge_five_criteria a b d h
  refine ⟨h5, ?_, b03_f6_all_mod_ge_five_and_prime_escapes.1 _ h5,
    (b03_f4_lucasStride_refuted a b d h5).2.2⟩
  intro T hT
  exact b03_f6_universal_common_divisor_refuted T ⟨b03_f2_lucasU a b d, h5, fun _ hx => hT hx⟩
}

/-- **Layer-3 Unified Divisibility-Palette Exclusion Hub**: fuses `F3` (Fibonacci `d ≥ 5`),
`F4` (Pell `d ≥ 3`, Jacobsthal `d ≥ 4`, general `5 ≤ U_d(a, b)`), and `F5` (cover-free arbitrary
`T ⊆ {x | x ≤ 2 ∨ U_d(a, b) ∣ x}`) with all-modulus `M ≥ 5` and all-prime `p ≥ 5` escapes. -/
theorem b03_f6_unified_fib_pell_jacobsthal_lucas_refutation :
    (∀ T : Set ℕ, (∃ M ≥ 5, ∀ x ∈ T, x ≤ 2 ∨ M ∣ x) →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ T) ∧
      (∀ M, 5 ≤ M → ∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (M ∣ vanEckNthTerm m)) ∧
      (∀ p, Nat.Prime p → 5 ≤ p → ∀ N_0,
        ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (p ∣ vanEckNthTerm m)) ∧
      (∀ d, 5 ≤ d →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) ∧
          (∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ∀ k, vanEckNthTerm m ≠ Nat.fib (d * k)) ∧
          (∀ T, T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T))) ∧
      (∀ d, 3 ≤ d →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 2 1 d) ∧
          (∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU 2 1 d ∣ x} →
            ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T))) ∧
      (∀ d, 4 ≤ d →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 1 2 d) ∧
          (∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU 1 2 d ∣ x} →
            ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T))) ∧
      (∀ a b d, 5 ≤ b03_f2_lucasU a b d →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d) ∧
          (∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU a b d ∣ x} →
            ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧
              ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ T)) := by {
  have hesc := b03_f6_all_mod_ge_five_and_prime_escapes
  have hcor := b03_f4_pell_jacobsthal_fib_corollaries
  refine ⟨b03_f6_universal_common_divisor_refuted, hesc.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hp5 N_0
    rcases hesc.2.1 p hp hp5 N_0 with ⟨m, hm, hgt, hndvd, _⟩
    exact ⟨m, hm, hgt, hndvd⟩
  · intro d hd
    have hf3 := b03_f3_fibStride_master_hub d hd
    have hbr := b03_f3_fibStride_lucasU_bridge d hd
    refine ⟨hf3.1, hf3.2.2.1, fun T hTd => ?_⟩
    rw [← b03_f2_lucasU_one_one_eq_fib d] at hTd
    exact (b03_f5_extended_div_hull_refuted 1 1 d hbr.1).1 T hTd
  · intro d hd
    exact ⟨hcor.1 d hd,
      fun T hT => ((b03_f6_lucas_regime_div_hull_refuted 2 1 d
        (Or.inr (Or.inl ⟨le_rfl, le_rfl, hd⟩))).2.1 T hT).1⟩
  · intro d hd
    exact ⟨hcor.2.1 d hd,
      fun T hT => ((b03_f6_lucas_regime_div_hull_refuted 1 2 d
        (Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl, hd⟩)))).2.1 T hT).1⟩
  · intro a b d h5
    refine ⟨(b03_f4_lucasStride_refuted a b d h5).1, fun T hT => ?_⟩
    exact ⟨(b03_f5_extended_div_hull_refuted a b d h5).1 T hT,
      (b03_f6_universal_common_divisor_refuted T ⟨b03_f2_lucasU a b d, h5, fun _ hx => hT hx⟩).2⟩
}
