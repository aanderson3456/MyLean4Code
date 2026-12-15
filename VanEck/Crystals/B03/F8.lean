/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F8 (Apex Crown): Universal Cover-Free Divisibility-Palette &
Generalized Lucas-Stride Exclusion Crown (`F6, F7 → F8`). -/
import Crystals.B03.F6
import Crystals.B03.F7

/-! ## Section 1: Cross-Synthesis Bridges (`F6` × `F7`) -/

/-- **Simultaneous Arithmetic Escape**: for `5 ≤ M` and `S ⊆ ModOneTwoSet M`, `vanEckNthTerm`
infinitely often exceeds `2`, avoids `M`-multiples, and escapes `S` simultaneously. -/
lemma b03_f8_mod_escape_outside_subset (M : ℕ) (S : Set ℕ) (hM : 5 ≤ M)
    (hS : S ⊆ ModOneTwoSet M) (N_0 : ℕ) :
    ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (M ∣ vanEckNthTerm m) ∧ vanEckNthTerm m ∉ S := by {
  rcases b03_f6_all_mod_ge_five_and_prime_escapes.1 M hM N_0 with ⟨m, hm, hgt, hndvd⟩
  exact ⟨m, hm, hgt, hndvd, fun hmem =>
    ((Set.ext_iff.mp (b03_f6_divHull_eq_modOneTwoSet M) _).mpr (hS hmem)).elim
      (Nat.not_le_of_lt hgt) hndvd⟩
}

/-- **Prime `p ∉ {2, 3}` Coprime Finite-Union Escape**: fuses `F6`'s prime threshold with `F7`'s
finite common-divisor union refutation into simultaneous `Nat.Coprime p` escape witnesses. -/
theorem b03_f8_prime_ne_two_three_coprime_union_escape (p : ℕ) (ι : Finset ℕ) (T : ℕ → Set ℕ)
    (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) (hT : ∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ p ∣ x) :
    5 ≤ p ∧ (⋃ i ∈ ι, T i) ⊆ ModOneTwoSet p ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ i ∈ ι, T i) ∧
      ∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (p ∣ vanEckNthTerm m) ∧
        Nat.Coprime p (vanEckNthTerm m) ∧ vanEckNthTerm m ∉ ⋃ i ∈ ι, T i := by {
  have hp5 : 5 ≤ p := b03_f6_prime_ge_five_of_ne_two_three p hp h2 h3
  have hun := b03_f7_finite_common_div_union_refuted ι T p hp5 hT
  refine ⟨hp5, hun.1, hun.2.1, fun N_0 => ?_⟩
  rcases b03_f8_mod_escape_outside_subset p _ hp5 hun.1 N_0 with ⟨m, hm, hgt, hndvd, hout⟩
  exact ⟨m, hm, hgt, hndvd, hp.coprime_iff_not_dvd.mpr hndvd, hout⟩
}

/-- **Four-Regime Finite & GCD Lucas-Stride Union Exclusion**: lifts `F6`'s four modulus-`5`
regimes to `F7`'s finite common-stride & GCD Lucas unions with uniform `≤ 2 * K + 7` hulls. -/
theorem b03_f8_lucas_regime_union_and_gcd_exclusion (a b g : ℕ) (D : Finset ℕ)
    (h : (1 ≤ a ∧ 1 ≤ b ∧ 5 ≤ g) ∨ (2 ≤ a ∧ 1 ≤ b ∧ 3 ≤ g) ∨
      (1 ≤ a ∧ 2 ≤ b ∧ 4 ≤ g) ∨ (5 ≤ a ∧ 2 ≤ g)) (hdvd : ∀ d ∈ D, g ∣ d) :
    5 ≤ b03_f2_lucasU a b g ∧
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d) ∧
    (∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (b03_f2_lucasU a b g ∣ vanEckNthTerm m) ∧
      vanEckNthTerm m ∉ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d) ∧
    (1 ≤ a → 1 ≤ b → ∀ K,
      (∀ x ∈ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d, x ≤ 2 ^ K → x ∈ b03_f5_lucasFinset a b K) ∧
      (b03_f5_lucasFinset a b K).card ≤ 2 * K + 7) ∧
    (∀ d₁ d₂, g = Nat.gcd d₁ d₂ →
      ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) ∧
      ∀ N_0, ∃ m > N_0,
        vanEckNthTerm m ∉ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) := by {
  have h5 : 5 ≤ b03_f2_lucasU a b g := (b03_f6_lucas_regime_div_hull_refuted a b g h).1
  have hfin := b03_f7_finite_lucas_stride_union_log_hull a b g D h5 hdvd
  refine ⟨h5, (b03_f7_subset_modOneTwoSet_refuted _ _ h5 hfin.1).1,
    b03_f8_mod_escape_outside_subset _ _ h5 hfin.1, hfin.2.2.1, fun d₁ d₂ hg =>
      let hgcd := b03_f7_lucas_gcd_stride_union_refuted a b d₁ d₂ (hg ▸ h5)
      ⟨hgcd.2.1, hgcd.2.2⟩⟩
}

/-! ## Section 2: Apex Convergence Theorems & Branch-3 Divisibility-Palette Crown -/

/-- **Universal Divisibility & Finite-Union Exclusion (`F6, F7 → F8`)**: unites `F6`'s cover-free
single-set refutation, `F7`'s finite common-divisor union, and `p ∉ {2, 3}` coprime escapes. -/
theorem b03_f8_universal_divisibility_and_union_exclusion :
    (∀ T : Set ℕ, (∃ M ≥ 5, ∀ x ∈ T, x ≤ 2 ∨ M ∣ x) →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ T) ∧
    (∀ (ι : Finset ℕ) (T : ℕ → Set ℕ) (M : ℕ), 5 ≤ M → (∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ M ∣ x) →
      (⋃ i ∈ ι, T i) ⊆ ModOneTwoSet M ∧ ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ i ∈ ι, T i) ∧
      ∀ N_0, ∃ m > N_0, 2 < vanEckNthTerm m ∧ ¬ (M ∣ vanEckNthTerm m) ∧
        vanEckNthTerm m ∉ ⋃ i ∈ ι, T i) ∧
    (∀ p, Nat.Prime p → p ≠ 2 → p ≠ 3 → ∀ N_0, ∃ m > N_0,
      2 < vanEckNthTerm m ∧ ¬ (p ∣ vanEckNthTerm m) ∧ Nat.Coprime p (vanEckNthTerm m)) ∧
    (∀ p (ι : Finset ℕ) (T : ℕ → Set ℕ), Nat.Prime p → p ≠ 2 → p ≠ 3 →
      (∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ p ∣ x) →
      ∀ N_0, ∃ m > N_0, Nat.Coprime p (vanEckNthTerm m) ∧ vanEckNthTerm m ∉ ⋃ i ∈ ι, T i) := by {
  refine ⟨b03_f6_universal_common_divisor_refuted, fun ι T M hM hT => ?_,
    fun p hp h2 h3 N_0 => b03_f6_all_mod_ge_five_and_prime_escapes.2.1 p hp
      (b03_f6_prime_ge_five_of_ne_two_three p hp h2 h3) N_0, fun p ι T hp h2 h3 hT N_0 => ?_⟩
  · have hun := b03_f7_finite_common_div_union_refuted ι T M hM hT
    exact ⟨hun.1, hun.2.1, b03_f8_mod_escape_outside_subset M (⋃ i ∈ ι, T i) hM hun.1⟩
  · rcases (b03_f8_prime_ne_two_three_coprime_union_escape p ι T hp h2 h3 hT).2.2.2 N_0
      with ⟨m, hm, _, _, hcop, hout⟩
    exact ⟨m, hm, hcop, hout⟩
}

/-- **Four-Regime Lucas, GCD-Union & `O(log X)` Hull Exclusion (`F6, F7 → F8`)**: unites `F6`'s
4-regime exclusions with `F7`'s GCD-common/finite Lucas stride unions & `≤ 2 * K + 7` cover. -/
theorem b03_f8_lucas_and_gcd_union_log_hull_exclusion :
    (∀ d, 5 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) ∧
      ∀ T, T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T)) ∧
    (∀ d, 3 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 2 1 d) ∧
      ∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU 2 1 d ∣ x} → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T)) ∧
    (∀ d, 4 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 1 2 d) ∧
      ∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU 1 2 d ∣ x} → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T)) ∧
    (∀ a b d, 5 ≤ a → 2 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d) ∧
      ∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU a b d ∣ x} → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T)) ∧
    (∀ a b d₁ d₂, 5 ≤ b03_f2_lucasU a b (Nat.gcd d₁ d₂) →
      ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) ∧
      ∀ N_0, ∃ m > N_0,
        vanEckNthTerm m ∉ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) ∧
    (∀ a b g (D : Finset ℕ), 5 ≤ b03_f2_lucasU a b g → (∀ d ∈ D, g ∣ d) →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d) ∧
      (1 ≤ a → 1 ≤ b → ∀ K,
        (∀ x ∈ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d, x ≤ 2 ^ K → x ∈ b03_f5_lucasFinset a b K) ∧
        (b03_f5_lucasFinset a b K).card ≤ 2 * K + 7) ∧
      (5 ≤ g → ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ ⋃ d ∈ D, b03_f1_fibStrideSet d)) := by {
  have hf6 := b03_f6_unified_fib_pell_jacobsthal_lucas_refutation
  refine ⟨fun d hd => ⟨(hf6.2.2.2.1 d hd).1, (hf6.2.2.2.1 d hd).2.2⟩, hf6.2.2.2.2.1,
    hf6.2.2.2.2.2.1, fun a b d ha hd => ?_, fun a b d₁ d₂ h5 => ?_, fun a b g D h5 hdvd => ?_⟩
  · have hreg := b03_f6_lucas_regime_div_hull_refuted a b d (Or.inr (Or.inr (Or.inr ⟨ha, hd⟩)))
    exact ⟨(hf6.2.2.2.2.2.2 a b d hreg.1).1, fun T hT => (hreg.2.1 T hT).1⟩
  · have hgcd := b03_f7_lucas_gcd_stride_union_refuted a b d₁ d₂ h5
    exact ⟨hgcd.2.1, hgcd.2.2⟩
  · have hfin := b03_f7_finite_lucas_stride_union_log_hull a b g D h5 hdvd
    exact ⟨(b03_f7_subset_modOneTwoSet_refuted _ _ h5 hfin.1).1, hfin.2.2.1, hfin.2.2.2⟩
}

/-- **Branch-3 Apex Crown**: unites `ModOneTwoSet M` (`M ≥ 5`), prime `p ≥ 5` escapes,
Lucas/Fibonacci/Pell/Jacobsthal stride & finite-union exclusions, and `F_d` `InfiniteTwos`. -/
theorem b03_f8_crown_divisibility_palettes :
    (∀ M, 5 ≤ M → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M)) ∧
    (∀ T : Set ℕ, (∃ M ≥ 5, ∀ x ∈ T, x ≤ 2 ∨ M ∣ x) →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ T) ∧
    (∀ (ι : Finset ℕ) (T : ℕ → Set ℕ) (M : ℕ), 5 ≤ M → (∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ M ∣ x) →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ i ∈ ι, T i)) ∧
    (∀ p, Nat.Prime p → 5 ≤ p → ∀ N_0, ∃ m > N_0,
      2 < vanEckNthTerm m ∧ ¬ (p ∣ vanEckNthTerm m) ∧ Nat.Coprime p (vanEckNthTerm m)) ∧
    ((∀ d, 5 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d)) ∧
      (∀ d, 3 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 2 1 d)) ∧
      (∀ d, 4 ≤ d → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 1 2 d)) ∧
      (∀ a b d, 5 ≤ b03_f2_lucasU a b d →
        ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d))) ∧
    (∀ a b g (D : Finset ℕ), ((1 ≤ a ∧ 1 ≤ b ∧ 5 ≤ g) ∨ (2 ≤ a ∧ 1 ≤ b ∧ 3 ≤ g) ∨
      (1 ≤ a ∧ 2 ≤ b ∧ 4 ≤ g) ∨ (5 ≤ a ∧ 2 ≤ g)) → (∀ d ∈ D, g ∣ d) →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d)) ∧
    (∀ d T, 5 ≤ d → T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} →
      (∀ N_0, (∀ m > N_0, vanEckNthTerm m ∈ T) → InfiniteTwos) ∧
      (2 ∉ T → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T))) := by {
  have hu := b03_f8_universal_divisibility_and_union_exclusion
  have hl := b03_f8_lucas_and_gcd_union_log_hull_exclusion
  have hf7 := b03_f7_lucas_log_hull_and_mod_escape_bundle
  refine ⟨hf7.2.2.2.2.1, hu.1, fun ι T M hM hT => (hu.2.1 ι T M hM hT).2.1,
    b03_f6_all_mod_ge_five_and_prime_escapes.2.1,
    ⟨fun d hd => (hl.1 d hd).1, fun d hd => (hl.2.1 d hd).1, fun d hd => (hl.2.2.1 d hd).1,
      fun a b d h5 => (hf7.2.1 a b d h5).1⟩,
    fun a b g D hreg hdvd => (b03_f8_lucas_regime_union_and_gcd_exclusion a b g D hreg hdvd).2.1,
    hf7.1⟩
}
