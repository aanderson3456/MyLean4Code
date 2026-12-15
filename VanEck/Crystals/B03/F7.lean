/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F7: Common-Divisor Lucas Unions, Finite Multi-Modulus Escapes,
and Layer-4 `O(log X)` Hull & Modular Escape Synthesis (`F3, F4, F5 → F7`). -/
import Crystals.B03.F3
import Crystals.B03.F4
import Crystals.B03.F5

/-! ## Section 1: Common-Divisor Lucas Strides & Finite-Union Modular Escapes -/

/-- If `g ∣ d`, the stride-`d` Lucas palette embeds into `ModOneTwoSet (U_g(a, b))`. -/
lemma b03_f7_lucasStride_dvd_sub_modOneTwoSet (a b g d : ℕ) (hdvd : g ∣ d) :
    b03_f4_lucasStrideSet a b d ⊆ ModOneTwoSet (b03_f2_lucasU a b g) := by {
  rcases hdvd with ⟨q, rfl⟩
  intro x hx
  rcases b03_f4_lucasStrideSet_sub_modOneTwoSet a b (g * q) hx with hle | hmod
  · exact Or.inl hle
  · exact Or.inr (Nat.mod_eq_zero_of_dvd
      (dvd_trans (b03_f2_lucasU_mul_dvd a b g q) (Nat.dvd_of_mod_eq_zero hmod)))
}

/-- Every `S ⊆ ModOneTwoSet M` (`5 ≤ M`) admits no tail of `vanEckNthTerm` & escapes i.o. -/
theorem b03_f7_subset_modOneTwoSet_refuted (M : ℕ) (S : Set ℕ) (hM : 5 ≤ M)
    (hS : S ⊆ ModOneTwoSet M) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ S) ∧
      (∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ S) := by {
  have hnot : ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ S) := fun ⟨N_0, htail⟩ =>
    b03_f5_modOneTwoSet_impossible M hM ⟨N_0, fun m hm => hS (htail m hm)⟩
  refine ⟨hnot, fun N_0 => ?_⟩
  by_contra hno
  exact hnot ⟨N_0, fun m hm => by_contra (fun hout => hno ⟨m, hm, hout⟩)⟩
}

/-- **GCD-Strided Lucas Union Refutation**: if `5 ≤ U_{gcd(d₁, d₂)}(a, b)`, the union of the
`d₁`- and `d₂`-stride Lucas palettes embeds in `ModOneTwoSet (U_{gcd(d₁, d₂)}(a, b))` and is
escaped infinitely often by `vanEckNthTerm`. -/
theorem b03_f7_lucas_gcd_stride_union_refuted (a b d₁ d₂ : ℕ)
    (h5 : 5 ≤ b03_f2_lucasU a b (Nat.gcd d₁ d₂)) :
    b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂ ⊆
        ModOneTwoSet (b03_f2_lucasU a b (Nat.gcd d₁ d₂)) ∧
      ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) ∧
      (∀ N_0, ∃ m > N_0,
        vanEckNthTerm m ∉ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) := by {
  have hsub := Set.union_subset
    (b03_f7_lucasStride_dvd_sub_modOneTwoSet a b (Nat.gcd d₁ d₂) d₁ (Nat.gcd_dvd_left d₁ d₂))
    (b03_f7_lucasStride_dvd_sub_modOneTwoSet a b (Nat.gcd d₁ d₂) d₂ (Nat.gcd_dvd_right d₁ d₂))
  have href := b03_f7_subset_modOneTwoSet_refuted (b03_f2_lucasU a b (Nat.gcd d₁ d₂))
    (b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) h5 hsub
  exact ⟨hsub, href.1, href.2⟩
}

/-- **Finite Common-Divisor Union Refutation**: for any `ι : Finset ℕ`, `M ≥ 5`, and family
`T : ℕ → Set ℕ` with `∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ M ∣ x`, `vanEckNthTerm` escapes
`⋃ i ∈ ι, T i` infinitely often. -/
theorem b03_f7_finite_common_div_union_refuted (ι : Finset ℕ) (T : ℕ → Set ℕ) (M : ℕ)
    (hM : 5 ≤ M) (hT : ∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ M ∣ x) :
    (⋃ i ∈ ι, T i) ⊆ ModOneTwoSet M ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ⋃ i ∈ ι, T i) ∧
      (∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ ⋃ i ∈ ι, T i) := by {
  have hsub : (⋃ i ∈ ι, T i) ⊆ ModOneTwoSet M := by {
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact (hT i hi x hxi).imp_right Nat.mod_eq_zero_of_dvd
  }
  have href := b03_f7_subset_modOneTwoSet_refuted M (⋃ i ∈ ι, T i) hM hsub
  exact ⟨hsub, href.1, href.2⟩
}

/-! ## Section 2: Finite Lucas-Stride `O(log X)` Hulls & Layer-4 Convergence Hub -/

/-- **Finite Common-Stride Lucas Union & Uniform `O(log X)` Cover**: if `5 ≤ U_g(a, b)` and
`∀ d ∈ D, g ∣ d`, then `⋃ d ∈ D, b03_f4_lucasStrideSet a b d` is escaped infinitely often,
admits the uniform `≤ 2 * K + 7` cover `b03_f5_lucasFinset`, and covers Fibonacci unions. -/
theorem b03_f7_finite_lucas_stride_union_log_hull (a b g : ℕ) (D : Finset ℕ)
    (h5 : 5 ≤ b03_f2_lucasU a b g) (hdvd : ∀ d ∈ D, g ∣ d) :
    (⋃ d ∈ D, b03_f4_lucasStrideSet a b d) ⊆ ModOneTwoSet (b03_f2_lucasU a b g) ∧
      (∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d) ∧
      (1 ≤ a → 1 ≤ b → ∀ K,
        (∀ x ∈ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d, x ≤ 2 ^ K → x ∈ b03_f5_lucasFinset a b K) ∧
          (b03_f5_lucasFinset a b K).card ≤ 2 * K + 7) ∧
      (5 ≤ g → ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ ⋃ d ∈ D, b03_f1_fibStrideSet d) := by {
  have hfin := b03_f7_finite_common_div_union_refuted D (b03_f4_lucasStrideSet a b)
    (b03_f2_lucasU a b g) h5 (fun d hd x hx =>
      (b03_f7_lucasStride_dvd_sub_modOneTwoSet a b g d (hdvd d hd) hx).imp_right
        Nat.dvd_of_mod_eq_zero)
  refine ⟨hfin.1, hfin.2.2, ?_, ?_⟩
  · intro ha hb K
    have hcov := b03_f5_lucasFinset_card_le a b K ha hb
    refine ⟨fun x hx hle => ?_, hcov.2.2⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨d, _, hxd⟩
    rcases hxd with hx2 | ⟨k, rfl⟩
    · exact hcov.2.1 x hx2
    · exact hcov.1 (d * k) hle
  · intro hg
    refine (b03_f7_finite_common_div_union_refuted D b03_f1_fibStrideSet (b03_f2_lucasU 1 1 g)
      (b03_f3_fibStride_lucasU_bridge g hg).1 (fun d hd x hx => ?_)).2.2
    have hmem : x ∈ b03_f4_lucasStrideSet 1 1 d :=
      hx.imp_right (fun ⟨k, hk⟩ => ⟨k, hk.trans (b03_f2_lucasU_one_one_eq_fib (d * k)).symm⟩)
    exact (b03_f7_lucasStride_dvd_sub_modOneTwoSet 1 1 g d (hdvd d hd) hmem).imp_right
      Nat.dvd_of_mod_eq_zero
}

/-- **Layer-4 Convergence Hub (`F3, F4, F5 → F7`)**: unites `F3` (`F_d`-divisibility dichotomy),
`F4` (`lucasStride_refuted`, `pell_jacobsthal_fib`), `F5` (`≤ 2K+7` cover, `ModOneTwoSet M`), and
`F7` (GCD & finite common-divisor Lucas union escapes). -/
theorem b03_f7_lucas_log_hull_and_mod_escape_bundle :
    (∀ d T, 5 ≤ d → T ⊆ {x | x ≤ 2 ∨ Nat.fib d ∣ x} →
      (∀ N_0, (∀ m > N_0, vanEckNthTerm m ∈ T) → InfiniteTwos) ∧
        (2 ∉ T → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T))) ∧
    (∀ a b d, 5 ≤ b03_f2_lucasU a b d →
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d) ∧
      (∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ b03_f4_lucasStrideSet a b d) ∧
      (∀ g : ℕ → ℕ, g 0 = 0 → IsVanEckFrom g 0 →
        ¬ (∃ N_0, ∀ m > N_0, g m ∈ b03_f4_lucasStrideSet a b d))) ∧
    ((∀ d, 3 ≤ d → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 2 1 d) ∧
      (∀ d, 4 ≤ d → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 1 2 d) ∧
      (∀ d, 5 ≤ d → b03_f4_lucasStrideSet 1 1 d = b03_f1_fibStrideSet d ∧
        ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) ∧
      (∀ a b d, 5 ≤ a → 2 ≤ d →
        ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d)) ∧
    (∀ a b K, 1 ≤ a → 1 ≤ b →
      (∀ n, b03_f2_lucasU a b n ≤ 2 ^ K → b03_f2_lucasU a b n ∈ b03_f5_lucasFinset a b K) ∧
        (∀ x, x ≤ 2 → x ∈ b03_f5_lucasFinset a b K) ∧
        (b03_f5_lucasFinset a b K).card ≤ 2 * K + 7) ∧
    (∀ M, 5 ≤ M → ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M)) ∧
    (∀ a b d₁ d₂, 5 ≤ b03_f2_lucasU a b (Nat.gcd d₁ d₂) →
      b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂ ⊆
        ModOneTwoSet (b03_f2_lucasU a b (Nat.gcd d₁ d₂)) ∧
      ∀ N_0, ∃ m > N_0,
        vanEckNthTerm m ∉ b03_f4_lucasStrideSet a b d₁ ∪ b03_f4_lucasStrideSet a b d₂) ∧
    (∀ (ι : Finset ℕ) (T : ℕ → Set ℕ) (M : ℕ), 5 ≤ M →
      (∀ i ∈ ι, ∀ x ∈ T i, x ≤ 2 ∨ M ∣ x) →
      ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ ⋃ i ∈ ι, T i) ∧
    (∀ a b g (D : Finset ℕ), 5 ≤ b03_f2_lucasU a b g → (∀ d ∈ D, g ∣ d) →
      ∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ ⋃ d ∈ D, b03_f4_lucasStrideSet a b d) := by {
  refine ⟨b03_f3_fib_div_unconditional_dichotomy, b03_f4_lucasStride_refuted,
    b03_f4_pell_jacobsthal_fib_corollaries, b03_f5_lucasFinset_card_le,
    b03_f5_modOneTwoSet_impossible, fun a b d₁ d₂ h5 => ?_,
    fun ι T M hM hT => (b03_f7_finite_common_div_union_refuted ι T M hM hT).2.2,
    fun a b g D h5 hdvd => (b03_f7_finite_lucas_stride_union_log_hull a b g D h5 hdvd).2.1⟩
  have hgcd := b03_f7_lucas_gcd_stride_union_refuted a b d₁ d₂ h5
  exact ⟨hgcd.1, hgcd.2.2⟩
}
