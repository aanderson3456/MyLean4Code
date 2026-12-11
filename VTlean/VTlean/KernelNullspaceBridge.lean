/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.PerfectUpperBridge
import VTlean.WalshIsingConservation

/-!
# KernelNullspaceBridge: Incidence Nullspace Decomposition of `PerfectUpperBridge`

This module decomposes Open Gate #2 (`PerfectUpperBridge n`) into signed incidence-kernel
orthogonality and dual row-span potential conditions:

1. `perfectUpperBridge_zero`: `PerfectUpperBridge 0` holds unconditionally (`A_mat 0 0 = 0`).
2. `algebraicSupport` & `algebraicSupport_is_PerfectCodeCandidate`: exact equivalence between
   `Nat`-valued algebraic exact covers (`is_perfect_algebraic n c`, `0 < n`) and combinatorial
   perfect codes (`is_PerfectCodeCandidate C`), yielding `PerfectUpperBridge_iff_perfectCode`.
3. `vtCode_is_PerfectCodeCandidate` & `exact_cover_shadow_conservation`: for `0 < n`, every
   perfect code `C` and `Finset.VTCode n 0` cover each shadow `y ∈ {0, 1}^{n-1}` exactly once:
   `∑_{x ∈ C} 1_{y ∈ dS(x)} = ∑_{x ∈ VT_0(n)} 1_{y ∈ dS(x)} = 1`.
4. `codeIndicator`, `signedCodeDiff`, & `vt0SignedDiff`: the signed indicator difference
   `δ = 1_C - 1_{VT_0}` lies in `ker_ℤ(A_nᵀ)` (`vt0SignedDiff_mem_kernel`) and is orthogonal
   to the entire rational row span `im_ℚ(A_n)` (`rowSpan_orthogonal_to_vt0SignedDiff`).
5. `ConstantPotentialInRowSpan_imp_PerfectUpperBridge` &
   `SubVT0RowPotential_imp_PerfectUpperBridge`: dual-potential sufficient conditions
   discharging `PerfectUpperBridge n`, alongside the exact nullspace-charge equivalence
   `NonposKernelCharge_iff_PerfectUpperBridge`.
-/

open B List.Vector Finset BigOperators

/-- At length `0`, `cumulativeDels x 0 = ∅`, so `is_perfect_algebraic 0 c` is vacuous and
`PerfectUpperBridge 0` holds unconditionally. -/
theorem perfectUpperBridge_zero : PerfectUpperBridge 0 := by
  intro c hc
  have h0 := hc List.Vector.nil
  simp [A_mat, cumulativeDels] at h0

/-- Every Varshamov-Tenengolts coset `VT_a(n)` (`0 < n`) is a perfect single-deletion code. -/
theorem vtCode_is_PerfectCodeCandidate {n : Nat} (a : Nat) (hn : 0 < n) :
    is_PerfectCodeCandidate (Finset.VTCode n a) :=
  (perfect_iff_shadowDeficit_eq_zero (Finset.VTCode n a)
    (vtCode_is_OptimalCodeCandidate n a)).mpr (shadowDeficit_vtCode_eq_zero a hn)

/-- Support finset `{x ∈ {0, 1}^n : c x = 1}` of an algebraic exact-cover vector `c`. -/
def algebraicSupport {n : Nat} (c : List.Vector B n → Nat) : Finset (List.Vector B n) :=
  Finset.univ.filter (fun x => c x = 1)

/-- For `0 < n`, an algebraic exact-cover vector `c` equals the `{0, 1}` indicator of
`algebraicSupport c`. -/
lemma apply_eq_ite_algebraicSupport {n : Nat} {c : List.Vector B n → Nat}
    (hn : 0 < n) (hc : is_perfect_algebraic n c) (x : List.Vector B n) :
    c x = if x ∈ algebraicSupport c then 1 else 0 := by
  have hle := perfect_algebraic_boolean hn hc x
  unfold algebraicSupport
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

/-- For `0 < n`, the total weight `∑ x, c x` of an algebraic exact cover equals the
cardinality of `algebraicSupport c`. -/
lemma sum_eq_card_algebraicSupport {n : Nat} {c : List.Vector B n → Nat}
    (hn : 0 < n) (hc : is_perfect_algebraic n c) :
    (∑ x : List.Vector B n, c x) = (algebraicSupport c).card := by
  have h_congr : (∑ x : List.Vector B n, c x) =
      ∑ x : List.Vector B n, if x ∈ algebraicSupport c then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    exact apply_eq_ite_algebraicSupport hn hc x
  rw [h_congr]
  simp only [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext x
  simp

/-- In an algebraic exact cover (`n = m + 1`), each shadow `y` has exact parent count `1`
inside `algebraicSupport c`. -/
lemma card_parents_algebraicSupport {m : Nat} {c : List.Vector B (m + 1) → Nat}
    (hc : is_perfect_algebraic (m + 1) c) (y : List.Vector B (m + 1 - 1)) :
    ((algebraicSupport c).filter (fun x => y ∈ dS x)).card = 1 := by
  have hy := hc y
  have h_term : ∀ x : List.Vector B (m + 1),
      A_mat (m + 1) (m + 1) x y * c x =
        if x ∈ algebraicSupport c ∧ y ∈ dS x then 1 else 0 := by
    intro x
    rw [apply_eq_ite_algebraicSupport (Nat.succ_pos m) hc x]
    dsimp [A_mat]
    have h_ds : cumulativeDels x (m + 1) = dS x := rfl
    rw [h_ds]
    by_cases hx : x ∈ algebraicSupport c <;> by_cases hyx : y ∈ dS x <;> simp [hx]
  rw [Finset.sum_congr rfl (fun x _ => h_term x)] at hy
  simp only [Finset.sum_boole, Nat.cast_id] at hy
  have h_filt : Finset.univ.filter (fun x => x ∈ algebraicSupport c ∧ y ∈ dS x) =
      (algebraicSupport c).filter (fun x => y ∈ dS x) := by
    ext x
    simp
  rwa [h_filt] at hy

/-- For `0 < n`, `algebraicSupport c` of any `is_perfect_algebraic n c` is a combinatorial
perfect single-deletion code (`is_PerfectCodeCandidate`). -/
theorem algebraicSupport_is_PerfectCodeCandidate {n : Nat} {c : List.Vector B n → Nat}
    (hn : 0 < n) (hc : is_perfect_algebraic n c) :
    is_PerfectCodeCandidate (algebraicSupport c) := by
  cases n with
  | zero => omega
  | succ m =>
    constructor
    · intro x₁ hx₁ x₂ hx₂ hne
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have h_sub : ({x₁, x₂} : Finset (List.Vector B (m + 1))) ⊆
          (algebraicSupport c).filter (fun x => y ∈ dS x) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx₁, hy₁⟩
        · exact Finset.mem_filter.mpr ⟨hx₂, hy₂⟩
      have h_le := Finset.card_le_card h_sub
      rw [Finset.card_pair hne, card_parents_algebraicSupport hc y] at h_le
      omega
    · apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro y _
      have h_pos : 0 < ((algebraicSupport c).filter (fun x => y ∈ dS x)).card := by
        rw [card_parents_algebraicSupport hc y]
        omega
      rcases Finset.card_pos.mp h_pos with ⟨x, hx⟩
      rcases Finset.mem_filter.mp hx with ⟨hxC, hyx⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxC, hyx⟩

/-- Exact equivalence between `PerfectUpperBridge n` and combinatorial perfect-code optimality. -/
theorem PerfectUpperBridge_iff_perfectCode {n : Nat} :
    PerfectUpperBridge n ↔
      ∀ C : Finset (List.Vector B n), is_PerfectCodeCandidate C →
        C.card ≤ (Finset.VTCode n 0).card := by
  constructor
  · intro hUpper C hC
    exact vt0_is_optimal_perfect_of_upper hUpper C hC
  · intro hPerf c hc
    cases n with
    | zero => exact perfectUpperBridge_zero c hc
    | succ m =>
      rw [sum_eq_card_algebraicSupport (Nat.succ_pos m) hc]
      exact hPerf (algebraicSupport c)
        (algebraicSupport_is_PerfectCodeCandidate (Nat.succ_pos m) hc)

/-- `{0, 1}` integer indicator `1_C(x)` of a code `C ⊆ {0, 1}^n`. -/
def codeIndicator {n : Nat} (C : Finset (List.Vector B n)) (x : List.Vector B n) : Int :=
  if x ∈ C then 1 else 0

/-- Signed indicator difference `δ_{C₁, C₂}(x) = 1_{C₁}(x) - 1_{C₂}(x) ∈ {-1, 0, 1}`. -/
def signedCodeDiff {n : Nat} (C₁ C₂ : Finset (List.Vector B n))
    (x : List.Vector B n) : Int :=
  codeIndicator C₁ x - codeIndicator C₂ x

/-- Canonical signed indicator difference `δ_C(x) = 1_C(x) - 1_{VT_0(n)}(x)` relative
to `Finset.VTCode n 0`. -/
def vt0SignedDiff {n : Nat} (C : Finset (List.Vector B n)) (x : List.Vector B n) : Int :=
  signedCodeDiff C (Finset.VTCode n 0) x

lemma sum_codeIndicator {n : Nat} (C : Finset (List.Vector B n)) :
    (∑ x : List.Vector B n, codeIndicator C x) = (C.card : Int) := by
  unfold codeIndicator
  simp only [Finset.sum_boole]
  have h_filt : Finset.univ.filter (fun x => x ∈ C) = C := by
    ext x
    simp
  rw [h_filt]

/-- The coordinate sum of `signedCodeDiff C₁ C₂` equals `|C₁| - |C₂|`. -/
theorem sum_signedCodeDiff {n : Nat} (C₁ C₂ : Finset (List.Vector B n)) :
    (∑ x : List.Vector B n, signedCodeDiff C₁ C₂ x) =
      (C₁.card : Int) - (C₂.card : Int) := by
  unfold signedCodeDiff
  rw [Finset.sum_sub_distrib, sum_codeIndicator, sum_codeIndicator]

/-- The coordinate sum of `vt0SignedDiff C` equals `|C| - |VT_0(n)|`. -/
theorem sum_vt0SignedDiff {n : Nat} (C : Finset (List.Vector B n)) :
    (∑ x : List.Vector B n, vt0SignedDiff C x) =
      (C.card : Int) - ((Finset.VTCode n 0).card : Int) :=
  sum_signedCodeDiff C (Finset.VTCode n 0)

/-- In any perfect code `C`, each shadow `y ∈ {0, 1}^{n-1}` is covered by exactly one
codeword `x ∈ C`. -/
theorem perfect_shadow_cover_count {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (y : List.Vector B (n - 1)) :
    (∑ x ∈ C, if y ∈ dS x then (1 : Int) else 0) = 1 := by
  have hc := indicator_is_perfect_algebraic hn C hC y
  cases n with
  | zero => omega
  | succ m =>
    have h_eq : (∑ x : List.Vector B (m + 1),
        A_mat (m + 1) (m + 1) x y * (if x ∈ C then 1 else 0)) =
          (C.filter (fun x => y ∈ dS x)).card := by
      have h_term : ∀ x : List.Vector B (m + 1),
          A_mat (m + 1) (m + 1) x y * (if x ∈ C then 1 else 0) =
            if x ∈ C ∧ y ∈ dS x then 1 else 0 := by
        intro x
        dsimp [A_mat]
        have h_ds : cumulativeDels x (m + 1) = dS x := rfl
        rw [h_ds]
        by_cases hx : x ∈ C <;> by_cases hyx : y ∈ dS x <;> simp [hx]
      rw [Finset.sum_congr rfl (fun x _ => h_term x)]
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp
    rw [h_eq] at hc
    simp only [Finset.sum_boole]
    exact_mod_cast hc

/-- **Exact Shadow-Conservation Identity**: for `0 < n`, any perfect code `C`, and every
shadow `y ∈ {0, 1}^{n-1}`, both `C` and `VT_0(n)` cover `y` with multiplicity `1`. -/
theorem exact_cover_shadow_conservation {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (y : List.Vector B (n - 1)) :
    (∑ x ∈ C, if y ∈ dS x then (1 : Int) else 0) = 1 ∧
      (∑ x ∈ Finset.VTCode n 0, if y ∈ dS x then (1 : Int) else 0) = 1 :=
  ⟨perfect_shadow_cover_count hn C hC y,
    perfect_shadow_cover_count hn (Finset.VTCode n 0) (vtCode_is_PerfectCodeCandidate 0 hn) y⟩

/-- Direct shadow-sum conservation equality between any perfect code `C` and `VT_0(n)`. -/
theorem exact_cover_shadow_sum_eq_vt0 {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (y : List.Vector B (n - 1)) :
    (∑ x ∈ C, if y ∈ dS x then (1 : Int) else 0) =
      ∑ x ∈ Finset.VTCode n 0, if y ∈ dS x then (1 : Int) else 0 := by
  rcases exact_cover_shadow_conservation hn C hC y with ⟨h1, h2⟩
  rw [h1, h2]

lemma sum_A_mat_mul_codeIndicator {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (y : List.Vector B (n - 1)) :
    (∑ x : List.Vector B n, (A_mat n n x y : Int) * codeIndicator C x) = 1 := by
  have hc := indicator_is_perfect_algebraic hn C hC y
  have h_cast :
      ((∑ x : List.Vector B n, A_mat n n x y * (if x ∈ C then 1 else 0) : Nat) : Int) = 1 := by
    exact_mod_cast hc
  push_cast at h_cast
  unfold codeIndicator
  convert h_cast using 2

/-- The signed difference `signedCodeDiff C₁ C₂` between any two perfect codes lies in the
integer nullspace `ker_ℤ(A_nᵀ)`. -/
theorem signedCodeDiff_mem_kernel {n : Nat} (hn : 0 < n)
    (C₁ C₂ : Finset (List.Vector B n))
    (hC₁ : is_PerfectCodeCandidate C₁) (hC₂ : is_PerfectCodeCandidate C₂)
    (y : List.Vector B (n - 1)) :
    (∑ x : List.Vector B n, (A_mat n n x y : Int) * signedCodeDiff C₁ C₂ x) = 0 := by
  have h_split :
      (∑ x : List.Vector B n, (A_mat n n x y : Int) * signedCodeDiff C₁ C₂ x) =
        (∑ x : List.Vector B n, (A_mat n n x y : Int) * codeIndicator C₁ x) -
          (∑ x : List.Vector B n, (A_mat n n x y : Int) * codeIndicator C₂ x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold signedCodeDiff
    ring
  rw [h_split, sum_A_mat_mul_codeIndicator hn C₁ hC₁ y,
    sum_A_mat_mul_codeIndicator hn C₂ hC₂ y, sub_self]

/-- `δ = 1_C - 1_{VT_0}` lies in the exact-cover incidence kernel `ker_ℤ(A_nᵀ)`. -/
theorem vt0SignedDiff_mem_kernel {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (y : List.Vector B (n - 1)) :
    (∑ x : List.Vector B n, (A_mat n n x y : Int) * vt0SignedDiff C x) = 0 :=
  signedCodeDiff_mem_kernel hn C (Finset.VTCode n 0) hC
    (vtCode_is_PerfectCodeCandidate 0 hn) y

/-- **Row-Span Orthogonality**: every vector in `im_ℚ(A_n)` (`x ↦ ∑_y A_{x,y} u(y)`) is
orthogonal to the signed indicator difference `signedCodeDiff C₁ C₂` of any two perfect codes. -/
theorem rowSpan_orthogonal_to_signedCodeDiff {n : Nat} (hn : 0 < n)
    (C₁ C₂ : Finset (List.Vector B n))
    (hC₁ : is_PerfectCodeCandidate C₁) (hC₂ : is_PerfectCodeCandidate C₂)
    (u : List.Vector B (n - 1) → Rat) :
    (∑ x : List.Vector B n,
      (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) *
        (signedCodeDiff C₁ C₂ x : Rat)) = 0 := by
  have h_mul :
      (∑ x : List.Vector B n,
        (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) *
          (signedCodeDiff C₁ C₂ x : Rat)) =
      ∑ x : List.Vector B n,
        ∑ y : List.Vector B (n - 1),
          u y * ((A_mat n n x y : Rat) * (signedCodeDiff C₁ C₂ x : Rat)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [h_mul, Finset.sum_comm]
  have h_zero : ∀ y : List.Vector B (n - 1),
      (∑ x : List.Vector B n,
        u y * ((A_mat n n x y : Rat) * (signedCodeDiff C₁ C₂ x : Rat))) = 0 := by
    intro y
    rw [← Finset.mul_sum]
    have h_ker_int := signedCodeDiff_mem_kernel hn C₁ C₂ hC₁ hC₂ y
    have h_ker_rat :
        (∑ x : List.Vector B n,
          (A_mat n n x y : Rat) * (signedCodeDiff C₁ C₂ x : Rat)) = 0 := by
      exact_mod_cast h_ker_int
    rw [h_ker_rat, mul_zero]
  simp [h_zero]

/-- Specializing row-span orthogonality to `δ = 1_C - 1_{VT_0}`. -/
theorem rowSpan_orthogonal_to_vt0SignedDiff {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (u : List.Vector B (n - 1) → Rat) :
    (∑ x : List.Vector B n,
      (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) *
        (vt0SignedDiff C x : Rat)) = 0 :=
  rowSpan_orthogonal_to_signedCodeDiff hn C (Finset.VTCode n 0) hC
    (vtCode_is_PerfectCodeCandidate 0 hn) u

/-- Dual-potential row-span condition `1_{2^n} ∈ im_ℚ(A_n)`: there exists a rational shadow
potential `u : {0, 1}^{n-1} → ℚ` whose deletion-sphere sum `(A_n u)(x)` is identically `1`. -/
def ConstantPotentialInRowSpan (n : Nat) : Prop :=
  ∃ u : List.Vector B (n - 1) → Rat,
    ∀ x : List.Vector B n,
      (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) = 1

/-- Under `ConstantPotentialInRowSpan n` (`0 < n`), every perfect code has cardinality
identically equal to `|VT_0(n)|`. -/
theorem ConstantPotentialInRowSpan_imp_perfect_card_eq_vt0 {n : Nat} (hn : 0 < n)
    (hRow : ConstantPotentialInRowSpan n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    C.card = (Finset.VTCode n 0).card := by
  rcases hRow with ⟨u, hu⟩
  have h_orth := rowSpan_orthogonal_to_vt0SignedDiff hn C hC u
  have h_simp :
      (∑ x : List.Vector B n,
        (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) *
          (vt0SignedDiff C x : Rat)) =
      ∑ x : List.Vector B n, (vt0SignedDiff C x : Rat) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hu x, one_mul]
  rw [h_simp] at h_orth
  have h_sum_int : (∑ x : List.Vector B n, vt0SignedDiff C x) = 0 := by
    exact_mod_cast h_orth
  rw [sum_vt0SignedDiff C] at h_sum_int
  omega

/-- **Sufficient Dual-Potential Theorem (`ConstantPotentialInRowSpan n → PerfectUpperBridge n`)**:
if the constant potential `1` lies in the rational row span of `A_nᵀ`, then
`PerfectUpperBridge n` holds unconditionally. -/
theorem ConstantPotentialInRowSpan_imp_PerfectUpperBridge {n : Nat}
    (hRow : ConstantPotentialInRowSpan n) : PerfectUpperBridge n := by
  rw [PerfectUpperBridge_iff_perfectCode]
  intro C hC
  cases n with
  | zero => exact vt0_is_optimal_perfect_zero C hC
  | succ m =>
    rw [ConstantPotentialInRowSpan_imp_perfect_card_eq_vt0 (Nat.succ_pos m) hRow C hC]

/-- Super-harmonic equality-dual potential condition: an unrestricted-sign shadow potential
`u : {0, 1}^{n-1} → ℚ` dominates `1` on every word (`A_n u ≥ 1`) with total shadow weight
strictly below `|VT_0(n)| + 1`. -/
def SubVT0RowPotential (n : Nat) : Prop :=
  ∃ u : List.Vector B (n - 1) → Rat,
    (∀ x : List.Vector B n,
      (1 : Rat) ≤ ∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) ∧
    (∑ y : List.Vector B (n - 1), u y) < ((Finset.VTCode n 0).card : Rat) + 1

lemma sum_A_mat_mul_rat_eq_sum_dS {m : Nat} (x : List.Vector B (m + 1))
    (u : List.Vector B (m + 1 - 1) → Rat) :
    (∑ y : List.Vector B (m + 1 - 1), (A_mat (m + 1) (m + 1) x y : Rat) * u y) =
      ∑ y ∈ dS x, u y := by
  have h_f : dS x =
      (Finset.univ : Finset (List.Vector B (m + 1 - 1))).filter (fun y => y ∈ dS x) := by
    ext y
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ y, h⟩, fun h => h.2⟩
  rw [h_f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  dsimp [A_mat]
  have h_ds : cumulativeDels x (m + 1) = dS x := rfl
  rw [h_ds]
  split_ifs <;> simp

/-- Every `ConstantPotentialInRowSpan n` (`0 < n`) automatically satisfies
`SubVT0RowPotential n`. -/
theorem ConstantPotentialInRowSpan_imp_SubVT0RowPotential {n : Nat} (hn : 0 < n)
    (hRow : ConstantPotentialInRowSpan n) : SubVT0RowPotential n := by
  rcases hRow with ⟨u, hu⟩
  refine ⟨u, ?_, ?_⟩
  · intro x
    rw [hu x]
  · have hVT := vtCode_is_PerfectCodeCandidate (n := n) 0 hn
    have h_part := partition_sum (Finset.VTCode n 0) hVT u hn
    cases n with
    | zero => omega
    | succ m =>
      have h_each : ∀ x ∈ Finset.VTCode (m + 1) 0, P x (m + 1) u = 1 := by
        intro x _
        rw [P_n_eq_sum_dS x (Nat.succ_pos m) u, ← sum_A_mat_mul_rat_eq_sum_dS x u, hu x]
      have h_sum_vt :
          (∑ x ∈ Finset.VTCode (m + 1) 0, P x (m + 1) u) =
            ((Finset.VTCode (m + 1) 0).card : Rat) := by
        rw [Finset.sum_congr rfl h_each]
        simp
      linarith

/-- **Super-Harmonic Dual-Potential Bridge (`SubVT0RowPotential n → PerfectUpperBridge n`)**:
extends `ConstantPotentialInRowSpan` to non-equipartition lengths where `|VT_a(n)|` varies. -/
theorem SubVT0RowPotential_imp_PerfectUpperBridge {n : Nat}
    (hSub : SubVT0RowPotential n) : PerfectUpperBridge n := by
  rw [PerfectUpperBridge_iff_perfectCode]
  intro C hC
  cases n with
  | zero => exact vt0_is_optimal_perfect_zero C hC
  | succ m =>
    rcases hSub with ⟨u, hu_ge, hu_lt⟩
    have hu_dS : ∀ x ∈ C, (1 : Rat) ≤ ∑ y ∈ dS x, u y := by
      intro x _
      rw [← sum_A_mat_mul_rat_eq_sum_dS x u]
      exact hu_ge x
    have h_le := perfect_card_le_unrestricted_dual (Nat.succ_pos m) C hC u hu_dS
    have h_card_lt : (C.card : Rat) < ((Finset.VTCode (m + 1) 0).card : Rat) + 1 :=
      lt_of_le_of_lt h_le hu_lt
    have h_int_lt : (C.card : Int) < ((Finset.VTCode (m + 1) 0).card : Int) + 1 := by
      exact_mod_cast h_card_lt
    omega

/-- Exact ternary-nullspace charge predicate: every perfect code `C` has non-positive net
signed difference `∑ x, (1_C(x) - 1_{VT_0}(x)) ≤ 0` in `ker_ℤ(A_nᵀ)`. -/
def NonposKernelCharge (n : Nat) : Prop :=
  ∀ C : Finset (List.Vector B n), is_PerfectCodeCandidate C →
    (∑ x : List.Vector B n, vt0SignedDiff C x) ≤ 0

/-- `NonposKernelCharge n` is logically equivalent to Open Gate #2 (`PerfectUpperBridge n`). -/
theorem NonposKernelCharge_iff_PerfectUpperBridge {n : Nat} :
    NonposKernelCharge n ↔ PerfectUpperBridge n := by
  rw [PerfectUpperBridge_iff_perfectCode]
  unfold NonposKernelCharge
  constructor
  · intro hK C hC
    have h0 := hK C hC
    rw [sum_vt0SignedDiff C] at h0
    omega
  · intro hP C hC
    have h0 := hP C hC
    rw [sum_vt0SignedDiff C]
    omega
