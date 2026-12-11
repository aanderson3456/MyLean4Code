/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Progressive

/-!
# PerfectUpperBridge: One-Sided Exact-Cover Bridge & Incidence Matrix Structure

This module formalizes Pillar 7's algebraic reductions for `VTlean.AlgebraicFractal`
and `VTlean.Progressive`:
1. `PerfectUpperBridge`: the surgical one-sided weakening of `PerfectSizeBridge`
   (`∑ x, c x ≤ |VT_0(n)|`) that suffices to prove `vt0_is_optimal_perfect_of_upper`.
2. `PerfectSizeBridge_imp_PerfectUpperBridge`: compatibility from `PerfectSizeBridge`
   via `vt_size_eq_sum_T` and `VTCode_zero_is_max`.
3. `perfect_algebraic_boolean`: every `Nat`-valued solution to `is_perfect_algebraic n c`
   (`0 < n`) is automatically `{0, 1}`-valued (`c x ≤ 1`, hence idempotent `c x * c x = c x`).
4. `A_mat_headBit_unit_diagonal`: unit diagonal `(A_mat (n+1) (n+1)) (b ::ᵥ y) y = 1`
   of the pure-lexicographic unimodular block split `A_{n+1}ᵀ = [L_{n+1} | R_{n+1}]`.
5. `e0_add_e1_le_one`: adjacent-transposition exclusion `e_0 c y' + e_1 c y' ≤ 1` on
   the 1-step boundary defect vectors of `VTlean.AlgebraicFractal`.
6. `perfect_card_le_unrestricted_dual` & `scaled_int_perfect_upper_bound`: free-sign
   rational and scaled-integer equality-LP dual bounds over perfect deletion partitions.
7. `isKempeSwap` & `kempeSwap_run_sum_eq`: run-volume conservation across Kempe cycles.
-/

open B List.Vector Finset BigOperators

/-- One-sided upper-bound bridge for perfect single-deletion-correcting codes:
every algebraic exact cover `A_nᵀ c = 1` has total weight at most `|VT_0(n)|`. -/
def PerfectUpperBridge (n : Nat) : Prop :=
  ∀ c : List.Vector B n → Nat, is_perfect_algebraic n c →
    (∑ x : List.Vector B n, c x) ≤ (Finset.VTCode n 0).card

/-- `PerfectSizeBridge n` implies `PerfectUpperBridge n` via `vt_size_eq_sum_T`
and the unconditionally verified DFT theorem `VTCode_zero_is_max`. -/
theorem PerfectSizeBridge_imp_PerfectUpperBridge {n : Nat}
    (h : PerfectSizeBridge n) : PerfectUpperBridge n := by
  intro c hc
  obtain ⟨a, ha⟩ := h c hc
  rw [ha, ← vt_size_eq_sum_T n a]
  exact VTCode_zero_is_max n a

/-- Helper: `sDel x 0` lies in the full cumulative deletion set `cumulativeDels x (m + 1)`. -/
lemma sDel_zero_mem_cumulativeDels {m : Nat} (x : List.Vector B (m + 1)) :
    sDel x 0 ∈ cumulativeDels x (m + 1) := by
  dsimp [cumulativeDels]
  have h_mem : sDel x 0 ∈ dS_le x m :=
    (mem_dS_le (X := x) (Y := sDel x 0) (k := m)).mpr ⟨0, Nat.zero_le m, rfl⟩
  exact List.mem_toFinset.mpr h_mem

/-- Automatic Booleanity: for `0 < n`, every `Nat`-valued solution `c` of the exact-cover
system `is_perfect_algebraic n c` satisfies `c x ≤ 1` at every word `x`. -/
theorem perfect_algebraic_boolean {n : Nat} {c : List.Vector B n → Nat}
    (hn : 0 < n) (hc : is_perfect_algebraic n c) (x : List.Vector B n) :
    c x ≤ 1 := by
  cases n with
  | zero => omega
  | succ m =>
    let y : List.Vector B (m + 1 - 1) := sDel x 0
    have hy_sum : ∑ z : List.Vector B (m + 1), A_mat (m + 1) (m + 1) z y * c z = 1 := hc y
    have hx_mem : x ∈ (Finset.univ : Finset (List.Vector B (m + 1))) := Finset.mem_univ x
    have h_le : A_mat (m + 1) (m + 1) x y * c x ≤
        ∑ z : List.Vector B (m + 1), A_mat (m + 1) (m + 1) z y * c z := by
      apply Finset.single_le_sum (fun z _ => Nat.zero_le _) hx_mem
    have hA : A_mat (m + 1) (m + 1) x y = 1 := by
      dsimp [A_mat, y]
      exact if_pos (sDel_zero_mem_cumulativeDels x)
    rw [hA, one_mul, hy_sum] at h_le
    exact h_le

/-- Boolean idempotence corollary: for `0 < n`, `is_perfect_algebraic n c` forces
`c x * c x = c x` for every `x : List.Vector B n`. -/
lemma perfect_algebraic_mul_self {n : Nat} {c : List.Vector B n → Nat}
    (hn : 0 < n) (hc : is_perfect_algebraic n c) (x : List.Vector B n) :
    c x * c x = c x := by
  have hle := perfect_algebraic_boolean hn hc x
  have hor : c x = 0 ∨ c x = 1 := by omega
  rcases hor with h0 | h1
  · rw [h0]
  · rw [h1]

/-- The `{0, 1}` indicator function of any `is_PerfectCodeCandidate C` (`0 < n`)
satisfies `is_perfect_algebraic n`. -/
lemma indicator_is_perfect_algebraic {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    is_perfect_algebraic n (fun x => if x ∈ C then 1 else 0) := by
  cases n with
  | zero => omega
  | succ m =>
    intro y
    have h_mul : ∀ x : List.Vector B (m + 1),
        A_mat (m + 1) (m + 1) x y * (if x ∈ C then 1 else 0) =
          if x ∈ C ∧ y ∈ dS x then 1 else 0 := by
      intro x
      dsimp [A_mat]
      have h_ds : cumulativeDels x (m + 1) = dS x := rfl
      rw [h_ds]
      by_cases hxC : x ∈ C <;> by_cases hy : y ∈ dS x <;> simp [hxC]
    rw [Finset.sum_congr rfl (fun x _ => h_mul x)]
    have h_boole :
        (∑ x : List.Vector B (m + 1), if x ∈ C ∧ y ∈ dS x then 1 else 0) =
          (Finset.univ.filter (fun x => x ∈ C ∧ y ∈ dS x)).card := by
      simp [Finset.sum_boole]
    have h_filt :
        Finset.univ.filter (fun x => x ∈ C ∧ y ∈ dS x) =
          C.filter (fun x => y ∈ dS x) := by
      ext x
      simp
    rw [h_boole, h_filt]
    rcases hC with ⟨h_disj, h_univ⟩
    have hy_mem : y ∈ C.biUnion dS := by
      rw [h_univ]
      exact Finset.mem_univ y
    rw [Finset.mem_biUnion] at hy_mem
    rcases hy_mem with ⟨x, hxC, hyx⟩
    have h_sing : C.filter (fun z => y ∈ dS z) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzC, hyz⟩
        by_contra h_neq
        have hd := h_disj x hxC z hzC (Ne.symm h_neq)
        exact Finset.disjoint_left.mp hd hyx hyz
      · rintro rfl
        exact ⟨hxC, hyx⟩
    rw [h_sing, Finset.card_singleton]

/-- `VT_0(n)` is optimal among all perfect single-deletion-correcting codes assuming
only the one-sided `PerfectUpperBridge n` hypothesis. -/
theorem vt0_is_optimal_perfect_of_upper {n : Nat} (hUpper : PerfectUpperBridge n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  cases n with
  | zero => exact vt0_is_optimal_perfect_zero C hC
  | succ m =>
    let c : List.Vector B (m + 1) → Nat := fun x => if x ∈ C then 1 else 0
    have hc : is_perfect_algebraic (m + 1) c :=
      indicator_is_perfect_algebraic (Nat.succ_pos m) C hC
    have h_sum : C.card = ∑ x : List.Vector B (m + 1), c x := by
      dsimp [c]
      have h_boole :
          (∑ x : List.Vector B (m + 1), if x ∈ C then 1 else 0) =
            (Finset.univ.filter (fun x => x ∈ C)).card := by
        simp
      have h_eq : Finset.univ.filter (fun x => x ∈ C) = C := by
        ext x
        simp
      rw [h_boole, h_eq]
    rw [h_sum]
    exact hUpper c hc

/-- Deleting index `0` from `b ::ᵥ y` recovers `y`. -/
lemma sDel_cons_zero {n : Nat} (b : B) (y : List.Vector B n) :
    sDel (b ::ᵥ y) 0 = y := by
  apply Subtype.ext
  change List.sDel (b :: y.val) 0 = y.val
  exact List.sDel_zero b y.val

/-- Unit diagonal of the `[L_{n+1} | R_{n+1}]` prefix decomposition: prepending any
head bit `b ∈ {O, I}` to `y : List.Vector B n` produces `y` upon deleting index `0`. -/
theorem A_mat_headBit_unit_diagonal {n : Nat} (b : B) (y : List.Vector B n) :
    A_mat (n + 1) (n + 1) (b ::ᵥ y) y = 1 := by
  dsimp [A_mat]
  have hy : y ∈ cumulativeDels (b ::ᵥ y) (n + 1) := by
    have h0 := sDel_zero_mem_cumulativeDels (b ::ᵥ y)
    rw [sDel_cons_zero b y] at h0
    exact h0
  exact if_pos hy

/-- Adjacent-transposition exclusion on the 1-step boundary defect vectors `e_0` and `e_1`
of `VTlean.AlgebraicFractal`: since `y'01` and `y'10` both delete to `y'0`, at most one
can be active in any perfect code (`e_0 hn c y' + e_1 hn c y' ≤ 1`). -/
theorem e0_add_e1_le_one {n : Nat} (hn : 0 < n) {c : List.Vector B (n + 1) → Nat}
    (hc : is_perfect_algebraic (n + 1) c) (y' : List.Vector B (n - 1)) :
    e_0 hn c y' + e_1 hn c y' ≤ 1 := by
  have h1 := (perfect_code_1_step_reduction hn c hc y').1
  let x10 : List.Vector B n := appendBit_sub_add hn y' B.I
  have hx10_mem : x10 ∈ (Finset.univ : Finset (List.Vector B n)) := Finset.mem_univ x10
  have h_single : A_mat n n x10 y' * c_0 c x10 ≤
      ∑ x' : List.Vector B n, A_mat n n x' y' * c_0 c x' :=
    Finset.single_le_sum (f := fun x' => A_mat n n x' y' * c_0 c x')
      (fun _ _ => Nat.zero_le _) hx10_mem
  have hA : A_mat n n x10 y' = 1 := by
    dsimp [A_mat, x10]
    exact if_pos (y_in_cumulativeDels_appendBit_sub_add hn y' B.I)
  have hc0 : c_0 c x10 = e_1 hn c y' := rfl
  rw [hA, one_mul, hc0] at h_single
  omega

/-- Unrestricted-sign rational equality-LP dual bound: unlike general packing codes
(which require `0 ≤ u y`), any perfect code satisfies `|C| ≤ ∑ y, u y` for an arbitrary
signed weight `u : List.Vector B (n - 1) → Rat` satisfying `1 ≤ ∑ y ∈ dS x, u y` on `C`. -/
theorem perfect_card_le_unrestricted_dual {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (u : List.Vector B (n - 1) → Rat)
    (hu : ∀ x ∈ C, (1 : Rat) ≤ ∑ y ∈ dS x, u y) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u y := by
  have h_part := partition_sum C hC u hn
  have h_P : ∑ x ∈ C, P x n u = ∑ x ∈ C, ∑ y ∈ dS x, u y := by
    apply Finset.sum_congr rfl
    intro x _
    exact P_n_eq_sum_dS x hn u
  have h_low : (C.card : Rat) ≤ ∑ x ∈ C, ∑ y ∈ dS x, u y := by
    have h1 : (∑ _x ∈ C, (1 : Rat)) ≤ ∑ x ∈ C, ∑ y ∈ dS x, u y :=
      Finset.sum_le_sum hu
    simpa using h1
  linarith

/-- Scaled-integer unrestricted-sign dual bound for perfect codes (`cert_solver` equality form):
for any scale `S : Int` and arbitrary signed integer multipliers `L : Vector B (n-1) → Int`,
`S * |C| ≤ ∑_y L(y) + ∑_x max(S - ∑_{y ∈ dS(x)} L(y), 0)` with zero rational arithmetic. -/
theorem scaled_int_perfect_upper_bound {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C)
    (S : Int) (L : List.Vector B (n - 1) → Int) :
    S * (C.card : Int) ≤
      (∑ y : List.Vector B (n - 1), L y) +
        ∑ x : List.Vector B n, max (S - ∑ y ∈ dS x, L y) 0 := by
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS := hC.1
  have h_cov : (∑ x ∈ C, ∑ y ∈ dS x, L y) = ∑ y : List.Vector B (n - 1), L y := by
    rw [← Finset.sum_biUnion h_disj, hC.2]
  have h_pt : ∀ x ∈ C, S ≤ (∑ y ∈ dS x, L y) + max (S - ∑ y ∈ dS x, L y) 0 := by
    intro x _
    have hm : S - ∑ y ∈ dS x, L y ≤ max (S - ∑ y ∈ dS x, L y) 0 := le_max_left _ _
    omega
  have h_sum_C : (∑ _x ∈ C, S) ≤
      (∑ x ∈ C, ∑ y ∈ dS x, L y) + ∑ x ∈ C, max (S - ∑ y ∈ dS x, L y) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum h_pt
  have h_sub : (∑ x ∈ C, max (S - ∑ y ∈ dS x, L y) 0) ≤
      ∑ x : List.Vector B n, max (S - ∑ y ∈ dS x, L y) 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
    intro x _ _
    exact le_max_right _ _
  have h_lhs : (∑ _x ∈ C, S) = (C.card : Int) * S := by
    simp [Finset.sum_const]
  have _ := hn
  linarith

/-- Two disjointly-packed word sets `(Cplus, Cminus)` form a Kempe shadow-exchange pair
if each is conflict-free and their deletion spheres partition the exact same shadow set. -/
def isKempeSwap {n : Nat} (Cplus Cminus : Finset (List.Vector B n)) : Prop :=
  is_OptimalCodeCandidate Cplus ∧
    is_OptimalCodeCandidate Cminus ∧
    Cplus.biUnion dS = Cminus.biUnion dS

/-- Every Kempe swap conserves total run volume (`rᵀ z⁺ = rᵀ z⁻`). -/
theorem kempeSwap_run_sum_eq {n : Nat} {Cplus Cminus : Finset (List.Vector B n)}
    (hK : isKempeSwap Cplus Cminus) :
    (∑ x ∈ Cplus, (dS x).card) = ∑ x ∈ Cminus, (dS x).card := by
  rcases hK with ⟨h1, h2, hEq⟩
  have hc1 : (Cplus.biUnion dS).card = ∑ x ∈ Cplus, (dS x).card :=
    Finset.card_biUnion h1
  have hc2 : (Cminus.biUnion dS).card = ∑ x ∈ Cminus, (dS x).card :=
    Finset.card_biUnion h2
  rw [← hc1, hEq, hc2]
