/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Networkx
import VTlean.Cuculiere

/-!
# Kleinian `D_2` Symmetry & Factorized Schrijver `ϑ'` Spectral Upper Bounds

This module formalizes the core algebraic machinery of **Pillar 4** for single-deletion-correcting
codes (`is_OptimalCodeCandidate`):

1. **Kleinian `D_2 = ⟨flip, rev⟩ ≅ ℤ_2 × ℤ_2` Automorphism Group**:
   - `flipCode_card_eq` and `flipCode_preserves_optimalCandidate` establish invariance under
     `B.Finset.flipCode`.
   - `revVec`, `flip_revVec_comm`, `dS_revVec`, `revCode_card_eq`, and
     `revCode_preserves_optimalCandidate` establish commuting reversal invariance, justifying
     4-sector `(++, +-, -+, --)` block-diagonalization of the deletion conflict graph `G_n`.
2. **Rational Factorized Schrijver `ϑ'` Matrix Upper Bound (`schrijver_quadratic_matrix_bound`)**:
   Given rational factor rows `F : List.Vector B n → Fin r → Rat` with Gram matrix
   `M x y = ∑ k : Fin r, F x k * F y k`, if `M x x ≤ θ - 1` for all `x` and `M x y ≤ -1` on every
   distinct disjoint-shadow non-edge (`Disjoint (dS x) (dS y)`), then `(C.card : Rat) ≤ θ` for
   every `is_OptimalCodeCandidate C`, collapsing to `C.card ≤ (Finset.VTCode n 0).card` whenever
   `θ < (Finset.VTCode n 0).card + 1`.
-/

open B List.Vector Finset BigOperators

section KleinianD2Symmetry

variable {n : Nat}

/-- Bitwise complementation (`B.Finset.flipCode`) preserves code cardinality. -/
theorem flipCode_card_eq (C : Finset (List.Vector B n)) :
    (B.Finset.flipCode C).card = C.card :=
  B.Finset.card_flipCode C

/-- Bitwise complementation (`B.Finset.flipCode`) preserves `is_OptimalCodeCandidate`
(pairwise disjointness of single-deletion spheres). -/
theorem flipCode_preserves_optimalCandidate (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    is_OptimalCodeCandidate (B.Finset.flipCode C) := by
  intro x hx y hy hne
  rw [B.Finset.mem_flipCode] at hx hy
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  have hne' : x' ≠ y' := by
    intro h_eq
    exact hne (congrArg B.Vector.flip h_eq)
  have h_disj := hC x' hx' y' hy' hne'
  rw [Finset.disjoint_iff_inter_eq_empty] at h_disj ⊢
  rw [List.Vector.dS_flip, List.Vector.dS_flip, ← B.Finset.flipCode_inter,
    h_disj, B.Finset.flipCode_empty]

/-- Coordinate reversal on `List.Vector B n`, the second generator of Kleinian `D_2`. -/
def revVec (x : List.Vector B n) : List.Vector B n :=
  ⟨x.val.reverse, by rw [List.length_reverse, x.property]⟩

@[simp]
lemma revVec_revVec (x : List.Vector B n) : revVec (revVec x) = x := by
  apply Subtype.ext
  exact List.reverse_reverse x.val

lemma revVec_injective : Function.Injective (@revVec n) := by
  intro x y h
  have h2 := congrArg revVec h
  rwa [revVec_revVec, revVec_revVec] at h2

lemma list_flip_append (xs ys : List B) :
    B.List.flip (xs ++ ys) = B.List.flip xs ++ B.List.flip ys := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    change B.flip a :: B.List.flip (xs' ++ ys) = (B.flip a :: B.List.flip xs') ++ B.List.flip ys
    rw [ih]
    rfl

lemma list_flip_reverse (xs : List B) :
    B.List.flip xs.reverse = (B.List.flip xs).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.reverse_cons]
    change B.List.flip (xs'.reverse ++ [a]) = (B.flip a :: B.List.flip xs').reverse
    rw [list_flip_append, ih, List.reverse_cons]
    rfl

/-- Kleinian `D_2` Abelian law: `B.Vector.flip` and `revVec` commute on `List.Vector B n`. -/
theorem flip_revVec_comm (x : List.Vector B n) :
    B.Vector.flip (revVec x) = revVec (B.Vector.flip x) := by
  apply Subtype.ext
  exact list_flip_reverse x.val

lemma list_sDel_reverse (xs : List B) :
    ∀ i : Nat, i ≤ xs.length - 1 →
      (List.sDel xs i).reverse = List.sDel xs.reverse (xs.length - 1 - i) := by
  induction xs with
  | nil =>
    intro i _
    rfl
  | cons a xs' ih =>
    cases xs' with
    | nil =>
      intro i _
      rfl
    | cons b xs'' =>
      intro i hi
      cases i with
      | zero =>
        rw [List.sDel_zero]
        have h_rev : (a :: b :: xs'').reverse = (b :: xs'').reverse ++ [a] :=
          List.reverse_cons
        rw [h_rev]
        have h_idx : (a :: b :: xs'').length - 1 - 0 = ((b :: xs'').reverse).length := by
          simp
        rw [h_idx]
        rw [List.sDel_append_of_ge _ _ _ (le_refl _) (List.cons_ne_nil a [])]
        simp [List.sDel_singleton]
      | succ i' =>
        have h_ne : (b :: xs'') ≠ [] := List.cons_ne_nil b xs''
        rw [List.sDel_cons _ _ _ h_ne]
        have h_rev1 : (a :: List.sDel (b :: xs'') i').reverse =
            (List.sDel (b :: xs'') i').reverse ++ [a] := List.reverse_cons
        have h_rev2 : (a :: b :: xs'').reverse = (b :: xs'').reverse ++ [a] :=
          List.reverse_cons
        rw [h_rev1, h_rev2]
        have hi' : i' ≤ (b :: xs'').length - 1 := by
          simp at hi ⊢
          omega
        rw [ih i' hi']
        have h_idx :
            (a :: b :: xs'').length - 1 - (i' + 1) = (b :: xs'').length - 1 - i' := by
          simp
        rw [h_idx]
        have h_lt : (b :: xs'').length - 1 - i' + 1 ≤ ((b :: xs'').reverse).length := by
          simp
        rw [List.sDel_append_of_lt _ _ _ h_lt]

/-- Reversing a vector commutes with single-coordinate deletion at mirrored index `n - 1 - i`. -/
lemma sDel_revVec (x : List.Vector B n) (i : Nat) (hi : i ≤ n - 1) :
    revVec (List.Vector.sDel x i) = List.Vector.sDel (revVec x) (n - 1 - i) := by
  apply Subtype.ext
  have hlen : x.val.length = n := x.property
  have hi' : i ≤ x.val.length - 1 := by omega
  have h_eq := list_sDel_reverse x.val i hi'
  simpa [revVec, List.Vector.sDel, hlen] using h_eq

/-- Image of a code under coordinate reversal `revVec`. -/
def revCode (C : Finset (List.Vector B n)) : Finset (List.Vector B n) :=
  C.image revVec

/-- Coordinate reversal preserves code cardinality. -/
theorem revCode_card_eq (C : Finset (List.Vector B n)) :
    (revCode C).card = C.card :=
  Finset.card_image_of_injective C revVec_injective

/-- Single-deletion sphere equivariance under coordinate reversal:
`dS (revVec x) = revCode (dS x)`. -/
theorem dS_revVec (x : List.Vector B n) :
    dS (revVec x) = revCode (dS x) := by
  ext y
  simp only [revCode, Finset.mem_image, List.Vector.mem_dS]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨List.Vector.sDel x (n - 1 - j), ⟨n - 1 - j, by omega, rfl⟩, ?_⟩
    rw [sDel_revVec x (n - 1 - j) (by omega)]
    have h_sub : n - 1 - (n - 1 - j) = j := by omega
    rw [h_sub]
  · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨n - 1 - i, by omega, sDel_revVec x i hi⟩

/-- Coordinate reversal (`revCode`) preserves `is_OptimalCodeCandidate`. -/
theorem revCode_preserves_optimalCandidate (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    is_OptimalCodeCandidate (revCode C) := by
  intro x hx y hy hne
  simp only [revCode, Finset.mem_image] at hx hy
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  have hne' : x' ≠ y' := fun h => hne (congrArg revVec h)
  have h_disj := hC x' hx' y' hy' hne'
  rw [Finset.disjoint_iff_ne] at h_disj ⊢
  intro a ha b hb hab
  rw [dS_revVec] at ha hb
  simp only [revCode, Finset.mem_image] at ha hb
  rcases ha with ⟨a', ha', rfl⟩
  rcases hb with ⟨b', hb', rfl⟩
  exact h_disj a' ha' b' hb' (revVec_injective hab)

end KleinianD2Symmetry

section SchrijverThetaPrimeBounds

/-- Rational Gram matrix `M(x, y) = ∑ k, F(x, k) * F(y, k)` associated with a rank-`r`
factor map. -/
abbrev schrijverGram {n r : Nat} (F : List.Vector B n → Fin r → Rat)
    (x y : List.Vector B n) : Rat :=
  ∑ k : Fin r, F x k * F y k

lemma schrijverGram_quad_nonneg {n r : Nat} (F : List.Vector B n → Fin r → Rat)
    (C : Finset (List.Vector B n)) :
    (0 : Rat) ≤ ∑ x ∈ C, ∑ y ∈ C, (∑ k : Fin r, F x k * F y k) := by
  have h_reord :
      (∑ x ∈ C, ∑ y ∈ C, ∑ k : Fin r, F x k * F y k) =
        ∑ k : Fin r, (∑ x ∈ C, F x k) * (∑ y ∈ C, F y k) := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, ∑ k : Fin r, F x k * F y k) =
          ∑ x ∈ C, ∑ k : Fin r, ∑ y ∈ C, F x k * F y k := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ k : Fin r, ∑ x ∈ C, ∑ y ∈ C, F x k * F y k := Finset.sum_comm
      _ = ∑ k : Fin r, (∑ x ∈ C, F x k) * (∑ y ∈ C, F y k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
  rw [h_reord]
  apply Finset.sum_nonneg
  intro k _
  exact mul_self_nonneg (∑ x ∈ C, F x k)

/-- **Rational Factorized Schrijver `ϑ'` Matrix Upper Bound**:
Given factor rows `F : List.Vector B n → Fin r → Rat` (`M x y = ∑ k : Fin r, F x k * F y k`),
if `M x x ≤ θ - 1` for every vertex `x` and `M x y ≤ -1` for every distinct disjoint-shadow pair
(`Disjoint (dS x) (dS y)`), then `(C.card : Rat) ≤ θ` for every `is_OptimalCodeCandidate C`. -/
theorem schrijver_quadratic_matrix_bound {n r : Nat}
    (F : List.Vector B n → Fin r → Rat) (θ : Rat)
    (h_diag : ∀ x : List.Vector B n, (∑ k : Fin r, F x k * F x k) ≤ θ - 1)
    (h_nonedge : ∀ x y : List.Vector B n,
      x ≠ y → Disjoint (dS x) (dS y) → (∑ k : Fin r, F x k * F y k) ≤ -1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ θ := by
  by_cases h_empty : C.card = 0
  · rw [h_empty]
    push_cast
    let x₀ : List.Vector B n := List.Vector.replicate n B.O
    have h0 : (0 : Rat) ≤ ∑ k : Fin r, F x₀ k * F x₀ k := by
      apply Finset.sum_nonneg
      intro k _
      exact mul_self_nonneg (F x₀ k)
    have hd := h_diag x₀
    linarith
  · have h_pos_nat : 0 < C.card := Nat.pos_of_ne_zero h_empty
    have h_pos_rat : (0 : Rat) < (C.card : Rat) := by exact_mod_cast h_pos_nat
    have h_psd := schrijverGram_quad_nonneg F C
    have h_row : ∀ x ∈ C,
        (∑ y ∈ C, ∑ k : Fin r, F x k * F y k) ≤ θ - (C.card : Rat) := by
      intro x hx
      have h_split :
          (∑ y ∈ C, ∑ k : Fin r, F x k * F y k) =
            (∑ k : Fin r, F x k * F x k) +
              (∑ y ∈ C.erase x, ∑ k : Fin r, F x k * F y k) := by
        conv_lhs => rw [← Finset.insert_erase hx]
        exact Finset.sum_insert (Finset.notMem_erase x C)
      rw [h_split]
      have h_off :
          (∑ y ∈ C.erase x, ∑ k : Fin r, F x k * F y k) ≤
            ∑ _y ∈ C.erase x, (-1 : Rat) := by
        apply Finset.sum_le_sum
        intro y hy
        have hy_mem : y ∈ C := Finset.mem_of_mem_erase hy
        have h_ne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        exact h_nonedge x y h_ne (hC x hx y hy_mem h_ne)
      have h_const : (∑ _y ∈ C.erase x, (-1 : Rat)) = -((C.erase x).card : Rat) := by
        simp
      have h_card_erase : ((C.erase x).card : Rat) + 1 = (C.card : Rat) := by
        exact_mod_cast Finset.card_erase_add_one hx
      have hd := h_diag x
      linarith
    have h_upper :
        (∑ x ∈ C, ∑ y ∈ C, ∑ k : Fin r, F x k * F y k) ≤
          (C.card : Rat) * (θ - (C.card : Rat)) := by
      calc
        (∑ x ∈ C, ∑ y ∈ C, ∑ k : Fin r, F x k * F y k) ≤
            ∑ _x ∈ C, (θ - (C.card : Rat)) := Finset.sum_le_sum h_row
        _ = (C.card : Rat) * (θ - (C.card : Rat)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have h_prod : (0 : Rat) ≤ (C.card : Rat) * (θ - (C.card : Rat)) :=
      le_trans h_psd h_upper
    nlinarith

/-- **Integer Floor Collapse to `VT_0(n)` (and dominance over all `VT_a(n)`)**:
Whenever a factorized Schrijver `ϑ'` witness satisfies `θ < (Finset.VTCode n 0).card + 1`,
every single-deletion-correcting code `C` satisfies `C.card ≤ (Finset.VTCode n 0).card`. -/
theorem schrijver_sub_vt0_imp_card_le_vt0 {n r : Nat}
    (F : List.Vector B n → Fin r → Rat) (θ : Rat)
    (h_diag : ∀ x : List.Vector B n, (∑ k : Fin r, F x k * F x k) ≤ θ - 1)
    (h_nonedge : ∀ x y : List.Vector B n,
      x ≠ y → Disjoint (dS x) (dS y) → (∑ k : Fin r, F x k * F y k) ≤ -1)
    (h_sub : θ < ((Finset.VTCode n 0).card : Rat) + 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  have h_rat : (C.card : Rat) ≤ θ :=
    schrijver_quadratic_matrix_bound F θ h_diag h_nonedge C hC
  have h_lt_rat : (C.card : Rat) < (((Finset.VTCode n 0).card + 1 : Nat) : Rat) := by
    push_cast
    exact lt_of_le_of_lt h_rat h_sub
  have h_lt_nat : C.card < (Finset.VTCode n 0).card + 1 := by
    exact_mod_cast h_lt_rat
  omega

/-- Combining a sub-`(|VT_0(n)| + 1)` Schrijver `ϑ'` certificate with `Cuculiere.VTCode_zero_is_max`
simultaneously bounds arbitrary codes `C` and every VT coset `VT_a(n)` by
`(Finset.VTCode n 0).card`. -/
theorem schrijver_and_cuculiere_vt0_global_max {n r : Nat}
    (F : List.Vector B n → Fin r → Rat) (θ : Rat)
    (h_diag : ∀ x : List.Vector B n, (∑ k : Fin r, F x k * F x k) ≤ θ - 1)
    (h_nonedge : ∀ x y : List.Vector B n,
      x ≠ y → Disjoint (dS x) (dS y) → (∑ k : Fin r, F x k * F y k) ≤ -1)
    (h_sub : θ < ((Finset.VTCode n 0).card : Rat) + 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) (a : Nat) :
    C.card ≤ (Finset.VTCode n 0).card ∧
      (Finset.VTCode n a).card ≤ (Finset.VTCode n 0).card :=
  ⟨schrijver_sub_vt0_imp_card_le_vt0 F θ h_diag h_nonedge h_sub C hC,
    VTCode_zero_is_max n a⟩

end SchrijverThetaPrimeBounds
