/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KulkarniKiyavashClosedForm

/-!
# Levenshtein's 1966 Single-Deletion `↔` Single-Insertion Equivalence & Constant `n + 2` Volume

This Round-6 Pillar-6 module formalizes Levenshtein's foundational duality between variable-volume
single-deletion spheres `dS x ⊆ {0, 1}^{n-1}` (`|dS x| = runs(x) ∈ {1, ..., n}`) and uniform-volume
single-insertion spheres `iS x ⊆ {0, 1}^{n+1}` (`|iS x| = n + 2` for every `x ∈ {0, 1}^n`):

1. **Single-Insertion Sphere (`iS x`)**:
   `iS x = {z : List.Vector B (n + 1) | x ∈ dS z}`, shown equal to `InsDel.IS x`.
2. **Levenshtein's 1966 Single-Deletion `↔` Single-Insertion Equivalence (`∀ n : Nat`)**:
   `is_OptimalCodeCandidate C ↔ (C : Set (List.Vector B n)).PairwiseDisjoint iS`.
3. **Universal Constant Insertion-Sphere Volume (`∀ n : Nat, ∀ x : List.Vector B n`)**:
   `(iS x).card = n + 2` (proved by prefix-head splitting into `1` opposite-head superword
   `flipBit b ::ᵥ b ::ᵥ xs` and `n + 1` same-head extensions `b ::ᵥ zs` for `zs ∈ iS xs`).
4. **Upward Insertion Sphere-Packing Bound & Bipartite Incidence Identity**:
   - `(n + 2) * C.card ≤ 2 ^ (n + 1)` for every `is_OptimalCodeCandidate C`.
   - `∑ z : List.Vector B (n + 1), (dS z).card = (n + 2) * 2 ^ n`.
-/

open B List.Vector Finset

section LevenshteinInsertionDuality

/-- The single-insertion sphere of `x : List.Vector B n`, defined as all superwords
`z : List.Vector B (n + 1)` whose single-deletion sphere contains `x`. -/
def iS {n : Nat} (x : List.Vector B n) : Finset (List.Vector B (n + 1)) :=
  Finset.univ.filter (fun z => x ∈ dS z)

@[simp]
lemma mem_iS {n : Nat} {x : List.Vector B n} {z : List.Vector B (n + 1)} :
    z ∈ iS x ↔ x ∈ dS z := by
  simp [iS]

/-- `iS x` coincides identically with `InsDel.IS x`. -/
lemma iS_eq_IS {n : Nat} (x : List.Vector B n) : iS x = IS x := by
  ext z
  rw [mem_iS]
  exact ⟨mem_IS_of_mem_dS z x, mem_dS_of_mem_IS x z⟩

/-- Pairwise disjointness of deletion spheres `dS x` and `dS y` is equivalent to pairwise
disjointness of insertion spheres `iS x` and `iS y`. -/
lemma disjoint_dS_iff_disjoint_iS {n : Nat} (x y : List.Vector B n) :
    Disjoint (dS x) (dS y) ↔ Disjoint (iS x) (iS y) := by
  rw [iS_eq_IS x, iS_eq_IS y, Finset.disjoint_iff_inter_eq_empty,
    Finset.disjoint_iff_inter_eq_empty]
  exact (IS_inter_empty_iff x y).symm

/-- **Levenshtein's 1966 Single-Deletion `↔` Single-Insertion Equivalence Theorem**:
A code `C ⊆ {0, 1}^n` corrects any single deletion (`is_OptimalCodeCandidate C`) if and only if
its single-insertion spheres `iS x` (`x ∈ C`) are pairwise disjoint in `{0, 1}^{n+1}`. -/
theorem levenshtein_insertion_equivalence {n : Nat} (C : Finset (List.Vector B n)) :
    is_OptimalCodeCandidate C ↔ (C : Set (List.Vector B n)).PairwiseDisjoint iS := by
  constructor
  · intro hC x hx y hy hxy
    exact (disjoint_dS_iff_disjoint_iS x y).mp (hC x hx y hy hxy)
  · intro hiS x hx y hy hxy
    exact (disjoint_dS_iff_disjoint_iS x y).mpr (hiS hx hy hxy)

private def lieFlipBit : B → B
  | B.O => B.I
  | B.I => B.O

private lemma lieFlipBit_ne (b : B) : lieFlipBit b ≠ b := by
  cases b <;> decide

private lemma eq_or_eq_lieFlipBit (c b : B) : c = b ∨ c = lieFlipBit b := by
  cases c <;> cases b <;> decide

private lemma card_vector_B_pow_lie (m : Nat) :
    Fintype.card (List.Vector B m) = 2 ^ m := by
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin m]

private lemma sDel_cons_zero_lie {m : Nat} (c : B) (zs : List.Vector B m) :
    sDel (c ::ᵥ zs) 0 = zs := by
  apply Subtype.ext
  change List.sDel (c :: zs.val) 0 = zs.val
  exact List.sDel_zero c zs.val

private lemma sDel_cons_succ_lie {m : Nat} (c : B) (zs : List.Vector B (m + 1)) (j : Nat) :
    sDel (c ::ᵥ zs) (j + 1) = c ::ᵥ sDel zs j := by
  apply Subtype.ext
  have hne : zs.val ≠ [] := by
    intro hnil
    have hlen : zs.val.length = m + 1 := zs.property
    rw [hnil] at hlen
    exact Nat.succ_ne_zero m hlen.symm
  change List.sDel (c :: zs.val) (j + 1) = c :: List.sDel zs.val j
  exact List.sDel_cons c zs.val j hne

/-- Opposite-head superword characterization: for `c ≠ b`, `(b ::ᵥ xs) ∈ dS (c ::ᵥ zs)` holds
if and only if `zs = b ::ᵥ xs` (deleting index `0`). -/
private lemma mem_dS_cons_of_ne {n : Nat} {b c : B} (hcb : c ≠ b)
    (xs : List.Vector B n) (zs : List.Vector B (n + 1)) :
    (b ::ᵥ xs) ∈ dS (c ::ᵥ zs) ↔ zs = (b ::ᵥ xs) := by
  constructor
  · intro hmem
    rcases (mem_dS (c ::ᵥ zs) (b ::ᵥ xs)).mp hmem with ⟨i, hi, heq⟩
    cases i with
    | zero =>
      rw [sDel_cons_zero_lie c zs] at heq
      exact heq.symm
    | succ j =>
      exfalso
      rw [sDel_cons_succ_lie c zs j] at heq
      have hval : (b ::ᵥ xs).val = (c ::ᵥ sDel zs j).val := congrArg Subtype.val heq
      exact hcb (List.cons.inj hval).1.symm
  · rintro rfl
    refine (mem_dS (c ::ᵥ b ::ᵥ xs) (b ::ᵥ xs)).mpr ⟨0, Nat.zero_le _, ?_⟩
    exact (sDel_cons_zero_lie c (b ::ᵥ xs)).symm

/-- Same-head superword characterization: `(b ::ᵥ xs) ∈ dS (b ::ᵥ zs)` holds if and only if
`xs ∈ dS zs`. -/
private lemma mem_dS_cons_same {n : Nat} (b : B)
    (xs : List.Vector B n) (zs : List.Vector B (n + 1)) :
    (b ::ᵥ xs) ∈ dS (b ::ᵥ zs) ↔ xs ∈ dS zs := by
  constructor
  · intro hmem
    rcases (mem_dS (b ::ᵥ zs) (b ::ᵥ xs)).mp hmem with ⟨i, hi, heq⟩
    cases i with
    | zero =>
      rw [sDel_cons_zero_lie b zs] at heq
      subst heq
      refine (mem_dS (b ::ᵥ xs) xs).mpr ⟨0, Nat.zero_le _, ?_⟩
      exact (sDel_cons_zero_lie b xs).symm
    | succ j =>
      rw [sDel_cons_succ_lie b zs j] at heq
      have hval : (b ::ᵥ xs).val = (b ::ᵥ sDel zs j).val := congrArg Subtype.val heq
      have hxs : xs = sDel zs j := Subtype.ext (List.cons.inj hval).2
      exact (mem_dS zs xs).mpr ⟨j, by omega, hxs⟩
  · intro hmem
    rcases (mem_dS zs xs).mp hmem with ⟨j, hj, hxs⟩
    refine (mem_dS (b ::ᵥ zs) (b ::ᵥ xs)).mpr ⟨j + 1, by omega, ?_⟩
    rw [sDel_cons_succ_lie b zs j, ← hxs]
    rfl

/-- **Universal Constant Insertion-Sphere Volume Theorem**:
For every block length `n : Nat` and every binary string `x : List.Vector B n`,
`(iS x).card = n + 2`. -/
theorem card_iS : ∀ {n : Nat} (x : List.Vector B n), (iS x).card = n + 2
  | 0, x => by
    have h_all : iS x = (Finset.univ : Finset (List.Vector B 1)) := by
      ext z
      simp only [mem_iS, Finset.mem_univ, iff_true]
      refine (mem_dS z x).mpr ⟨0, Nat.le_refl 0, ?_⟩
      apply Subtype.ext
      rw [List.eq_nil_of_length_eq_zero x.property,
        List.eq_nil_of_length_eq_zero (sDel z 0).property]
    rw [h_all, Finset.card_univ, card_vector_B_pow_lie 1]
    rfl
  | n + 1, x => by
    let b : B := x.head
    let xs : List.Vector B n := x.tail
    have hx_eq : b ::ᵥ xs = x := List.Vector.cons_head_tail x
    rw [← hx_eq]
    let zFlip : List.Vector B (n + 2) := lieFlipBit b ::ᵥ b ::ᵥ xs
    let sameSet : Finset (List.Vector B (n + 2)) := (iS xs).image (fun zs => b ::ᵥ zs)
    have h_decomp : iS (b ::ᵥ xs) = insert zFlip sameSet := by
      ext z
      simp only [mem_iS, Finset.mem_insert, sameSet, Finset.mem_image]
      constructor
      · intro hz
        have hz_ht : z.head ::ᵥ z.tail = z := List.Vector.cons_head_tail z
        rw [← hz_ht] at hz
        rcases eq_or_eq_lieFlipBit z.head b with hsame | hflip
        · right
          rw [hsame] at hz hz_ht
          exact ⟨z.tail, (mem_dS_cons_same b xs z.tail).mp hz, hz_ht⟩
        · left
          rw [hflip] at hz hz_ht
          have htail : z.tail = b ::ᵥ xs :=
            (mem_dS_cons_of_ne (lieFlipBit_ne b) xs z.tail).mp hz
          rw [htail] at hz_ht
          exact hz_ht.symm
      · rintro (rfl | ⟨zs, hzs, rfl⟩)
        · exact (mem_dS_cons_of_ne (lieFlipBit_ne b) xs (b ::ᵥ xs)).mpr rfl
        · exact (mem_dS_cons_same b xs zs).mpr hzs
    have h_not_mem : zFlip ∉ sameSet := by
      simp only [sameSet, Finset.mem_image]
      rintro ⟨zs, _, h_eq⟩
      have hval : (b ::ᵥ zs).val = zFlip.val := congrArg Subtype.val h_eq
      exact lieFlipBit_ne b (List.cons.inj hval).1.symm
    have h_inj : Function.Injective (fun zs : List.Vector B (n + 1) => b ::ᵥ zs) := by
      intro u v huv
      apply Subtype.ext
      exact (List.cons.inj (congrArg Subtype.val huv)).2
    rw [h_decomp, Finset.card_insert_of_notMem h_not_mem,
      Finset.card_image_of_injective _ h_inj, card_iS xs]

/-- **Upward Insertion Sphere-Packing Bound**: Because single-insertion spheres of any
single-deletion-correcting code `C ⊆ {0, 1}^n` are pairwise disjoint and each has size `n + 2`,
`(n + 2) * C.card ≤ 2 ^ (n + 1)` holds unconditionally for all `n : Nat`. -/
theorem insertion_sphere_packing_bound {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n + 2) * C.card ≤ 2 ^ (n + 1) := by
  have hiS : (C : Set (List.Vector B n)).PairwiseDisjoint iS :=
    (levenshtein_insertion_equivalence C).mp hC
  have h_biUnion : (C.biUnion iS).card = (n + 2) * C.card := by
    rw [Finset.card_biUnion hiS]
    have h_const : ∀ x ∈ C, (iS x).card = n + 2 := fun x _ => card_iS x
    rw [Finset.sum_congr rfl h_const, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← h_biUnion]
  calc
    (C.biUnion iS).card ≤ (Finset.univ : Finset (List.Vector B (n + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (n + 1) := by rw [Finset.card_univ, card_vector_B_pow_lie (n + 1)]

/-- **Bipartite Deletion–Insertion Incidence Identity**: Summing deletion-sphere volumes
`(dS z).card` over all `z ∈ {0, 1}^{n+1}` equals `(n + 2) * 2^n`. -/
theorem sum_card_dS_eq_succ_succ_mul_two_pow (n : Nat) :
    (∑ z : List.Vector B (n + 1), (dS z).card) = (n + 2) * 2 ^ n := by
  have h_dS : ∀ z : List.Vector B (n + 1),
      (dS z).card = ∑ x : List.Vector B n, (if x ∈ dS z then 1 else 0) := by
    intro z
    rw [← Finset.card_filter]
    have h_eq :
        (Finset.univ.filter (fun x : List.Vector B n => x ∈ dS z)) =
          (dS z : Finset (List.Vector B n)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    exact (congrArg Finset.card h_eq).symm
  have h_iS : ∀ x : List.Vector B n,
      (∑ z : List.Vector B (n + 1), (if x ∈ dS z then 1 else 0)) = n + 2 := by
    intro x
    rw [← Finset.card_filter]
    exact card_iS x
  calc
    (∑ z : List.Vector B (n + 1), (dS z).card)
      = ∑ z : List.Vector B (n + 1), ∑ x : List.Vector B n, (if x ∈ dS z then 1 else 0) :=
        Finset.sum_congr rfl (fun z _ => h_dS z)
    _ = ∑ x : List.Vector B n, ∑ z : List.Vector B (n + 1), (if x ∈ dS z then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ _x : List.Vector B n, (n + 2) :=
        Finset.sum_congr rfl (fun x _ => h_iS x)
    _ = (n + 2) * 2 ^ n := by
        rw [Finset.sum_const, Finset.card_univ, card_vector_B_pow_lie n,
          smul_eq_mul, Nat.mul_comm]

end LevenshteinInsertionDuality
