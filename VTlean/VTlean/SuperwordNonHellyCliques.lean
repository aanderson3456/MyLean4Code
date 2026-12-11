/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.DegreeOneNoGoAndCliqueDual
import VTlean.SubwordLaplacianNerve

/-!
# SuperwordNonHellyCliques: Diamond Deletion Commutation & Non-Helly Conflict Cliques

This module formalizes Pillar 4's upward superword clique structure and non-Helly simplicial
obstructions in the single-deletion conflict graph `G_n` (`0 sorry`, `0` custom axioms):

1. **Diamond Deletion Commutation (`list_sDel_comm`, `sDel_sDel_comm`, `sDel_sDel_mem_inter`):**
   For every superword `z : List.Vector B (n + 1)` and deletion indices `i < j ≤ n`, deleting
   position `i` then `j - 1` produces the exact same length-`(n - 1)` shadow in
   `dS (sDel z i) ∩ dS (sDel z j)` as deleting `j` then `i`.

2. **Universal Upward Superword Clique Theorem (`dS_superword_isConflictClique` &
   `code_inter_dS_superword_card_le_one`):**
   For every `n : Nat` and every superword `z : List.Vector B (n + 1)`, `dS z` is a conflict
   clique in `{0, 1}^n` (`|dS z| = runsList z.val`, up to `n + 1`), so `(C ∩ dS z).card ≤ 1` for
   every single-deletion-correcting code `C`. Moreover, we prove the exact Helly dichotomy: the
   pure alternating superword clique `dS (altVec (n + 1))` of size `n + 1` is **Helly** (sharing
   `altVec (n - 1)` across all `n + 1` members, `dS_altVec_succ_helly`), whereas the single-run-2
   alternating-tail superword `nonHellySuperword n` (`0110101...`) generates a **pure non-Helly
   superword clique** `dS (nonHellySuperword n)` of maximum pure size `n` (`3 ≤ n`).

3. **Arbitrarily Large Size-`(n + 1)` Non-Helly Alternating Superword Cliques (`3 ≤ n`):**
   Adjoining the companion codeword `nonHellyCompanion n` (`1011010...`) to
   `dS (nonHellySuperword n)` yields `nonHellySuperClique n` of **exact size `n + 1`**
   (`exists_size_succ_nonHelly_conflictClique`) with **empty** global common shadow intersection
   (`¬ ∃ y : List.Vector B (n - 1), ∀ x ∈ nonHellySuperClique n, y ∈ dS x`).

4. **`2 ^ (n - 4)` Center-Word & `2 ^ (n - 3)` Prefix Hollow-`S^2` Non-Helly 4-Cliques:**
   For every tail `w : List.Vector B m`, `centerFourClique w` (`{0100, 0110, 1010, 1100} ++ w`
   in `{0, 1}^{m + 4}`, weight-2 balanced 4-bit prefixes) and `hollowTetraClique3 w`
   (`{010, 011, 101, 110} ++ w` in `{0, 1}^{m + 3}`) form injective families of `2 ^ m`
   pairwise-distinct 4-element non-Helly conflict cliques with empty 4-way shadow intersection.
-/

open B List.Vector Finset BigOperators

/-! ### Part 1: Diamond Deletion Commutation Lemma -/

/-- **List Diamond Deletion Commutation**: for any binary list `xs` and deletion positions
`i < j < xs.length`, deleting `i` then `j - 1` yields the same list as deleting `j` then `i`. -/
theorem list_sDel_comm :
    ∀ (xs : List B) {i j : Nat}, i < j → j < xs.length →
      List.sDel (List.sDel xs i) (j - 1) = List.sDel (List.sDel xs j) i
  | [], _, _, _, hj => by
    simp only [List.length_nil] at hj
    omega
  | [_], _, _, hij, hj => by
    simp only [List.length_singleton] at hj
    omega
  | a :: b :: rest, 0, j' + 1, _, _ => by
    have h_lhs : List.sDel (a :: b :: rest) 0 = b :: rest := rfl
    have h_rhs : List.sDel (a :: b :: rest) (j' + 1) = a :: List.sDel (b :: rest) j' := rfl
    rw [h_lhs, h_rhs, Nat.add_sub_cancel, List.sDel_zero]
  | a :: b :: rest, i' + 1, j' + 1, hij, hj => by
    have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
    have hj' : j' < (b :: rest).length := by
      simp only [List.length_cons] at hj ⊢
      omega
    have h_pos : 1 ≤ rest.length := by
      simp only [List.length_cons] at hj'
      omega
    have h_ne_i : List.sDel (b :: rest) i' ≠ [] := by
      intro h_nil
      have h_len := List.length_sDel (b :: rest) i'
      rw [h_nil] at h_len
      simp only [List.length_nil, List.length_cons] at h_len
      omega
    have h_ne_j : List.sDel (b :: rest) j' ≠ [] := by
      intro h_nil
      have h_len := List.length_sDel (b :: rest) j'
      rw [h_nil] at h_len
      simp only [List.length_nil, List.length_cons] at h_len
      omega
    have h_di : List.sDel (a :: b :: rest) (i' + 1) = a :: List.sDel (b :: rest) i' := rfl
    have h_dj : List.sDel (a :: b :: rest) (j' + 1) = a :: List.sDel (b :: rest) j' := rfl
    have h_j_pos : 1 ≤ j' := by omega
    have h_sub : j' + 1 - 1 = (j' - 1) + 1 := by omega
    rw [h_di, h_dj, h_sub, List.sDel_cons a _ (j' - 1) h_ne_i,
      List.sDel_cons a _ i' h_ne_j]
    exact congrArg (List.cons a) (list_sDel_comm (b :: rest) hij' hj')

/-- **Vector Diamond Deletion Commutation**: for every superword `z : List.Vector B (n + 1)`
and indices `i < j ≤ n`, `sDel (sDel z i) (j - 1) = sDel (sDel z j) i`. -/
theorem sDel_sDel_comm {n : Nat} (z : List.Vector B (n + 1))
    {i j : Nat} (hij : i < j) (hj : j ≤ n) :
    sDel (sDel z i) (j - 1) = sDel (sDel z j) i := by
  apply Subtype.ext
  have hj_lt : j < z.val.length := by
    rw [z.2]
    omega
  exact list_sDel_comm z.val hij hj_lt

/-- For every superword `z : List.Vector B (n + 1)` and deletion indices `i < j ≤ n`, the
commuting double deletion `sDel (sDel z i) (j - 1)` lies in `dS (sDel z i) ∩ dS (sDel z j)`. -/
theorem sDel_sDel_mem_inter {n : Nat} (z : List.Vector B (n + 1))
    {i j : Nat} (hij : i < j) (hj : j ≤ n) :
    sDel (sDel z i) (j - 1) ∈ dS (sDel z i) ∩ dS (sDel z j) := by
  rw [Finset.mem_inter]
  refine ⟨?_, ?_⟩
  · rw [List.Vector.mem_dS]
    exact ⟨j - 1, by omega, rfl⟩
  · rw [List.Vector.mem_dS]
    exact ⟨i, by omega, sDel_sDel_comm z hij hj⟩

private lemma mem_dS_succ_iff {k : Nat} (X : List.Vector B (k + 1)) (Y : List.Vector B k) :
    Y ∈ dS X ↔ ∃ i : Nat, i ≤ k ∧ Y = sDel X i :=
  List.Vector.mem_dS X Y

/-! ### Part 2: Universal Upward Superword Clique Theorem & Alternating Helly Dichotomy -/

/-- **Universal Upward Superword Clique Theorem (`∀ n, ∀ z ∈ {0, 1}^{n+1}`)**:
Every deletion sphere `dS z` of a length-`(n + 1)` superword `z` is a conflict clique in `G_n`. -/
theorem dS_superword_isConflictClique {n : Nat} (z : List.Vector B (n + 1)) :
    IsConflictClique (dS z) := by
  intro x hx y hy hne
  rw [List.Vector.mem_dS] at hx hy
  rcases hx with ⟨i, hi, rfl⟩
  rcases hy with ⟨j, hj, rfl⟩
  have hij_ne : i ≠ j := by
    intro h_eq
    subst h_eq
    exact hne rfl
  rw [Finset.not_disjoint_iff]
  rcases Nat.lt_or_gt_of_ne hij_ne with h_lt | h_gt
  · exact ⟨sDel (sDel z i) (j - 1),
      (Finset.mem_inter.mp (sDel_sDel_mem_inter z h_lt hj)).1,
      (Finset.mem_inter.mp (sDel_sDel_mem_inter z h_lt hj)).2⟩
  · exact ⟨sDel (sDel z j) (i - 1),
      (Finset.mem_inter.mp (sDel_sDel_mem_inter z h_gt hi)).2,
      (Finset.mem_inter.mp (sDel_sDel_mem_inter z h_gt hi)).1⟩

/-- Every single-deletion-correcting code `C ⊆ {0, 1}^n` contains at most one codeword in the
deletion sphere `dS z` of any superword `z ∈ {0, 1}^{n+1}`. -/
theorem code_inter_dS_superword_card_le_one {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (z : List.Vector B (n + 1)) :
    (C ∩ dS z).card ≤ 1 := by
  let K : Finset (List.Vector B n) := dS z
  have h_filt : C ∩ K = C.filter (· ∈ K) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
  change (C ∩ K).card ≤ 1
  rw [h_filt]
  exact conflict_clique_card_filter_le_one C K hC (dS_superword_isConflictClique z)

/-- Alternating binary list `b, flip b, b, flip b, ...` of length `m` starting with bit `b`. -/
def altList : Nat → B → List B
  | 0, _ => []
  | k + 1, b => b :: altList k (B.flip b)

lemma altList_length : ∀ (m : Nat) (b : B), (altList m b).length = m
  | 0, _ => rfl
  | k + 1, b => by
    simp only [altList, List.length_cons, altList_length k (B.flip b)]

private lemma flip_flip_B (b : B) : B.flip (B.flip b) = b := by
  cases b
  · rfl
  · rfl

lemma runsList_altList_succ : ∀ (k : Nat) (b : B), runsList (altList (k + 1) b) = k + 1
  | 0, _ => rfl
  | k' + 1, b => by
    have h_ne : b ≠ B.flip b := by
      cases b
      · decide
      · decide
    have h_step : runsList (altList (k' + 2) b) =
        (if b = B.flip b then 0 else 1) + runsList (altList (k' + 1) (B.flip b)) := rfl
    rw [h_step, if_neg h_ne, runsList_altList_succ k' (B.flip b)]
    omega

/-- Alternating binary vector `0 1 0 1 ...` of length `m` starting with `B.O`. -/
def altVec (m : Nat) : List.Vector B m :=
  ⟨altList m B.O, altList_length m B.O⟩

/-- The upward superword clique `dS (altVec (n + 1))` has exact maximum run cardinality `n + 1`. -/
theorem dS_altVec_succ_card (n : Nat) :
    (dS (altVec (n + 1))).card = n + 1 := by
  rw [dS_card_eq_runsList (altVec (n + 1))]
  exact runsList_altList_succ n B.O

/-- **Alternating Double-Deletion Helly Lemma**: every single deletion of `altList (m + 2) b`
admits a second deletion recovering `altList m b`. -/
lemma exists_sDel_sDel_altList :
    ∀ (m : Nat) (b : B) (j : Nat),
      ∃ j' : Nat, j' ≤ m ∧ List.sDel (List.sDel (altList (m + 2) b) j) j' = altList m b
  | 0, b, j => by
    refine ⟨0, Nat.le_refl 0, ?_⟩
    cases j with
    | zero => rfl
    | succ _ => rfl
  | m' + 1, b, 0 => by
    refine ⟨0, Nat.zero_le (m' + 1), ?_⟩
    change List.sDel (B.flip b :: altList (m' + 1) (B.flip (B.flip b))) 0 = altList (m' + 1) b
    rw [List.sDel_zero, flip_flip_B]
  | m' + 1, b, j₁ + 1 => by
    obtain ⟨j₁', hj₁'_le, hj₁'_eq⟩ := exists_sDel_sDel_altList m' (B.flip b) j₁
    refine ⟨j₁' + 1, Nat.succ_le_succ hj₁'_le, ?_⟩
    have h_ne1 : altList (m' + 2) (B.flip b) ≠ [] := by
      intro h_nil
      have h_len := altList_length (m' + 2) (B.flip b)
      rw [h_nil] at h_len
      simp only [List.length_nil] at h_len
      omega
    have h_ne2 : List.sDel (altList (m' + 2) (B.flip b)) j₁ ≠ [] := by
      intro h_nil
      have h_len := List.length_sDel (altList (m' + 2) (B.flip b)) j₁
      rw [h_nil, altList_length] at h_len
      simp only [List.length_nil] at h_len
      omega
    change List.sDel (List.sDel (b :: altList (m' + 2) (B.flip b)) (j₁ + 1)) (j₁' + 1) =
      b :: altList m' (B.flip b)
    rw [List.sDel_cons b _ j₁ h_ne1, List.sDel_cons b _ j₁' h_ne2, hj₁'_eq]

/-- **Pure Alternating Superword Cliques Are Helly (`1 ≤ n`)**: every `x ∈ dS (altVec (n + 1))`
contains the common alternating shadow `altVec (n - 1)` in `dS x`. -/
theorem dS_altVec_succ_helly {n : Nat} (hn : 1 ≤ n) :
    ∀ x ∈ dS (altVec (n + 1)), altVec (n - 1) ∈ dS x := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 1 := ⟨n - 1, by omega⟩
  intro x hx
  rcases (mem_dS_succ_iff (altVec (m + 2)) x).mp hx with ⟨j, _, rfl⟩
  apply (mem_dS_succ_iff (sDel (altVec (m + 2)) j) (altVec m)).mpr
  obtain ⟨j', hj'_le, hj'_eq⟩ := exists_sDel_sDel_altList m B.O j
  refine ⟨j', hj'_le, ?_⟩
  apply Subtype.ext
  exact hj'_eq.symm

/-! ### Part 3: Size-`n` Pure & Size-`(n + 1)` Augmented Non-Helly Alternating Superword Cliques -/

private lemma list_sDel_head_I_of_II (xs : List B) (k : Nat) :
    ∃ tl : List B, List.sDel (B.I :: B.I :: xs) k = B.I :: tl := by
  cases k with
  | zero => exact ⟨xs, rfl⟩
  | succ k' => exact ⟨List.sDel (B.I :: xs) k', rfl⟩

private lemma list_sDel_OI_eq_of_head_I {xs tl : List B} {k : Nat}
    (h : List.sDel (B.O :: B.I :: xs) k = B.I :: tl) :
    B.I :: tl = B.I :: xs := by
  cases k with
  | zero => exact h.symm
  | succ k' =>
    change B.O :: List.sDel (B.I :: xs) k' = B.I :: tl at h
    nomatch h

/-- **Universal 3-Prefix Non-Helly Obstruction**: for any tail `t : List B`, no binary list can
simultaneously arise as a single deletion of `110 ++ t`, `010 ++ t`, and `011 ++ t`. -/
lemma no_common_list_sDel_three_prefixes (t : List B) (ys : List B)
    (h0 : ∃ k, ys = List.sDel (B.I :: B.I :: B.O :: t) k)
    (h1 : ∃ k, ys = List.sDel (B.O :: B.I :: B.O :: t) k)
    (h2 : ∃ k, ys = List.sDel (B.O :: B.I :: B.I :: t) k) :
    False := by
  rcases h0 with ⟨k0, hk0⟩
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  obtain ⟨tl, htl⟩ := list_sDel_head_I_of_II (B.O :: t) k0
  have h_ys : ys = B.I :: tl := hk0.trans htl
  have h_eq1 : B.I :: tl = B.I :: B.O :: t :=
    list_sDel_OI_eq_of_head_I (hk1.symm.trans h_ys)
  have h_eq2 : B.I :: tl = B.I :: B.I :: t :=
    list_sDel_OI_eq_of_head_I (hk2.symm.trans h_ys)
  have h_abs : B.I :: B.O :: t = B.I :: B.I :: t := h_eq1.symm.trans h_eq2
  nomatch h_abs

/-- Underlying list of the non-Helly alternating-tail superword `0 1 1 0 1 0 1 ...`
of length `n + 1` (for `n = m + 3 ≥ 3`). -/
def nonHellySuperList : Nat → List B
  | 0 => [B.O]
  | 1 => [B.O, B.I]
  | 2 => [B.O, B.I, B.I]
  | m + 3 => B.O :: B.I :: B.I :: altList (m + 1) B.O

lemma nonHellySuperList_length : ∀ n : Nat, (nonHellySuperList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 => by
    simp only [nonHellySuperList, List.length_cons, altList_length]

/-- Non-Helly alternating-tail superword `0 1 1 0 1 0 1 ...` in `{0, 1}^{n + 1}`. -/
def nonHellySuperword (n : Nat) : List.Vector B (n + 1) :=
  ⟨nonHellySuperList n, nonHellySuperList_length n⟩

/-- Underlying list of the companion alternating-tail codeword `1 0 1 1 0 1 0 ...` of length `n`. -/
def nonHellyCompanionList : Nat → List B
  | 0 => []
  | 1 => [B.I]
  | 2 => [B.I, B.O]
  | m + 3 => B.I :: B.O :: B.I :: altList m B.I

lemma nonHellyCompanionList_length : ∀ n : Nat, (nonHellyCompanionList n).length = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 => by
    simp only [nonHellyCompanionList, List.length_cons, altList_length]

/-- Companion codeword `1 0 1 ++ altList (n - 3) B.I` in `{0, 1}^n` that conflicts with every
member of `dS (nonHellySuperword n)` to form a size-`(n + 1)` non-Helly clique. -/
def nonHellyCompanion (n : Nat) : List.Vector B n :=
  ⟨nonHellyCompanionList n, nonHellyCompanionList_length n⟩

/-- **Size-`(n + 1)` Non-Helly Alternating Superword Clique (`3 ≤ n`)**:
`insert (nonHellyCompanion n) (dS (nonHellySuperword n))`. -/
def nonHellySuperClique (n : Nat) : Finset (List.Vector B n) :=
  insert (nonHellyCompanion n) (dS (nonHellySuperword n))

/-- `dS (nonHellySuperword n)` is a pure superword conflict clique of exact size `n` (`3 ≤ n`). -/
theorem dS_nonHellySuperword_card {n : Nat} (hn : 3 ≤ n) :
    (dS (nonHellySuperword n)).card = n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 3 := ⟨n - 3, by omega⟩
  rw [dS_card_eq_runsList (nonHellySuperword (m + 3))]
  have h_val : (nonHellySuperword (m + 3)).val =
      B.O :: B.I :: B.I :: altList (m + 1) B.O := rfl
  rw [h_val]
  have h_r1 : runsList (B.O :: B.I :: B.I :: altList (m + 1) B.O) =
      1 + runsList (B.I :: B.I :: altList (m + 1) B.O) := rfl
  have h_r2 : runsList (B.I :: B.I :: altList (m + 1) B.O) =
      0 + runsList (altList (m + 2) B.I) := rfl
  rw [h_r1, h_r2, runsList_altList_succ (m + 1) B.I]
  omega

/-- **Pure Superword Non-Helly Theorem (`3 ≤ n`)**: `dS (nonHellySuperword n)` has size `n`
and empty global common shadow intersection. -/
theorem dS_nonHellySuperword_empty_inter {n : Nat} (hn : 3 ≤ n) :
    ¬ ∃ y : List.Vector B (n - 1), ∀ x ∈ dS (nonHellySuperword n), y ∈ dS x := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 3 := ⟨n - 3, by omega⟩
  rintro ⟨y, hy⟩
  let z := nonHellySuperword (m + 3)
  have hz_val : z.val = B.O :: B.I :: B.I :: B.O :: altList m B.I := rfl
  have h0_mem : sDel z 0 ∈ dS z := by
    rw [List.Vector.mem_dS]
    exact ⟨0, by omega, rfl⟩
  have h1_mem : sDel z 1 ∈ dS z := by
    rw [List.Vector.mem_dS]
    exact ⟨1, by omega, rfl⟩
  have h3_mem : sDel z 3 ∈ dS z := by
    rw [List.Vector.mem_dS]
    exact ⟨3, by omega, rfl⟩
  have hy0 := (List.Vector.mem_dS (sDel z 0) y).mp (hy (sDel z 0) h0_mem)
  have hy1 := (List.Vector.mem_dS (sDel z 1) y).mp (hy (sDel z 1) h1_mem)
  have hy3 := (List.Vector.mem_dS (sDel z 3) y).mp (hy (sDel z 3) h3_mem)
  rcases hy0 with ⟨k0, _, hk0⟩
  rcases hy1 with ⟨k1, _, hk1⟩
  rcases hy3 with ⟨k3, _, hk3⟩
  have hs0 : (sDel z 0).val = B.I :: B.I :: B.O :: altList m B.I := rfl
  have hs1 : (sDel z 1).val = B.O :: B.I :: B.O :: altList m B.I := rfl
  have hs3 : (sDel z 3).val = B.O :: B.I :: B.I :: altList m B.I := by
    change B.O :: B.I :: B.I :: List.sDel (B.O :: altList m B.I) 0 =
      B.O :: B.I :: B.I :: altList m B.I
    rw [List.sDel_zero]
  exact no_common_list_sDel_three_prefixes (altList m B.I) y.val
    ⟨k0, by rw [← hs0]; exact congrArg Subtype.val hk0⟩
    ⟨k1, by rw [← hs1]; exact congrArg Subtype.val hk1⟩
    ⟨k3, by rw [← hs3]; exact congrArg Subtype.val hk3⟩

lemma nonHellyCompanion_notMem_dS {n : Nat} (hn : 3 ≤ n) :
    nonHellyCompanion n ∉ dS (nonHellySuperword n) := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 3 := ⟨n - 3, by omega⟩
  intro h_mem
  rw [mem_dS_succ_iff] at h_mem
  rcases h_mem with ⟨i, _, h_eq⟩
  have h_val : (nonHellyCompanion (m + 3)).val =
      (sDel (nonHellySuperword (m + 3)) i).val := congrArg Subtype.val h_eq
  cases i with
  | zero =>
    change B.I :: B.O :: B.I :: altList m B.I =
      B.I :: B.I :: B.O :: altList m B.I at h_val
    nomatch h_val
  | succ i' =>
    change B.I :: B.O :: B.I :: altList m B.I =
      B.O :: List.sDel (B.I :: B.I :: altList (m + 1) B.O) i' at h_val
    nomatch h_val

private lemma list_sDel_two_of_three (a b c : B) (xs : List B) :
    List.sDel (a :: b :: c :: xs) 2 = a :: b :: xs := by
  cases xs with
  | nil => rfl
  | cons d rest => rfl

private lemma nonHellyCompanion_conflicts_sDel (m : Nat) {i : Nat} (hi : i ≤ m + 3) :
    ¬ Disjoint (dS (nonHellyCompanion (m + 3)))
        (dS (sDel (nonHellySuperword (m + 3)) i)) := by
  let w := nonHellyCompanion (m + 3)
  let z := nonHellySuperword (m + 3)
  rw [Finset.not_disjoint_iff]
  cases i with
  | zero =>
    refine ⟨sDel w 2, ?_, ?_⟩
    · rw [List.Vector.mem_dS]
      exact ⟨2, by omega, rfl⟩
    · rw [List.Vector.mem_dS]
      refine ⟨1, by omega, ?_⟩
      apply Subtype.ext
      change List.sDel (B.I :: B.O :: B.I :: altList m B.I) 2 =
        List.sDel (B.I :: B.I :: B.O :: altList m B.I) 1
      rw [list_sDel_two_of_three]
      rfl
  | succ i1 =>
    cases i1 with
    | zero =>
      refine ⟨sDel w 2, ?_, ?_⟩
      · rw [List.Vector.mem_dS]
        exact ⟨2, by omega, rfl⟩
      · rw [List.Vector.mem_dS]
        refine ⟨0, by omega, ?_⟩
        apply Subtype.ext
        change List.sDel (B.I :: B.O :: B.I :: altList m B.I) 2 =
          List.sDel (B.O :: B.I :: B.O :: altList m B.I) 0
        rw [list_sDel_two_of_three]
        rfl
    | succ i2 =>
      cases i2 with
      | zero =>
        refine ⟨sDel w 2, ?_, ?_⟩
        · rw [List.Vector.mem_dS]
          exact ⟨2, by omega, rfl⟩
        · rw [List.Vector.mem_dS]
          refine ⟨0, by omega, ?_⟩
          apply Subtype.ext
          change List.sDel (B.I :: B.O :: B.I :: altList m B.I) 2 =
            List.sDel (B.O :: B.I :: B.O :: altList m B.I) 0
          rw [list_sDel_two_of_three]
          rfl
      | succ i3 =>
        cases i3 with
        | zero =>
          refine ⟨sDel w 1, ?_, ?_⟩
          · rw [List.Vector.mem_dS]
            exact ⟨1, by omega, rfl⟩
          · rw [List.Vector.mem_dS]
            refine ⟨0, by omega, ?_⟩
            apply Subtype.ext
            have hz3 : (sDel z 3).val = B.O :: B.I :: B.I :: altList m B.I := by
              change B.O :: B.I :: B.I :: List.sDel (B.O :: altList m B.I) 0 =
                B.O :: B.I :: B.I :: altList m B.I
              rw [List.sDel_zero]
            change (sDel w 1).val = List.sDel (sDel z 3).val 0
            rw [hz3]
            rfl
        | succ k =>
          cases m with
          | zero => omega
          | succ m' =>
            refine ⟨sDel w 0, ?_, ?_⟩
            · rw [List.Vector.mem_dS]
              exact ⟨0, by omega, rfl⟩
            · obtain ⟨j', hj'_le, hj'_eq⟩ :=
                exists_sDel_sDel_altList m' B.O (k + 1)
              rw [List.Vector.mem_dS]
              refine ⟨j' + 3, by omega, ?_⟩
              apply Subtype.ext
              have h_w0 : (sDel w 0).val =
                  [B.O, B.I, B.I] ++ altList m' B.O := rfl
              have h_ne1 : altList (m' + 2) B.O ≠ [] := by
                intro h_nil
                have h_len := altList_length (m' + 2) B.O
                rw [h_nil] at h_len
                simp only [List.length_nil] at h_len
                omega
              have h_zk : (sDel z (k + 4)).val =
                  [B.O, B.I, B.I] ++ List.sDel (altList (m' + 2) B.O) (k + 1) := by
                change List.sDel ([B.O, B.I, B.I] ++ altList (m' + 2) B.O) (k + 4) =
                  [B.O, B.I, B.I] ++ List.sDel (altList (m' + 2) B.O) (k + 1)
                have h_ge : ([B.O, B.I, B.I] : List B).length ≤ k + 4 := by
                  simp only [List.length_cons, List.length_nil]
                  omega
                have h_sub : k + 4 - ([B.O, B.I, B.I] : List B).length = k + 1 := by
                  simp only [List.length_cons, List.length_nil]
                  omega
                rw [List.sDel_append_of_ge _ _ _ h_ge h_ne1, h_sub]
              have h_ne2 : List.sDel (altList (m' + 2) B.O) (k + 1) ≠ [] := by
                intro h_nil
                have h_len := List.length_sDel (altList (m' + 2) B.O) (k + 1)
                rw [h_nil, altList_length] at h_len
                simp only [List.length_nil] at h_len
                omega
              change (sDel w 0).val = List.sDel (sDel z (k + 4)).val (j' + 3)
              rw [h_w0, h_zk]
              have h_ge2 : ([B.O, B.I, B.I] : List B).length ≤ j' + 3 := by
                simp only [List.length_cons, List.length_nil]
                omega
              have h_sub2 : j' + 3 - ([B.O, B.I, B.I] : List B).length = j' := by
                simp only [List.length_cons, List.length_nil]
                omega
              rw [List.sDel_append_of_ge _ _ _ h_ge2 h_ne2, h_sub2, hj'_eq]

/-- `nonHellySuperClique n` is a conflict clique in `{0, 1}^n` for all `3 ≤ n`. -/
theorem nonHellySuperClique_isConflictClique {n : Nat} (hn : 3 ≤ n) :
    IsConflictClique (nonHellySuperClique n) := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 3 := ⟨n - 3, by omega⟩
  intro x hx y hy hne
  unfold nonHellySuperClique at hx hy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx_ds
  · rcases hy with rfl | hy_ds
    · exact absurd rfl hne
    · rcases (mem_dS_succ_iff (nonHellySuperword (m + 3)) y).mp hy_ds with ⟨i, hi, rfl⟩
      exact nonHellyCompanion_conflicts_sDel m hi
  · rcases hy with rfl | hy_ds
    · rcases (mem_dS_succ_iff (nonHellySuperword (m + 3)) x).mp hx_ds with ⟨i, hi, rfl⟩
      exact fun hd => nonHellyCompanion_conflicts_sDel m hi hd.symm
    · exact dS_superword_isConflictClique (nonHellySuperword (m + 3)) x hx_ds y hy_ds hne

/-- `nonHellySuperClique n` has exact cardinality `n + 1` for all `3 ≤ n`. -/
theorem nonHellySuperClique_card {n : Nat} (hn : 3 ≤ n) :
    (nonHellySuperClique n).card = n + 1 := by
  unfold nonHellySuperClique
  rw [Finset.card_insert_of_notMem (nonHellyCompanion_notMem_dS hn)]
  exact congrArg (· + 1) (dS_nonHellySuperword_card hn)

/-- `nonHellySuperClique n` has empty global common shadow intersection for all `3 ≤ n`. -/
theorem nonHellySuperClique_empty_inter {n : Nat} (hn : 3 ≤ n) :
    ¬ ∃ y : List.Vector B (n - 1), ∀ x ∈ nonHellySuperClique n, y ∈ dS x := by
  rintro ⟨y, hy⟩
  exact dS_nonHellySuperword_empty_inter hn
    ⟨y, fun x hx => hy x (Finset.mem_insert_of_mem hx)⟩

/-- Every single-deletion-correcting code `C` intersects `nonHellySuperClique n` (`3 ≤ n`)
in at most one codeword. -/
theorem code_inter_nonHellySuperClique_card_le_one {n : Nat} (hn : 3 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C ∩ nonHellySuperClique n).card ≤ 1 := by
  have h_filt : C ∩ nonHellySuperClique n = C.filter (· ∈ nonHellySuperClique n) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
  rw [h_filt]
  exact conflict_clique_card_filter_le_one C (nonHellySuperClique n) hC
    (nonHellySuperClique_isConflictClique hn)

/-- **Arbitrarily Large Size-`(n + 1)` Non-Helly Superword Clique Theorem (`3 ≤ n`)**:
For every block length `n ≥ 3`, `nonHellySuperClique n` is a conflict clique of exact size
`n + 1` whose global common shadow intersection is empty. -/
theorem exists_size_succ_nonHelly_conflictClique {n : Nat} (hn : 3 ≤ n) :
    IsConflictClique (nonHellySuperClique n) ∧
      (nonHellySuperClique n).card = n + 1 ∧
      ¬ ∃ y : List.Vector B (n - 1), ∀ x ∈ nonHellySuperClique n, y ∈ dS x :=
  ⟨nonHellySuperClique_isConflictClique hn,
    nonHellySuperClique_card hn,
    nonHellySuperClique_empty_inter hn⟩

/-! ### Part 4: `2 ^ (n - 3)` Prefix & `2 ^ (n - 4)` Center-Word Hollow-`S^2` Non-Helly 4-Cliques -/

/-- Prefix-`abc` extension `(a :: b :: c :: w)` in `List.Vector B (m + 3)` for a tail `w`. -/
def pref3Vec {m : Nat} (a b c : B) (w : List.Vector B m) : List.Vector B (m + 3) :=
  ⟨a :: b :: c :: w.val, by simp only [List.length_cons, w.2]⟩

/-- 4-element hollow-`S^2` non-Helly conflict clique `{010, 011, 101, 110} ++ w` in
`{0, 1}^{m + 3}` parameterized by an arbitrary tail `w : List.Vector B m`. -/
def hollowTetraClique3 {m : Nat} (w : List.Vector B m) :
    Finset (List.Vector B (m + 3)) :=
  {pref3Vec B.O B.I B.O w, pref3Vec B.O B.I B.I w,
    pref3Vec B.I B.O B.I w, pref3Vec B.I B.I B.O w}

/-- Every `hollowTetraClique3 w` has exact cardinality `4`. -/
theorem hollowTetraClique3_card {m : Nat} (w : List.Vector B m) :
    (hollowTetraClique3 w).card = 4 := by
  unfold hollowTetraClique3
  have h01 : pref3Vec B.O B.I B.O w ≠ pref3Vec B.O B.I B.I w := by
    intro h
    have hv := congrArg Subtype.val h
    nomatch hv
  have h02 : pref3Vec B.O B.I B.O w ≠ pref3Vec B.I B.O B.I w := by
    intro h
    have hv := congrArg Subtype.val h
    nomatch hv
  have h03 : pref3Vec B.O B.I B.O w ≠ pref3Vec B.I B.I B.O w := by
    intro h
    have hv := congrArg Subtype.val h
    nomatch hv
  have h12 : pref3Vec B.O B.I B.I w ≠ pref3Vec B.I B.O B.I w := by
    intro h
    have hv := congrArg Subtype.val h
    nomatch hv
  have h13 : pref3Vec B.O B.I B.I w ≠ pref3Vec B.I B.I B.O w := by
    intro h
    have hv := congrArg Subtype.val h
    nomatch hv
  have h23 : pref3Vec B.I B.O B.I w ≠ pref3Vec B.I B.I B.O w := by
    intro h
    have hv := congrArg Subtype.val h
    nomatch hv
  have nm0 : pref3Vec B.O B.I B.O w ∉
      ({pref3Vec B.O B.I B.I w, pref3Vec B.I B.O B.I w,
        pref3Vec B.I B.I B.O w} : Finset (List.Vector B (m + 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01, h02, h03⟩
  have nm1 : pref3Vec B.O B.I B.I w ∉
      ({pref3Vec B.I B.O B.I w, pref3Vec B.I B.I B.O w} :
        Finset (List.Vector B (m + 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have nm2 : pref3Vec B.I B.O B.I w ∉
      ({pref3Vec B.I B.I B.O w} : Finset (List.Vector B (m + 3))) := by
    simp only [Finset.mem_singleton]
    exact h23
  rw [Finset.card_insert_of_notMem nm0, Finset.card_insert_of_notMem nm1,
    Finset.card_insert_of_notMem nm2, Finset.card_singleton]

private lemma pref3_conflict_aux {m : Nat} (u v : List.Vector B (m + 3))
    {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2)
    (h_eq : List.sDel u.val i = List.sDel v.val j) :
    ¬ Disjoint (dS u) (dS v) := by
  rw [Finset.not_disjoint_iff]
  refine ⟨sDel u i, ?_, ?_⟩
  · rw [List.Vector.mem_dS]
    exact ⟨i, by omega, rfl⟩
  · rw [List.Vector.mem_dS]
    refine ⟨j, by omega, ?_⟩
    exact Subtype.ext h_eq

/-- Every `hollowTetraClique3 w` is a conflict clique in `{0, 1}^{m + 3}`. -/
theorem hollowTetraClique3_isConflictClique {m : Nat} (w : List.Vector B m) :
    IsConflictClique (hollowTetraClique3 w) := by
  have c01 : ¬ Disjoint (dS (pref3Vec B.O B.I B.O w)) (dS (pref3Vec B.O B.I B.I w)) := by
    refine pref3_conflict_aux _ _ (i := 2) (j := 2) (by omega) (by omega) ?_
    change List.sDel (B.O :: B.I :: B.O :: w.val) 2 =
      List.sDel (B.O :: B.I :: B.I :: w.val) 2
    rw [list_sDel_two_of_three, list_sDel_two_of_three]
  have c02 : ¬ Disjoint (dS (pref3Vec B.O B.I B.O w)) (dS (pref3Vec B.I B.O B.I w)) := by
    refine pref3_conflict_aux _ _ (i := 0) (j := 2) (by omega) (by omega) ?_
    change List.sDel (B.O :: B.I :: B.O :: w.val) 0 =
      List.sDel (B.I :: B.O :: B.I :: w.val) 2
    rw [list_sDel_two_of_three]
    rfl
  have c03 : ¬ Disjoint (dS (pref3Vec B.O B.I B.O w)) (dS (pref3Vec B.I B.I B.O w)) :=
    pref3_conflict_aux _ _ (i := 0) (j := 0) (by omega) (by omega) rfl
  have c12 : ¬ Disjoint (dS (pref3Vec B.O B.I B.I w)) (dS (pref3Vec B.I B.O B.I w)) :=
    pref3_conflict_aux _ _ (i := 0) (j := 1) (by omega) (by omega) rfl
  have c13 : ¬ Disjoint (dS (pref3Vec B.O B.I B.I w)) (dS (pref3Vec B.I B.I B.O w)) := by
    refine pref3_conflict_aux _ _ (i := 0) (j := 2) (by omega) (by omega) ?_
    change List.sDel (B.O :: B.I :: B.I :: w.val) 0 =
      List.sDel (B.I :: B.I :: B.O :: w.val) 2
    rw [list_sDel_two_of_three]
    rfl
  have c23 : ¬ Disjoint (dS (pref3Vec B.I B.O B.I w)) (dS (pref3Vec B.I B.I B.O w)) := by
    refine pref3_conflict_aux _ _ (i := 2) (j := 0) (by omega) (by omega) ?_
    change List.sDel (B.I :: B.O :: B.I :: w.val) 2 =
      List.sDel (B.I :: B.I :: B.O :: w.val) 0
    rw [list_sDel_two_of_three]
    rfl
  intro x hx y hy hne
  unfold hollowTetraClique3 at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact c01
  · exact c02
  · exact c03
  · exact fun hd => c01 hd.symm
  · exact absurd rfl hne
  · exact c12
  · exact c13
  · exact fun hd => c02 hd.symm
  · exact fun hd => c12 hd.symm
  · exact absurd rfl hne
  · exact c23
  · exact fun hd => c03 hd.symm
  · exact fun hd => c13 hd.symm
  · exact fun hd => c23 hd.symm
  · exact absurd rfl hne

/-- Every `hollowTetraClique3 w` is non-Helly (its 4-way shadow intersection is empty). -/
theorem hollowTetraClique3_empty_inter {m : Nat} (w : List.Vector B m) :
    ¬ ∃ y : List.Vector B (m + 2), ∀ x ∈ hollowTetraClique3 w, y ∈ dS x := by
  rintro ⟨y, hy⟩
  have h0 : y ∈ dS (pref3Vec B.I B.I B.O w) := by
    apply hy
    unfold hollowTetraClique3
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have h1 : y ∈ dS (pref3Vec B.O B.I B.O w) := by
    apply hy
    unfold hollowTetraClique3
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  have h2 : y ∈ dS (pref3Vec B.O B.I B.I w) := by
    apply hy
    unfold hollowTetraClique3
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  rcases (mem_dS_succ_iff _ y).mp h0 with ⟨k0, _, hk0⟩
  rcases (mem_dS_succ_iff _ y).mp h1 with ⟨k1, _, hk1⟩
  rcases (mem_dS_succ_iff _ y).mp h2 with ⟨k2, _, hk2⟩
  exact no_common_list_sDel_three_prefixes w.val y.val
    ⟨k0, congrArg Subtype.val hk0⟩
    ⟨k1, congrArg Subtype.val hk1⟩
    ⟨k2, congrArg Subtype.val hk2⟩

/-- The tail map `w ↦ hollowTetraClique3 w` is injective across all `w : List.Vector B m`. -/
theorem hollowTetraClique3_injective (m : Nat) :
    Function.Injective (hollowTetraClique3 (m := m)) := by
  intro w1 w2 h_eq
  have h_mem : pref3Vec B.O B.I B.O w1 ∈ hollowTetraClique3 w2 := by
    rw [← h_eq]
    unfold hollowTetraClique3
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  unfold hollowTetraClique3 at h_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at h_mem
  rcases h_mem with h0 | h1 | h2 | h3
  · apply Subtype.ext
    have hv := congrArg Subtype.val h0
    change B.O :: B.I :: B.O :: w1.val = B.O :: B.I :: B.O :: w2.val at hv
    exact (List.cons.inj (List.cons.inj (List.cons.inj hv).2).2).2
  · have hv := congrArg Subtype.val h1
    nomatch hv
  · have hv := congrArg Subtype.val h2
    nomatch hv
  · have hv := congrArg Subtype.val h3
    nomatch hv

private lemma card_univ_vec_B_local (m : Nat) :
    (Finset.univ : Finset (List.Vector B m)).card = 2 ^ m := by
  rw [Finset.card_univ]
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin m]

/-- Across all tails `w ∈ {0, 1}^m`, `hollowTetraClique3` produces `2 ^ m` (`= 2 ^ (n - 3)`
for `n = m + 3`) pairwise-distinct hollow-`S^2` non-Helly 4-cliques. -/
theorem card_image_hollowTetraClique3 (m : Nat) :
    ((Finset.univ : Finset (List.Vector B m)).image
      (hollowTetraClique3 (m := m))).card = 2 ^ m := by
  rw [Finset.card_image_of_injective _ (hollowTetraClique3_injective m),
    card_univ_vec_B_local m]

/-- **Center-Word Balanced-Prefix Non-Helly 4-Clique (`{0100, 0110, 1010, 1100} ++ w`)**:
For every tail `w : List.Vector B m` (`n = m + 4 ≥ 4`), each of the four 4-bit prefixes has
balanced center Hamming weight `2`, forming a hollow-`S^2` non-Helly 4-clique in
`{0, 1}^{m + 4}`. -/
def centerFourClique {m : Nat} (w : List.Vector B m) :
    Finset (List.Vector B (m + 4)) :=
  hollowTetraClique3 (B.O ::ᵥ w)

/-- Every `centerFourClique w` has exact cardinality `4`. -/
theorem centerFourClique_card {m : Nat} (w : List.Vector B m) :
    (centerFourClique w).card = 4 :=
  hollowTetraClique3_card (B.O ::ᵥ w)

/-- Every `centerFourClique w` is a conflict clique in `{0, 1}^{m + 4}`. -/
theorem centerFourClique_isConflictClique {m : Nat} (w : List.Vector B m) :
    IsConflictClique (centerFourClique w) :=
  hollowTetraClique3_isConflictClique (B.O ::ᵥ w)

/-- Every `centerFourClique w` has empty global 4-way shadow intersection. -/
theorem centerFourClique_empty_inter {m : Nat} (w : List.Vector B m) :
    ¬ ∃ y : List.Vector B (m + 3), ∀ x ∈ centerFourClique w, y ∈ dS x :=
  hollowTetraClique3_empty_inter (B.O ::ᵥ w)

/-- The map `w ↦ centerFourClique w` is injective across all `2 ^ m` tails `w : List.Vector B m`. -/
theorem centerFourClique_injective (m : Nat) :
    Function.Injective (centerFourClique (m := m)) := by
  intro w1 w2 h_eq
  have h_cons : (B.O ::ᵥ w1) = (B.O ::ᵥ w2) :=
    hollowTetraClique3_injective (m + 1) h_eq
  apply Subtype.ext
  have hv : B.O :: w1.val = B.O :: w2.val := congrArg Subtype.val h_cons
  exact (List.cons.inj hv).2

/-- **`2 ^ (n - 4)` Center-Word Hollow-`S^2` Non-Helly 4-Cliques (`n = m + 4`)**:
For every `m : Nat` (`n = m + 4 ≥ 4`), `centerFourClique` yields `2 ^ m = 2 ^ (n - 4)`
pairwise-distinct 4-element non-Helly conflict cliques in `{0, 1}^{m + 4}`. -/
theorem card_image_centerFourClique (m : Nat) :
    ((Finset.univ : Finset (List.Vector B m)).image
      (centerFourClique (m := m))).card = 2 ^ m := by
  rw [Finset.card_image_of_injective _ (centerFourClique_injective m),
    card_univ_vec_B_local m]
