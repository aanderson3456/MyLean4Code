/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.RootDualN9
import VTlean.PrefixShadowClosure

/-!
# Prefix-Bit Slicing (`C|_0`, `C|_1`), Cross-Slice Bipartite Exclusion & Inductive Step Bounds

This Round-5 Pillar-6 module formalizes all-`n` prefix-bit slicing of single-deletion-correcting
codes (`sliceHead b C`) and establishes:

1. **Exact Head-Slice Partition & Deletion-Disjointness Inheritance**:
   - `sliceHead_preserves_optimalCandidate`: every prefix slice `sliceHead b C` of an
     `is_OptimalCodeCandidate C` is itself an `is_OptimalCodeCandidate` for all `n : Nat`.
   - `card_eq_sliceHead_O_add_I`: `C.card = (sliceHead B.O C).card + (sliceHead B.I C).card`.

2. **Cross-Slice Bipartite Shadow Exclusion Law**:
   For `C : Finset (List.Vector B (m + 2))` and `y : List.Vector B m`:
   - `B.I ::ᵥ y ∈ sliceHead B.O C` and `y ∈ (sliceHead B.I C).biUnion dS` cannot both hold
     (`cross_slice_bipartite_exclusion_O_I`), because `B.O ::ᵥ B.I ::ᵥ y ∈ C` and `B.I ::ᵥ x ∈ C`
     (`y ∈ dS x`) would collide on the common deletion shadow `B.I ::ᵥ y`.
   - Dually, `B.O ::ᵥ y ∈ sliceHead B.I C` excludes `y ∈ (sliceHead B.O C).biUnion dS`
     (`cross_slice_bipartite_exclusion_I_O`).

3. **Strengthened Cross-Slice & Inductive Cardinality Bounds**:
   - `(sliceHead B.O C).card + ((sliceHead B.I C).biUnion dS).card ≤
       (sliceHead B.O (sliceHead B.O C)).card + 2 ^ m` (and its `O ↔ I` dual),
   - `C.card ≤ (sliceHead B.O (sliceHead B.O C)).card + 2 ^ m`,
   - `inductive_step_card_le_two_mul` (`M(n + 1) ≤ 2 * M(n)`) and `inductive_pow_step_card_le`,
   - Unconditional corollaries at `n = 10, 11, 12` derived from `absolute_optimality_up_to_9`.
-/

open B List.Vector Finset

section HeadSlicing

/-- Prefix-bit fiber `C|_b = {x ∈ {0,1}^n | b ::ᵥ x ∈ C}` of a length-`(n + 1)` code `C`. -/
def sliceHead {n : Nat} (b : B) (C : Finset (List.Vector B (n + 1))) :
    Finset (List.Vector B n) :=
  (Finset.univ : Finset (List.Vector B n)).filter (fun x => (b ::ᵥ x) ∈ C)

@[simp]
lemma mem_sliceHead {n : Nat} (b : B) (C : Finset (List.Vector B (n + 1)))
    (x : List.Vector B n) :
    x ∈ sliceHead b C ↔ (b ::ᵥ x) ∈ C := by
  simp [sliceHead]

private lemma card_vector_B_pow_slice (m : Nat) :
    Fintype.card (List.Vector B m) = 2 ^ m := by
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin m]

private lemma sDel_cons_succ {m : Nat} (b : B) (x : List.Vector B (m + 1)) (i : Nat) :
    sDel (b ::ᵥ x) (i + 1) = b ::ᵥ sDel x i := by
  apply Subtype.ext
  have hx_ne : x.val ≠ [] := by
    intro hnil
    have hlen : x.val.length = m + 1 := x.property
    rw [hnil] at hlen
    exact Nat.succ_ne_zero m hlen.symm
  change List.sDel (b :: x.val) (i + 1) = b :: List.sDel x.val i
  exact List.sDel_cons b x.val i hx_ne

/-- Slicing a single-deletion-correcting code by leading bit `b` preserves deletion-disjointness
for every `n : Nat`. -/
theorem sliceHead_preserves_optimalCandidate {n : Nat} (b : B)
    (C : Finset (List.Vector B (n + 1))) (hC : is_OptimalCodeCandidate C) :
    is_OptimalCodeCandidate (sliceHead b C) := by
  intro x hx y hy hxy
  rw [mem_sliceHead] at hx hy
  cases n with
  | zero =>
    exfalso
    apply hxy
    apply Subtype.ext
    rw [List.eq_nil_of_length_eq_zero x.property, List.eq_nil_of_length_eq_zero y.property]
  | succ m =>
    rw [Finset.disjoint_left]
    intro d hdx hdy
    rw [mem_dS] at hdx hdy
    rcases hdx with ⟨i, hi, rfl⟩
    rcases hdy with ⟨j, hj, h_eq⟩
    have hbx_ne_by : (b ::ᵥ x) ≠ (b ::ᵥ y) := by
      intro hcons
      apply hxy
      apply Subtype.ext
      have hval : (b ::ᵥ x).val = (b ::ᵥ y).val := congrArg Subtype.val hcons
      exact (List.cons.inj hval).2
    have hdisj := hC (b ::ᵥ x) hx (b ::ᵥ y) hy hbx_ne_by
    have hmem_x : (b ::ᵥ sDel x i) ∈ dS (b ::ᵥ x) :=
      (mem_dS (b ::ᵥ x) (b ::ᵥ sDel x i)).mpr ⟨i + 1, by omega, (sDel_cons_succ b x i).symm⟩
    have hmem_y : (b ::ᵥ sDel x i) ∈ dS (b ::ᵥ y) := by
      refine (mem_dS (b ::ᵥ y) (b ::ᵥ sDel x i)).mpr ⟨j + 1, by omega, ?_⟩
      rw [h_eq]
      exact (sDel_cons_succ b y j).symm
    exact Finset.disjoint_left.mp hdisj hmem_x hmem_y

/-- Exact head-bit cardinality partition `|C| = |C|_0| + |C|_1|`. -/
theorem card_eq_sliceHead_O_add_I {n : Nat}
    (C : Finset (List.Vector B (n + 1))) :
    C.card = (sliceHead B.O C).card + (sliceHead B.I C).card := by
  let imgO : Finset (List.Vector B (n + 1)) := (sliceHead B.O C).image (fun x => B.O ::ᵥ x)
  let imgI : Finset (List.Vector B (n + 1)) := (sliceHead B.I C).image (fun x => B.I ::ᵥ x)
  have h_union : C = imgO ∪ imgI := by
    ext z
    simp only [imgO, imgI, Finset.mem_union, Finset.mem_image, mem_sliceHead]
    constructor
    · intro hz
      have h_decomp : z.head ::ᵥ z.tail = z := List.Vector.cons_head_tail z
      have h_in : (z.head ::ᵥ z.tail) ∈ C := by
        rw [h_decomp]
        exact hz
      cases hhead : z.head
      · rw [hhead] at h_in h_decomp
        exact Or.inl ⟨z.tail, h_in, h_decomp⟩
      · rw [hhead] at h_in h_decomp
        exact Or.inr ⟨z.tail, h_in, h_decomp⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  have h_disj : Disjoint imgO imgI := by
    rw [Finset.disjoint_left]
    intro z hzO hzI
    simp only [imgO, imgI, Finset.mem_image] at hzO hzI
    rcases hzO with ⟨x, _, hx_eq⟩
    rcases hzI with ⟨y, _, hy_eq⟩
    have hval : (B.O ::ᵥ x).val = (B.I ::ᵥ y).val :=
      congrArg Subtype.val (hx_eq.trans hy_eq.symm)
    have hbit : B.O = B.I := (List.cons.inj hval).1
    cases hbit
  have h_inj : ∀ b : B, Function.Injective (fun x : List.Vector B n => b ::ᵥ x) := by
    intro b x y hxy
    apply Subtype.ext
    have hval : (b ::ᵥ x).val = (b ::ᵥ y).val := congrArg Subtype.val hxy
    exact (List.cons.inj hval).2
  calc
    C.card = (imgO ∪ imgI).card := congrArg Finset.card h_union
    _ = imgO.card + imgI.card := Finset.card_union_of_disjoint h_disj
    _ = (sliceHead B.O C).card + (sliceHead B.I C).card := by
      rw [Finset.card_image_of_injective _ (h_inj B.O),
        Finset.card_image_of_injective _ (h_inj B.I)]

end HeadSlicing

section CrossSliceBipartiteExclusion

variable {m : Nat}

/-- General opposite-head Cross-Slice Bipartite Shadow Exclusion: for `b1 ≠ b2`, a codeword
`b1 ::ᵥ b2 ::ᵥ y ∈ C` (`b2 ::ᵥ y ∈ sliceHead b1 C`) and a deletion shadow
`y ∈ (sliceHead b2 C).biUnion dS` cannot coexist because both produce shadow `b2 ::ᵥ y`. -/
theorem cross_slice_bipartite_exclusion {b1 b2 : B} (hb : b1 ≠ b2)
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C)
    (y : List.Vector B m) :
    ¬ ((b2 ::ᵥ y) ∈ sliceHead b1 C ∧ y ∈ (sliceHead b2 C).biUnion dS) := by
  rintro ⟨hy1, hy2⟩
  rw [mem_sliceHead] at hy1
  have hy2' : y ∈ ((sliceHead b2 C).biUnion dS : Finset (List.Vector B m)) := hy2
  rcases Finset.mem_biUnion.mp hy2' with ⟨x, hx2, hyx⟩
  rw [mem_sliceHead] at hx2
  rcases (mem_dS x y).mp hyx with ⟨j, hj, rfl⟩
  let u : List.Vector B (m + 2) := b1 ::ᵥ b2 ::ᵥ sDel x j
  let v : List.Vector B (m + 2) := b2 ::ᵥ x
  have huv_ne : u ≠ v := by
    intro heq
    have hval : u.val = v.val := congrArg Subtype.val heq
    exact hb (List.cons.inj hval).1
  have h_in_u : (b2 ::ᵥ sDel x j) ∈ dS u := by
    refine (mem_dS u (b2 ::ᵥ sDel x j)).mpr ⟨0, Nat.zero_le _, ?_⟩
    apply Subtype.ext
    change (b2 :: (sDel x j).val) = List.sDel (b1 :: b2 :: (sDel x j).val) 0
    rfl
  have h_in_v : (b2 ::ᵥ sDel x j) ∈ dS v :=
    (mem_dS v (b2 ::ᵥ sDel x j)).mpr ⟨j + 1, by omega, (sDel_cons_succ b2 x j).symm⟩
  exact Finset.disjoint_left.mp (hC u hy1 v hx2 huv_ne) h_in_u h_in_v

/-- **Cross-Slice Bipartite Shadow Exclusion Law (`01` vs `1*`)**: `B.I ::ᵥ y ∈ sliceHead B.O C`
and `y ∈ (sliceHead B.I C).biUnion dS` cannot both hold. -/
theorem cross_slice_bipartite_exclusion_O_I
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C)
    (y : List.Vector B m) :
    ¬ ((B.I ::ᵥ y) ∈ sliceHead B.O C ∧ y ∈ (sliceHead B.I C).biUnion dS) :=
  cross_slice_bipartite_exclusion (by decide) C hC y

/-- **Dual Cross-Slice Bipartite Shadow Exclusion Law (`10` vs `0*`)**:
`B.O ::ᵥ y ∈ sliceHead B.I C` and `y ∈ (sliceHead B.O C).biUnion dS` cannot both hold. -/
theorem cross_slice_bipartite_exclusion_I_O
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C)
    (y : List.Vector B m) :
    ¬ ((B.O ::ᵥ y) ∈ sliceHead B.I C ∧ y ∈ (sliceHead B.O C).biUnion dS) :=
  cross_slice_bipartite_exclusion (by decide) C hC y

/-- Disjointness inside `{0,1}^m` between the `01`-prefix fiber `sliceHead B.I (sliceHead B.O C)`
and the shadow footprint `(sliceHead B.I C).biUnion dS`. -/
lemma disjoint_sliceHead_OI_biUnion_dS_I
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C) :
    Disjoint (sliceHead B.I (sliceHead B.O C)) ((sliceHead B.I C).biUnion dS) := by
  rw [Finset.disjoint_left]
  intro y hyOI hyI
  rw [mem_sliceHead] at hyOI
  exact cross_slice_bipartite_exclusion_O_I C hC y ⟨hyOI, hyI⟩

/-- Dual disjointness inside `{0,1}^m` between `sliceHead B.O (sliceHead B.I C)` and
`(sliceHead B.O C).biUnion dS`. -/
lemma disjoint_sliceHead_IO_biUnion_dS_O
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C) :
    Disjoint (sliceHead B.O (sliceHead B.I C)) ((sliceHead B.O C).biUnion dS) := by
  rw [Finset.disjoint_left]
  intro y hyIO hyO
  rw [mem_sliceHead] at hyIO
  exact cross_slice_bipartite_exclusion_I_O C hC y ⟨hyIO, hyO⟩

/-- **Strengthened Cross-Slice Inequality (`O`-slice + `I`-shadows)**:
`|C|_0| + |⋃_{x ∈ C|_1} dS(x)| ≤ |C|_{00}| + 2^m`. -/
theorem sliceHead_O_card_add_biUnion_I_le
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C) :
    (sliceHead B.O C).card + ((sliceHead B.I C).biUnion dS).card ≤
      (sliceHead B.O (sliceHead B.O C)).card + 2 ^ m := by
  have h_split :
      (sliceHead B.O C).card =
        (sliceHead B.O (sliceHead B.O C)).card +
          (sliceHead B.I (sliceHead B.O C)).card :=
    card_eq_sliceHead_O_add_I (sliceHead B.O C)
  have h_disj := disjoint_sliceHead_OI_biUnion_dS_I C hC
  let shadowI : Finset (List.Vector B m) := (sliceHead B.I C).biUnion dS
  have h_disj' : Disjoint (sliceHead B.I (sliceHead B.O C)) shadowI := h_disj
  have h_pack :
      (sliceHead B.I (sliceHead B.O C)).card + shadowI.card ≤ 2 ^ m := by
    rw [← Finset.card_union_of_disjoint h_disj']
    calc
      (sliceHead B.I (sliceHead B.O C) ∪ shadowI).card ≤
          (Finset.univ : Finset (List.Vector B m)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ m := by rw [Finset.card_univ, card_vector_B_pow_slice m]
  change (sliceHead B.O C).card + shadowI.card ≤
    (sliceHead B.O (sliceHead B.O C)).card + 2 ^ m
  omega

/-- **Dual Strengthened Cross-Slice Inequality (`I`-slice + `O`-shadows)**:
`|C|_1| + |⋃_{x ∈ C|_0} dS(x)| ≤ |C|_{11}| + 2^m`. -/
theorem sliceHead_I_card_add_biUnion_O_le
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C) :
    (sliceHead B.I C).card + ((sliceHead B.O C).biUnion dS).card ≤
      (sliceHead B.I (sliceHead B.I C)).card + 2 ^ m := by
  have h_split :
      (sliceHead B.I C).card =
        (sliceHead B.O (sliceHead B.I C)).card +
          (sliceHead B.I (sliceHead B.I C)).card :=
    card_eq_sliceHead_O_add_I (sliceHead B.I C)
  have h_disj := disjoint_sliceHead_IO_biUnion_dS_O C hC
  let shadowO : Finset (List.Vector B m) := (sliceHead B.O C).biUnion dS
  have h_disj' : Disjoint (sliceHead B.O (sliceHead B.I C)) shadowO := h_disj
  have h_pack :
      (sliceHead B.O (sliceHead B.I C)).card + shadowO.card ≤ 2 ^ m := by
    rw [← Finset.card_union_of_disjoint h_disj']
    calc
      (sliceHead B.O (sliceHead B.I C) ∪ shadowO).card ≤
          (Finset.univ : Finset (List.Vector B m)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ m := by rw [Finset.card_univ, card_vector_B_pow_slice m]
  change (sliceHead B.I C).card + shadowO.card ≤
    (sliceHead B.I (sliceHead B.I C)).card + 2 ^ m
  omega

/-- Two-step skip recurrence `|C| ≤ |C|_{00}| + 2^m` deduced from Cross-Slice Shadow Exclusion
because every codeword in `C|_1` emits at least one disjoint deletion shadow. -/
theorem card_le_sliceHead_OO_add_two_pow
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (sliceHead B.O (sliceHead B.O C)).card + 2 ^ m := by
  have h_part := card_eq_sliceHead_O_add_I C
  have hI_opt := sliceHead_preserves_optimalCandidate B.I C hC
  have hI_disj : (sliceHead B.I C : Set (List.Vector B (m + 1))).PairwiseDisjoint dS := hI_opt
  have hI_le_biUnion : (sliceHead B.I C).card ≤ ((sliceHead B.I C).biUnion dS).card := by
    rw [Finset.card_biUnion hI_disj]
    have h_one : ∀ x ∈ sliceHead B.I C, 1 ≤ (dS x).card := by
      intro x _
      rw [Finset.one_le_card]
      exact ⟨sDel x 0, (mem_dS x (sDel x 0)).mpr ⟨0, Nat.zero_le _, rfl⟩⟩
    calc
      (sliceHead B.I C).card = ∑ _x ∈ sliceHead B.I C, 1 := by simp
      _ ≤ ∑ x ∈ sliceHead B.I C, (dS x).card := Finset.sum_le_sum h_one
  have h_cross := sliceHead_O_card_add_biUnion_I_le C hC
  omega

end CrossSliceBipartiteExclusion

section InductiveStepCorollaries

/-- **Inductive Doubling Step (`M(n + 1) ≤ 2 * M(n)`)**: Any upper bound `Bnd` valid for all
length-`n` single-deletion-correcting codes implies the upper bound `2 * Bnd` at length `n + 1`. -/
theorem inductive_step_card_le_two_mul {n Bnd : Nat}
    (h_base : ∀ S : Finset (List.Vector B n), is_OptimalCodeCandidate S → S.card ≤ Bnd)
    (C : Finset (List.Vector B (n + 1))) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 2 * Bnd := by
  have hO : (sliceHead B.O C).card ≤ Bnd :=
    h_base (sliceHead B.O C) (sliceHead_preserves_optimalCandidate B.O C hC)
  have hI : (sliceHead B.I C).card ≤ Bnd :=
    h_base (sliceHead B.I C) (sliceHead_preserves_optimalCandidate B.I C hC)
  have h_sum := card_eq_sliceHead_O_add_I C
  omega

/-- Iterated `k`-step inductive bound `M(n + k) ≤ 2^k * M(n)`. -/
theorem inductive_pow_step_card_le {n Bnd : Nat} :
    ∀ (k : Nat),
      (∀ S : Finset (List.Vector B n), is_OptimalCodeCandidate S → S.card ≤ Bnd) →
      ∀ (C : Finset (List.Vector B (n + k))), is_OptimalCodeCandidate C →
        C.card ≤ 2 ^ k * Bnd
  | 0, h_base, C, hC => by
    simpa using h_base C hC
  | k + 1, h_base, C, hC => by
    have h_prev := inductive_pow_step_card_le k h_base
    have h_step := inductive_step_card_le_two_mul h_prev C hC
    calc
      C.card ≤ 2 * (2 ^ k * Bnd) := h_step
      _ = 2 ^ (k + 1) * Bnd := by ring

/-- Unconditional length-`10` upper bound `|C| ≤ 104` (`2 * |VT_0(9)|`) derived via 1-step prefix
slicing from `absolute_optimality_n9` (`|VT_0(9)| = 52`). -/
theorem unconditional_slice_bound_n10
    (C : Finset (List.Vector B 10)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 104 := by
  have h2 := inductive_step_card_le_two_mul absolute_optimality_n9 C hC
  rw [RootDualN9.vt0_card_n9] at h2
  exact h2

/-- Unconditional length-`11` upper bound `|C| ≤ 208` (`4 * |VT_0(9)|`) derived via 2-step prefix
slicing from `absolute_optimality_n9`. -/
theorem unconditional_slice_bound_n11
    (C : Finset (List.Vector B 11)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 208 := by
  have h4 := inductive_pow_step_card_le 2 absolute_optimality_n9 C hC
  rw [RootDualN9.vt0_card_n9] at h4
  simpa using h4

/-- Unconditional length-`12` upper bound `|C| ≤ 416` (`8 * |VT_0(9)|`) derived via 3-step prefix
slicing from `absolute_optimality_n9`. -/
theorem unconditional_slice_bound_n12
    (C : Finset (List.Vector B 12)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 416 := by
  have h8 := inductive_pow_step_card_le 3 absolute_optimality_n9 C hC
  rw [RootDualN9.vt0_card_n9] at h8
  simpa using h8

end InductiveStepCorollaries
