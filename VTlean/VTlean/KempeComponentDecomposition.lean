/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.SuperShadowKempeInflation
import VTlean.C2ReverseObstruction
import VTlean.KleinianD2Theta

/-!
# KempeComponentDecomposition: Connected Kempe Islands & Local Island Balance

This module formalizes **Round 6 (Pillar 3)**: the finite connected-component calculus of
shared-shadow Kempe islands on `{0, 1}^n`, disjoint shadow envelopes across distinct islands,
`rev`-closed and singleton Kempe island balance, and the reduction of Open Gate #1 from
`StrictlySplitKempeClosure n` to `LocalKempeIslandBalance n`:

1. **Finite Conflict-Shadow Reachability (`kempeComponent U x`)**:
   - Defines `kempeStep`, `kempeIter`, and `kempeComponent U x` via `U.card`-step finset
     reflexive-transitive closure under shared-shadow adjacency `¬ Disjoint (dS u) (dS v)`.
   - Proves exact fixed-point stabilization (`kempeStep_kempeComponent_eq`), reflexivity on `U`
     (`mem_kempeComponent_self`), symmetry (`kempeComponent_symm`), transitivity
     (`kempeComponent_trans`), equality of intersecting islands
     (`kempeComponent_eq_of_inter_nonempty`), idempotence (`kempeComponent_idem`), and
     **Disjoint Shadow Envelopes across Distinct Kempe Islands**
     (`disjoint_biUnion_dS_of_kempeComponent_ne`).
2. **`rev`-Equivariant & Singleton Kempe Islands (`kempeDiff C (revCode C)`)**:
   - Proves `revCode_kempeComponent`: `revCode (kempeComponent U x) =
     kempeComponent (revCode U) (revVec x)`.
   - Proves singleton island isolation & balance (`singleton_island_of_isolated_from_revDiff`,
     `singleton_island_revVec_balance`, `no_singleton_rev_island_of_inclusion_maximal`) when
     `x ∈ C \ revCode C` is isolated from `revCode C \ C`, plus general `rev`-closed island
     cardinality and shadow-volume conservation (`rev_closed_island_card_and_shadow_balance`).
3. **Connected Island Extraction & `LocalKempeIslandBalance n` Reduction**:
   - Proves `envelope_subset_iff_disjoint_complement`: local shadow-envelope confinement
     `U.biUnion dS ⊆ (V.biUnion dS) ∪ missingShadows C` is equivalent to global conflict-freeness
     `Disjoint (U.biUnion dS) ((C \ V).biUnion dS)`.
   - Formulates `LocalKempeIslandBalance n` and proves
     `LocalKempeIslandBalance_imp_StrictlySplitKempeClosure`
     (`LocalKempeIslandBalance n → StrictlySplitKempeClosure n`), chaining directly into
     `AsymptoticReverseC2Completion n`, plus `exists_improving_connected_kempe_island` decomposing
     any multi-component Kempe exchange into a single connected Kempe island.
-/

open B List.Vector Finset BigOperators

section KempeReachabilityAndIslands

variable {n : Nat}

/-- Shared-shadow conflict adjacency on `List.Vector B n`: `dS u` and `dS v` overlap. -/
def shadowAdj (u v : List.Vector B n) : Prop :=
  ¬ Disjoint (dS u) (dS v)

lemma shadowAdj_refl (x : List.Vector B n) : shadowAdj x x := by
  unfold shadowAdj
  intro hdisj
  rcases dS_nonempty x with ⟨y, hy⟩
  exact Finset.disjoint_left.mp hdisj hy hy

lemma shadowAdj_symm {u v : List.Vector B n} (h : shadowAdj u v) : shadowAdj v u :=
  fun hdisj => h hdisj.symm

/-- One-step shared-shadow neighborhood expansion of `S` inside a finite universe `U`. -/
def kempeStep (U S : Finset (List.Vector B n)) : Finset (List.Vector B n) :=
  S ∪ U.filter (fun z => ∃ w ∈ S, ¬ Disjoint (dS w) (dS z))

/-- `k`-step iterated shared-shadow expansion of `S` inside `U`. -/
def kempeIter (U : Finset (List.Vector B n)) :
    Nat → Finset (List.Vector B n) → Finset (List.Vector B n)
  | 0, S => S
  | k + 1, S => kempeStep U (kempeIter U k S)

/-- Connected Kempe island of `x` in `U` under shared-shadow adjacency (`¬ Disjoint (dS u) (dS v)`),
defined via `U.card`-step finset reflexive-transitive closure. -/
def kempeComponent (U : Finset (List.Vector B n)) (x : List.Vector B n) :
    Finset (List.Vector B n) :=
  kempeIter U U.card (if x ∈ U then {x} else ∅)

lemma subset_kempeStep (U S : Finset (List.Vector B n)) :
    S ⊆ kempeStep U S :=
  Finset.subset_union_left

lemma kempeStep_subset_of_subset {U S : Finset (List.Vector B n)} (hSU : S ⊆ U) :
    kempeStep U S ⊆ U :=
  Finset.union_subset hSU (Finset.filter_subset _ U)

lemma kempeStep_mono (U : Finset (List.Vector B n))
    {S T : Finset (List.Vector B n)} (hST : S ⊆ T) :
    kempeStep U S ⊆ kempeStep U T := by
  intro z hz
  rcases Finset.mem_union.mp hz with hzS | hzF
  · exact Finset.mem_union_left _ (hST hzS)
  · rcases Finset.mem_filter.mp hzF with ⟨hzU, w, hwS, hadj⟩
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hzU, w, hST hwS, hadj⟩)

lemma subset_kempeIter (U : Finset (List.Vector B n)) :
    ∀ (k : Nat) (S : Finset (List.Vector B n)), S ⊆ kempeIter U k S
  | 0, _ => Finset.Subset.refl _
  | k + 1, S =>
    Finset.Subset.trans (subset_kempeIter U k S) (subset_kempeStep U (kempeIter U k S))

lemma kempeIter_subset_of_subset {U S : Finset (List.Vector B n)} (hSU : S ⊆ U) :
    ∀ k : Nat, kempeIter U k S ⊆ U
  | 0 => hSU
  | k + 1 => kempeStep_subset_of_subset (kempeIter_subset_of_subset hSU k)

lemma kempeIter_add (U : Finset (List.Vector B n)) :
    ∀ (a b : Nat) (S : Finset (List.Vector B n)),
      kempeIter U (a + b) S = kempeIter U a (kempeIter U b S)
  | 0, b, S => by simp [kempeIter]
  | a + 1, b, S => by
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [hEq]
    simp only [kempeIter]
    rw [kempeIter_add U a b S]

lemma kempeIter_of_fixed {U T : Finset (List.Vector B n)} (hfix : kempeStep U T = T) :
    ∀ m : Nat, kempeIter U m T = T
  | 0 => rfl
  | m + 1 => by
    simp only [kempeIter]
    rw [kempeIter_of_fixed hfix m, hfix]

private lemma kempeStep_empty (U : Finset (List.Vector B n)) :
    kempeStep U ∅ = ∅ := by
  ext z
  simp [kempeStep]

private lemma exists_fixed_le_or_card_ge (U S : Finset (List.Vector B n)) :
    ∀ k : Nat,
      (∃ j ≤ k, kempeStep U (kempeIter U j S) = kempeIter U j S) ∨
        k + 1 ≤ (kempeIter U k S).card
  | 0 => by
    by_cases hne : S.Nonempty
    · exact Or.inr (Finset.card_pos.mpr hne)
    · have hempty : S = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        exact hne ⟨z, hz⟩
      refine Or.inl ⟨0, Nat.le_refl 0, ?_⟩
      simp only [kempeIter, hempty, kempeStep_empty]
  | k + 1 => by
    rcases exists_fixed_le_or_card_ge U S k with ⟨j, hj, hfix⟩ | hcard
    · exact Or.inl ⟨j, by omega, hfix⟩
    · by_cases hfix : kempeStep U (kempeIter U k S) = kempeIter U k S
      · exact Or.inl ⟨k, by omega, hfix⟩
      · have hssub : kempeIter U k S ⊂ kempeStep U (kempeIter U k S) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨subset_kempeStep U (kempeIter U k S), Ne.symm hfix⟩
        have hlt : (kempeIter U k S).card < (kempeIter U (k + 1) S).card :=
          Finset.card_lt_card hssub
        exact Or.inr (by omega)

/-- Pigeonhole Stabilization: `U.card` iterations of `kempeStep U` reach an exact fixed point
for every seed `S ⊆ U`. -/
theorem kempeStep_kempeIter_card_eq {U S : Finset (List.Vector B n)} (hSU : S ⊆ U) :
    kempeStep U (kempeIter U U.card S) = kempeIter U U.card S := by
  have hsub : kempeIter U U.card S ⊆ U := kempeIter_subset_of_subset hSU U.card
  have hle : (kempeIter U U.card S).card ≤ U.card := Finset.card_le_card hsub
  rcases exists_fixed_le_or_card_ge U S U.card with ⟨j, hj, hfix⟩ | hgt
  · have hsplit : U.card = (U.card - j) + j := by omega
    have hiter_eq : kempeIter U U.card S = kempeIter U j S := by
      conv_lhs => rw [hsplit]
      rw [kempeIter_add U (U.card - j) j S]
      exact kempeIter_of_fixed hfix (U.card - j)
    rw [hiter_eq, hfix]
  · omega

/-- Every Kempe island `kempeComponent U x` is contained in `U`. -/
lemma kempeComponent_subset (U : Finset (List.Vector B n)) (x : List.Vector B n) :
    kempeComponent U x ⊆ U := by
  unfold kempeComponent
  apply kempeIter_subset_of_subset
  split_ifs with hx
  · exact Finset.singleton_subset_iff.mpr hx
  · exact Finset.empty_subset U

lemma kempeComponent_eq_empty_of_notMem {U : Finset (List.Vector B n)}
    {x : List.Vector B n} (hx : x ∉ U) :
    kempeComponent U x = ∅ := by
  unfold kempeComponent
  rw [if_neg hx]
  exact kempeIter_of_fixed (kempeStep_empty U) U.card

/-- Every Kempe island `kempeComponent U x` is closed under one-step shared-shadow expansion
in `U`. -/
theorem kempeStep_kempeComponent_eq (U : Finset (List.Vector B n)) (x : List.Vector B n) :
    kempeStep U (kempeComponent U x) = kempeComponent U x := by
  unfold kempeComponent
  apply kempeStep_kempeIter_card_eq
  split_ifs with hx
  · exact Finset.singleton_subset_iff.mpr hx
  · exact Finset.empty_subset U

/-- Neighbor-Closure Law: if `u ∈ kempeComponent U x`, `v ∈ U`, and `dS u` overlaps `dS v`,
then `v ∈ kempeComponent U x`. -/
lemma mem_kempeComponent_of_adj (U : Finset (List.Vector B n))
    {x u v : List.Vector B n}
    (hu : u ∈ kempeComponent U x) (hv : v ∈ U)
    (hadj : ¬ Disjoint (dS u) (dS v)) :
    v ∈ kempeComponent U x := by
  rw [← kempeStep_kempeComponent_eq U x]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, u, hu, hadj⟩)

/-- A subset `C₀ ⊆ U` is `U`-Kempe-closed if no element of `C₀` shares a shadow with `U \ C₀`. -/
private def IsKempeClosed (U C₀ : Finset (List.Vector B n)) : Prop :=
  C₀ ⊆ U ∧ ∀ u ∈ C₀, ∀ v ∈ U, ¬ Disjoint (dS u) (dS v) → v ∈ C₀

private lemma kempeStep_subset_of_closed {U C₀ S : Finset (List.Vector B n)}
    (hclosed : IsKempeClosed U C₀) (hSC : S ⊆ C₀) :
    kempeStep U S ⊆ C₀ := by
  intro z hz
  rcases Finset.mem_union.mp hz with hzS | hzF
  · exact hSC hzS
  · rcases Finset.mem_filter.mp hzF with ⟨hzU, w, hwS, hadj⟩
    exact hclosed.2 w (hSC hwS) z hzU hadj

private lemma kempeIter_subset_of_closed {U C₀ S : Finset (List.Vector B n)}
    (hclosed : IsKempeClosed U C₀) (hSC : S ⊆ C₀) :
    ∀ k : Nat, kempeIter U k S ⊆ C₀
  | 0 => hSC
  | k + 1 => kempeStep_subset_of_closed hclosed (kempeIter_subset_of_closed hclosed hSC k)

private lemma kempeComponent_subset_of_closed {U C₀ : Finset (List.Vector B n)}
    (hclosed : IsKempeClosed U C₀) {x : List.Vector B n} (hx : x ∈ C₀) :
    kempeComponent U x ⊆ C₀ := by
  unfold kempeComponent
  rw [if_pos (hclosed.1 hx)]
  exact kempeIter_subset_of_closed hclosed (Finset.singleton_subset_iff.mpr hx) U.card

private lemma isKempeClosed_kempeComponent (U : Finset (List.Vector B n))
    (x : List.Vector B n) :
    IsKempeClosed U (kempeComponent U x) :=
  ⟨kempeComponent_subset U x,
    fun _ hu _ hv hadj => mem_kempeComponent_of_adj U hu hv hadj⟩

private lemma isKempeClosed_sdiff {U C₀ : Finset (List.Vector B n)}
    (hclosed : IsKempeClosed U C₀) :
    IsKempeClosed U (U \ C₀) := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro u hu v hvU hadj
  rw [Finset.mem_sdiff] at hu ⊢
  refine ⟨hvU, ?_⟩
  intro hvC
  have hadj_symm : ¬ Disjoint (dS v) (dS u) := fun h => hadj h.symm
  exact hu.2 (hclosed.2 v hvC u hu.1 hadj_symm)

/-- Reflexivity on `U`: every `x ∈ U` belongs to its own Kempe island `kempeComponent U x`. -/
theorem mem_kempeComponent_self {U : Finset (List.Vector B n)}
    {x : List.Vector B n} (hx : x ∈ U) :
    x ∈ kempeComponent U x := by
  unfold kempeComponent
  rw [if_pos hx]
  exact subset_kempeIter U U.card {x} (Finset.mem_singleton_self x)

/-- Transitivity of Kempe reachability: `y ∈ kempeComponent U x` and `z ∈ kempeComponent U y`
imply `z ∈ kempeComponent U x`. -/
theorem kempeComponent_trans {U : Finset (List.Vector B n)}
    {x y z : List.Vector B n}
    (hy : y ∈ kempeComponent U x) (hz : z ∈ kempeComponent U y) :
    z ∈ kempeComponent U x :=
  kempeComponent_subset_of_closed (isKempeClosed_kempeComponent U x) hy hz

/-- Symmetry of Kempe reachability: `y ∈ kempeComponent U x` implies `x ∈ kempeComponent U y`. -/
theorem kempeComponent_symm {U : Finset (List.Vector B n)}
    {x y : List.Vector B n} (hy : y ∈ kempeComponent U x) :
    x ∈ kempeComponent U y := by
  have hxU : x ∈ U := by
    by_contra hx_not
    rw [kempeComponent_eq_empty_of_notMem hx_not] at hy
    exact Finset.notMem_empty y hy
  by_contra hx_not_Ky
  have hx_compl : x ∈ U \ kempeComponent U y := Finset.mem_sdiff.mpr ⟨hxU, hx_not_Ky⟩
  have hsub := kempeComponent_subset_of_closed
    (isKempeClosed_sdiff (isKempeClosed_kempeComponent U y)) hx_compl
  have hy_compl : y ∈ U \ kempeComponent U y := hsub hy
  have hyU : y ∈ U := (Finset.mem_sdiff.mp hy_compl).1
  exact (Finset.mem_sdiff.mp hy_compl).2 (mem_kempeComponent_self hyU)

/-- Membership implies identical Kempe islands: if `y ∈ kempeComponent U x`, then
`kempeComponent U x = kempeComponent U y`. -/
theorem kempeComponent_eq_of_mem {U : Finset (List.Vector B n)}
    {x y : List.Vector B n} (hy : y ∈ kempeComponent U x) :
    kempeComponent U x = kempeComponent U y := by
  apply Finset.Subset.antisymm
  · exact kempeComponent_subset_of_closed
      (isKempeClosed_kempeComponent U y) (kempeComponent_symm hy)
  · exact kempeComponent_subset_of_closed
      (isKempeClosed_kempeComponent U x) hy

/-- Two Kempe islands that overlap in at least one vertex are identical. -/
theorem kempeComponent_eq_of_inter_nonempty {U : Finset (List.Vector B n)}
    {x y : List.Vector B n}
    (hinter : (kempeComponent U x ∩ kempeComponent U y).Nonempty) :
    kempeComponent U x = kempeComponent U y := by
  rcases hinter with ⟨z, hz⟩
  have hzx : z ∈ kempeComponent U x := (Finset.mem_inter.mp hz).1
  have hzy : z ∈ kempeComponent U y := (Finset.mem_inter.mp hz).2
  exact (kempeComponent_eq_of_mem hzx).trans (kempeComponent_eq_of_mem hzy).symm

/-- Idempotence of Kempe island extraction: restricting the universe `U` to `kempeComponent U x`
leaves the island of `x` invariant. -/
theorem kempeComponent_idem (U : Finset (List.Vector B n)) (x : List.Vector B n) :
    kempeComponent (kempeComponent U x) x = kempeComponent U x := by
  by_cases hx : x ∈ U
  · let K := kempeComponent U x
    apply Finset.Subset.antisymm (kempeComponent_subset K x)
    have hxK : x ∈ K := mem_kempeComponent_self hx
    have hxKK : x ∈ kempeComponent K x := mem_kempeComponent_self hxK
    have hclosed_U : IsKempeClosed U (kempeComponent K x) := by
      refine ⟨Finset.Subset.trans (kempeComponent_subset K x) (kempeComponent_subset U x), ?_⟩
      intro u hu v hvU hadj
      have huK : u ∈ K := kempeComponent_subset K x hu
      have hvK : v ∈ K := mem_kempeComponent_of_adj U huK hvU hadj
      exact mem_kempeComponent_of_adj K hu hvK hadj
    exact kempeComponent_subset_of_closed hclosed_U hxKK
  · rw [kempeComponent_eq_empty_of_notMem hx,
      kempeComponent_eq_empty_of_notMem (Finset.notMem_empty x)]

/-- Disjoint Shadow Envelopes across Distinct Kempe Islands:
if `kempeComponent U x ≠ kempeComponent U y`, then their deletion-shadow envelopes are completely
disjoint in `{0, 1}^(n - 1)`. -/
theorem disjoint_biUnion_dS_of_kempeComponent_ne {U : Finset (List.Vector B n)}
    {x y : List.Vector B n} (hne : kempeComponent U x ≠ kempeComponent U y) :
    Disjoint ((kempeComponent U x).biUnion dS) ((kempeComponent U y).biUnion dS) := by
  rw [Finset.disjoint_left]
  intro s hsx hsy
  rcases Finset.mem_biUnion.mp hsx with ⟨u, hu, hsu⟩
  rcases Finset.mem_biUnion.mp hsy with ⟨v, hv, hsv⟩
  have hvU : v ∈ U := kempeComponent_subset U y hv
  have hadj : ¬ Disjoint (dS u) (dS v) := fun hdisj =>
    Finset.disjoint_left.mp hdisj hsu hsv
  have hv_in_x : v ∈ kempeComponent U x := mem_kempeComponent_of_adj U hu hvU hadj
  have hinter : (kempeComponent U x ∩ kempeComponent U y).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨hv_in_x, hv⟩⟩
  exact hne (kempeComponent_eq_of_inter_nonempty hinter)

/-- The finite partition of `U` into its distinct connected Kempe islands. -/
def kempeIslands (U : Finset (List.Vector B n)) : Finset (Finset (List.Vector B n)) :=
  U.image (kempeComponent U)

lemma biUnion_kempeIslands_eq (U : Finset (List.Vector B n)) :
    (kempeIslands U).biUnion id = U := by
  ext z
  simp only [kempeIslands, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨K, ⟨x, _, rfl⟩, hzK⟩
    exact kempeComponent_subset U x hzK
  · intro hzU
    exact ⟨kempeComponent U z, ⟨z, hzU, rfl⟩, mem_kempeComponent_self hzU⟩

lemma kempeIslands_pairwiseDisjoint (U : Finset (List.Vector B n)) :
    (kempeIslands U : Set (Finset (List.Vector B n))).PairwiseDisjoint id := by
  intro K₁ hK₁ K₂ hK₂ hne
  rcases Finset.mem_image.mp hK₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hK₂ with ⟨x₂, _, rfl⟩
  change Disjoint (kempeComponent U x₁) (kempeComponent U x₂)
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  exact hne (kempeComponent_eq_of_inter_nonempty ⟨z, Finset.mem_inter.mpr ⟨hz₁, hz₂⟩⟩)

lemma kempeIslands_shadows_pairwiseDisjoint (U : Finset (List.Vector B n)) :
    (kempeIslands U : Set (Finset (List.Vector B n))).PairwiseDisjoint
      (fun K => K.biUnion dS) := by
  intro K₁ hK₁ K₂ hK₂ hne
  rcases Finset.mem_image.mp hK₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hK₂ with ⟨x₂, _, rfl⟩
  exact disjoint_biUnion_dS_of_kempeComponent_ne hne

lemma card_eq_sum_kempeIslands_inter {U A : Finset (List.Vector B n)} (hAU : A ⊆ U) :
    A.card = ∑ K ∈ kempeIslands U, (K ∩ A).card := by
  have hpart : (kempeIslands U).biUnion (fun K => K ∩ A) = A := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hzA⟩
      exact hzA
    · intro hzA
      have hzU : z ∈ U := hAU hzA
      exact ⟨kempeComponent U z, Finset.mem_image_of_mem _ hzU,
        mem_kempeComponent_self hzU, hzA⟩
  have hdisj :
      (kempeIslands U : Set (Finset (List.Vector B n))).PairwiseDisjoint
        (fun K => K ∩ A) := by
    intro K₁ hK₁ K₂ hK₂ hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (kempeIslands_pairwiseDisjoint U hK₁ hK₂ hne)
  conv_lhs => rw [← hpart]
  exact Finset.card_biUnion hdisj

lemma card_biUnion_dS_eq_sum_kempeIslands {U A : Finset (List.Vector B n)} (hAU : A ⊆ U) :
    (A.biUnion dS).card = ∑ K ∈ kempeIslands U, ((K ∩ A).biUnion dS).card := by
  have hpart :
      (kempeIslands U).biUnion (fun K => (K ∩ A).biUnion dS) = A.biUnion dS := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, z, ⟨_, hzA⟩, hyz⟩
      exact ⟨z, hzA, hyz⟩
    · rintro ⟨z, hzA, hyz⟩
      have hzU : z ∈ U := hAU hzA
      exact ⟨kempeComponent U z, Finset.mem_image_of_mem _ hzU,
        z, ⟨mem_kempeComponent_self hzU, hzA⟩, hyz⟩
  have hdisj :
      (kempeIslands U : Set (Finset (List.Vector B n))).PairwiseDisjoint
        (fun K => (K ∩ A).biUnion dS) := by
    intro K₁ hK₁ K₂ hK₂ hne
    have hsub₁ : (K₁ ∩ A).biUnion dS ⊆ K₁.biUnion dS :=
      Finset.biUnion_subset_biUnion_of_subset_left dS Finset.inter_subset_left
    have hsub₂ : (K₂ ∩ A).biUnion dS ⊆ K₂.biUnion dS :=
      Finset.biUnion_subset_biUnion_of_subset_left dS Finset.inter_subset_left
    exact Disjoint.mono hsub₁ hsub₂
      (kempeIslands_shadows_pairwiseDisjoint U hK₁ hK₂ hne)
  conv_lhs => rw [← hpart]
  exact Finset.card_biUnion hdisj

end KempeReachabilityAndIslands

section RevClosedAndSingletonIslands

variable {n : Nat}

/-- Symmetric difference `(C \ D) ∪ (D \ C)` between two codes or word blocks. -/
def kempeDiff (C D : Finset (List.Vector B n)) : Finset (List.Vector B n) :=
  (C \ D) ∪ (D \ C)

/-- Minimal `revVec`-orbit Kempe island of `x` in `U`: combines `kempeComponent U x` with its
mirror component `kempeComponent U (revVec x)`. -/
def kempeRevIsland (U : Finset (List.Vector B n)) (x : List.Vector B n) :
    Finset (List.Vector B n) :=
  kempeComponent U x ∪ kempeComponent U (revVec x)

lemma mem_revCode_iff_revVec_mem {m : Nat} (S : Finset (List.Vector B m))
    (x : List.Vector B m) :
    x ∈ revCode S ↔ revVec x ∈ S := by
  simp only [revCode, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [revVec_revVec]
  · intro hx
    exact ⟨revVec x, hx, revVec_revVec x⟩

lemma revCode_involutive {m : Nat} (S : Finset (List.Vector B m)) :
    revCode (revCode S) = S := by
  ext x
  rw [mem_revCode_iff_revVec_mem, mem_revCode_iff_revVec_mem, revVec_revVec]

lemma disjoint_dS_revVec_iff (u v : List.Vector B n) :
    Disjoint (dS (revVec u)) (dS (revVec v)) ↔ Disjoint (dS u) (dS v) := by
  have h_imp : ∀ a b : List.Vector B n,
      Disjoint (dS (revVec a)) (dS (revVec b)) → Disjoint (dS a) (dS b) := by
    intro a b hdisj
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hrya : revVec y ∈ dS (revVec a) := by
      rw [dS_revVec, mem_revCode_iff_revVec_mem, revVec_revVec]
      exact hya
    have hryb : revVec y ∈ dS (revVec b) := by
      rw [dS_revVec, mem_revCode_iff_revVec_mem, revVec_revVec]
      exact hyb
    exact Finset.disjoint_left.mp hdisj hrya hryb
  constructor
  · exact h_imp u v
  · intro h
    have h' := h_imp (revVec u) (revVec v)
    rw [revVec_revVec, revVec_revVec] at h'
    exact h' h

private lemma revCode_kempeStep (U S : Finset (List.Vector B n)) :
    revCode (kempeStep U S) = kempeStep (revCode U) (revCode S) := by
  ext z
  simp only [kempeStep, mem_revCode_iff_revVec_mem, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hzS | ⟨hzU, w, hwS, hadj⟩)
    · exact Or.inl hzS
    · refine Or.inr ⟨hzU, revVec w, ?_, ?_⟩
      · rwa [revVec_revVec]
      · intro hdisj
        have hdisj' : Disjoint (dS (revVec (revVec w))) (dS (revVec z)) :=
          (disjoint_dS_revVec_iff (revVec w) z).mpr hdisj
        rw [revVec_revVec] at hdisj'
        exact hadj hdisj'
  · rintro (hzS | ⟨hzU, w, hwS, hadj⟩)
    · exact Or.inl hzS
    · refine Or.inr ⟨hzU, revVec w, hwS, ?_⟩
      intro hdisj
      have hdisj' : Disjoint (dS (revVec (revVec w))) (dS (revVec (revVec z))) :=
        (disjoint_dS_revVec_iff (revVec w) (revVec z)).mpr hdisj
      rw [revVec_revVec, revVec_revVec] at hdisj'
      exact hadj hdisj'

private lemma revCode_kempeIter (U : Finset (List.Vector B n)) :
    ∀ (k : Nat) (S : Finset (List.Vector B n)),
      revCode (kempeIter U k S) = kempeIter (revCode U) k (revCode S)
  | 0, _ => rfl
  | k + 1, S => by
    simp only [kempeIter]
    rw [revCode_kempeStep, revCode_kempeIter U k S]

/-- Reversal Equivariance of Kempe Islands: reversing a Kempe island in `U` produces the
Kempe island of `revVec x` in `revCode U`. -/
theorem revCode_kempeComponent (U : Finset (List.Vector B n)) (x : List.Vector B n) :
    revCode (kempeComponent U x) = kempeComponent (revCode U) (revVec x) := by
  unfold kempeComponent
  rw [revCode_kempeIter, revCode_card_eq U]
  have hseed :
      revCode (if x ∈ U then ({x} : Finset (List.Vector B n)) else ∅) =
        if revVec x ∈ revCode U then {revVec x} else ∅ := by
    have hiff : revVec x ∈ revCode U ↔ x ∈ U := by
      rw [mem_revCode_iff_revVec_mem, revVec_revVec]
    by_cases hx : x ∈ U
    · rw [if_pos hx, if_pos (hiff.mpr hx)]
      ext z
      simp only [revCode, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨x, rfl, rfl⟩
    · rw [if_neg hx, if_neg (fun h => hx (hiff.mp h))]
      ext z
      simp [revCode]
  rw [hseed]

lemma revCode_kempeDiff_self (C : Finset (List.Vector B n)) :
    revCode (kempeDiff C (revCode C)) = kempeDiff C (revCode C) := by
  ext z
  simp only [kempeDiff, mem_revCode_iff_revVec_mem, Finset.mem_union, Finset.mem_sdiff,
    revVec_revVec]
  exact or_comm

lemma revCode_kempeRevIsland_of_rev_closed {U : Finset (List.Vector B n)}
    (hU : revCode U = U) (x : List.Vector B n) :
    revCode (kempeRevIsland U x) = kempeRevIsland U x := by
  have h1 : revCode (kempeComponent U x) = kempeComponent U (revVec x) := by
    rw [revCode_kempeComponent, hU]
  have h2 : revCode (kempeComponent U (revVec x)) = kempeComponent U x := by
    rw [revCode_kempeComponent, hU, revVec_revVec]
  ext z
  have h_union :
      z ∈ revCode (kempeRevIsland U x) ↔
        z ∈ revCode (kempeComponent U x) ∨ z ∈ revCode (kempeComponent U (revVec x)) := by
    simp only [kempeRevIsland, mem_revCode_iff_revVec_mem, Finset.mem_union]
  rw [h_union, h1, h2]
  simp only [kempeRevIsland, Finset.mem_union]
  exact or_comm

/-- Singleton Kempe Island Isolation: if `x ∈ C \ revCode C` is conflict-isolated from
`revCode C \ C`, then its Kempe island in `kempeDiff C (revCode C)` is the singleton `{x}`. -/
theorem singleton_island_of_isolated_from_revDiff
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    {x : List.Vector B n} (hx : x ∈ C \ revCode C)
    (hiso : ∀ y ∈ revCode C \ C, Disjoint (dS x) (dS y)) :
    kempeComponent (kempeDiff C (revCode C)) x = {x} := by
  let W := kempeDiff C (revCode C)
  have hxW : x ∈ W := Finset.mem_union_left _ hx
  have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
  have hstep : kempeStep W {x} = {x} := by
    apply Finset.Subset.antisymm _ (subset_kempeStep W {x})
    intro z hz
    rcases Finset.mem_union.mp hz with hz_sing | hzF
    · exact hz_sing
    · rcases Finset.mem_filter.mp hzF with ⟨hzW, w, hw_sing, hadj⟩
      rw [Finset.mem_singleton.mp hw_sing] at hadj
      rcases Finset.mem_union.mp hzW with hz_left | hz_right
      · by_cases hzx : z = x
        · exact Finset.mem_singleton.mpr hzx
        · exact False.elim (hadj (hC x hxC z (Finset.mem_sdiff.mp hz_left).1 (Ne.symm hzx)))
      · exact False.elim (hadj (hiso z hz_right))
  unfold kempeComponent
  rw [if_pos hxW]
  exact kempeIter_of_fixed hstep W.card

/-- Singleton Island Mirror Balance: when `x ∈ C \ revCode C` is isolated from `revCode C \ C`,
its reversed partner `revVec x` has deletion sphere completely disjoint from `C.biUnion dS`, so
adjoining `revVec x` forms a valid `rev`-balanced pair `{x, revVec x}` in `insert (revVec x) C`
with strictly larger cardinality and strictly smaller `shadowDeficit`. -/
theorem singleton_island_revVec_balance
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    {x : List.Vector B n} (hx : x ∈ C \ revCode C)
    (hiso : ∀ y ∈ revCode C \ C, Disjoint (dS x) (dS y)) :
    Disjoint (dS (revVec x)) (C.biUnion dS) ∧
      is_OptimalCodeCandidate (insert (revVec x) C) ∧
      C.card < (insert (revVec x) C).card ∧
      shadowDeficit (insert (revVec x) C) < shadowDeficit C := by
  have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
  have hx_not_rev : x ∉ revCode C := (Finset.mem_sdiff.mp hx).2
  have hdisj_all : Disjoint (dS (revVec x)) (C.biUnion dS) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
    rw [Finset.disjoint_biUnion_right]
    intro w hwC
    have hw_eq : w = revVec (revVec w) := (revVec_revVec w).symm
    rw [hw_eq, disjoint_dS_revVec_iff]
    have hrw_rev : revVec w ∈ revCode C := by
      rw [mem_revCode_iff_revVec_mem, revVec_revVec]
      exact hwC
    by_cases hrw_C : revVec w ∈ C
    · have hne : x ≠ revVec w := by
        intro heq
        apply hx_not_rev
        rw [heq]
        exact hrw_rev
      exact hC x hxC (revVec w) hrw_C hne
    · exact hiso (revVec w) (Finset.mem_sdiff.mpr ⟨hrw_rev, hrw_C⟩)
  obtain ⟨hopt, hcard, hdef⟩ := insert_disjoint_dS_valid C hC hdisj_all
  exact ⟨hdisj_all, hopt, hcard, hdef⟩

/-- Elimination of Singleton Asymmetric Islands in Inclusion-Maximal Codes:
in every inclusion-maximal SDECC `C`, every asymmetric codeword `x ∈ C \ revCode C` shares a
Kempe island in `kempeDiff C (revCode C)` with at least one word of `revCode C \ C`. -/
theorem no_singleton_rev_island_of_inclusion_maximal
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (hmax : is_inclusion_maximal C)
    {x : List.Vector B n} (hx : x ∈ C \ revCode C) :
    (kempeComponent (kempeDiff C (revCode C)) x ∩ (revCode C \ C)).Nonempty ∧
      2 ≤ (kempeComponent (kempeDiff C (revCode C)) x).card := by
  have h_not_iso : ¬ (∀ y ∈ revCode C \ C, Disjoint (dS x) (dS y)) := by
    intro hiso
    obtain ⟨hdisj, _, _, _⟩ := singleton_island_revVec_balance C hC hx hiso
    exact hmax (revVec x) hdisj
  push Not at h_not_iso
  rcases h_not_iso with ⟨y, hy_revDiff, hadj⟩
  let W := kempeDiff C (revCode C)
  have hxW : x ∈ W := Finset.mem_union_left _ hx
  have hyW : y ∈ W := Finset.mem_union_right _ hy_revDiff
  have hxK : x ∈ kempeComponent W x := mem_kempeComponent_self hxW
  have hyK : y ∈ kempeComponent W x := mem_kempeComponent_of_adj W hxK hyW hadj
  have hxy_ne : x ≠ y := by
    intro heq
    rw [heq] at hx
    exact (Finset.mem_sdiff.mp hy_revDiff).2 (Finset.mem_sdiff.mp hx).1
  have hpair_sub : ({x, y} : Finset (List.Vector B n)) ⊆ kempeComponent W x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact hxK
    · rw [Finset.mem_singleton.mp hzy]
      exact hyK
  have h2 : 2 ≤ (kempeComponent W x).card := by
    have hp : ({x, y} : Finset (List.Vector B n)).card = 2 := Finset.card_pair hxy_ne
    rw [← hp]
    exact Finset.card_le_card hpair_sub
  exact ⟨⟨y, Finset.mem_inter.mpr ⟨hyK, hy_revDiff⟩⟩, h2⟩

/-- General `rev`-Closed Kempe Island Balance Law:
for every SDECC `C` and every `x`, the `rev`-closed Kempe island
`I := kempeRevIsland (kempeDiff C (revCode C)) x` satisfies `revCode I = I`, exact cardinality
balance `(I ∩ C).card = (I ∩ revCode C).card`, exact shadow-volume balance
`((I ∩ C).biUnion dS).card = ((I ∩ revCode C).biUnion dS).card`, and produces a valid
cardinality-preserving local island swap `(C \ (I ∩ C)) ∪ (I ∩ revCode C)`. -/
theorem rev_closed_island_card_and_shadow_balance
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (x : List.Vector B n) :
    let I := kempeRevIsland (kempeDiff C (revCode C)) x
    revCode I = I ∧
      (I ∩ C).card = (I ∩ revCode C).card ∧
      ((I ∩ C).biUnion dS).card = ((I ∩ revCode C).biUnion dS).card ∧
      is_OptimalCodeCandidate ((C \ (I ∩ C)) ∪ (I ∩ revCode C)) ∧
      ((C \ (I ∩ C)) ∪ (I ∩ revCode C)).card = C.card := by
  let W := kempeDiff C (revCode C)
  let I := kempeRevIsland W x
  have hW_rev : revCode W = W := revCode_kempeDiff_self C
  have hI_rev : revCode I = I := revCode_kempeRevIsland_of_rev_closed hW_rev x
  have hI_sub : I ⊆ W :=
    Finset.union_subset (kempeComponent_subset W x) (kempeComponent_subset W (revVec x))
  have h_rev_IC : revCode (I ∩ C) = I ∩ revCode C := by
    ext z
    rw [mem_revCode_iff_revVec_mem, Finset.mem_inter, Finset.mem_inter]
    constructor
    · rintro ⟨hzI_rev, hzC_rev⟩
      have hzI : z ∈ I := by
        rw [← hI_rev, mem_revCode_iff_revVec_mem]
        exact hzI_rev
      have hz_in_rev : z ∈ revCode C := by
        rw [mem_revCode_iff_revVec_mem]
        exact hzC_rev
      exact ⟨hzI, hz_in_rev⟩
    · rintro ⟨hzI, hz_rev⟩
      have hrzI : revVec z ∈ I := by
        have hz_in_revI : z ∈ revCode I := by rwa [hI_rev]
        exact (mem_revCode_iff_revVec_mem I z).mp hz_in_revI
      exact ⟨hrzI, (mem_revCode_iff_revVec_mem C z).mp hz_rev⟩
  have hcard_eq : (I ∩ C).card = (I ∩ revCode C).card := by
    rw [← h_rev_IC, revCode_card_eq]
  have h_biUnion_rev :
      ((I ∩ revCode C).biUnion dS) = revCode ((I ∩ C).biUnion dS) := by
    rw [← h_rev_IC]
    ext y
    rw [mem_revCode_iff_revVec_mem, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu_rev, hyu⟩
      rw [mem_revCode_iff_revVec_mem] at hu_rev
      refine ⟨revVec u, hu_rev, ?_⟩
      have hy_in : y ∈ revCode (dS (revVec u)) := by
        rw [← dS_revVec (revVec u), revVec_revVec]
        exact hyu
      exact (mem_revCode_iff_revVec_mem _ y).mp hy_in
    · rintro ⟨w, hw, hyw⟩
      refine ⟨revVec w, ?_, ?_⟩
      · rw [mem_revCode_iff_revVec_mem, revVec_revVec]
        exact hw
      · rw [dS_revVec, mem_revCode_iff_revVec_mem]
        exact hyw
  have hvol_eq : ((I ∩ C).biUnion dS).card = ((I ∩ revCode C).biUnion dS).card := by
    rw [h_biUnion_rev, revCode_card_eq]
  have hrev_opt : is_OptimalCodeCandidate (revCode C) :=
    revCode_preserves_optimalCandidate C hC
  have hU_opt : is_OptimalCodeCandidate (I ∩ revCode C) := by
    intro a ha b hb hne
    exact hrev_opt a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hne
  have hdisj_swap : Disjoint ((I ∩ revCode C).biUnion dS) ((C \ (I ∩ C)).biUnion dS) := by
    rw [Finset.disjoint_left]
    intro y hyU hyCV
    rcases Finset.mem_biUnion.mp hyU with ⟨u, hu, hyu⟩
    rcases Finset.mem_biUnion.mp hyCV with ⟨w, hw, hyw⟩
    have huI : u ∈ I := (Finset.mem_inter.mp hu).1
    have hu_rev : u ∈ revCode C := (Finset.mem_inter.mp hu).2
    have huW : u ∈ W := hI_sub huI
    have hu_not_C : u ∉ C := by
      rcases Finset.mem_union.mp huW with huL | huR
      · exact False.elim ((Finset.mem_sdiff.mp huL).2 hu_rev)
      · exact (Finset.mem_sdiff.mp huR).2
    have hwC : w ∈ C := (Finset.mem_sdiff.mp hw).1
    have hw_not_IC : w ∉ I ∩ C := (Finset.mem_sdiff.mp hw).2
    have hw_not_I : w ∉ I := fun hwI => hw_not_IC (Finset.mem_inter.mpr ⟨hwI, hwC⟩)
    by_cases hw_rev : w ∈ revCode C
    · have huw_ne : u ≠ w := fun heq => hu_not_C (heq ▸ hwC)
      exact Finset.disjoint_left.mp (hrev_opt u hu_rev w hw_rev huw_ne) hyu hyw
    · have hwW : w ∈ W := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwC, hw_rev⟩)
      have hadj : ¬ Disjoint (dS u) (dS w) := fun hd => Finset.disjoint_left.mp hd hyu hyw
      rcases Finset.mem_union.mp huI with huK1 | huK2
      · exact hw_not_I (Finset.mem_union_left _ (mem_kempeComponent_of_adj W huK1 hwW hadj))
      · exact hw_not_I (Finset.mem_union_right _ (mem_kempeComponent_of_adj W huK2 hwW hadj))
  have hC'_opt : is_OptimalCodeCandidate ((C \ (I ∩ C)) ∪ (I ∩ revCode C)) := by
    intro a ha b hb hne
    rcases Finset.mem_union.mp ha with haL | haR
    · rcases Finset.mem_union.mp hb with hbL | hbR
      · exact hC a (Finset.sdiff_subset haL) b (Finset.sdiff_subset hbL) hne
      · exact Disjoint.mono
          (Finset.subset_biUnion_of_mem dS haL)
          (Finset.subset_biUnion_of_mem dS hbR)
          hdisj_swap.symm
    · rcases Finset.mem_union.mp hb with hbL | hbR
      · exact Disjoint.mono
          (Finset.subset_biUnion_of_mem dS haR)
          (Finset.subset_biUnion_of_mem dS hbL)
          hdisj_swap
      · exact hU_opt a haR b hbR hne
  have hdisj_words : Disjoint (C \ (I ∩ C)) (I ∩ revCode C) := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    rcases dS_nonempty z with ⟨y, hy⟩
    exact Finset.disjoint_left.mp hdisj_swap
      (Finset.mem_biUnion.mpr ⟨z, hzR, hy⟩)
      (Finset.mem_biUnion.mpr ⟨z, hzL, hy⟩)
  have hC'_card : ((C \ (I ∩ C)) ∪ (I ∩ revCode C)).card = C.card := by
    rw [Finset.card_union_of_disjoint hdisj_words, ← hcard_eq]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  exact ⟨hI_rev, hcard_eq, hvol_eq, hC'_opt, hC'_card⟩

end RevClosedAndSingletonIslands

section LocalKempeIslandBalanceReduction

variable {n : Nat}

/-- Exact equivalence between local shadow-envelope confinement
`U.biUnion dS ⊆ (V.biUnion dS) ∪ missingShadows C` and global conflict-freeness
`Disjoint (U.biUnion dS) ((C \ V).biUnion dS)` for any `V ⊆ C` in an SDECC `C`. -/
theorem envelope_subset_iff_disjoint_complement
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    {V U : Finset (List.Vector B n)} (hV : V ⊆ C) :
    U.biUnion dS ⊆ (V.biUnion dS) ∪ missingShadows C ↔
      Disjoint (U.biUnion dS) ((C \ V).biUnion dS) := by
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro y hyU hyCV
    rcases Finset.mem_union.mp (hsub hyU) with hyV | hy_miss
    · rcases Finset.mem_biUnion.mp hyV with ⟨v, hvV, hyv⟩
      rcases Finset.mem_biUnion.mp hyCV with ⟨w, hwCV, hyw⟩
      have hvw_ne : v ≠ w := by
        intro heq
        rw [← heq] at hwCV
        exact (Finset.mem_sdiff.mp hwCV).2 hvV
      exact Finset.disjoint_left.mp (hC v (hV hvV) w (Finset.sdiff_subset hwCV) hvw_ne) hyv hyw
    · have hy_in_C : y ∈ C.biUnion dS :=
        Finset.biUnion_subset_biUnion_of_subset_left dS Finset.sdiff_subset hyCV
      exact (Finset.mem_sdiff.mp hy_miss).2 hy_in_C
  · intro hdisj y hyU
    by_cases hyV : y ∈ V.biUnion dS
    · exact Finset.mem_union_left _ hyV
    · have hy_diff : y ∈ U.biUnion dS \ V.biUnion dS :=
        Finset.mem_sdiff.mpr ⟨hyU, hyV⟩
      exact Finset.mem_union_right _
        (kempe_new_shadows_subset_missingShadows C V U hdisj hy_diff)

/-- A shadow-augmenting Kempe replacement `(V, U)` on `C` is a **local connected (`rev`-island)
Kempe replacement** if:
- `V ⊆ C` and `is_OptimalCodeCandidate U`,
- `U` packs inside `V`'s own shadow envelope plus uncovered shadows
  `U.biUnion dS ⊆ (V.biUnion dS) ∪ missingShadows C`,
- `kempeDiff V U` forms a single `rev`-orbit connected Kempe island
  `kempeRevIsland (kempeDiff V U) x = kempeDiff V U` for some `x ∈ kempeDiff V U`, and
- `V.card ≤ U.card` with `(V.biUnion dS).card < (U.biUnion dS).card`. -/
def IsLocalKempeIslandReplacement (C V U : Finset (List.Vector B n)) : Prop :=
  V ⊆ C ∧
  is_OptimalCodeCandidate U ∧
  U.biUnion dS ⊆ (V.biUnion dS) ∪ missingShadows C ∧
  (∃ x ∈ kempeDiff V U, kempeRevIsland (kempeDiff V U) x = kempeDiff V U) ∧
  V.card ≤ U.card ∧
  (V.biUnion dS).card < (U.biUnion dS).card

/-- Round-6 Localized Open Gate #1 (`8 ≤ n`):
Every inclusion-maximal, super-shadow-saturated SDECC `C` with positive residual deficit
`0 < shadowDeficit C` admits a local connected (`rev`-island) Kempe replacement `(V, U)` inside
its own shadow envelope `(V.biUnion dS) ∪ missingShadows C` without decreasing cardinality. -/
def LocalKempeIslandBalance (n : Nat) : Prop :=
  8 ≤ n →
    ∀ C : Finset (List.Vector B n),
      is_OptimalCodeCandidate C →
      is_inclusion_maximal C →
      is_super_shadow_saturated C →
      0 < shadowDeficit C →
      ∃ V U : Finset (List.Vector B n), IsLocalKempeIslandReplacement C V U

/-- Every `IsLocalKempeIslandReplacement` on an inclusion-maximal, super-shadow-saturated SDECC
`C` is automatically an `IsStrictlySplitKempeExchange`. -/
theorem local_kempe_replacement_is_strictly_split
    (C V U : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C)
    (hmax : is_inclusion_maximal C)
    (hsat : is_super_shadow_saturated C)
    (hloc : IsLocalKempeIslandReplacement C V U) :
    IsStrictlySplitKempeExchange C V U := by
  rcases hloc with ⟨hV, hU_opt, henv, _, hcard, hvol⟩
  have hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS) :=
    (envelope_subset_iff_disjoint_complement C hC hV).mp henv
  exact kempe_exchange_is_strictly_split_of_saturated C V U
    hmax hsat hV hU_opt hdisj hcard hvol

/-- Master Round-6 Open Gate #1 Reduction
(`LocalKempeIslandBalance n → StrictlySplitKempeClosure n`):
proving local connected (`rev`-island) Kempe balance inside `(V.biUnion dS) ∪ missingShadows C`
implies `StrictlySplitKempeClosure n`. -/
theorem local_kempe_island_balance_imp_strictly_split {n : Nat}
    (hLocal : LocalKempeIslandBalance n) :
    StrictlySplitKempeClosure n := by
  intro hn C hC hmax hsat hdef
  obtain ⟨V, U, hloc⟩ := hLocal hn C hC hmax hsat hdef
  exact ⟨V, U, local_kempe_replacement_is_strictly_split C V U hC hmax hsat hloc⟩

/-- CamelCase alias for `local_kempe_island_balance_imp_strictly_split` matching `VTlean.Dream`
conventions. -/
theorem LocalKempeIslandBalance_imp_StrictlySplitKempeClosure {n : Nat}
    (hLocal : LocalKempeIslandBalance n) :
    StrictlySplitKempeClosure n :=
  local_kempe_island_balance_imp_strictly_split hLocal

/-- Chained reduction `LocalKempeIslandBalance n → InteriorReverseKempeClosure n`. -/
theorem LocalKempeIslandBalance_imp_InteriorReverseKempeClosure {n : Nat}
    (hLocal : LocalKempeIslandBalance n) :
    InteriorReverseKempeClosure n :=
  strictly_split_imp_interior_reverse_kempe
    (local_kempe_island_balance_imp_strictly_split hLocal)

/-- Chained reduction `LocalKempeIslandBalance n → AsymptoticReverseC2Completion n`. -/
theorem local_kempe_island_balance_imp_asymptotic_completion {n : Nat}
    (hLocal : LocalKempeIslandBalance n) :
    AsymptoticReverseC2Completion n :=
  strictly_split_imp_asymptotic_completion
    (local_kempe_island_balance_imp_strictly_split hLocal)

/-- CamelCase alias for `local_kempe_island_balance_imp_asymptotic_completion`. -/
theorem LocalKempeIslandBalance_imp_AsymptoticReverseC2Completion {n : Nat}
    (hLocal : LocalKempeIslandBalance n) :
    AsymptoticReverseC2Completion n :=
  local_kempe_island_balance_imp_asymptotic_completion hLocal

/-- Direct Round-6 Plug-In Optimality Theorem (`8 ≤ n`): combining `LocalKempeIslandBalance n`
with `PerfectUpperBridge n` yields `C.card ≤ (Finset.VTCode n 0).card` for every SDECC `C`. -/
theorem local_kempe_island_and_upper_bridge_card_le_vt0 {n : Nat} (hn : 8 ≤ n)
    (hLocal : LocalKempeIslandBalance n)
    (hUpper : PerfectUpperBridge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  strictly_split_and_upper_bridge_card_le_vt0 hn
    (local_kempe_island_balance_imp_strictly_split hLocal) hUpper C hC

private lemma forall_eq_of_forall_le_of_sum_ge {α : Type*} :
    ∀ (s : Finset α) (f g : α → Nat),
      (∀ a ∈ s, f a ≤ g a) →
      (∑ a ∈ s, g a) ≤ (∑ a ∈ s, f a) →
      ∀ a ∈ s, f a = g a := by
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ _ a ha
    exact False.elim (Finset.notMem_empty a ha)
  | @insert b t hb ih =>
    intro f g hle hsum
    rw [Finset.sum_insert hb, Finset.sum_insert hb] at hsum
    have hfb : f b ≤ g b := hle b (Finset.mem_insert_self b t)
    have ht_le : (∑ a ∈ t, f a) ≤ ∑ a ∈ t, g a :=
      Finset.sum_le_sum (fun a ha => hle a (Finset.mem_insert_of_mem ha))
    have hfb_eq : f b = g b := by omega
    have ht_ge : (∑ a ∈ t, g a) ≤ ∑ a ∈ t, f a := by omega
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact hfb_eq
    · exact ih f g (fun c hc => hle c (Finset.mem_insert_of_mem hc)) ht_ge a hat

/-- Connected Kempe Island Extraction Theorem:
Every shadow-augmenting Kempe exchange `(V, U)` on an SDECC `C` decomposes along the connected
Kempe islands of `kempeDiff V U` into at least one single connected Kempe island `(V_K, U_K)`
such that `(C \ V_K) ∪ U_K` is a valid SDECC and either `V_K.card < U_K.card` (strictly
increasing code cardinality) or `IsLocalKempeIslandReplacement C V_K U_K` (preserving cardinality
while strictly shrinking `shadowDeficit` on a single connected island). -/
theorem exists_improving_connected_kempe_island
    (C V U : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C)
    (hV : V ⊆ C)
    (hU : is_OptimalCodeCandidate U)
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS))
    (hcard : V.card ≤ U.card)
    (hvol : (V.biUnion dS).card < (U.biUnion dS).card) :
    ∃ V_K U_K : Finset (List.Vector B n),
      V_K ⊆ C ∧
      is_OptimalCodeCandidate ((C \ V_K) ∪ U_K) ∧
      (V_K.card < U_K.card ∨ IsLocalKempeIslandReplacement C V_K U_K) := by
  let V' := V \ U
  let U' := U \ V
  let W := V' ∪ U'
  have hV'_sub_C : V' ⊆ C := Finset.Subset.trans Finset.sdiff_subset hV
  have hV'_card_add : V'.card + (V ∩ U).card = V.card :=
    Finset.card_sdiff_add_card_inter V U
  have hU'_card_add : U'.card + (V ∩ U).card = U.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter U V
  have hcard' : V'.card ≤ U'.card := by omega
  have hV_split : V' ∪ (V ∩ U) = V := Finset.sdiff_union_inter V U
  have hU_split : U' ∪ (V ∩ U) = U := by
    rw [Finset.inter_comm]
    exact Finset.sdiff_union_inter U V
  have hdisj_V'_I : Disjoint (V'.biUnion dS) ((V ∩ U).biUnion dS) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_biUnion.mp hy1 with ⟨a, ha, hya⟩
    rcases Finset.mem_biUnion.mp hy2 with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun heq => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp (heq ▸ hb)).2
    exact Finset.disjoint_left.mp
      (hC a (hV'_sub_C ha) b (hV (Finset.mem_inter.mp hb).1) hab) hya hyb
  have hdisj_U'_I : Disjoint (U'.biUnion dS) ((V ∩ U).biUnion dS) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_biUnion.mp hy1 with ⟨a, ha, hya⟩
    rcases Finset.mem_biUnion.mp hy2 with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun heq => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp (heq ▸ hb)).1
    exact Finset.disjoint_left.mp
      (hU a (Finset.sdiff_subset ha) b (Finset.mem_inter.mp hb).2 hab) hya hyb
  have hV_bi : (V.biUnion dS).card = (V'.biUnion dS).card + ((V ∩ U).biUnion dS).card := by
    conv_lhs => rw [← hV_split]
    rw [Finset.union_biUnion]
    exact Finset.card_union_of_disjoint hdisj_V'_I
  have hU_bi : (U.biUnion dS).card = (U'.biUnion dS).card + ((V ∩ U).biUnion dS).card := by
    conv_lhs => rw [← hU_split]
    rw [Finset.union_biUnion]
    exact Finset.card_union_of_disjoint hdisj_U'_I
  have hvol' : (V'.biUnion dS).card < (U'.biUnion dS).card := by omega
  have hdisj' : Disjoint (U'.biUnion dS) ((C \ V').biUnion dS) := by
    rw [Finset.disjoint_left]
    intro y hyU' hyCV'
    rcases Finset.mem_biUnion.mp hyU' with ⟨u, huU', hyu⟩
    rcases Finset.mem_biUnion.mp hyCV' with ⟨w, hwCV', hyw⟩
    have huU : u ∈ U := (Finset.mem_sdiff.mp huU').1
    have hu_not_V : u ∉ V := (Finset.mem_sdiff.mp huU').2
    have hwC : w ∈ C := (Finset.mem_sdiff.mp hwCV').1
    have hw_not_V' : w ∉ V' := (Finset.mem_sdiff.mp hwCV').2
    by_cases hwV : w ∈ V
    · have hwU : w ∈ U := by
        by_contra hw_not_U
        exact hw_not_V' (Finset.mem_sdiff.mpr ⟨hwV, hw_not_U⟩)
      have huw : u ≠ w := fun heq => hu_not_V (heq ▸ hwV)
      exact Finset.disjoint_left.mp (hU u huU w hwU huw) hyu hyw
    · exact Finset.disjoint_left.mp hdisj
        (Finset.mem_biUnion.mpr ⟨u, huU, hyu⟩)
        (Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hwV⟩, hyw⟩)
  have hsum_V' := card_eq_sum_kempeIslands_inter (Finset.subset_union_left : V' ⊆ W)
  have hsum_U' := card_eq_sum_kempeIslands_inter (Finset.subset_union_right : U' ⊆ W)
  have hsum_biV' := card_biUnion_dS_eq_sum_kempeIslands (Finset.subset_union_left : V' ⊆ W)
  have hsum_biU' := card_biUnion_dS_eq_sum_kempeIslands (Finset.subset_union_right : U' ⊆ W)
  have hex_K :
      ∃ K ∈ kempeIslands W,
        (K ∩ V').card < (K ∩ U').card ∨
          ((K ∩ V').card ≤ (K ∩ U').card ∧
            ((K ∩ V').biUnion dS).card < ((K ∩ U').biUnion dS).card) := by
    by_contra h_none
    push Not at h_none
    have hle_each : ∀ K ∈ kempeIslands W, (K ∩ U').card ≤ (K ∩ V').card :=
      fun K hK => (h_none K hK).1
    have hsum_ge : (∑ K ∈ kempeIslands W, (K ∩ V').card) ≤
        ∑ K ∈ kempeIslands W, (K ∩ U').card := by
      rw [← hsum_V', ← hsum_U']
      exact hcard'
    have heq_each := forall_eq_of_forall_le_of_sum_ge
      (kempeIslands W) (fun K => (K ∩ U').card) (fun K => (K ∩ V').card) hle_each hsum_ge
    have hvol_le_each :
        ∀ K ∈ kempeIslands W, ((K ∩ U').biUnion dS).card ≤ ((K ∩ V').biUnion dS).card := by
      intro K hK
      have hcard_K_le : (K ∩ V').card ≤ (K ∩ U').card := by
        have h_eq : (K ∩ U').card = (K ∩ V').card := heq_each K hK
        omega
      exact (h_none K hK).2 hcard_K_le
    have hvol_sum_le :
        (∑ K ∈ kempeIslands W, ((K ∩ U').biUnion dS).card) ≤
          ∑ K ∈ kempeIslands W, ((K ∩ V').biUnion dS).card :=
      Finset.sum_le_sum hvol_le_each
    rw [← hsum_biU', ← hsum_biV'] at hvol_sum_le
    omega
  rcases hex_K with ⟨K, hK_mem, hK_good⟩
  rcases Finset.mem_image.mp hK_mem with ⟨x, hxW, rfl⟩
  let K := kempeComponent W x
  let V_K := K ∩ V'
  let U_K := K ∩ U'
  have hVK_C : V_K ⊆ C := Finset.Subset.trans Finset.inter_subset_right hV'_sub_C
  have hUK_opt : is_OptimalCodeCandidate U_K := by
    intro a ha b hb hne
    exact hU a (Finset.sdiff_subset (Finset.mem_inter.mp ha).2)
      b (Finset.sdiff_subset (Finset.mem_inter.mp hb).2) hne
  have hdisj_K : Disjoint (U_K.biUnion dS) ((C \ V_K).biUnion dS) := by
    rw [Finset.disjoint_left]
    intro y hyUK hyCVK
    rcases Finset.mem_biUnion.mp hyUK with ⟨u, huUK, hyu⟩
    rcases Finset.mem_biUnion.mp hyCVK with ⟨w, hwCVK, hyw⟩
    have huK : u ∈ K := (Finset.mem_inter.mp huUK).1
    have huU' : u ∈ U' := (Finset.mem_inter.mp huUK).2
    have hwC : w ∈ C := (Finset.mem_sdiff.mp hwCVK).1
    have hw_not_VK : w ∉ V_K := (Finset.mem_sdiff.mp hwCVK).2
    by_cases hwV' : w ∈ V'
    · have hwW : w ∈ W := Finset.mem_union_left _ hwV'
      have hadj : ¬ Disjoint (dS u) (dS w) := fun hd => Finset.disjoint_left.mp hd hyu hyw
      have hwK : w ∈ K := mem_kempeComponent_of_adj W huK hwW hadj
      exact hw_not_VK (Finset.mem_inter.mpr ⟨hwK, hwV'⟩)
    · exact Finset.disjoint_left.mp hdisj'
        (Finset.mem_biUnion.mpr ⟨u, huU', hyu⟩)
        (Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hwV'⟩, hyw⟩)
  have hC'_K_opt : is_OptimalCodeCandidate ((C \ V_K) ∪ U_K) := by
    intro a ha b hb hne
    rcases Finset.mem_union.mp ha with haL | haR
    · rcases Finset.mem_union.mp hb with hbL | hbR
      · exact hC a (Finset.sdiff_subset haL) b (Finset.sdiff_subset hbL) hne
      · exact Disjoint.mono
          (Finset.subset_biUnion_of_mem dS haL)
          (Finset.subset_biUnion_of_mem dS hbR)
          hdisj_K.symm
    · rcases Finset.mem_union.mp hb with hbL | hbR
      · exact Disjoint.mono
          (Finset.subset_biUnion_of_mem dS haR)
          (Finset.subset_biUnion_of_mem dS hbL)
          hdisj_K
      · exact hUK_opt a haR b hbR hne
  refine ⟨V_K, U_K, hVK_C, hC'_K_opt, ?_⟩
  rcases hK_good with hcard_lt | ⟨hcard_le, hvol_lt⟩
  · exact Or.inl hcard_lt
  · right
    have henv_K : U_K.biUnion dS ⊆ (V_K.biUnion dS) ∪ missingShadows C :=
      (envelope_subset_iff_disjoint_complement C hC hVK_C).mpr hdisj_K
    have hdiff_eq_K : kempeDiff V_K U_K = K := by
      ext z
      simp only [kempeDiff, V_K, U_K, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨⟨hzK, _⟩, _⟩ | ⟨⟨hzK, _⟩, _⟩) <;> exact hzK
      · intro hzK
        have hzW : z ∈ W := kempeComponent_subset W x hzK
        rcases Finset.mem_union.mp hzW with hzV' | hzU'
        · left
          refine ⟨⟨hzK, hzV'⟩, ?_⟩
          rintro ⟨_, hzU'_bad⟩
          exact (Finset.mem_sdiff.mp hzU'_bad).2 (Finset.mem_sdiff.mp hzV').1
        · right
          refine ⟨⟨hzK, hzU'⟩, ?_⟩
          rintro ⟨_, hzV'_bad⟩
          exact (Finset.mem_sdiff.mp hzU').2 (Finset.mem_sdiff.mp hzV'_bad).1
    have hxK : x ∈ K := mem_kempeComponent_self hxW
    have hrev_eq_K : kempeRevIsland (kempeDiff V_K U_K) x = kempeDiff V_K U_K := by
      rw [hdiff_eq_K]
      apply Finset.Subset.antisymm
      · exact Finset.union_subset (kempeComponent_subset K x)
          (kempeComponent_subset K (revVec x))
      · have hidem : kempeComponent K x = K := kempeComponent_idem W x
        unfold kempeRevIsland
        rw [hidem]
        exact Finset.subset_union_left
    exact ⟨hVK_C, hUK_opt, henv_K, ⟨x, hdiff_eq_K.symm ▸ hxK, hrev_eq_K⟩, hcard_le, hvol_lt⟩

end LocalKempeIslandBalanceReduction
