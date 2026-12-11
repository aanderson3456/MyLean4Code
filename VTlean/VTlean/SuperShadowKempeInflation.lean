/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.C2ReverseObstruction

/-!
# SuperShadowKempeInflation: Super-Shadow Saturation & Strictly Split Kempe Reduction

This module advances Open Gate #1 (`InteriorReverseKempeClosure n` from
`VTlean.C2ReverseObstruction`) across all block lengths `n`:

1. **1-for-1 Super-Shadow Kempe Inflation (`super_shadow_kempe_step`)**:
   - `sdiff_subset_missingShadows_iff_disjoint_erase`: exact set-theoretic equivalence
     `dS x' \ dS x ⊆ missingShadows C ↔ Disjoint (dS x' \ dS x) ((C.erase x).biUnion dS)`.
   - `super_shadow_kempe_step`: whenever `x ∈ C`, `dS x ⊂ dS x'`, and
     `dS x' \ dS x ⊆ missingShadows C`, the 1-for-1 inflated code `C' = (C.erase x) ∪ {x'}`
     satisfies `is_OptimalCodeCandidate C'`, `C'.card = C.card`, and
     `shadowDeficit C' < shadowDeficit C`
     (with `missingShadows C' = missingShadows C \ (dS x' \ dS x)`).
2. **Well-Founded Joint Super-Shadow & Inclusion-Maximal Saturation
   (`exists_super_shadow_saturated_code`)**:
   - Every SDECC `C` upgrades without losing cardinality (`C.card ≤ C_star.card`,
     `shadowDeficit C_star ≤ shadowDeficit C`) to a joint fixed point `C_star` satisfying
     `is_inclusion_maximal C_star` and `is_super_shadow_saturated C_star`.
   - `uncovered_shadow_super_shadow_collision` & `unit_super_shadow_extension_subset_covered`:
     every `+1`-run super-sphere `dS x'` (`dS x ⊂ dS x'`, `(dS x').card ≤ (dS x).card + 1`)
     above any `x ∈ C_star` is completely covered (`dS x' ⊆ C_star.biUnion dS`), and every
     uncovered shadow `y ∈ missingShadows C_star` lying in a larger super-sphere `dS x'`
     (`dS x ⊂ dS x'`) forces a colliding sibling `z ≠ y` in
     `(dS x' \ dS x) ∩ (C_star.erase x).biUnion dS` (requiring `(dS x).card + 2 ≤ (dS x').card`).
   - `monopole_neighbors_covered_of_super_shadow_saturated`: any remaining monopole
     `replicate (m + 2) b ∈ C_star` has both 2-run neighbors `headFlipShadow m b` and
     `tailFlipShadow m b` already covered (`∉ missingShadows C_star`).
3. **Reduction to `StrictlySplitKempeClosure n`**:
   - Eliminates all 0-for-`q` insertions (`V = ∅`) and all 1-for-1 nested super-shadow inflations
     (`V = {x}, U = {x'}, dS x ⊆ dS x'`), proving every shadow-augmenting Kempe witness `(V, U)`
     on `C_star` either is a non-nested shadow-releasing move absorbing `≥ 2` missing shadows
     or inserts a multi-word block `2 ≤ U.card` (and at unit deficit `shadowDeficit C_star = 1`,
     `2 ≤ U.card` is mandatory).
   - Proves `strictly_split_imp_interior_reverse_kempe` (`StrictlySplitKempeClosure n →
     InteriorReverseKempeClosure n`), `strictly_split_iff_interior_reverse_kempe`, and
     `strictly_split_imp_asymptotic_completion`.
-/

open B List.Vector Finset BigOperators

section SuperShadowKempeStep

variable {n : Nat}

/-- Set-equality identity between `(C.erase x) ∪ {x'}` and `replaceCode C x x'`. -/
lemma erase_union_singleton_eq_replaceCode (C : Finset (List.Vector B n))
    (x x' : List.Vector B n) :
    (C.erase x) ∪ {x'} = replaceCode C x x' := by
  unfold replaceCode
  ext z
  rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  exact or_comm

/-- Exact characterization of super-shadow feasibility in terms of `missingShadows C`:
for any code `C` and words `x, x'`, the shadow increment `dS x' \ dS x` is contained in
`missingShadows C` if and only if it is disjoint from `(C.erase x).biUnion dS`. -/
theorem sdiff_subset_missingShadows_iff_disjoint_erase
    (C : Finset (List.Vector B n)) (x x' : List.Vector B n) :
    dS x' \ dS x ⊆ missingShadows C ↔
      Disjoint (dS x' \ dS x) ((C.erase x).biUnion dS) := by
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro y hy_diff hy_er
    have hy_miss : y ∈ missingShadows C := hsub hy_diff
    unfold missingShadows at hy_miss
    have hy_not_C : y ∉ C.biUnion dS := (Finset.mem_sdiff.mp hy_miss).2
    have hy_in_C : y ∈ C.biUnion dS :=
      Finset.biUnion_subset_biUnion_of_subset_left dS (Finset.erase_subset x C) hy_er
    exact hy_not_C hy_in_C
  · intro hdisj y hy_diff
    unfold missingShadows
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ y, ?_⟩
    intro hy_C
    rcases Finset.mem_biUnion.mp hy_C with ⟨w, hwC, hy_w⟩
    by_cases hwx : w = x
    · rw [hwx] at hy_w
      exact (Finset.mem_sdiff.mp hy_diff).2 hy_w
    · have hw_er : w ∈ C.erase x := Finset.mem_erase.mpr ⟨hwx, hwC⟩
      have hy_er : y ∈ (C.erase x).biUnion dS :=
        Finset.mem_biUnion.mpr ⟨w, hw_er, hy_w⟩
      exact Finset.disjoint_left.mp hdisj hy_diff hy_er

/-- Shadow-footprint expansion identity under a super-shadow replacement `x ↦ x'` (`x ∈ C`,
`dS x ⊆ dS x'`). -/
lemma biUnion_super_shadow_kempe_step (C : Finset (List.Vector B n))
    {x x' : List.Vector B n} (hx : x ∈ C) (hxx' : dS x ⊆ dS x') :
    (((C.erase x) ∪ {x'}).biUnion dS) = (C.biUnion dS) ∪ (dS x' \ dS x) := by
  ext y
  rw [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨w, hw, hy_w⟩
    rcases Finset.mem_union.mp hw with hw_er | hw_sing
    · left
      exact Finset.mem_biUnion.mpr ⟨w, (Finset.mem_erase.mp hw_er).2, hy_w⟩
    · rw [Finset.mem_singleton.mp hw_sing] at hy_w
      by_cases hy_x : y ∈ dS x
      · left
        exact Finset.mem_biUnion.mpr ⟨x, hx, hy_x⟩
      · right
        exact Finset.mem_sdiff.mpr ⟨hy_w, hy_x⟩
  · rintro (hy_C | hy_diff)
    · rcases Finset.mem_biUnion.mp hy_C with ⟨w, hwC, hy_w⟩
      by_cases hwx : w = x
      · rw [hwx] at hy_w
        refine ⟨x', Finset.mem_union_right _ (Finset.mem_singleton_self x'), hxx' hy_w⟩
      · refine ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwx, hwC⟩), hy_w⟩
    · refine ⟨x', Finset.mem_union_right _ (Finset.mem_singleton_self x'),
        (Finset.mem_sdiff.mp hy_diff).1⟩

/-- Exact uncovered-shadow shrinkage law under a super-shadow replacement `x ↦ x'` (`x ∈ C`,
`dS x ⊆ dS x'`): `missingShadows` loses precisely `dS x' \ dS x`. -/
lemma missingShadows_super_shadow_kempe_step (C : Finset (List.Vector B n))
    {x x' : List.Vector B n} (hx : x ∈ C) (hxx' : dS x ⊆ dS x') :
    missingShadows ((C.erase x) ∪ {x'}) = missingShadows C \ (dS x' \ dS x) := by
  unfold missingShadows
  rw [biUnion_super_shadow_kempe_step C hx hxx']
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]

/-- Exact deficit drop identity under a valid super-shadow step
(`dS x' \ dS x ⊆ missingShadows C`): `shadowDeficit` decreases by `(dS x' \ dS x).card`. -/
lemma shadowDeficit_super_shadow_kempe_step_add_eq (C : Finset (List.Vector B n))
    {x x' : List.Vector B n} (hx : x ∈ C) (hxx' : dS x ⊆ dS x')
    (hmiss : dS x' \ dS x ⊆ missingShadows C) :
    shadowDeficit ((C.erase x) ∪ {x'}) + (dS x' \ dS x).card = shadowDeficit C := by
  rw [← card_missingShadows_eq_shadowDeficit ((C.erase x) ∪ {x'}),
    ← card_missingShadows_eq_shadowDeficit C,
    missingShadows_super_shadow_kempe_step C hx hxx']
  exact Finset.card_sdiff_add_card_eq_card hmiss

/-- 1-for-1 Super-Shadow Kempe Inflation (`super_shadow_kempe_step`):
If `x ∈ C`, `dS x ⊂ dS x'`, and `dS x' \ dS x ⊆ missingShadows C`, then
`C' = (C.erase x) ∪ {x'}` satisfies `is_OptimalCodeCandidate C'`, `C'.card = C.card`, and
`shadowDeficit C' < shadowDeficit C`. -/
theorem super_shadow_kempe_step (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {x x' : List.Vector B n}
    (hx : x ∈ C) (hxx' : dS x ⊂ dS x')
    (hmiss : dS x' \ dS x ⊆ missingShadows C) :
    is_OptimalCodeCandidate ((C.erase x) ∪ {x'}) ∧
      ((C.erase x) ∪ {x'}).card = C.card ∧
      shadowDeficit ((C.erase x) ∪ {x'}) < shadowDeficit C := by
  have h_disj : Disjoint (dS x' \ dS x) ((C.erase x).biUnion dS) :=
    (sdiff_subset_missingShadows_iff_disjoint_erase C x x').mp hmiss
  rw [erase_union_singleton_eq_replaceCode C x x']
  obtain ⟨h_opt', h_card', _⟩ := reverse_c2_step_valid C hC hx hxx' h_disj
  have h_def' : shadowDeficit (replaceCode C x x') < shadowDeficit C :=
    reverse_c2_step_shadowDeficit_lt C hC hx hxx' h_disj
  exact ⟨h_opt', h_card', h_def'⟩

end SuperShadowKempeStep

section JointSuperShadowSaturation

variable {n : Nat}

/-- `C` is super-shadow-saturated if no codeword `x ∈ C` admits a strict super-sphere `x'`
(`dS x ⊂ dS x'`) whose shadow increment `dS x' \ dS x` lies inside `missingShadows C`. -/
def is_super_shadow_saturated (C : Finset (List.Vector B n)) : Prop :=
  ∀ x ∈ C, ∀ x' : List.Vector B n,
    dS x ⊂ dS x' → ¬ (dS x' \ dS x ⊆ missingShadows C)

/-- Exact logical equivalence between `is_super_shadow_saturated C` and
`is_reverse_c2_saturated C`. -/
theorem is_super_shadow_saturated_iff_reverse_c2_saturated
    (C : Finset (List.Vector B n)) :
    is_super_shadow_saturated C ↔ is_reverse_c2_saturated C := by
  unfold is_super_shadow_saturated is_reverse_c2_saturated
  constructor
  · intro h x hx x' hxx' hdisj
    exact h x hx x' hxx'
      ((sdiff_subset_missingShadows_iff_disjoint_erase C x x').mpr hdisj)
  · intro h x hx x' hxx' hsub
    exact h x hx x' hxx'
      ((sdiff_subset_missingShadows_iff_disjoint_erase C x x').mp hsub)

/-- Well-Founded Super-Shadow & Inclusion-Maximal Joint Saturation
(`exists_super_shadow_saturated_code`):
For every `n` and every SDECC `C`, repeated disjoint insertions and 1-for-1 super-shadow Kempe
inflations terminate in an SDECC `C_star` with `C.card ≤ C_star.card`,
`shadowDeficit C_star ≤ shadowDeficit C`, `is_inclusion_maximal C_star`, and
`is_super_shadow_saturated C_star`. -/
theorem exists_super_shadow_saturated_code (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    ∃ C_star : Finset (List.Vector B n),
      is_OptimalCodeCandidate C_star ∧
      C.card ≤ C_star.card ∧
      shadowDeficit C_star ≤ shadowDeficit C ∧
      is_inclusion_maximal C_star ∧
      is_super_shadow_saturated C_star := by
  obtain ⟨C_sat, hopt, hcard, hdef, hinc, hrev⟩ := reverse_c2_maximal_saturation C hC
  exact ⟨C_sat, hopt, hcard, hdef, hinc,
    (is_super_shadow_saturated_iff_reverse_c2_saturated C_sat).mpr hrev⟩

/-- Uncovered-Shadow Super-Shadow Collision Law:
In any super-shadow-saturated code `C`, if an uncovered shadow `y ∈ missingShadows C` belongs to
a strict super-sphere `dS x'` above `x ∈ C` (`dS x ⊂ dS x'`), then `dS x' \ dS x` must contain
a second shadow `z ≠ y` already covered by `(C.erase x).biUnion dS`, forcing
`(dS x).card + 2 ≤ (dS x').card`. -/
theorem uncovered_shadow_super_shadow_collision (C : Finset (List.Vector B n))
    (hsat : is_super_shadow_saturated C)
    {y : List.Vector B (n - 1)} (hy_miss : y ∈ missingShadows C)
    {x x' : List.Vector B n} (hx : x ∈ C) (hxx' : dS x ⊂ dS x') (hy_x' : y ∈ dS x') :
    (∃ z ∈ dS x' \ dS x, z ≠ y ∧ z ∈ (C.erase x).biUnion dS) ∧
      (dS x).card + 2 ≤ (dS x').card := by
  have hy_not_C : y ∉ C.biUnion dS := (Finset.mem_sdiff.mp hy_miss).2
  have hy_not_x : y ∉ dS x := fun hy_x =>
    hy_not_C (Finset.mem_biUnion.mpr ⟨x, hx, hy_x⟩)
  have hy_diff : y ∈ dS x' \ dS x := Finset.mem_sdiff.mpr ⟨hy_x', hy_not_x⟩
  have h_not_sub : ¬ (dS x' \ dS x ⊆ missingShadows C) := hsat x hx x' hxx'
  rw [Finset.subset_iff] at h_not_sub
  push Not at h_not_sub
  rcases h_not_sub with ⟨z, hz_diff, hz_not_miss⟩
  have hz_C : z ∈ C.biUnion dS := by
    by_contra hz_not_C
    exact hz_not_miss (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_C⟩)
  have hzy : z ≠ y := fun h_eq => hy_not_C (h_eq ▸ hz_C)
  rcases Finset.mem_biUnion.mp hz_C with ⟨w, hwC, hz_w⟩
  have hwx : w ≠ x := fun h_eq =>
    (Finset.mem_sdiff.mp hz_diff).2 (h_eq ▸ hz_w)
  have hz_er : z ∈ (C.erase x).biUnion dS :=
    Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hwx, hwC⟩, hz_w⟩
  have hpair_sub : ({y, z} : Finset (List.Vector B (n - 1))) ⊆ dS x' \ dS x := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu_z
    · exact hy_diff
    · rw [Finset.mem_singleton.mp hu_z]
      exact hz_diff
  have h2_le_sdiff : 2 ≤ (dS x' \ dS x).card := by
    have hcard_pair : ({y, z} : Finset (List.Vector B (n - 1))).card = 2 :=
      Finset.card_pair (Ne.symm hzy)
    rw [← hcard_pair]
    exact Finset.card_le_card hpair_sub
  have hsplit : (dS x' \ dS x).card + (dS x).card = (dS x').card :=
    Finset.card_sdiff_add_card_eq_card hxx'.1
  exact ⟨⟨z, hz_diff, hzy, hz_er⟩, by omega⟩

/-- Unit-Step (`+1`-Run) Super-Shadow Total Absorption:
In any super-shadow-saturated code `C`, every `+1`-run super-sphere `dS x'` above any `x ∈ C`
(`dS x ⊂ dS x'`, `(dS x').card ≤ (dS x).card + 1`) is completely covered by `C.biUnion dS`
(and disjoint from `missingShadows C`). -/
theorem unit_super_shadow_extension_subset_covered (C : Finset (List.Vector B n))
    (hsat : is_super_shadow_saturated C)
    {x x' : List.Vector B n} (hx : x ∈ C) (hxx' : dS x ⊂ dS x')
    (hunit : (dS x').card ≤ (dS x).card + 1) :
    dS x' ⊆ C.biUnion dS ∧ Disjoint (dS x') (missingShadows C) := by
  have hsub : dS x' ⊆ C.biUnion dS := by
    intro y hy_x'
    by_contra hy_not_C
    have hy_miss : y ∈ missingShadows C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not_C⟩
    obtain ⟨_, h2⟩ := uncovered_shadow_super_shadow_collision C hsat hy_miss hx hxx' hy_x'
    omega
  refine ⟨hsub, ?_⟩
  rw [Finset.disjoint_left]
  intro y hy_x' hy_miss
  exact (Finset.mem_sdiff.mp hy_miss).2 (hsub hy_x')

/-- Monopole 2-Run Neighbor Absorption under Super-Shadow Saturation:
For any remaining monopole `replicate (m + 2) b ∈ C` in a super-shadow-saturated code `C`,
both 2-run boundary neighbors `headFlipShadow m b` and `tailFlipShadow m b` are already covered
in `C.biUnion dS` (and absent from `missingShadows C`). -/
theorem monopole_neighbors_covered_of_super_shadow_saturated {m : Nat}
    (C : Finset (List.Vector B (m + 2)))
    (hsat : is_super_shadow_saturated C) (b : B)
    (hmono : List.Vector.replicate (m + 2) b ∈ C) :
    headFlipShadow m b ∈ C.biUnion dS ∧
      tailFlipShadow m b ∈ C.biUnion dS ∧
      headFlipShadow m b ∉ missingShadows C ∧
      tailFlipShadow m b ∉ missingShadows C := by
  have hrev : is_reverse_c2_saturated C :=
    (is_super_shadow_saturated_iff_reverse_c2_saturated C).mp hsat
  obtain ⟨hh, ht⟩ := two_run_boundary_shadows_absorbed_of_monopole C hrev b hmono
  have hh_not : headFlipShadow m b ∉ missingShadows C := fun hm =>
    (Finset.mem_sdiff.mp hm).2 hh
  have ht_not : tailFlipShadow m b ∉ missingShadows C := fun hm =>
    (Finset.mem_sdiff.mp hm).2 ht
  exact ⟨hh, ht, hh_not, ht_not⟩

end JointSuperShadowSaturation

section StrictlySplitKempeReduction

variable {n : Nat}

private lemma biUnion_singleton_eq {α β : Type*} [DecidableEq β]
    (a : α) (f : α → Finset β) :
    ({a} : Finset α).biUnion f = f a := by
  ext y
  simp

private lemma card_add_card_sdiff_comm {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    A.card + (B \ A).card = B.card + (A \ B).card := by
  have hdisj1 : Disjoint A (B \ A) := by
    rw [Finset.disjoint_left]
    intro y hyA hyBA
    exact (Finset.mem_sdiff.mp hyBA).2 hyA
  have hdisj2 : Disjoint B (A \ B) := by
    rw [Finset.disjoint_left]
    intro y hyB hyAB
    exact (Finset.mem_sdiff.mp hyAB).2 hyB
  have hunion : A ∪ (B \ A) = B ∪ (A \ B) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2] at hcard
  exact hcard

/-- Every newly gained shadow `U.biUnion dS \ V.biUnion dS` of a conflict-free Kempe replacement
`(V, U)` lies in `missingShadows C`. -/
lemma kempe_new_shadows_subset_missingShadows
    (C V U : Finset (List.Vector B n))
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS)) :
    U.biUnion dS \ V.biUnion dS ⊆ missingShadows C := by
  intro y hy_diff
  have hyU : y ∈ U.biUnion dS := (Finset.mem_sdiff.mp hy_diff).1
  have hy_not_V : y ∉ V.biUnion dS := (Finset.mem_sdiff.mp hy_diff).2
  unfold missingShadows
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ y, ?_⟩
  intro hyC
  rcases Finset.mem_biUnion.mp hyC with ⟨w, hwC, hy_w⟩
  by_cases hwV : w ∈ V
  · exact hy_not_V (Finset.mem_biUnion.mpr ⟨w, hwV, hy_w⟩)
  · have hwCV : w ∈ C \ V := Finset.mem_sdiff.mpr ⟨hwC, hwV⟩
    exact Finset.disjoint_left.mp hdisj hyU (Finset.mem_biUnion.mpr ⟨w, hwCV, hy_w⟩)

/-- In an inclusion-maximal code `C`, every replacement word `u ∈ U` of a conflict-free Kempe
exchange `(V, U)` must intersect the released shadow pool `V.biUnion dS`. -/
lemma kempe_inserted_intersects_removed_of_inclusion_maximal
    (C V U : Finset (List.Vector B n))
    (hmax : is_inclusion_maximal C)
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS)) :
    ∀ u ∈ U, ¬ Disjoint (dS u) (V.biUnion dS) := by
  intro u huU hdisj_uV
  have hdisj_uCV : Disjoint (dS u) ((C \ V).biUnion dS) :=
    Disjoint.mono_left (Finset.subset_biUnion_of_mem dS huU) hdisj
  apply hmax u
  rw [Finset.disjoint_left]
  intro y hy_u hy_C
  rcases Finset.mem_biUnion.mp hy_C with ⟨w, hwC, hy_w⟩
  by_cases hwV : w ∈ V
  · exact Finset.disjoint_left.mp hdisj_uV hy_u (Finset.mem_biUnion.mpr ⟨w, hwV, hy_w⟩)
  · have hwCV : w ∈ C \ V := Finset.mem_sdiff.mpr ⟨hwC, hwV⟩
    exact Finset.disjoint_left.mp hdisj_uCV hy_u (Finset.mem_biUnion.mpr ⟨w, hwCV, hy_w⟩)

/-- In an inclusion-maximal code `C`, every shadow-augmenting Kempe exchange `(V, U)` removes at
least one codeword (`V.Nonempty`, ruling out `V = ∅` disjoint insertions). -/
lemma kempe_removed_nonempty_of_inclusion_maximal
    (C V U : Finset (List.Vector B n))
    (hmax : is_inclusion_maximal C)
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS))
    (hvol : (V.biUnion dS).card < (U.biUnion dS).card) :
    V.Nonempty := by
  have hU_bi_pos : 0 < (U.biUnion dS).card := by omega
  rcases Finset.card_pos.mp hU_bi_pos with ⟨y, hyU⟩
  rcases Finset.mem_biUnion.mp hyU with ⟨u, huU, _⟩
  have h_hit := kempe_inserted_intersects_removed_of_inclusion_maximal C V U hmax hdisj u huU
  by_contra h_no_V
  apply h_hit
  rw [Finset.disjoint_left]
  intro z _ hzV
  rcases Finset.mem_biUnion.mp hzV with ⟨v, hvV, _⟩
  exact h_no_V ⟨v, hvV⟩

/-- On a super-shadow-saturated code `C`, any 1-for-1 shadow-augmenting Kempe exchange
(`V.card = 1`, `U.card = 1`) must strictly release at least one old shadow
(`(V.biUnion dS \ U.biUnion dS).Nonempty`) and simultaneously absorb at least two missing shadows
(`2 ≤ (U.biUnion dS \ V.biUnion dS).card`). -/
theorem singleton_kempe_strictly_releases_and_absorbs_two
    (C V U : Finset (List.Vector B n))
    (hsat : is_super_shadow_saturated C)
    (hV : V ⊆ C)
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS))
    (hvol : (V.biUnion dS).card < (U.biUnion dS).card)
    (hV1 : V.card = 1) (hU1 : U.card = 1) :
    (V.biUnion dS \ U.biUnion dS).Nonempty ∧
      2 ≤ (U.biUnion dS \ V.biUnion dS).card := by
  have hrel : (V.biUnion dS \ U.biUnion dS).Nonempty := by
    rcases Finset.card_eq_one.mp hV1 with ⟨x, rfl⟩
    rcases Finset.card_eq_one.mp hU1 with ⟨x', rfl⟩
    rw [biUnion_singleton_eq, biUnion_singleton_eq] at hvol ⊢
    by_contra h_no_rel
    have hsub : dS x ⊆ dS x' := by
      intro y hy_x
      by_contra hy_not_x'
      exact h_no_rel ⟨y, Finset.mem_sdiff.mpr ⟨hy_x, hy_not_x'⟩⟩
    have hne : dS x ≠ dS x' := by
      intro heq
      rw [heq] at hvol
      omega
    have hxx' : dS x ⊂ dS x' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hxC : x ∈ C := hV (Finset.mem_singleton_self x)
    have hmiss_raw := kempe_new_shadows_subset_missingShadows C {x} {x'} hdisj
    rw [biUnion_singleton_eq, biUnion_singleton_eq] at hmiss_raw
    exact hsat x hxC x' hxx' hmiss_raw
  have h1_le_rel : 1 ≤ (V.biUnion dS \ U.biUnion dS).card := Finset.card_pos.mpr hrel
  have hbal := card_add_card_sdiff_comm (V.biUnion dS) (U.biUnion dS)
  exact ⟨hrel, by omega⟩

/-- Unit-Deficit Multi-Word Kempe Theorem (`shadowDeficit C = 1`):
In any inclusion-maximal, super-shadow-saturated SDECC `C` with `shadowDeficit C = 1`, no 1-for-1
shadow-augmenting Kempe exchange exists: every shadow-augmenting Kempe exchange `(V, U)` satisfies
`2 ≤ U.card`, `V.biUnion dS ⊆ U.biUnion dS`, and yields a perfect code `(C \ V) ∪ U`. -/
theorem deficit_one_forces_multiword_perfect_kempe
    (C V U : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C)
    (hmax : is_inclusion_maximal C)
    (hsat : is_super_shadow_saturated C)
    (hdef1 : shadowDeficit C = 1)
    (hV : V ⊆ C)
    (hU_opt : is_OptimalCodeCandidate U)
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS))
    (hcard : V.card ≤ U.card)
    (hvol : (V.biUnion dS).card < (U.biUnion dS).card) :
    2 ≤ U.card ∧
      V.biUnion dS ⊆ U.biUnion dS ∧
      is_PerfectCodeCandidate ((C \ V) ∪ U) := by
  have hnew_sub := kempe_new_shadows_subset_missingShadows C V U hdisj
  have hnew_le : (U.biUnion dS \ V.biUnion dS).card ≤ 1 := by
    have hle := Finset.card_le_card hnew_sub
    rw [card_missingShadows_eq_shadowDeficit C, hdef1] at hle
    exact hle
  have hV_nonempty := kempe_removed_nonempty_of_inclusion_maximal C V U hmax hdisj hvol
  have h1_le_V : 1 ≤ V.card := Finset.card_pos.mpr hV_nonempty
  have h2_le_U : 2 ≤ U.card := by
    by_contra hlt2
    have hV1 : V.card = 1 := by omega
    have hU1 : U.card = 1 := by omega
    obtain ⟨_, h2_le⟩ :=
      singleton_kempe_strictly_releases_and_absorbs_two C V U hsat hV hdisj hvol hV1 hU1
    omega
  have hbal := card_add_card_sdiff_comm (V.biUnion dS) (U.biUnion dS)
  have hrel_zero : (V.biUnion dS \ U.biUnion dS).card = 0 := by omega
  have hsub_VU : V.biUnion dS ⊆ U.biUnion dS := by
    have hempty : V.biUnion dS \ U.biUnion dS = ∅ := Finset.card_eq_zero.mp hrel_zero
    intro y hyV
    by_contra hy_not_U
    have hy_in : y ∈ V.biUnion dS \ U.biUnion dS := Finset.mem_sdiff.mpr ⟨hyV, hy_not_U⟩
    rw [hempty] at hy_in
    exact Finset.notMem_empty y hy_in
  obtain ⟨h_opt', _, h_def_lt⟩ := kempe_augment_step_valid C hC hV hU_opt hdisj hcard hvol
  have h_def_zero : shadowDeficit ((C \ V) ∪ U) = 0 := by omega
  have h_perf : is_PerfectCodeCandidate ((C \ V) ∪ U) :=
    (perfect_iff_shadowDeficit_eq_zero ((C \ V) ∪ U) h_opt').mpr h_def_zero
  exact ⟨h2_le_U, hsub_VU, h_perf⟩

/-- A shadow-augmenting Kempe exchange `(V, U)` on `C` is **strictly split** if:
- `V ⊆ C` is nonempty (`V.Nonempty`, excluding `V = ∅` disjoint insertions),
- every replacement word `u ∈ U` intersects `V.biUnion dS`,
- all newly covered shadows `U.biUnion dS \ V.biUnion dS` come from `missingShadows C`, and
- either `(V, U)` strictly releases at least one old shadow
  (`(V.biUnion dS \ U.biUnion dS).Nonempty`) while absorbing at least two missing shadows
  (`2 ≤ (U.biUnion dS \ V.biUnion dS).card`),
  or `(V, U)` inserts a multi-word block (`2 ≤ U.card`).
In particular, all 1-for-1 nested super-shadow inflations (`V = {x}, U = {x'}, dS x ⊆ dS x'`)
are excluded. -/
def IsStrictlySplitKempeExchange (C V U : Finset (List.Vector B n)) : Prop :=
  V ⊆ C ∧
  V.Nonempty ∧
  is_OptimalCodeCandidate U ∧
  Disjoint (U.biUnion dS) ((C \ V).biUnion dS) ∧
  (∀ u ∈ U, ¬ Disjoint (dS u) (V.biUnion dS)) ∧
  (U.biUnion dS \ V.biUnion dS ⊆ missingShadows C) ∧
  V.card ≤ U.card ∧
  (V.biUnion dS).card < (U.biUnion dS).card ∧
  (((V.biUnion dS \ U.biUnion dS).Nonempty ∧ 2 ≤ (U.biUnion dS \ V.biUnion dS).card) ∨
    2 ≤ U.card)

/-- Explicit verification that `IsStrictlySplitKempeExchange` excludes every 1-for-1 nested
super-shadow move `(V = {x}, U = {x'}, dS x ⊆ dS x')`. -/
lemma strictly_split_excludes_nested_singleton
    (C : Finset (List.Vector B n)) {x x' : List.Vector B n}
    (hsub : dS x ⊆ dS x') :
    ¬ IsStrictlySplitKempeExchange C {x} {x'} := by
  intro hsplit
  rcases hsplit with ⟨_, _, _, _, _, _, _, _, hdich⟩
  rcases hdich with ⟨⟨y, hy_sdiff⟩, _⟩ | h2
  · rw [biUnion_singleton_eq, biUnion_singleton_eq] at hy_sdiff
    exact (Finset.mem_sdiff.mp hy_sdiff).2 (hsub (Finset.mem_sdiff.mp hy_sdiff).1)
  · rw [Finset.card_singleton] at h2
    omega

/-- Complete Structural Classification of Saturated Kempe Exchanges:
On any inclusion-maximal, super-shadow-saturated code `C`, every valid shadow-augmenting Kempe
exchange `(V, U)` automatically satisfies `IsStrictlySplitKempeExchange C V U`. -/
theorem kempe_exchange_is_strictly_split_of_saturated
    (C V U : Finset (List.Vector B n))
    (hmax : is_inclusion_maximal C)
    (hsat : is_super_shadow_saturated C)
    (hV : V ⊆ C)
    (hU_opt : is_OptimalCodeCandidate U)
    (hdisj : Disjoint (U.biUnion dS) ((C \ V).biUnion dS))
    (hcard : V.card ≤ U.card)
    (hvol : (V.biUnion dS).card < (U.biUnion dS).card) :
    IsStrictlySplitKempeExchange C V U := by
  have hV_ne := kempe_removed_nonempty_of_inclusion_maximal C V U hmax hdisj hvol
  have hhit := kempe_inserted_intersects_removed_of_inclusion_maximal C V U hmax hdisj
  have hmiss := kempe_new_shadows_subset_missingShadows C V U hdisj
  have hdich :
      ((V.biUnion dS \ U.biUnion dS).Nonempty ∧ 2 ≤ (U.biUnion dS \ V.biUnion dS).card) ∨
        2 ≤ U.card := by
    by_cases h2 : 2 ≤ U.card
    · exact Or.inr h2
    · have h1_le_V : 1 ≤ V.card := Finset.card_pos.mpr hV_ne
      have hV1 : V.card = 1 := by omega
      have hU1 : U.card = 1 := by omega
      exact Or.inl
        (singleton_kempe_strictly_releases_and_absorbs_two C V U hsat hV hdisj hvol hV1 hU1)
  exact ⟨hV, hV_ne, hU_opt, hdisj, hhit, hmiss, hcard, hvol, hdich⟩

/-- Sharpened Open Gate #1 Predicate (`8 ≤ n`, strictly excluding all 0-for-`q` insertions and
all 1-for-1 super-shadow inflations):
Every inclusion-maximal, super-shadow-saturated SDECC `C` with positive residual deficit
`0 < shadowDeficit C` admits a strictly split shadow-augmenting Kempe exchange `(V, U)`. -/
def StrictlySplitKempeClosure (n : Nat) : Prop :=
  8 ≤ n →
    ∀ C : Finset (List.Vector B n),
      is_OptimalCodeCandidate C →
      is_inclusion_maximal C →
      is_super_shadow_saturated C →
      0 < shadowDeficit C →
      ∃ V U : Finset (List.Vector B n), IsStrictlySplitKempeExchange C V U

/-- Master Open Gate #1 Reduction (`StrictlySplitKempeClosure n → InteriorReverseKempeClosure n`):
establishing strictly split Kempe exchanges on joint inclusion-maximal, super-shadow-saturated
codes suffices for full `InteriorReverseKempeClosure n`. -/
theorem strictly_split_imp_interior_reverse_kempe {n : Nat}
    (hSplit : StrictlySplitKempeClosure n) :
    InteriorReverseKempeClosure n := by
  intro hn C hC hmax hrev hdef
  have hsat : is_super_shadow_saturated C :=
    (is_super_shadow_saturated_iff_reverse_c2_saturated C).mpr hrev
  obtain ⟨V, U, hV, _, hU_opt, hdisj, _, _, hcard, hvol, _⟩ :=
    hSplit hn C hC hmax hsat hdef
  exact ⟨V, hV, U, hU_opt, hdisj, hcard, hvol⟩

/-- CamelCase alias for `strictly_split_imp_interior_reverse_kempe` matching `VTlean.Dream`
bridge-naming conventions. -/
theorem StrictlySplitKempeClosure_imp_InteriorReverseKempeClosure {n : Nat}
    (hSplit : StrictlySplitKempeClosure n) :
    InteriorReverseKempeClosure n :=
  strictly_split_imp_interior_reverse_kempe hSplit

/-- Exact Lossless Equivalence (`StrictlySplitKempeClosure n ↔ InteriorReverseKempeClosure n`):
restricting `InteriorReverseKempeClosure n` to `IsStrictlySplitKempeExchange` loses zero
generality because all `V = ∅` and nested `(1, 1)` super-shadow moves are already obstructed
by `is_inclusion_maximal` and `is_super_shadow_saturated`. -/
theorem strictly_split_iff_interior_reverse_kempe {n : Nat} :
    StrictlySplitKempeClosure n ↔ InteriorReverseKempeClosure n := by
  constructor
  · exact strictly_split_imp_interior_reverse_kempe
  · intro hKempe hn C hC hmax hsat hdef
    have hrev : is_reverse_c2_saturated C :=
      (is_super_shadow_saturated_iff_reverse_c2_saturated C).mp hsat
    obtain ⟨V, hV, U, hU_opt, hdisj, hcard, hvol⟩ :=
      hKempe hn C hC hmax hrev hdef
    exact ⟨V, U,
      kempe_exchange_is_strictly_split_of_saturated C V U
        hmax hsat hV hU_opt hdisj hcard hvol⟩

/-- Direct Non-Perfect-to-Perfect Completion from `StrictlySplitKempeClosure n` (`8 ≤ n`). -/
theorem strictly_split_imp_asymptotic_completion {n : Nat}
    (hSplit : StrictlySplitKempeClosure n) :
    AsymptoticReverseC2Completion n :=
  interior_reverse_kempe_imp_asymptotic_completion
    (strictly_split_imp_interior_reverse_kempe hSplit)

/-- CamelCase alias for `strictly_split_imp_asymptotic_completion`. -/
theorem StrictlySplitKempeClosure_imp_AsymptoticReverseC2Completion {n : Nat}
    (hSplit : StrictlySplitKempeClosure n) :
    AsymptoticReverseC2Completion n :=
  strictly_split_imp_asymptotic_completion hSplit

/-- Direct Round-5 Plug-In Optimality Theorem (`8 ≤ n`): combining `StrictlySplitKempeClosure n`
with `PerfectUpperBridge n` proves `C.card ≤ (Finset.VTCode n 0).card` for every SDECC `C`. -/
theorem strictly_split_and_upper_bridge_card_le_vt0 {n : Nat} (hn : 8 ≤ n)
    (hSplit : StrictlySplitKempeClosure n)
    (hUpper : PerfectUpperBridge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  interior_kempe_and_upper_bridge_card_le_vt0 hn
    (strictly_split_imp_interior_reverse_kempe hSplit) hUpper C hC

end StrictlySplitKempeReduction
