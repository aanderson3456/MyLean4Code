/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.C2Canonical
import VTlean.WalshIsingConservation
import VTlean.PerfectUpperBridge

/-!
# C2ReverseObstruction: Boundary Absorption & Interior Kempe-Defect Decomposition

This module decomposes Open Gate #1 (`AsymptoticReverseC2Completion n` from `VTlean.C2Canonical`)
into unconditional boundary-absorption invariants plus the minimal single-step interior
unsticking predicate `InteriorReverseKempeClosure n`:

1. `missingShadows`, `is_inclusion_maximal`, `is_reverse_c2_saturated`, and
   `reverse_c2_maximal_saturation`: by strong induction on `shadowDeficit C`, every SDECC `C`
   inflates without losing cardinality into an inclusion-maximal, reverse-`C_2`-saturated
   SDECC `C_sat` (`shadowDeficit C_sat ≤ shadowDeficit C`).
2. **1-Run & 2-Run Boundary Absorption Invariants**:
   - `constant_shadow_absorbed_of_inclusion_maximal`: both 1-run constant shadows `0^(n-1)`
     and `1^(n-1)` belong to `C.biUnion dS` (`∉ missingShadows C`) in any inclusion-maximal `C`.
   - `headFlipVec`, `tailFlipVec`, `dS_headFlipVec`, `dS_tailFlipVec`: explicit 2-run boundary
     codewords `1 0^(m+1)`, `0 1^(m+1)`, `0^(m+1) 1`, `1^(m+1) 0` of exact sphere size `2`,
     strictly dominating the 1-run monopoles `0^(m+2)` and `1^(m+2)`.
   - `all_six_boundary_shadows_absorbed`: in every reverse-`C_2`-saturated code containing
     `{0^(m+2), 1^(m+2)}`, all six extreme 1-run and 2-run boundary shadows
     `{0^(m+1), 1^(m+1), 1 0^m, 0 1^m, 0^m 1, 1^m 0}` are strictly covered, isolating any
     residual deficit `missingShadows C` to the interior/multi-run bulk.
3. **Kempe Shadow-Augmenting Calculus & Open Gate #1 Reduction**:
   - `kempe_augment_step_valid`: replacing `V ⊆ C` by conflict-free `U` with `V.card ≤ U.card`
     and `(V.biUnion dS).card < (U.biUnion dS).card` preserves `is_OptimalCodeCandidate`,
     satisfies `C.card ≤ ((C \ V) ∪ U).card`, and strictly decreases `shadowDeficit`.
   - `InteriorReverseKempeClosure n` & `interior_reverse_kempe_imp_asymptotic_completion`:
     proves `InteriorReverseKempeClosure n → AsymptoticReverseC2Completion n` for all `n ≥ 8`
     by well-founded strong induction on `shadowDeficit`.
-/

open B List.Vector Finset BigOperators

section SaturationAndDeficit

variable {n : Nat}

/-- The set of uncovered deletion shadows `Finset.univ \ C.biUnion dS` in `{0, 1}^(n - 1)`. -/
def missingShadows (C : Finset (List.Vector B n)) : Finset (List.Vector B (n - 1)) :=
  Finset.univ \ C.biUnion dS

/-- The cardinality of `missingShadows C` equals `shadowDeficit C`. -/
lemma card_missingShadows_eq_shadowDeficit (C : Finset (List.Vector B n)) :
    (missingShadows C).card = shadowDeficit C := by
  unfold missingShadows shadowDeficit
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_vector_sub_one n]

/-- An SDECC `C` is perfect iff `missingShadows C = ∅`. -/
lemma perfect_iff_missingShadows_eq_empty (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    is_PerfectCodeCandidate C ↔ missingShadows C = ∅ := by
  rw [perfect_iff_shadowDeficit_eq_zero C hC, ← card_missingShadows_eq_shadowDeficit C,
    Finset.card_eq_zero]

/-- `C` is inclusion-maximal if every candidate vector `z` has a deletion shadow already
covered by `C` (so no disjoint sphere can be inserted into `C`). -/
def is_inclusion_maximal (C : Finset (List.Vector B n)) : Prop :=
  ∀ z : List.Vector B n, ¬ Disjoint (dS z) (C.biUnion dS)

/-- `C` is reverse-`C_2`-saturated if no codeword `v ∈ C` admits a strict super-sphere `u`
(`dS v ⊂ dS u`) whose newly inflated shadows `dS u \ dS v` avoid `(C.erase v).biUnion dS`. -/
def is_reverse_c2_saturated (C : Finset (List.Vector B n)) : Prop :=
  ∀ v ∈ C, ∀ u : List.Vector B n,
    dS v ⊂ dS u → ¬ Disjoint (dS u \ dS v) ((C.erase v).biUnion dS)

/-- Inserting a word `z` whose sphere `dS z` is disjoint from `C.biUnion dS` preserves
`is_OptimalCodeCandidate`, strictly increases `C.card`, and strictly drops `shadowDeficit`. -/
lemma insert_disjoint_dS_valid (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {z : List.Vector B n}
    (hz : Disjoint (dS z) (C.biUnion dS)) :
    is_OptimalCodeCandidate (insert z C) ∧
      C.card < (insert z C).card ∧
      shadowDeficit (insert z C) < shadowDeficit C := by
  have hz_notMem : z ∉ C := by
    intro hzC
    rcases dS_nonempty z with ⟨y, hy⟩
    have hy_bi : y ∈ C.biUnion dS := Finset.mem_biUnion.mpr ⟨z, hzC, hy⟩
    exact Finset.disjoint_left.mp hz hy hy_bi
  have hdisj_each : ∀ x ∈ C, Disjoint (dS z) (dS x) := by
    intro x hxC
    exact Disjoint.mono_right (Finset.subset_biUnion_of_mem dS hxC) hz
  have h_opt : is_OptimalCodeCandidate (insert z C) := by
    rw [is_OptimalCodeCandidate_iff_is_DelCode] at hC ⊢
    apply DelCode_insert C z hC
    intro x hxC
    exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj_each x hxC)
  have h_card : C.card < (insert z C).card := by
    rw [Finset.card_insert_of_notMem hz_notMem]
    omega
  have h_def : shadowDeficit (insert z C) < shadowDeficit C := by
    have hsum1 := run_sum_add_shadowDeficit_eq C hC
    have hsum2 := run_sum_add_shadowDeficit_eq (insert z C) h_opt
    rw [Finset.sum_insert hz_notMem] at hsum2
    have hpos : 1 ≤ (dS z).card := one_le_card_dS z
    omega
  exact ⟨h_opt, h_card, h_def⟩

/-- A valid reverse-`C_2` step strictly decreases `shadowDeficit`. -/
lemma reverse_c2_step_shadowDeficit_lt (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {v u : List.Vector B n}
    (hv : v ∈ C) (hvu : dS v ⊂ dS u)
    (h_holes : Disjoint (dS u \ dS v) ((C.erase v).biUnion dS)) :
    shadowDeficit (replaceCode C v u) < shadowDeficit C := by
  obtain ⟨h_opt', _, hvol_lt⟩ := reverse_c2_step_valid C hC hv hvu h_holes
  have hsum1 := run_sum_add_shadowDeficit_eq C hC
  have hsum2 := run_sum_add_shadowDeficit_eq (replaceCode C v u) h_opt'
  omega

/-- Auxiliary strong induction on `d = shadowDeficit C` driving any SDECC `C` to a fixed point
that is simultaneously inclusion-maximal and reverse-`C_2`-saturated. -/
private lemma reverse_c2_maximal_saturation_aux :
    ∀ (d : Nat) (C : Finset (List.Vector B n)),
      shadowDeficit C = d →
      is_OptimalCodeCandidate C →
      ∃ C_sat : Finset (List.Vector B n),
        is_OptimalCodeCandidate C_sat ∧
        C.card ≤ C_sat.card ∧
        shadowDeficit C_sat ≤ shadowDeficit C ∧
        is_inclusion_maximal C_sat ∧
        is_reverse_c2_saturated C_sat := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro C hd hC
    by_cases h_inc : is_inclusion_maximal C
    · by_cases h_rev : is_reverse_c2_saturated C
      · exact ⟨C, hC, Nat.le_refl _, Nat.le_refl _, h_inc, h_rev⟩
      · unfold is_reverse_c2_saturated at h_rev
        push Not at h_rev
        rcases h_rev with ⟨v, hvC, u, hvu, h_disj⟩
        let C' := replaceCode C v u
        obtain ⟨hC'_opt, hC'_card, _⟩ := reverse_c2_step_valid C hC hvC hvu h_disj
        have hC'_card_eq : C'.card = C.card := hC'_card
        have hdef_lt : shadowDeficit C' < shadowDeficit C :=
          reverse_c2_step_shadowDeficit_lt C hC hvC hvu h_disj
        have hlt_d : shadowDeficit C' < d := hd ▸ hdef_lt
        obtain ⟨C_sat, hsat_opt, hsat_card, hsat_def, hsat_inc, hsat_rev⟩ :=
          ih (shadowDeficit C') hlt_d C' rfl hC'_opt
        refine ⟨C_sat, hsat_opt, ?_, ?_, hsat_inc, hsat_rev⟩
        · omega
        · omega
    · unfold is_inclusion_maximal at h_inc
      push Not at h_inc
      rcases h_inc with ⟨z, hz_disj⟩
      obtain ⟨h_ins_opt, h_ins_card, h_ins_def⟩ := insert_disjoint_dS_valid C hC hz_disj
      have hlt_d : shadowDeficit (insert z C) < d := hd ▸ h_ins_def
      obtain ⟨C_sat, hsat_opt, hsat_card, hsat_def, hsat_inc, hsat_rev⟩ :=
        ih (shadowDeficit (insert z C)) hlt_d (insert z C) rfl h_ins_opt
      refine ⟨C_sat, hsat_opt, ?_, ?_, hsat_inc, hsat_rev⟩
      · omega
      · omega

/-- Well-Founded Reverse-`C_2` & Inclusion-Maximal Saturation: every `is_OptimalCodeCandidate C`
inflates via cardinality-nondecreasing insertions and reverse-`C_2` expansions into an SDECC
`C_sat` that is both inclusion-maximal and reverse-`C_2`-saturated. -/
theorem reverse_c2_maximal_saturation (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    ∃ C_sat : Finset (List.Vector B n),
      is_OptimalCodeCandidate C_sat ∧
      C.card ≤ C_sat.card ∧
      shadowDeficit C_sat ≤ shadowDeficit C ∧
      is_inclusion_maximal C_sat ∧
      is_reverse_c2_saturated C_sat :=
  reverse_c2_maximal_saturation_aux (shadowDeficit C) C rfl hC

end SaturationAndDeficit

section BoundaryOneAndTwoRunAbsorption

/-- 1-Run Endpoint Shadow Absorption: in every inclusion-maximal code `C`, both constant
1-run deletion shadows `replicate (n - 1) B.O` and `replicate (n - 1) B.I` are covered by `C`
(hence absent from `missingShadows C`). -/
theorem constant_shadow_absorbed_of_inclusion_maximal {n : Nat}
    (C : Finset (List.Vector B n)) (hmax : is_inclusion_maximal C) (b : B) :
    List.Vector.replicate (n - 1) b ∈ C.biUnion dS := by
  have h_not_disj := hmax (List.Vector.replicate n b)
  rw [dS_replicate_eq_singleton, Finset.disjoint_singleton_left] at h_not_disj
  exact Decidable.of_not_not h_not_disj

/-- Corollary: neither `0^(n-1)` nor `1^(n-1)` can lie in `missingShadows C` for an
inclusion-maximal code `C`. -/
lemma constant_shadow_notMem_missingShadows {n : Nat}
    (C : Finset (List.Vector B n)) (hmax : is_inclusion_maximal C) (b : B) :
    List.Vector.replicate (n - 1) b ∉ missingShadows C := by
  unfold missingShadows
  rw [Finset.mem_sdiff]
  intro h
  exact h.2 (constant_shadow_absorbed_of_inclusion_maximal C hmax b)

/-- Left-boundary 2-run vector `(flip b) ::ᵥ replicate (m + 1) b` of length `m + 2`
(`1 0^(m+1)` for `b = B.O`, `0 1^(m+1)` for `b = B.I`). -/
def headFlipVec (m : Nat) (b : B) : List.Vector B (m + 2) :=
  (B.flip b) ::ᵥ List.Vector.replicate (m + 1) b

/-- Left-boundary 2-run shadow `(flip b) ::ᵥ replicate m b` of length `m + 1`
(`1 0^m` for `b = B.O`, `0 1^m` for `b = B.I`). -/
def headFlipShadow (m : Nat) (b : B) : List.Vector B (m + 1) :=
  (B.flip b) ::ᵥ List.Vector.replicate m b

/-- Right-boundary 2-run vector `appendBit (replicate (m + 1) b) (flip b)` of length `m + 2`
(`0^(m+1) 1` for `b = B.O`, `1^(m+1) 0` for `b = B.I`). -/
def tailFlipVec (m : Nat) (b : B) : List.Vector B (m + 2) :=
  appendBit (List.Vector.replicate (m + 1) b) (B.flip b)

/-- Right-boundary 2-run shadow `appendBit (replicate m b) (flip b)` of length `m + 1`
(`0^m 1` for `b = B.O`, `1^m 0` for `b = B.I`). -/
def tailFlipShadow (m : Nat) (b : B) : List.Vector B (m + 1) :=
  appendBit (List.Vector.replicate m b) (B.flip b)

private lemma b_ne_flip (b : B) : b ≠ B.flip b := by
  cases b <;> decide

lemma replicate_ne_headFlipShadow (m : Nat) (b : B) :
    List.Vector.replicate (m + 1) b ≠ headFlipShadow m b := by
  intro h_eq
  have hval : (List.Vector.replicate (m + 1) b).val = (headFlipShadow m b).val :=
    congrArg Subtype.val h_eq
  change (b :: List.replicate m b) = (B.flip b :: List.replicate m b) at hval
  injection hval with hhead _
  exact b_ne_flip b hhead

private lemma list_replicate_succ_append (m : Nat) (b : B) :
    List.replicate (m + 1) b = List.replicate m b ++ [b] := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (b :: ·) ih

lemma replicate_ne_tailFlipShadow (m : Nat) (b : B) :
    List.Vector.replicate (m + 1) b ≠ tailFlipShadow m b := by
  intro h_eq
  have hval : (List.Vector.replicate (m + 1) b).val = (tailFlipShadow m b).val :=
    congrArg Subtype.val h_eq
  change List.replicate (m + 1) b = List.replicate m b ++ [B.flip b] at hval
  rw [list_replicate_succ_append m b] at hval
  have hinj := List.append_inj_right' hval rfl
  injection hinj with hlast _
  exact b_ne_flip b hlast

/-- Exact membership characterization of `dS (headFlipVec m b)`. -/
lemma mem_dS_headFlipVec_iff (m : Nat) (b : B) (y : List.Vector B (m + 1)) :
    y ∈ (dS (headFlipVec m b) : Finset (List.Vector B (m + 1))) ↔
      y = List.Vector.replicate (m + 1) b ∨ y = headFlipShadow m b := by
  apply Iff.trans (mem_dS (headFlipVec m b) y)
  constructor
  · rintro ⟨i, _, rfl⟩
    cases i with
    | zero =>
      left
      unfold headFlipVec
      exact sDel_zero (B.flip b) (List.Vector.replicate (m + 1) b)
    | succ k =>
      right
      unfold headFlipVec headFlipShadow
      rw [sDel_cons (B.flip b) k (List.Vector.replicate (m + 1) b)]
      rw [sDel_replicate k b]
      rfl
  · rintro (rfl | rfl)
    · refine ⟨0, Nat.zero_le _, ?_⟩
      unfold headFlipVec
      exact (sDel_zero (B.flip b) (List.Vector.replicate (m + 1) b)).symm
    · refine ⟨1, by omega, ?_⟩
      unfold headFlipVec headFlipShadow
      rw [sDel_cons (B.flip b) 0 (List.Vector.replicate (m + 1) b)]
      rw [sDel_replicate 0 b]
      rfl

/-- Exact membership characterization of `dS (tailFlipVec m b)`. -/
lemma mem_dS_tailFlipVec_iff (m : Nat) (b : B) (y : List.Vector B (m + 1)) :
    y ∈ (dS (tailFlipVec m b) : Finset (List.Vector B (m + 1))) ↔
      y = List.Vector.replicate (m + 1) b ∨ y = tailFlipShadow m b := by
  apply Iff.trans (mem_dS (tailFlipVec m b) y)
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlt : i < m + 1
    · right
      apply Subtype.ext
      change List.sDel (List.replicate (m + 1) b ++ [B.flip b]) i =
        List.replicate m b ++ [B.flip b]
      have hlen : (List.replicate (m + 1) b).length = m + 1 := List.length_replicate
      rw [List.sDel_append_of_lt _ _ i (by omega), List.sDel_replicate]
      rfl
    · left
      have hi_eq : i = m + 1 := by omega
      rw [hi_eq]
      apply Subtype.ext
      change List.sDel (List.replicate (m + 1) b ++ [B.flip b]) (m + 1) =
        List.replicate (m + 1) b
      have hlen : (List.replicate (m + 1) b).length = m + 1 := List.length_replicate
      rw [List.sDel_append_of_ge _ _ (m + 1) (by omega) (List.cons_ne_nil _ _)]
      rw [hlen, Nat.sub_self]
      have hnil : List.sDel [B.flip b] 0 = [] := rfl
      rw [hnil, List.append_nil]
  · rintro (rfl | rfl)
    · refine ⟨m + 1, by omega, ?_⟩
      apply Subtype.ext
      change List.replicate (m + 1) b =
        List.sDel (List.replicate (m + 1) b ++ [B.flip b]) (m + 1)
      have hlen : (List.replicate (m + 1) b).length = m + 1 := List.length_replicate
      rw [List.sDel_append_of_ge _ _ (m + 1) (by omega) (List.cons_ne_nil _ _)]
      rw [hlen, Nat.sub_self]
      have hnil : List.sDel [B.flip b] 0 = [] := rfl
      rw [hnil, List.append_nil]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      apply Subtype.ext
      change List.replicate m b ++ [B.flip b] =
        List.sDel (List.replicate (m + 1) b ++ [B.flip b]) 0
      have hlen : (List.replicate (m + 1) b).length = m + 1 := List.length_replicate
      rw [List.sDel_append_of_lt _ _ 0 (by omega), List.sDel_replicate]
      rfl

/-- Exact 2-element deletion sphere of the left-boundary 2-run vector `headFlipVec m b`. -/
theorem dS_headFlipVec (m : Nat) (b : B) :
    (dS (headFlipVec m b) : Finset (List.Vector B (m + 1))) =
      {List.Vector.replicate (m + 1) b, headFlipShadow m b} := by
  ext (y : List.Vector B (m + 1))
  exact (mem_dS_headFlipVec_iff m b y).trans
    (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm

/-- Exact 2-element deletion sphere of the right-boundary 2-run vector `tailFlipVec m b`. -/
theorem dS_tailFlipVec (m : Nat) (b : B) :
    (dS (tailFlipVec m b) : Finset (List.Vector B (m + 1))) =
      {List.Vector.replicate (m + 1) b, tailFlipShadow m b} := by
  ext (y : List.Vector B (m + 1))
  exact (mem_dS_tailFlipVec_iff m b y).trans
    (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm

/-- Both `headFlipVec m b` and `tailFlipVec m b` have exact deletion-sphere size `2`. -/
lemma card_dS_headFlipVec (m : Nat) (b : B) : (dS (headFlipVec m b)).card = 2 := by
  have h : (dS (headFlipVec m b) : Finset (List.Vector B (m + 1))).card = 2 := by
    rw [dS_headFlipVec]
    exact Finset.card_pair (replicate_ne_headFlipShadow m b)
  exact h

lemma card_dS_tailFlipVec (m : Nat) (b : B) : (dS (tailFlipVec m b)).card = 2 := by
  have h : (dS (tailFlipVec m b) : Finset (List.Vector B (m + 1))).card = 2 := by
    rw [dS_tailFlipVec]
    exact Finset.card_pair (replicate_ne_tailFlipShadow m b)
  exact h

/-- `headFlipVec m b` strictly `C_2`-dominates the constant monopole `replicate (m + 2) b`. -/
lemma dS_replicate_ssubset_headFlipVec (m : Nat) (b : B) :
    dS (List.Vector.replicate (m + 2) b) ⊂ dS (headFlipVec m b) := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro (y : List.Vector B (m + 1)) hy
    rw [dS_replicate_eq_singleton] at hy
    have hy_eq : y = List.Vector.replicate (m + 1) b := Finset.mem_singleton.mp hy
    exact (mem_dS_headFlipVec_iff m b y).mpr (Or.inl hy_eq)
  · intro h_eq
    have hcard := congrArg Finset.card h_eq
    rw [dS_replicate_eq_singleton, Finset.card_singleton, card_dS_headFlipVec] at hcard
    omega

/-- `tailFlipVec m b` strictly `C_2`-dominates the constant monopole `replicate (m + 2) b`. -/
lemma dS_replicate_ssubset_tailFlipVec (m : Nat) (b : B) :
    dS (List.Vector.replicate (m + 2) b) ⊂ dS (tailFlipVec m b) := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro (y : List.Vector B (m + 1)) hy
    rw [dS_replicate_eq_singleton] at hy
    have hy_eq : y = List.Vector.replicate (m + 1) b := Finset.mem_singleton.mp hy
    exact (mem_dS_tailFlipVec_iff m b y).mpr (Or.inl hy_eq)
  · intro h_eq
    have hcard := congrArg Finset.card h_eq
    rw [dS_replicate_eq_singleton, Finset.card_singleton, card_dS_tailFlipVec] at hcard
    omega

/-- In any reverse-`C_2`-saturated code containing the monopole `replicate (m + 2) b`,
both 2-run boundary shadows `headFlipShadow m b` and `tailFlipShadow m b` are absorbed into
`C.biUnion dS` (neither can remain an uncovered shadow hole). -/
theorem two_run_boundary_shadows_absorbed_of_monopole {m : Nat}
    (C : Finset (List.Vector B (m + 2)))
    (hsat : is_reverse_c2_saturated C) (b : B)
    (hmono : List.Vector.replicate (m + 2) b ∈ C) :
    headFlipShadow m b ∈ C.biUnion dS ∧ tailFlipShadow m b ∈ C.biUnion dS := by
  let v := List.Vector.replicate (m + 2) b
  constructor
  · have h_blk := hsat v hmono (headFlipVec m b) (dS_replicate_ssubset_headFlipVec m b)
    by_contra h_not_cov
    apply h_blk
    rw [Finset.disjoint_left]
    intro (y : List.Vector B (m + 1)) hy_diff hy_er
    have hy_in_u : y ∈ (dS (headFlipVec m b) : Finset (List.Vector B (m + 1))) :=
      (Finset.mem_sdiff.mp hy_diff).1
    have hy_not_v : y ∉ dS v := (Finset.mem_sdiff.mp hy_diff).2
    rcases (mem_dS_headFlipVec_iff m b y).mp hy_in_u with rfl | rfl
    · apply hy_not_v
      rw [dS_replicate_eq_singleton (m + 2) b]
      exact Finset.mem_singleton_self _
    · apply h_not_cov
      exact Finset.biUnion_subset_biUnion_of_subset_left dS (Finset.erase_subset v C) hy_er
  · have h_blk := hsat v hmono (tailFlipVec m b) (dS_replicate_ssubset_tailFlipVec m b)
    by_contra h_not_cov
    apply h_blk
    rw [Finset.disjoint_left]
    intro (y : List.Vector B (m + 1)) hy_diff hy_er
    have hy_in_u : y ∈ (dS (tailFlipVec m b) : Finset (List.Vector B (m + 1))) :=
      (Finset.mem_sdiff.mp hy_diff).1
    have hy_not_v : y ∉ dS v := (Finset.mem_sdiff.mp hy_diff).2
    rcases (mem_dS_tailFlipVec_iff m b y).mp hy_in_u with rfl | rfl
    · apply hy_not_v
      rw [dS_replicate_eq_singleton (m + 2) b]
      exact Finset.mem_singleton_self _
    · apply h_not_cov
      exact Finset.biUnion_subset_biUnion_of_subset_left dS (Finset.erase_subset v C) hy_er

/-- Complete Six-Shadow Boundary Absorption Theorem: in every reverse-`C_2`-saturated code `C`
containing both antipodal monopoles `0^(m+2)` and `1^(m+2)`, all six extreme 1-run and 2-run
boundary shadows `{0^(m+1), 1^(m+1), 1 0^m, 0 1^m, 0^m 1, 1^m 0}` belong to `C.biUnion dS`
(isolating `missingShadows C` entirely to interior / multi-run shadows). -/
theorem all_six_boundary_shadows_absorbed {m : Nat}
    (C : Finset (List.Vector B (m + 2)))
    (hsat : is_reverse_c2_saturated C)
    (hmO : List.Vector.replicate (m + 2) B.O ∈ C)
    (hmI : List.Vector.replicate (m + 2) B.I ∈ C) :
    List.Vector.replicate (m + 1) B.O ∈ C.biUnion dS ∧
    List.Vector.replicate (m + 1) B.I ∈ C.biUnion dS ∧
    headFlipShadow m B.O ∈ C.biUnion dS ∧
    headFlipShadow m B.I ∈ C.biUnion dS ∧
    tailFlipShadow m B.O ∈ C.biUnion dS ∧
    tailFlipShadow m B.I ∈ C.biUnion dS := by
  have hcO : List.Vector.replicate (m + 1) B.O ∈ C.biUnion dS := by
    refine Finset.mem_biUnion.mpr ⟨List.Vector.replicate (m + 2) B.O, hmO, ?_⟩
    rw [dS_replicate_eq_singleton (m + 2) B.O]
    exact Finset.mem_singleton_self _
  have hcI : List.Vector.replicate (m + 1) B.I ∈ C.biUnion dS := by
    refine Finset.mem_biUnion.mpr ⟨List.Vector.replicate (m + 2) B.I, hmI, ?_⟩
    rw [dS_replicate_eq_singleton (m + 2) B.I]
    exact Finset.mem_singleton_self _
  obtain ⟨hhO, htO⟩ := two_run_boundary_shadows_absorbed_of_monopole C hsat B.O hmO
  obtain ⟨hhI, htI⟩ := two_run_boundary_shadows_absorbed_of_monopole C hsat B.I hmI
  exact ⟨hcO, hcI, hhO, hhI, htO, htI⟩

end BoundaryOneAndTwoRunAbsorption

section InteriorKempeDefectReduction

variable {n : Nat}

/-- General Shadow-Augmenting Kempe Exchange Step (`V ↦ U`):
Given an SDECC `C`, removing `V ⊆ C` and inserting an internally disjoint block `U` whose
shadow footprint `U.biUnion dS` is disjoint from `(C \ V).biUnion dS`, with `V.card ≤ U.card`
and `(V.biUnion dS).card < (U.biUnion dS).card`, produces a valid SDECC `C' = (C \ V) ∪ U`
with `C.card ≤ C'.card` and strictly smaller shadow deficit `shadowDeficit C' < shadowDeficit C`. -/
theorem kempe_augment_step_valid (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C)
    {V U : Finset (List.Vector B n)} (hV : V ⊆ C)
    (hU_opt : is_OptimalCodeCandidate U)
    (hdisj_UV : Disjoint (U.biUnion dS) ((C \ V).biUnion dS))
    (hcard_VU : V.card ≤ U.card)
    (hvol_VU : (V.biUnion dS).card < (U.biUnion dS).card) :
    is_OptimalCodeCandidate ((C \ V) ∪ U) ∧
      C.card ≤ ((C \ V) ∪ U).card ∧
      shadowDeficit ((C \ V) ∪ U) < shadowDeficit C := by
  have hCV_opt : is_OptimalCodeCandidate (C \ V) := by
    intro x hx y hy hne
    exact hC x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hne
  have hdisj_words : Disjoint (C \ V) U := by
    rw [Finset.disjoint_left]
    intro x hxCV hxU
    rcases dS_nonempty x with ⟨y, hy⟩
    have hyU : y ∈ U.biUnion dS := Finset.mem_biUnion.mpr ⟨x, hxU, hy⟩
    have hyCV : y ∈ (C \ V).biUnion dS := Finset.mem_biUnion.mpr ⟨x, hxCV, hy⟩
    exact Finset.disjoint_left.mp hdisj_UV hyU hyCV
  have h_opt' : is_OptimalCodeCandidate ((C \ V) ∪ U) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hxCV | hxU
    · rcases Finset.mem_union.mp hy with hyCV | hyU
      · exact hCV_opt x hxCV y hyCV hne
      · have h1 : dS x ⊆ (C \ V).biUnion dS := Finset.subset_biUnion_of_mem dS hxCV
        have h2 : dS y ⊆ U.biUnion dS := Finset.subset_biUnion_of_mem dS hyU
        exact Disjoint.mono h1 h2 hdisj_UV.symm
    · rcases Finset.mem_union.mp hy with hyCV | hyU
      · have h1 : dS x ⊆ U.biUnion dS := Finset.subset_biUnion_of_mem dS hxU
        have h2 : dS y ⊆ (C \ V).biUnion dS := Finset.subset_biUnion_of_mem dS hyCV
        exact Disjoint.mono h1 h2 hdisj_UV
      · exact hU_opt x hxU y hyU hne
  have h_card' : C.card ≤ ((C \ V) ∪ U).card := by
    rw [Finset.card_union_of_disjoint hdisj_words]
    have hsplit : (C \ V).card + V.card = C.card := Finset.card_sdiff_add_card_eq_card hV
    omega
  have h_def' : shadowDeficit ((C \ V) ∪ U) < shadowDeficit C := by
    have hbi_union : (((C \ V) ∪ U).biUnion dS).card =
        ((C \ V).biUnion dS).card + (U.biUnion dS).card := by
      rw [Finset.union_biUnion]
      exact Finset.card_union_of_disjoint hdisj_UV.symm
    have hC_split : (C \ V) ∪ V = C := Finset.sdiff_union_of_subset hV
    have hdisj_CV_V : Disjoint ((C \ V).biUnion dS) (V.biUnion dS) := by
      rw [Finset.disjoint_left]
      intro y hyCV hyV
      rcases Finset.mem_biUnion.mp hyCV with ⟨x1, hx1CV, hy1⟩
      rcases Finset.mem_biUnion.mp hyV with ⟨x2, hx2V, hy2⟩
      have hx1_ne_x2 : x1 ≠ x2 := by
        intro heq
        rw [heq] at hx1CV
        exact (Finset.mem_sdiff.mp hx1CV).2 hx2V
      have hdisj12 := hC x1 (Finset.sdiff_subset hx1CV) x2 (hV hx2V) hx1_ne_x2
      exact Finset.disjoint_left.mp hdisj12 hy1 hy2
    have hbi_C : (C.biUnion dS).card =
        ((C \ V).biUnion dS).card + (V.biUnion dS).card := by
      conv_lhs => rw [← hC_split]
      rw [Finset.union_biUnion]
      exact Finset.card_union_of_disjoint hdisj_CV_V
    have hcap' : (((C \ V) ∪ U).biUnion dS).card ≤ 2 ^ (n - 1) :=
      card_biUnion_dS_le ((C \ V) ∪ U)
    unfold shadowDeficit
    omega
  exact ⟨h_opt', h_card', h_def'⟩

/-- Minimal Interior Kempe-Defect Predicate (`8 ≤ n`, decomposing Open Gate #1):
Every inclusion-maximal, reverse-`C_2`-saturated SDECC `C` (which has already absorbed both
1-run constant shadows and exhausted all local 1-for-1 reverse-`C_2` expansions) with positive
residual interior deficit `0 < shadowDeficit C` admits a shadow-augmenting Kempe exchange
`(V, U)` (`V.card ≤ U.card`, `(V.biUnion dS).card < (U.biUnion dS).card`). -/
def InteriorReverseKempeClosure (n : Nat) : Prop :=
  8 ≤ n →
    ∀ C : Finset (List.Vector B n),
      is_OptimalCodeCandidate C →
      is_inclusion_maximal C →
      is_reverse_c2_saturated C →
      0 < shadowDeficit C →
      ∃ V ⊆ C, ∃ U : Finset (List.Vector B n),
        is_OptimalCodeCandidate U ∧
        Disjoint (U.biUnion dS) ((C \ V).biUnion dS) ∧
        V.card ≤ U.card ∧
        (V.biUnion dS).card < (U.biUnion dS).card

private lemma interior_kempe_to_perfect_aux (hn : 8 ≤ n)
    (hKempe : InteriorReverseKempeClosure n) :
    ∀ (d : Nat) (C : Finset (List.Vector B n)),
      shadowDeficit C = d →
      is_OptimalCodeCandidate C →
      ∃ C_perf : Finset (List.Vector B n),
        is_PerfectCodeCandidate C_perf ∧ C.card ≤ C_perf.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro C hd hC
    obtain ⟨C_sat, hsat_opt, hsat_card, hsat_def, hsat_inc, hsat_rev⟩ :=
      reverse_c2_maximal_saturation C hC
    by_cases hzero : shadowDeficit C_sat = 0
    · have hperf : is_PerfectCodeCandidate C_sat :=
        (perfect_iff_shadowDeficit_eq_zero C_sat hsat_opt).mpr hzero
      exact ⟨C_sat, hperf, hsat_card⟩
    · have hpos : 0 < shadowDeficit C_sat := Nat.pos_of_ne_zero hzero
      obtain ⟨V, hV, U, hU_opt, hdisj, hcard_VU, hvol_VU⟩ :=
        hKempe hn C_sat hsat_opt hsat_inc hsat_rev hpos
      obtain ⟨hnext_opt, hnext_card, hnext_def⟩ :=
        kempe_augment_step_valid C_sat hsat_opt hV hU_opt hdisj hcard_VU hvol_VU
      have hlt_d : shadowDeficit ((C_sat \ V) ∪ U) < d := by omega
      obtain ⟨C_perf, hperf, hperf_card⟩ :=
        ih (shadowDeficit ((C_sat \ V) ∪ U)) hlt_d ((C_sat \ V) ∪ U) rfl hnext_opt
      exact ⟨C_perf, hperf, by omega⟩

/-- Master Open Gate #1 Reduction Theorem:
The single-step interior Kempe unsticking predicate `InteriorReverseKempeClosure n` implies full
`AsymptoticReverseC2Completion n` for all `n ≥ 8`. -/
theorem interior_reverse_kempe_imp_asymptotic_completion {n : Nat}
    (hKempe : InteriorReverseKempeClosure n) :
    AsymptoticReverseC2Completion n := by
  intro hn C hC
  exact interior_kempe_to_perfect_aux hn hKempe (shadowDeficit C) C rfl hC

/-- Direct Round-4 Plug-In Theorem (`8 ≤ n`): combining `InteriorReverseKempeClosure n` with
`PerfectUpperBridge n` yields `C.card ≤ (Finset.VTCode n 0).card` for every SDECC `C`. -/
theorem interior_kempe_and_upper_bridge_card_le_vt0 {n : Nat} (hn : 8 ≤ n)
    (hKempe : InteriorReverseKempeClosure n)
    (hUpper : PerfectUpperBridge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  asymptotic_reverse_c2_card_le_vt0 hn
    (interior_reverse_kempe_imp_asymptotic_completion hKempe)
    (vt0_is_optimal_perfect_of_upper hUpper) C hC

end InteriorKempeDefectReduction
