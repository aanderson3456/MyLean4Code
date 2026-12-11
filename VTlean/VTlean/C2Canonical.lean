/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Progressive

/-!
# C2Canonical: Forward-`C_2` Canonicalization, Monopole Adjoining & Reverse-`C_2` Surgery

This module formalizes Pillar 3's canonical exchange reductions and the Non-Perfect-to-Perfect
bridge over `VTlean.DelCode`, `VTlean.Networkx`, and `VTlean.Progressive`:
1. `is_OptimalCodeCandidate_iff_is_DelCode`: exact equivalence between `Networkx`'s
   `is_OptimalCodeCandidate` (`Disjoint (dS x) (dS y)`) and `DelCode`'s `is_DelCode`
   (`dS x ∩ dS y = ∅`), lifting `DelCode_replaceCode` and `card_replaceCode`.
2. `forward_c2_canonicalization`: well-founded strong induction on total shadow volume
   `∑ x ∈ C, (dS x).card` transforming any SDECC `C` into a `C_2`-shadow-minimal SDECC `Ĉ`
   (`∀ x ∈ Ĉ, ∀ y, ¬ (dS y ⊂ dS x)`) of identical cardinality `Ĉ.card = C.card`.
3. `monopole_adjoin_canonical`: for `2 ≤ n`, every SDECC `C` transforms into a shadow-minimal
   SDECC `C'` with `C.card ≤ C'.card` containing both antipodal unit-sphere monopoles
   `List.Vector.replicate n B.O` and `List.Vector.replicate n B.I`.
4. `reverse_c2_step_valid`: cardinality-preserving reverse-`C_2` shadow inflation `v ↦ u`
   (`dS v ⊂ dS u`) absorbing uncovered holes in `(dS u \ dS v)` while strictly increasing
   total shadow coverage `∑ x ∈ C, (dS x).card`.
5. `ReverseC2Completion` & `AsymptoticReverseC2Completion`: formal Non-Perfect-to-Perfect
   bridge hypotheses (`8 ≤ n`, bypassing low-dimensional `n ∈ {5, 6, 7}` Kempe islands)
   plugging directly into `VTlean.Progressive` / `VTlean.PerfectUpperBridge`.
6. `nonperfect_reciprocal_degree_identity`: generalizes `Progressive`'s
   `perfect_code_reciprocal_degree_identity` to arbitrary non-perfect SDECCs.
-/

open B List.Vector Finset BigOperators

section EquivalenceAndReplace

variable {n : Nat}

/-- Every deletion sphere `dS x` is nonempty since deleting index `0` belongs to `dS x`. -/
lemma dS_nonempty (x : List.Vector B n) : (dS x).Nonempty := by
  refine ⟨sDel x 0, ?_⟩
  rw [mem_dS]
  exact ⟨0, Nat.zero_le _, rfl⟩

/-- Every deletion sphere `dS x` has cardinality at least `1`. -/
lemma one_le_card_dS (x : List.Vector B n) : 1 ≤ (dS x).card :=
  Finset.card_pos.mpr (dS_nonempty x)

/-- Exact equivalence between `is_OptimalCodeCandidate` and `DelCode.is_DelCode`. -/
theorem is_OptimalCodeCandidate_iff_is_DelCode (C : Finset (List.Vector B n)) :
    is_OptimalCodeCandidate C ↔ is_DelCode C := by
  unfold is_OptimalCodeCandidate is_DelCode
  constructor
  · intro h x hx y hy hne
    exact Finset.disjoint_iff_inter_eq_empty.mp (h x hx y hy hne)
  · intro h x hx y hy hne
    exact Finset.disjoint_iff_inter_eq_empty.mpr (h x hx y hy hne)

/-- Lifting `DelCode.DelCode_replaceCode` to `is_OptimalCodeCandidate`: replacing `u ∈ C`
with `v` satisfying `dS v ⊆ dS u` preserves deletion-sphere disjointness. -/
theorem optimalCodeCandidate_replaceCode (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (u v : List.Vector B n)
    (hu : u ∈ C) (hvu : dS v ⊆ dS u) :
    is_OptimalCodeCandidate (replaceCode C u v) := by
  rw [is_OptimalCodeCandidate_iff_is_DelCode] at hC ⊢
  exact DelCode_replaceCode C u v hC hu hvu

/-- Lifting `DelCode.card_replaceCode` to `is_OptimalCodeCandidate`: forward-`C_2`
replacement `u ↦ v` (`dS v ⊆ dS u`) preserves exact code cardinality. -/
theorem card_replaceCode_of_optimalCandidate (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (u v : List.Vector B n)
    (hu : u ∈ C) (hvu : dS v ⊆ dS u) :
    (replaceCode C u v).card = C.card := by
  have hDel : is_DelCode C := (is_OptimalCodeCandidate_iff_is_DelCode C).mp hC
  exact card_replaceCode C hDel u hu v hvu

/-- When `u ∈ C`, `is_OptimalCodeCandidate C`, and `dS v ⊆ dS u`, `v` cannot belong
to `C.erase u` because `dS v` is nonempty and would collide with `dS u`. -/
lemma notMem_erase_of_dS_subset (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {u v : List.Vector B n}
    (hu : u ∈ C) (hvu : dS v ⊆ dS u) :
    v ∉ C.erase u := by
  intro hv_mem
  have hv_ne : v ≠ u := (Finset.mem_erase.mp hv_mem).1
  have hv_C : v ∈ C := (Finset.mem_erase.mp hv_mem).2
  have hdisj : Disjoint (dS v) (dS u) := hC v hv_C u hu hv_ne
  have hdisj_self : Disjoint (dS v) (dS v) := Disjoint.mono_right hvu hdisj
  rcases dS_nonempty v with ⟨y, hy⟩
  exact Finset.disjoint_left.mp hdisj_self hy hy

/-- Strict shadow-volume drop under a strict `C_2` replacement `dS v ⊂ dS u`. -/
lemma sum_dS_card_replaceCode_lt (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {u v : List.Vector B n}
    (hu : u ∈ C) (hvu : dS v ⊂ dS u) :
    (∑ x ∈ replaceCode C u v, (dS x).card) < ∑ x ∈ C, (dS x).card := by
  have hsub : dS v ⊆ dS u := hvu.1
  have hv_notMem : v ∉ C.erase u := notMem_erase_of_dS_subset C hC hu hsub
  have hlt : (dS v).card < (dS u).card := Finset.card_lt_card hvu
  have hins : (∑ x ∈ replaceCode C u v, (dS x).card) =
      (dS v).card + ∑ x ∈ C.erase u, (dS x).card := by
    unfold replaceCode
    exact Finset.sum_insert hv_notMem
  have herase : (dS u).card + (∑ x ∈ C.erase u, (dS x).card) =
      ∑ x ∈ C, (dS x).card :=
    Finset.add_sum_erase C (fun x => (dS x).card) hu
  omega

end EquivalenceAndReplace

section ForwardC2Canonicalization

variable {n : Nat}

/-- A vector `u` is `C_2`-dominated if some vector `v` has a strictly smaller deletion sphere. -/
def is_C2_dominated (u : List.Vector B n) : Prop :=
  ∃ v : List.Vector B n, dS v ⊂ dS u

/-- A code `C` is `C_2`-shadow-minimal if none of its codewords is `C_2`-dominated. -/
def is_C2_shadow_minimal (C : Finset (List.Vector B n)) : Prop :=
  ∀ x ∈ C, ∀ y : List.Vector B n, ¬ (dS y ⊂ dS x)

/-- Auxiliary strong-induction step on shadow volume `m = ∑ x ∈ C, (dS x).card`, also
recording that every already shadow-minimal codeword `z ∈ C` remains in `Ĉ`. -/
private lemma forward_c2_canonicalization_aux :
    ∀ (m : Nat) (C : Finset (List.Vector B n)),
      (∑ x ∈ C, (dS x).card) = m →
      is_OptimalCodeCandidate C →
      ∃ C_hat : Finset (List.Vector B n),
        is_OptimalCodeCandidate C_hat ∧
        C_hat.card = C.card ∧
        (∀ x ∈ C_hat, ∀ y : List.Vector B n, ¬ (dS y ⊂ dS x)) ∧
        (∀ z ∈ C, (∀ y : List.Vector B n, ¬ (dS y ⊂ dS z)) → z ∈ C_hat) := by
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro C hm hC
  by_cases hmin : ∀ x ∈ C, ∀ y : List.Vector B n, ¬ (dS y ⊂ dS x)
  · exact ⟨C, hC, rfl, hmin, fun z hz _ => hz⟩
  · push Not at hmin
    rcases hmin with ⟨u, huC, v, hvu⟩
    let C' := replaceCode C u v
    have hC' : is_OptimalCodeCandidate C' :=
      optimalCodeCandidate_replaceCode C hC u v huC hvu.1
    have hcard' : C'.card = C.card :=
      card_replaceCode_of_optimalCandidate C hC u v huC hvu.1
    have hvol_lt : (∑ x ∈ C', (dS x).card) < m := by
      rw [← hm]
      exact sum_dS_card_replaceCode_lt C hC huC hvu
    obtain ⟨C_hat, hChat_opt, hChat_card, hChat_min, hChat_keep⟩ :=
      ih (∑ x ∈ C', (dS x).card) hvol_lt C' rfl hC'
    refine ⟨C_hat, hChat_opt, hChat_card.trans hcard', hChat_min, ?_⟩
    intro z hzC hz_min
    have hzu : z ≠ u := by
      intro h_eq
      rw [h_eq] at hz_min
      exact hz_min v hvu
    have hzC' : z ∈ C' := by
      unfold C' replaceCode
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzC⟩)
    exact hChat_keep z hzC' hz_min

/-- Well-Founded Forward-`C_2` Canonicalization: by strong induction on `∑ x ∈ C, (dS x).card`,
every `is_OptimalCodeCandidate C` maps to a shadow-minimal `is_OptimalCodeCandidate Ĉ`
with `Ĉ.card = C.card`. -/
theorem forward_c2_canonicalization (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    ∃ C_hat : Finset (List.Vector B n),
      is_OptimalCodeCandidate C_hat ∧
      C_hat.card = C.card ∧
      (∀ x ∈ C_hat, ∀ y : List.Vector B n, ¬ (dS y ⊂ dS x)) := by
  obtain ⟨C_hat, hopt, hcard, hmin, _⟩ :=
    forward_c2_canonicalization_aux (∑ x ∈ C, (dS x).card) C rfl hC
  exact ⟨C_hat, hopt, hcard, hmin⟩

end ForwardC2Canonicalization

section MonopoleAdjoinAndReverseC2

variable {n : Nat}

/-- The deletion sphere of a constant vector `replicate n b` is the singleton
`{replicate (n - 1) b}`. -/
lemma dS_replicate_eq_singleton (n : Nat) (b : B) :
    dS (List.Vector.replicate n b) = {List.Vector.replicate (n - 1) b} := by
  ext y
  rw [mem_dS, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact sDel_replicate i b
  · rintro rfl
    exact ⟨0, Nat.zero_le _, (sDel_replicate 0 b).symm⟩

/-- Every constant monopole `replicate n b` has `(dS (replicate n b)).card = 1` and is
therefore unconditionally shadow-minimal (`¬ dS y ⊂ dS (replicate n b)`). -/
lemma replicate_not_c2_dominated (b : B) (y : List.Vector B n) :
    ¬ (dS y ⊂ dS (List.Vector.replicate n b)) := by
  intro hssub
  have hlt : (dS y).card < (dS (List.Vector.replicate n b)).card :=
    Finset.card_lt_card hssub
  rw [dS_replicate_eq_singleton, Finset.card_singleton] at hlt
  have hge : 1 ≤ (dS y).card := one_le_card_dS y
  omega

/-- For `1 ≤ m`, `replicate m B.O ≠ replicate m B.I`. -/
lemma replicate_O_ne_replicate_I {m : Nat} (hm : 1 ≤ m) :
    List.Vector.replicate m B.O ≠ List.Vector.replicate m B.I := by
  cases m with
  | zero => omega
  | succ k =>
    intro h_eq
    have hval : (List.Vector.replicate (k + 1) B.O).val =
        (List.Vector.replicate (k + 1) B.I).val :=
      congrArg Subtype.val h_eq
    change (B.O :: List.replicate k B.O) = (B.I :: List.replicate k B.I) at hval
    injection hval with hhead _
    cases hhead

/-- Adjoining a single monopole `replicate n b` to an SDECC `C` without decreasing `C.card`,
either by `replaceCode` (if some `u ∈ C` already covers `replicate (n - 1) b`) or by `insert`,
while preserving any existing codeword whose deletion sphere avoids `replicate (n - 1) b`. -/
lemma adjoin_single_monopole (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (b : B) :
    ∃ C₁ : Finset (List.Vector B n),
      is_OptimalCodeCandidate C₁ ∧
      C.card ≤ C₁.card ∧
      List.Vector.replicate n b ∈ C₁ ∧
      (∀ z ∈ C, List.Vector.replicate (n - 1) b ∉ dS z → z ∈ C₁) := by
  let m_b := List.Vector.replicate n b
  let y_b := List.Vector.replicate (n - 1) b
  have hdS_mb : dS m_b = {y_b} := dS_replicate_eq_singleton n b
  by_cases hcov : ∃ u ∈ C, y_b ∈ dS u
  · rcases hcov with ⟨u, huC, hy_u⟩
    have hsub : dS m_b ⊆ dS u := by
      rw [hdS_mb, Finset.singleton_subset_iff]
      exact hy_u
    refine ⟨replaceCode C u m_b,
      optimalCodeCandidate_replaceCode C hC u m_b huC hsub, ?_, ?_, ?_⟩
    · rw [card_replaceCode_of_optimalCandidate C hC u m_b huC hsub]
    · unfold replaceCode
      exact Finset.mem_insert_self m_b (C.erase u)
    · intro z hzC hy_not_z
      have hzu : z ≠ u := by
        intro heq
        rw [heq] at hy_not_z
        exact hy_not_z hy_u
      unfold replaceCode
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzC⟩)
  · push Not at hcov
    refine ⟨insert m_b C, ?_, Finset.card_le_card (Finset.subset_insert m_b C),
      Finset.mem_insert_self m_b C, fun z hzC _ => Finset.mem_insert_of_mem hzC⟩
    rw [is_OptimalCodeCandidate_iff_is_DelCode] at hC ⊢
    apply DelCode_insert C m_b hC
    intro c hcC
    rw [hdS_mb]
    exact Finset.singleton_inter_of_notMem (hcov c hcC)

/-- Monopole Adjoin & Shadow-Minimal Canonicalization (`2 ≤ n`): every SDECC `C` maps to a
shadow-minimal SDECC `C'` with `C.card ≤ C'.card` containing both `List.Vector.replicate n B.O`
and `List.Vector.replicate n B.I`. -/
theorem monopole_adjoin_canonical {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    ∃ C' : Finset (List.Vector B n),
      is_OptimalCodeCandidate C' ∧
      C.card ≤ C'.card ∧
      List.Vector.replicate n B.O ∈ C' ∧
      List.Vector.replicate n B.I ∈ C' ∧
      (∀ x ∈ C', ∀ y : List.Vector B n, ¬ (dS y ⊂ dS x)) := by
  obtain ⟨C₁, hC₁, hcard₁, hmO₁, _⟩ := adjoin_single_monopole C hC B.O
  obtain ⟨C₂, hC₂, hcard₂, hmI₂, hkeep₂⟩ := adjoin_single_monopole C₁ hC₁ B.I
  have hyI_not_mO : List.Vector.replicate (n - 1) B.I ∉ dS (List.Vector.replicate n B.O) := by
    rw [dS_replicate_eq_singleton, Finset.mem_singleton]
    exact Ne.symm (replicate_O_ne_replicate_I (by omega))
  have hmO₂ : List.Vector.replicate n B.O ∈ C₂ := hkeep₂ _ hmO₁ hyI_not_mO
  obtain ⟨C', hC'_opt, hC'_card, hC'_min, hC'_keep⟩ :=
    forward_c2_canonicalization_aux (∑ x ∈ C₂, (dS x).card) C₂ rfl hC₂
  refine ⟨C', hC'_opt, ?_, ?_, ?_, hC'_min⟩
  · omega
  · exact hC'_keep _ hmO₂ (replicate_not_c2_dominated B.O)
  · exact hC'_keep _ hmI₂ (replicate_not_c2_dominated B.I)

/-- Reverse-`C_2` Shadow Expansion Step (`v ↦ u` with `dS v ⊂ dS u`): when the newly inflated
shadows `dS u \ dS v` are disjoint from the remaining code's shadow footprint
`(C.erase v).biUnion dS`, replacing `v` by `u` preserves `is_OptimalCodeCandidate` and `C.card`
while strictly increasing total shadow coverage `∑ x ∈ C, (dS x).card`. -/
theorem reverse_c2_step_valid (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {v u : List.Vector B n}
    (hv : v ∈ C) (hvu : dS v ⊂ dS u)
    (h_holes : Disjoint (dS u \ dS v) ((C.erase v).biUnion dS)) :
    is_OptimalCodeCandidate (replaceCode C v u) ∧
      (replaceCode C v u).card = C.card ∧
      (∑ x ∈ C, (dS x).card) < ∑ x ∈ replaceCode C v u, (dS x).card := by
  have hdisj_each : ∀ w ∈ C.erase v, Disjoint (dS u) (dS w) := by
    intro w hw
    have hw_ne : w ≠ v := (Finset.mem_erase.mp hw).1
    have hw_C : w ∈ C := (Finset.mem_erase.mp hw).2
    have hvw_disj : Disjoint (dS v) (dS w) := hC v hv w hw_C (Ne.symm hw_ne)
    rw [Finset.disjoint_left]
    intro y hy_u hy_w
    by_cases hy_v : y ∈ dS v
    · exact Finset.disjoint_left.mp hvw_disj hy_v hy_w
    · have hy_diff : y ∈ dS u \ dS v := Finset.mem_sdiff.mpr ⟨hy_u, hy_v⟩
      have hy_bi : y ∈ (C.erase v).biUnion dS := Finset.mem_biUnion.mpr ⟨w, hw, hy_w⟩
      exact Finset.disjoint_left.mp h_holes hy_diff hy_bi
  have hu_notMem : u ∉ C.erase v := by
    intro hu_er
    have hdisj_uu : Disjoint (dS u) (dS u) := hdisj_each u hu_er
    rcases dS_nonempty v with ⟨y, hy_v⟩
    have hy_u : y ∈ dS u := hvu.1 hy_v
    exact Finset.disjoint_left.mp hdisj_uu hy_u hy_u
  have hC'_opt : is_OptimalCodeCandidate (replaceCode C v u) := by
    rw [is_OptimalCodeCandidate_iff_is_DelCode] at hC ⊢
    unfold replaceCode
    apply DelCode_insert (C.erase v) u (DelCode_erase C v hC)
    intro w hw
    exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj_each w hw)
  have hC'_card : (replaceCode C v u).card = C.card := by
    unfold replaceCode
    rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_erase_of_mem hv]
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hvol_gt : (∑ x ∈ C, (dS x).card) < ∑ x ∈ replaceCode C v u, (dS x).card := by
    have hlt : (dS v).card < (dS u).card := Finset.card_lt_card hvu
    have hins : (∑ x ∈ replaceCode C v u, (dS x).card) =
        (dS u).card + ∑ x ∈ C.erase v, (dS x).card := by
      unfold replaceCode
      exact Finset.sum_insert hu_notMem
    have herase : (dS v).card + (∑ x ∈ C.erase v, (dS x).card) =
        ∑ x ∈ C, (dS x).card :=
      Finset.add_sum_erase C (fun x => (dS x).card) hv
    omega
  exact ⟨hC'_opt, hC'_card, hvol_gt⟩

/-- Full-regime Non-Perfect-to-Perfect Completion predicate at block length `n`:
every valid SDECC `C` embeds in cardinality into a perfect SDECC `C_perf`. -/
def ReverseC2Completion (n : Nat) : Prop :=
  ∀ C : Finset (List.Vector B n), is_OptimalCodeCandidate C →
    ∃ C_perf : Finset (List.Vector B n),
      is_PerfectCodeCandidate C_perf ∧ C.card ≤ C_perf.card

/-- Post-equipartition (`8 ≤ n`) Asymptotic Reverse-`C_2` Completion bridge:
bypasses the low-dimensional `n ∈ {5, 6, 7}` non-VT Kempe islands (discharged unconditionally
by root dual certificates for `n ≤ 8`) while transporting `n ≥ 8` codes into perfect codes. -/
def AsymptoticReverseC2Completion (n : Nat) : Prop :=
  8 ≤ n → ∀ C : Finset (List.Vector B n), is_OptimalCodeCandidate C →
    ∃ C_perf : Finset (List.Vector B n),
      is_PerfectCodeCandidate C_perf ∧ C.card ≤ C_perf.card

/-- Direct bridge composition: combining `AsymptoticReverseC2Completion n` (`8 ≤ n`) with any
perfect-code optimality bound `∀ C_p, is_PerfectCodeCandidate C_p → C_p.card ≤ |VT_0(n)|`
yields `C.card ≤ |VT_0(n)|` for all SDECCs `C`. -/
theorem asymptotic_reverse_c2_card_le_vt0 {n : Nat} (hn : 8 ≤ n)
    (hRev : AsymptoticReverseC2Completion n)
    (hPerfOpt : ∀ C_p : Finset (List.Vector B n),
      is_PerfectCodeCandidate C_p → C_p.card ≤ (Finset.VTCode n 0).card)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  obtain ⟨C_perf, hPerf, hle⟩ := hRev hn C hC
  exact Nat.le_trans hle (hPerfOpt C_perf hPerf)

end MonopoleAdjoinAndReverseC2

section NonPerfectReciprocalIdentity

variable {n : Nat}

/-- Generalized reciprocal-run density on `List.Vector B (n - 1)` for arbitrary (not
necessarily perfect) deletion codes `C`: assigns `((dS x).card : Rat)⁻¹` to shadows covered
by `x ∈ C` and `0` to uncovered shadow holes. -/
def reciprocalShadowDensity (C : Finset (List.Vector B n))
    (y : List.Vector B (n - 1)) : Rat :=
  ∑ x ∈ C.filter (fun x => y ∈ dS x), ((dS x).card : Rat)⁻¹

/-- Generalization of `VTlean.Progressive.perfect_code_reciprocal_degree_identity` to ALL
single-deletion-correcting codes (perfect or non-perfect): `(C.card : Rat)` equals the exact
total `reciprocalShadowDensity C` summed over `List.Vector B (n - 1)`. -/
theorem nonperfect_reciprocal_degree_identity (C : Finset (List.Vector B n)) :
    (C.card : Rat) = ∑ y : List.Vector B (n - 1), reciprocalShadowDensity C y := by
  unfold reciprocalShadowDensity
  have h_ite : ∀ y : List.Vector B (n - 1),
      (∑ x ∈ C.filter (fun x => y ∈ dS x), ((dS x).card : Rat)⁻¹) =
        ∑ x ∈ C, if y ∈ dS x then ((dS x).card : Rat)⁻¹ else 0 := by
    intro y
    rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun y _ => h_ite y), Finset.sum_comm]
  have h_each : ∀ x ∈ C,
      (∑ y : List.Vector B (n - 1), if y ∈ dS x then ((dS x).card : Rat)⁻¹ else 0) = 1 := by
    intro x _
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun y => y ∈ dS x)) = dS x := by
      ext y
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < (dS x).card := one_le_card_dS x
    have hne : ((dS x).card : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
    exact mul_inv_cancel₀ hne
  rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul, mul_one]

end NonPerfectReciprocalIdentity
