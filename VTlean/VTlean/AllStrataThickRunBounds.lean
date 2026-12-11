/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.ThickRunStratumBounds
import VTlean.ExactRunCountBinomial

/-!
# All-Strata Thick-Run Packing Ceilings & Telescoping Volume-Deficit Bounds

This module formalizes **Round 6 (Pillar 2)** in pure-kernel Lean 4:
generalizing Round 5's low-run (`r ≤ 2`) thick-run conservation theorem across
every non-alternating run stratum `1 ≤ r ≤ n - 1`, and evaluating the resulting
`(n + 1)`-scaled low-run volume-deficit sum in closed form.

## Main Results
1. **Pigeonhole Thick-Run Shadow Existence (`1 ≤ r ≤ n - 1`)**:
   - `exists_inThickRun_of_dS_card_lt`: every `x : List.Vector B n` with
     `(dS x).card < n` has at least one deletion index `i < n` belonging to a
     maximal contiguous run of length `≥ 2`.
   - `exists_thick_shadow_preserving_runs_and_leadBit` &
     `exists_thick_shadow_preserving_runs_and_head`: for every `1 ≤ r ≤ n - 1`
     and `x` with `(dS x).card = r`, there exists a shadow `y ∈ dS x`
     preserving both `(dS y).card = r` and `leadBit y = leadBit x`
     (`y.head = x.head` on `List.Vector B (m + 2)`).
2. **All-Strata Half-Cube & Full-Stratum SDECC Ceilings (`1 ≤ r ≤ n - 1`)**:
   - `card_stratum_leadBit_le_choose` & `card_stratum_head_le_choose`:
     `|{x ∈ C : |dS x| = r ∧ leadBit x = b}| ≤ (n - 2).choose (r - 1)`.
   - `card_stratum_codewords_le_two_mul_choose`:
     `|{x ∈ C : |dS x| = r}| ≤ 2 * (n - 2).choose (r - 1)`, cutting the ambient
     hypercube stratum size `2 * (n - 1).choose (r - 1)` by `(n - r) / (n - 1)`
     (`thick_run_stratum_compression_identity`), and yielding `|C_{n-1}| ≤ 2`
     at `r = n - 1` (`card_penultimate_stratum_le_two`).
3. **`(n + 1)`-Scaled Volume-Deficit Conservation & Telescoping Binomial Sums**:
   - `succ_mul_card_add_deficit_and_high_strata_eq` &
     `succ_mul_card_le_two_pow_add_low_strata`:
     `(n + 1) * |C| ≤ 2^n + ∑_{r=1}^{⌊n/2⌋} (n + 1 - 2r) * |C_r|`.
   - `telescoping_weighted_thick_strata_sum` &
     `telescoping_weighted_thick_strata_half_sum`: exact general-`k` telescoping
     evaluation and uniform all-`n` closed form
     `∑_{r=1}^{⌊n/2⌋} (n + 1 - 2r) * 2 * (n - 2).choose (r - 1) =
      2^(n - 2) + (n - 1) * (n - 2).choose (⌊n/2⌋ - 1)`, yielding
     `succ_mul_card_le_five_mul_two_pow_add_central_choose`.
-/

open B List.Vector Finset BigOperators

section PigeonholeThickRunShadows

/-- Compatibility of `leadBit` (`VTlean.ThickRunStratumBounds`) with
`headBit` (`VTlean.ExactRunCountBinomial`) on `List.Vector B (m + 1)`. -/
lemma leadBit_eq_headBit {m : Nat} (x : List.Vector B (m + 1)) :
    leadBit x = headBit x := by
  rcases x with ⟨_ | ⟨a, xs⟩, hlen⟩
  · cases hlen
  · rfl

/-- Compatibility of `leadBit` with Mathlib's `List.Vector.head` on
`List.Vector B (m + 1)`. -/
lemma leadBit_eq_head {m : Nat} (x : List.Vector B (m + 1)) :
    leadBit x = x.head := by
  conv_lhs => rw [← List.Vector.cons_head_tail x]
  rfl

/-- Compatibility of `headBit` with Mathlib's `List.Vector.head` on
`List.Vector B (m + 1)`. -/
lemma headBit_eq_head {m : Nat} (x : List.Vector B (m + 1)) :
    headBit x = x.head := by
  rw [← leadBit_eq_headBit, leadBit_eq_head]

/-- **Pigeonhole Existence of a Thick Run (List Form):**
Every binary list `l` with strictly fewer runs than its length
(`runsList l < l.length`) contains at least one index `i < l.length`
belonging to a contiguous run of length `≥ 2`. -/
lemma exists_inThickRunList_of_runsList_lt :
    ∀ {l : List B}, runsList l < l.length → ∃ i < l.length, inThickRunList l i
  | [], h => by simp [runsList] at h
  | [_], h => by simp [runsList] at h
  | a :: b :: xs, h => by
    change (if a = b then 0 else 1) + runsList (b :: xs) < xs.length + 2 at h
    by_cases hab : a = b
    · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
      dsimp [inThickRunList]
      exact hab
    · rw [if_neg hab] at h
      have h_sub : runsList (b :: xs) < (b :: xs).length := by
        change runsList (b :: xs) < xs.length + 1
        omega
      obtain ⟨j, hj_lt, hj_thick⟩ := exists_inThickRunList_of_runsList_lt h_sub
      refine ⟨j + 1, Nat.succ_lt_succ hj_lt, ?_⟩
      exact inThickRunList_prepend a (b :: xs) j hj_thick

/-- **Pigeonhole Existence of a Thick Run (`(dS x).card < n`):**
Every binary vector `x : List.Vector B n` whose run count `(dS x).card` is
strictly less than `n` has at least one deletion index `i < n` lying inside
a maximal run of length `≥ 2`. -/
theorem exists_inThickRun_of_dS_card_lt {n : Nat} {x : List.Vector B n}
    (h : (dS x).card < n) :
    ∃ i < n, inThickRun x i := by
  cases n with
  | zero => omega
  | succ m =>
    have h_runs : runsList x.val < x.val.length := by
      rw [x.2, ← dS_card_eq_runsList x]
      exact h
    obtain ⟨i, hi_lt, hi_thick⟩ := exists_inThickRunList_of_runsList_lt h_runs
    rw [x.2] at hi_lt
    exact ⟨i, hi_lt, hi_thick⟩

/-- **All-Strata Thick-Run Shadow Existence (`leadBit` Form, `1 ≤ r ≤ n - 1`):**
For every `x : List.Vector B n` with `(dS x).card = r` (`1 ≤ r ≤ n - 1`),
deleting from a thick run produces a shadow `y ∈ dS x` in `{0, 1}^{n - 1}`
preserving both `(dS y).card = r` and `leadBit y = leadBit x`. -/
theorem exists_thick_shadow_preserving_runs_and_leadBit {n r : Nat}
    (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (x : List.Vector B n) (hx : (dS x).card = r) :
    ∃ y ∈ dS x, (dS y).card = r ∧ leadBit y = leadBit x := by
  have hn2 : 2 ≤ n := by omega
  have hlt : (dS x).card < n := by omega
  obtain ⟨i, hi_lt, hi_thick⟩ := exists_inThickRun_of_dS_card_lt hlt
  refine ⟨sDel x i, ?_, ?_⟩
  · rw [List.Vector.mem_dS]
    exact ⟨i, by omega, rfl⟩
  · obtain ⟨h_lead, h_runs⟩ :=
      thick_run_sDel_preserves_leadBit_and_runs hn2 x i hi_thick
    exact ⟨h_runs.trans hx, h_lead⟩

/-- **All-Strata Thick-Run Shadow Existence (`List.Vector.head` Form):**
For every `x : List.Vector B (m + 2)` with `(dS x).card = r`
(`1 ≤ r ≤ m + 1`), there exists a shadow `y ∈ dS x` (`y : List.Vector B (m + 1)`)
preserving both `(dS y).card = r` and `y.head = x.head`. -/
theorem exists_thick_shadow_preserving_runs_and_head {m r : Nat}
    (hr1 : 1 ≤ r) (hrm : r ≤ m + 1)
    (x : List.Vector B (m + 2)) (hx : (dS x).card = r) :
    ∃ y ∈ dS x, (dS y).card = r ∧ y.head = x.head := by
  obtain ⟨y, hy_mem, hy_runs, hy_lead⟩ :=
    exists_thick_shadow_preserving_runs_and_leadBit hr1 hrm x hx
  let y' : List.Vector B (m + 1) := y
  refine ⟨y', hy_mem, hy_runs, ?_⟩
  exact (leadBit_eq_head y').symm.trans (hy_lead.trans (leadBit_eq_head x))

end PigeonholeThickRunShadows

section AllStrataHalfCubeCeilings

private lemma leadBit_reconFromTransition {m : Nat}
    (b : B) (w : List.Vector B m) :
    leadBit (reconFromTransition (b, w)) = b := by
  rw [leadBit_eq_headBit]
  exact congrArg Prod.fst ((transitionEquiv m).right_inv (b, w))

private lemma diffVec_reconFromTransition {m : Nat}
    (b : B) (w : List.Vector B m) :
    diffVec (reconFromTransition (b, w)) = w :=
  congrArg Prod.snd ((transitionEquiv m).right_inv (b, w))

/-- **Exact Half-Cube Binomial Run-Stratum Count (`1 ≤ m`, `1 ≤ r`):**
In `{0, 1}^m`, the number of words with run count `r` and prescribed leading
bit `b` is `(m - 1).choose (r - 1)`. -/
theorem univ_card_runs_with_leadBit {m r : Nat}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (b : B) :
    (Finset.univ.filter (fun y : List.Vector B m =>
      (dS y).card = r ∧ leadBit y = b)).card =
      Nat.choose (m - 1) (r - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    have hbij :
        (Finset.univ.filter (fun y : List.Vector B (m' + 1) =>
          (dS y).card = r ∧ leadBit y = b)).card =
        (Finset.univ.filter (fun w : List.Vector B m' =>
          hammingWt w = r - 1)).card := by
      symm
      apply Finset.card_bij (fun w _ => reconFromTransition (b, w))
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨Finset.mem_univ _, ?_, leadBit_reconFromTransition b w⟩
        rw [dS_card_reconFromTransition, hw.2]
        omega
      · intro w₁ _ w₂ _ h_eq
        have h_diff := congrArg diffVec h_eq
        rwa [diffVec_reconFromTransition, diffVec_reconFromTransition] at h_diff
      · intro y hy
        rw [Finset.mem_filter] at hy
        rcases hy with ⟨_, hy_runs, hy_lead⟩
        refine ⟨diffVec y, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have h_wt := dS_card_eq_one_add_hammingWt_diffVec y
          exact ⟨Finset.mem_univ _, by omega⟩
        · have hb : b = headBit y := by
            rw [← leadBit_eq_headBit]
            exact hy_lead.symm
          rw [hb]
          exact (transitionEquiv m').left_inv y
    change (Finset.univ.filter (fun y : List.Vector B (m' + 1) =>
      (dS y).card = r ∧ leadBit y = b)).card = Nat.choose m' (r - 1)
    rw [hbij, card_vectors_with_hammingWt m' (r - 1)]

/-- `List.Vector.head` variant of `univ_card_runs_with_leadBit` on
`List.Vector B (m + 1)`. -/
theorem univ_card_runs_with_head {m r : Nat} (hr : 1 ≤ r) (b : B) :
    (Finset.univ.filter (fun y : List.Vector B (m + 1) =>
      (dS y).card = r ∧ y.head = b)).card =
      Nat.choose m (r - 1) := by
  have h_eq :
      (Finset.univ.filter (fun y : List.Vector B (m + 1) =>
        (dS y).card = r ∧ y.head = b)) =
      (Finset.univ.filter (fun y : List.Vector B (m + 1) =>
        (dS y).card = r ∧ leadBit y = b)) := by
    ext y
    simp only [Finset.mem_filter, leadBit_eq_head]
  rw [h_eq]
  exact univ_card_runs_with_leadBit (Nat.succ_pos m) hr b

/-- **All-Strata Half-Cube SDECC Ceiling (`leadBit` Form, `1 ≤ r ≤ n - 1`):**
For every single-deletion-correcting code `C ⊆ {0, 1}^n` and every run count
`1 ≤ r ≤ n - 1`, at most `(n - 2).choose (r - 1)` codewords in `C` have run
count `r` and leading bit `b`. -/
theorem card_stratum_leadBit_le_choose {n r : Nat}
    (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) (b : B) :
    (C.filter (fun x => (dS x).card = r ∧ leadBit x = b)).card ≤
      Nat.choose (n - 2) (r - 1) := by
  let Crb := C.filter (fun x => (dS x).card = r ∧ leadBit x = b)
  let Srb := Finset.univ.filter (fun y : List.Vector B (n - 1) =>
    (dS y).card = r ∧ leadBit y = b)
  let F : List.Vector B n → Finset (List.Vector B (n - 1)) :=
    fun x => dS x ∩ Srb
  have h_one_le : ∀ x ∈ Crb, 1 ≤ (F x).card := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hx_r, hx_b⟩
    obtain ⟨y, hy_mem, hy_r, hy_b⟩ :=
      exists_thick_shadow_preserving_runs_and_leadBit hr1 hrn x hx_r
    exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
      ⟨hy_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_r, hy_b.trans hx_b⟩⟩⟩
  have h_disj : (Crb : Set (List.Vector B n)).PairwiseDisjoint F := by
    intro x₁ hx₁ x₂ hx₂ hne
    have hx₁C := (Finset.mem_filter.mp hx₁).1
    have hx₂C := (Finset.mem_filter.mp hx₂).1
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (hC x₁ hx₁C x₂ hx₂C hne)
  have h_sub : Crb.biUnion F ⊆ Srb := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, _, hyF⟩
    exact (Finset.mem_inter.mp hyF).2
  have h_card_le : Crb.card ≤ Srb.card := by
    calc Crb.card
        = ∑ _x ∈ Crb, 1 := by simp
      _ ≤ ∑ x ∈ Crb, (F x).card := Finset.sum_le_sum h_one_le
      _ = (Crb.biUnion F).card := (Finset.card_biUnion h_disj).symm
      _ ≤ Srb.card := Finset.card_le_card h_sub
  have h_srb : Srb.card = Nat.choose ((n - 1) - 1) (r - 1) :=
    univ_card_runs_with_leadBit (by omega : 1 ≤ n - 1) hr1 b
  have h_idx : (n - 1) - 1 = n - 2 := by omega
  rw [h_idx] at h_srb
  exact h_card_le.trans (le_of_eq h_srb)

/-- **All-Strata Half-Cube SDECC Ceiling (`List.Vector.head` Form):**
For every single-deletion-correcting code `C ⊆ {0, 1}^{m + 1}` and every
`1 ≤ r ≤ m`, at most `(m - 1).choose (r - 1)` codewords in `C` satisfy
`(dS x).card = r ∧ x.head = b`. -/
theorem card_stratum_head_le_choose {m r : Nat}
    (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (C : Finset (List.Vector B (m + 1))) (hC : is_OptimalCodeCandidate C)
    (b : B) :
    (C.filter (fun x => (dS x).card = r ∧ x.head = b)).card ≤
      Nat.choose (m - 1) (r - 1) := by
  have h_eq :
      (C.filter (fun x => (dS x).card = r ∧ x.head = b)) =
      (C.filter (fun x => (dS x).card = r ∧ leadBit x = b)) := by
    ext x
    simp only [Finset.mem_filter, leadBit_eq_head]
  rw [h_eq]
  exact card_stratum_leadBit_le_choose hr1 hrm C hC b

/-- **All-Strata Full-Stratum SDECC Ceiling (`1 ≤ r ≤ n - 1`):**
Every single-deletion-correcting code `C ⊆ {0, 1}^n` packs at most
`2 * (n - 2).choose (r - 1)` codewords of run count `r` for all
`1 ≤ r ≤ n - 1`. -/
theorem card_stratum_codewords_le_two_mul_choose {n r : Nat}
    (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card = r)).card ≤
      2 * Nat.choose (n - 2) (r - 1) := by
  let Cr := C.filter (fun x => (dS x).card = r)
  let CrO := C.filter (fun x => (dS x).card = r ∧ leadBit x = B.O)
  let CrI := C.filter (fun x => (dS x).card = r ∧ leadBit x = B.I)
  have h_union : Cr = CrO ∪ CrI := by
    ext x
    simp only [Cr, CrO, CrI, Finset.mem_union, Finset.mem_filter]
    cases leadBit x <;> simp
  have h_disj : Disjoint CrO CrI := by
    rw [Finset.disjoint_left]
    intro x hxO hxI
    rw [Finset.mem_filter] at hxO hxI
    rw [hxO.2.2] at hxI
    cases hxI.2.2
  have h_split : Cr.card = CrO.card + CrI.card := by
    rw [h_union]
    exact Finset.card_union_of_disjoint h_disj
  have hO := card_stratum_leadBit_le_choose hr1 hrn C hC B.O
  have hI := card_stratum_leadBit_le_choose hr1 hrn C hC B.I
  change Cr.card ≤ 2 * Nat.choose (n - 2) (r - 1)
  change CrO.card ≤ Nat.choose (n - 2) (r - 1) at hO
  change CrI.card ≤ Nat.choose (n - 2) (r - 1) at hI
  omega

/-- **Penultimate Run-Stratum Ceiling (`r = n - 1`, `2 ≤ n`):**
Although `{0, 1}^n` contains `2 * (n - 1)` words with `n - 1` runs, every
single-deletion-correcting code `C ⊆ {0, 1}^n` packs at most `2` of them. -/
theorem card_penultimate_stratum_le_two {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card = n - 1)).card ≤ 2 := by
  have h := card_stratum_codewords_le_two_mul_choose
    (by omega : 1 ≤ n - 1) (Nat.le_refl (n - 1)) C hC
  have h_idx : (n - 1) - 1 = n - 2 := by omega
  rw [h_idx, Nat.choose_self (n - 2), Nat.mul_one] at h
  exact h

private lemma choose_mul_succ_eq :
    ∀ (m k : Nat),
      (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k
  | 0, _ => by simp
  | m' + 1, 0 => by simp [Nat.choose_one_right]
  | m' + 1, k' + 1 => by
    by_cases hle : k' + 1 ≤ m'
    · rw [Nat.choose_succ_succ m' (k' + 1), Nat.choose_succ_succ m' k']
      have ih1 := choose_mul_succ_eq m' k'
      have ih2 := choose_mul_succ_eq m' (k' + 1)
      have hsub : (m' + 1) - (k' + 1) = m' - k' := by omega
      rw [hsub, Nat.mul_add, Nat.mul_add, ih2, ← ih1]
      have hcoef : (k' + 2) + (m' - (k' + 1)) = (k' + 1) + (m' - k') := by
        omega
      calc (k' + 2) * Nat.choose m' (k' + 1) +
              (m' - (k' + 1)) * Nat.choose m' (k' + 1)
          = ((k' + 2) + (m' - (k' + 1))) * Nat.choose m' (k' + 1) := by
              ring
        _ = ((k' + 1) + (m' - k')) * Nat.choose m' (k' + 1) := by
              rw [hcoef]
        _ = (k' + 1) * Nat.choose m' (k' + 1) +
              (m' - k') * Nat.choose m' (k' + 1) := by
              ring
    · have hlt1 : m' < k' + 1 := by omega
      have hlt2 : m' + 1 < k' + 2 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt2, Nat.mul_zero]
      by_cases hk : k' = m'
      · subst hk
        simp
      · have hlt0 : m' + 1 < k' + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt0, Nat.mul_zero]

/-- **Exact `(n - r) / (n - 1)` Stratum Compression Identity (`1 ≤ r ≤ n - 1`):**
Cross-multiplied identity comparing the thick-run SDECC stratum ceiling
`2 * (n - 2).choose (r - 1)` against the ambient hypercube stratum cardinality
`2 * (n - 1).choose (r - 1)`. -/
theorem thick_run_stratum_compression_identity {n r : Nat}
    (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    (n - 1) * (2 * Nat.choose (n - 2) (r - 1)) =
      (n - r) * (2 * Nat.choose (n - 1) (r - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hjm : j ≤ m := by omega
  have h_pascal : Nat.choose (m + 1) j =
      Nat.choose m j + (if j = 0 then 0 else Nat.choose m (j - 1)) := by
    cases j with
    | zero => simp
    | succ j' =>
      simp [Nat.choose_succ_succ, Nat.add_comm]
  cases j with
  | zero =>
    simp
  | succ j' =>
    have h_abs := choose_mul_succ_eq m j'
    have hsub1 : (m + 2) - 1 = m + 1 := rfl
    have hsub2 : (m + 2) - 2 = m := rfl
    have hsub3 : (j' + 2) - 1 = j' + 1 := rfl
    have hsub4 : (m + 2) - (j' + 2) = m - j' := by omega
    rw [hsub1, hsub2, hsub3, hsub4, Nat.choose_succ_succ m j']
    calc (m + 1) * (2 * Nat.choose m (j' + 1))
        = 2 * ((m - j') * Nat.choose m (j' + 1) +
            (j' + 1) * Nat.choose m (j' + 1)) := by
            have hm1 : m + 1 = (m - j') + (j' + 1) := by omega
            rw [hm1]
            ring
      _ = 2 * ((m - j') * Nat.choose m (j' + 1) +
            (m - j') * Nat.choose m j') := by
            rw [h_abs]
      _ = (m - j') * (2 * (Nat.choose m j' + Nat.choose m (j' + 1))) := by
            ring

end AllStrataHalfCubeCeilings

section VolumeDeficitAndTelescopingSums

private lemma runsList_le_length :
    ∀ (l : List B), runsList l ≤ l.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | a :: b :: xs => by
    have ih : runsList (b :: xs) ≤ xs.length + 1 := runsList_le_length (b :: xs)
    have hif : (if a = b then 0 else 1) ≤ 1 := by
      by_cases h : a = b <;> simp [h]
    change (if a = b then 0 else 1) + runsList (b :: xs) ≤ xs.length + 2
    omega

private lemma dS_card_le_length {n : Nat} (hn : 1 ≤ n)
    (x : List.Vector B n) : (dS x).card ≤ n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [dS_card_eq_runsList x]
    have h := runsList_le_length x.val
    rwa [x.2] at h

/-- Exact `2^n`-scaled sphere-packing identity (`1 ≤ n`):
`(∑_{x ∈ C} 2 * |dS x|) + 2 * shadowDeficit C = 2^n`. -/
theorem two_mul_run_sum_add_two_mul_shadowDeficit_eq {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (∑ x ∈ C, 2 * (dS x).card) + 2 * shadowDeficit C = 2 ^ n := by
  have h_run := run_sum_add_shadowDeficit_eq C hC
  rw [← Finset.mul_sum]
  have h_pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Fiberwise decomposition of any run-dependent sum over `C ⊆ {0, 1}^n`
(`1 ≤ n`) across the run strata `r ∈ Finset.Icc 1 n`. -/
lemma sum_code_by_run_strata {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (g : Nat → Nat) :
    (∑ x ∈ C, g (dS x).card) =
      ∑ r ∈ Finset.Icc 1 n,
        g r * (C.filter (fun x => (dS x).card = r)).card := by
  let Cr : Nat → Finset (List.Vector B n) :=
    fun r => C.filter (fun x => (dS x).card = r)
  have h_part : C = (Finset.Icc 1 n).biUnion Cr := by
    ext x
    simp only [Cr, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨(dS x).card,
        ⟨one_le_card_dS x, dS_card_le_length hn x⟩, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have h_disj : ((Finset.Icc 1 n : Finset Nat) : Set Nat).PairwiseDisjoint Cr := by
    intro r₁ _ r₂ _ hne
    change Disjoint (Cr r₁) (Cr r₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  conv_lhs => rw [h_part]
  rw [Finset.sum_biUnion h_disj]
  apply Finset.sum_congr rfl
  intro r _
  have h_const : (∑ x ∈ Cr r, g (dS x).card) = ∑ _x ∈ Cr r, g r := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [h_const, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- **`(n + 1)`-Scaled Stratum Volume-Deficit Conservation Identity (`1 ≤ n`):**
Exact `Nat` balance separating low-run excess (`1 ≤ r ≤ n / 2`) from
uncovered shadow deficit and high-run tax (`n / 2 + 1 ≤ r ≤ n`). -/
theorem succ_mul_card_add_deficit_and_high_strata_eq {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n + 1) * C.card + 2 * shadowDeficit C +
      ∑ r ∈ Finset.Icc (n / 2 + 1) n,
        (2 * r - (n + 1)) * (C.filter (fun x => (dS x).card = r)).card =
    2 ^ n +
      ∑ r ∈ Finset.Icc 1 (n / 2),
        (n + 1 - 2 * r) * (C.filter (fun x => (dS x).card = r)).card := by
  let cnt : Nat → Nat := fun r => (C.filter (fun x => (dS x).card = r)).card
  have h_card_strata : (n + 1) * C.card =
      ∑ r ∈ Finset.Icc 1 n, (n + 1) * cnt r := by
    have h1 := sum_code_by_run_strata hn C (fun _ => n + 1)
    have h_lhs : (∑ _x ∈ C, (n + 1)) = (n + 1) * C.card := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [← h_lhs]
    exact h1
  have h_run_strata : (∑ x ∈ C, 2 * (dS x).card) =
      ∑ r ∈ Finset.Icc 1 n, (2 * r) * cnt r :=
    sum_code_by_run_strata hn C (fun r => 2 * r)
  have h_icc_union :
      Finset.Icc 1 n =
        Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) n := by
    ext r
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have h_icc_disj :
      Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) n) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_Icc] at hr1 hr2
    omega
  have h_split_card : (∑ r ∈ Finset.Icc 1 n, (n + 1) * cnt r) =
      (∑ r ∈ Finset.Icc 1 (n / 2), (n + 1) * cnt r) +
        (∑ r ∈ Finset.Icc (n / 2 + 1) n, (n + 1) * cnt r) := by
    rw [h_icc_union, Finset.sum_union h_icc_disj]
  have h_split_run : (∑ r ∈ Finset.Icc 1 n, (2 * r) * cnt r) =
      (∑ r ∈ Finset.Icc 1 (n / 2), (2 * r) * cnt r) +
        (∑ r ∈ Finset.Icc (n / 2 + 1) n, (2 * r) * cnt r) := by
    rw [h_icc_union, Finset.sum_union h_icc_disj]
  have h_low_eq :
      (∑ r ∈ Finset.Icc 1 (n / 2), (n + 1) * cnt r) =
        (∑ r ∈ Finset.Icc 1 (n / 2), (n + 1 - 2 * r) * cnt r) +
          (∑ r ∈ Finset.Icc 1 (n / 2), (2 * r) * cnt r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [← Nat.add_mul]
    have h_add : (n + 1 - 2 * r) + 2 * r = n + 1 := by omega
    rw [h_add]
  have h_high_eq :
      (∑ r ∈ Finset.Icc (n / 2 + 1) n, (2 * r) * cnt r) =
        (∑ r ∈ Finset.Icc (n / 2 + 1) n, (n + 1) * cnt r) +
          (∑ r ∈ Finset.Icc (n / 2 + 1) n, (2 * r - (n + 1)) * cnt r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [← Nat.add_mul]
    have h_add : (n + 1) + (2 * r - (n + 1)) = 2 * r := by omega
    rw [h_add]
  have h_vol := two_mul_run_sum_add_two_mul_shadowDeficit_eq hn C hC
  rw [h_run_strata, h_split_run] at h_vol
  rw [h_card_strata, h_split_card, h_low_eq]
  change (∑ r ∈ Finset.Icc 1 (n / 2), (n + 1 - 2 * r) * cnt r) +
      (∑ r ∈ Finset.Icc 1 (n / 2), (2 * r) * cnt r) +
      (∑ r ∈ Finset.Icc (n / 2 + 1) n, (n + 1) * cnt r) +
      2 * shadowDeficit C +
      (∑ r ∈ Finset.Icc (n / 2 + 1) n, (2 * r - (n + 1)) * cnt r) =
    2 ^ n + (∑ r ∈ Finset.Icc 1 (n / 2), (n + 1 - 2 * r) * cnt r)
  omega

/-- **`(n + 1)`-Scaled Low-Strata Upper Bound (`1 ≤ n`):**
Dropping uncovered shadow deficit and high-run tax from
`succ_mul_card_add_deficit_and_high_strata_eq` bounds `(n + 1) * C.card`
solely by `2^n` plus the low-run strata `1 ≤ r ≤ n / 2`. -/
theorem succ_mul_card_le_two_pow_add_low_strata {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n + 1) * C.card ≤
      2 ^ n +
        ∑ r ∈ Finset.Icc 1 (n / 2),
          (n + 1 - 2 * r) * (C.filter (fun x => (dS x).card = r)).card := by
  have h := succ_mul_card_add_deficit_and_high_strata_eq hn C hC
  omega

private lemma icc_one_succ_eq_insert (k : Nat) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext r
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- **General-`k` Telescoping Evaluation of Weighted Thick-Run Binomial Strata:**
For all `2 ≤ n` and `2 * k ≤ n + 1`,
`∑_{r=1}^k (n + 1 - 2r) * (2 * (n - 2).choose (r - 1)) =
 2 * k * (n - 2).choose k + 2 * ∑_{j=0}^{k-1} (n - 2).choose j`. -/
theorem telescoping_weighted_thick_strata_sum {n k : Nat}
    (hn : 2 ≤ n) (hk : 2 * k ≤ n + 1) :
    (∑ r ∈ Finset.Icc 1 k,
      (n + 1 - 2 * r) * (2 * Nat.choose (n - 2) (r - 1))) =
    2 * k * Nat.choose (n - 2) k +
      2 * ∑ j ∈ Finset.range k, Nat.choose (n - 2) j := by
  induction k with
  | zero =>
    have h_emp : (Finset.Icc 1 0 : Finset Nat) = ∅ := by
      ext r
      simp
    rw [h_emp, Finset.sum_empty, Finset.sum_range_zero]
    simp
  | succ k' ih =>
    have h_notin : (k' + 1) ∉ Finset.Icc 1 k' := by
      rw [Finset.mem_Icc]
      omega
    rw [icc_one_succ_eq_insert k', Finset.sum_insert h_notin,
      ih (by omega : 2 * k' ≤ n + 1), Finset.sum_range_succ]
    set m := n - 2
    have hkm : k' ≤ m := by omega
    have h_sub_r : (k' + 1) - 1 = k' := rfl
    rw [h_sub_r]
    have h_abs : (k' + 1) * Nat.choose m (k' + 1) =
        (m - k') * Nat.choose m k' :=
      choose_mul_succ_eq m k'
    have h_coef : n + 1 - 2 * (k' + 1) + k' = (m - k') + 1 := by omega
    set c := Nat.choose m k'
    set S := ∑ j ∈ Finset.range k', Nat.choose m j
    calc (n + 1 - 2 * (k' + 1)) * (2 * c) + (2 * k' * c + 2 * S)
        = 2 * ((n + 1 - 2 * (k' + 1) + k') * c) + 2 * S := by ring
      _ = 2 * (((m - k') + 1) * c) + 2 * S := by rw [h_coef]
      _ = 2 * ((m - k') * c) + 2 * (S + c) := by ring
      _ = 2 * ((k' + 1) * Nat.choose m (k' + 1)) + 2 * (S + c) := by
          rw [← h_abs]
      _ = 2 * (k' + 1) * Nat.choose m (k' + 1) + 2 * (S + c) := by ring

private lemma sum_range_choose_succ (m : Nat) :
    ∀ k : Nat,
      (∑ j ∈ Finset.range (k + 1), Nat.choose (m + 1) j) + Nat.choose m k =
        2 * ∑ j ∈ Finset.range (k + 1), Nat.choose m j
  | 0 => by simp
  | k' + 1 => by
    have ih := sum_range_choose_succ m k'
    have h_pas : Nat.choose (m + 1) (k' + 1) =
        Nat.choose m k' + Nat.choose m (k' + 1) :=
      Nat.choose_succ_succ m k'
    rw [Finset.sum_range_succ _ (k' + 1),
      Finset.sum_range_succ (fun j => Nat.choose m j) (k' + 1), h_pas]
    omega

private lemma two_mul_sum_half_choose :
    ∀ m : Nat,
      2 * (∑ j ∈ Finset.range (m / 2 + 1), Nat.choose m j) =
        2 ^ m + (if m % 2 = 0 then Nat.choose m (m / 2) else 0)
  | 0 => by simp
  | m' + 1 => by
    have ih := two_mul_sum_half_choose m'
    by_cases heven : m' % 2 = 0
    · have h_div : (m' + 1) / 2 = m' / 2 := by omega
      have h_mod : (m' + 1) % 2 = 1 := by omega
      rw [h_div, if_neg (by omega : ¬ ((m' + 1) % 2 = 0)), Nat.add_zero]
      rw [if_pos heven] at ih
      have h_step := sum_range_choose_succ m' (m' / 2)
      have h_pow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by
        simp [Nat.pow_succ, Nat.mul_comm]
      omega
    · have h_odd : m' % 2 = 1 := by omega
      have h_div : (m' + 1) / 2 = m' / 2 + 1 := by omega
      have h_mod : (m' + 1) % 2 = 0 := by omega
      rw [h_div, if_pos h_mod]
      rw [if_neg heven, Nat.add_zero] at ih
      rw [Finset.sum_range_succ _ (m' / 2 + 1)]
      have h_step := sum_range_choose_succ m' (m' / 2)
      have h_sym_abs := choose_mul_succ_eq m' (m' / 2)
      have h_eq_half : m' - m' / 2 = m' / 2 + 1 := by omega
      rw [h_eq_half] at h_sym_abs
      have h_central :
          Nat.choose m' (m' / 2 + 1) = Nat.choose m' (m' / 2) :=
        Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (m' / 2)) h_sym_abs
      have h_pascal :
          Nat.choose (m' + 1) (m' / 2 + 1) = 2 * Nat.choose m' (m' / 2) := by
        rw [Nat.choose_succ_succ m' (m' / 2), h_central]
        omega
      have h_pow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by
        simp [Nat.pow_succ, Nat.mul_comm]
      omega

/-- **Uniform All-`n` Closed Form at `k = n / 2` (`2 ≤ n`):**
For every `2 ≤ n` (both even and odd, with zero parity split in the result),
`∑_{r=1}^{⌊n/2⌋} (n + 1 - 2r) * (2 * (n - 2).choose (r - 1)) =
 2^(n - 2) + (n - 1) * (n - 2).choose (⌊n/2⌋ - 1)`. -/
theorem telescoping_weighted_thick_strata_half_sum {n : Nat} (hn : 2 ≤ n) :
    (∑ r ∈ Finset.Icc 1 (n / 2),
      (n + 1 - 2 * r) * (2 * Nat.choose (n - 2) (r - 1))) =
    2 ^ (n - 2) + (n - 1) * Nat.choose (n - 2) (n / 2 - 1) := by
  rw [telescoping_weighted_thick_strata_sum hn (by omega : 2 * (n / 2) ≤ n + 1)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h_div : (m + 2) / 2 = m / 2 + 1 := by omega
  have h_sub1 : (m + 2) - 2 = m := rfl
  have h_sub2 : (m + 2) - 1 = m + 1 := rfl
  have h_sub3 : (m / 2 + 1) - 1 = m / 2 := rfl
  rw [h_div, h_sub1, h_sub2, h_sub3]
  have h_abs := choose_mul_succ_eq m (m / 2)
  have h_half := two_mul_sum_half_choose m
  have h_lhs_abs :
      2 * (m / 2 + 1) * Nat.choose m (m / 2 + 1) =
        2 * (m - m / 2) * Nat.choose m (m / 2) := by
    calc 2 * (m / 2 + 1) * Nat.choose m (m / 2 + 1)
        = 2 * ((m / 2 + 1) * Nat.choose m (m / 2 + 1)) := by ring
      _ = 2 * ((m - m / 2) * Nat.choose m (m / 2)) := by rw [h_abs]
      _ = 2 * (m - m / 2) * Nat.choose m (m / 2) := by ring
  rw [h_lhs_abs, h_half]
  by_cases heven : m % 2 = 0
  · rw [if_pos heven]
    have h_coef : 2 * (m - m / 2) + 1 = m + 1 := by omega
    calc 2 * (m - m / 2) * Nat.choose m (m / 2) +
            (2 ^ m + Nat.choose m (m / 2))
        = 2 ^ m + (2 * (m - m / 2) + 1) * Nat.choose m (m / 2) := by ring
      _ = 2 ^ m + (m + 1) * Nat.choose m (m / 2) := by rw [h_coef]
  · rw [if_neg heven, Nat.add_zero]
    have h_coef : 2 * (m - m / 2) = m + 1 := by omega
    rw [h_coef]
    ring

/-- **Closed-Form All-`n` Thick-Run Volume-Deficit Upper Bound (`2 ≤ n`):**
Combining `succ_mul_card_le_two_pow_add_low_strata`,
`card_stratum_codewords_le_two_mul_choose`, and
`telescoping_weighted_thick_strata_half_sum` yields the sum-free bound
`(n + 1) * C.card ≤ 5 * 2^(n - 2) + (n - 1) * (n - 2).choose (n / 2 - 1)`. -/
theorem succ_mul_card_le_five_mul_two_pow_add_central_choose {n : Nat}
    (hn : 2 ≤ n) (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    (n + 1) * C.card ≤
      5 * 2 ^ (n - 2) + (n - 1) * Nat.choose (n - 2) (n / 2 - 1) := by
  have h_base := succ_mul_card_le_two_pow_add_low_strata (by omega : 1 ≤ n) C hC
  have h_sum_le :
      (∑ r ∈ Finset.Icc 1 (n / 2),
        (n + 1 - 2 * r) * (C.filter (fun x => (dS x).card = r)).card) ≤
      (∑ r ∈ Finset.Icc 1 (n / 2),
        (n + 1 - 2 * r) * (2 * Nat.choose (n - 2) (r - 1))) := by
    apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact Nat.mul_le_mul_left (n + 1 - 2 * r)
      (card_stratum_codewords_le_two_mul_choose hr.1 (by omega : r ≤ n - 1) C hC)
  rw [telescoping_weighted_thick_strata_half_sum hn] at h_sum_le
  have h_pow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    change 2 ^ (m + 2) = 4 * 2 ^ m
    rw [Nat.pow_add]
    ring
  omega

end VolumeDeficitAndTelescopingSums
