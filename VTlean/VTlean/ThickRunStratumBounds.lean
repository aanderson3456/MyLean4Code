/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KulkarniKiyavash
import VTlean.C2ReverseObstruction

/-!
# Low-Run Packing Ceilings & Thick-Run Stratum Conservation

This module formalizes **Round 5 (Pillar 2)** in pure-kernel Lean 4:
exact all-`n` low-run codeword packing bounds and thick-run deletion-shadow
invariance on the Sloane single-deletion hypergraph.

## Main Results
1. **1-Run Stratum Classification & Ceiling (`card_one_run_codewords_le_two`)**:
   Every `x : List.Vector B n` (`0 < n`) with `(dS x).card = 1` is one of the
   two antipodal monopoles `replicate n B.O` or `replicate n B.I`, yielding
   `(C.filter (fun x => (dS x).card = 1)).card ≤ 2`.
2. **Thick-Run Shadow Preservation (`thick_run_sDel_preserves_leadBit_and_runs`,
   `thick_run_mem_dS_preserves_leadBit_and_runs`)**:
   Deleting any symbol from a maximal contiguous run of length `≥ 2` preserves
   both the leading bit (`leadBit`) and the run count (`(dS ·).card`).
3. **Low-Run Stratum Conservation & Exact All-`n` Packing Ceilings**:
   - `low_run_shadow_volume_bound`: `|C₁| + 2 |C₂| ≤ 2n - 2` for all `2 ≤ n`.
   - `card_two_run_codewords_le`: `|C₂| ≤ n - 1` for all `1 ≤ n` (tight for all `n`).
   - `card_le_two_run_codewords_le_n`: `|C_{≤2}| ≤ n` for all `1 ≤ n` (healing
     `Dream.lean` Conjecture 3 at `r = 2`: although `{0,1}^n` contains `2n`
     words of `≤ 2` runs, every SDECC packs at most `n` of them).
   - `card_le_two_run_codewords_le_even_floor`: parity-exact ceiling
     `|C_{≤2}| ≤ 2 * (n / 2)` for all `2 ≤ n` (`n` for even `n`, `n - 1` for
     odd `n`), proved by combining boundary monopole exclusion (`headFlipVec` /
     `tailFlipVec`) with thick-run leading-bit and run-count preservation.
   - `three_mul_card_le_two_pow_add_low_run_ceiling`: low-run-deflated global
     sphere-packing inequality `3 * C.card ≤ 2 ^ (n - 1) + 2 + 2 * (n / 2)`.
-/

open B List.Vector Finset BigOperators

section LowRunClassification

/-- Leading bit of a binary list (defaulting to `B.O` on `[]`). -/
def leadBitList : List B → B
  | [] => B.O
  | b :: _ => b

/-- Leading bit of a length-`n` binary vector (total across all `n : Nat`). -/
def leadBit {n : Nat} (x : List.Vector B n) : B :=
  leadBitList x.val

/-- Length of the leading contiguous run of identical bits in a binary list. -/
def leadRunLen : List B → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: xs => if a = b then 1 + leadRunLen (b :: xs) else 1

lemma runsList_pos_of_ne_nil : ∀ {l : List B}, l ≠ [] → 1 ≤ runsList l
  | [], h => False.elim (h rfl)
  | [_], _ => Nat.le_refl 1
  | a :: b :: xs, _ => by
    have ih := runsList_pos_of_ne_nil (List.cons_ne_nil b xs)
    change 1 ≤ (if a = b then 0 else 1) + runsList (b :: xs)
    omega

lemma runsList_replicate :
    ∀ (m : Nat) (b : B), 0 < m → runsList (List.replicate m b) = 1
  | 0, _, h => by omega
  | 1, _, _ => rfl
  | k + 2, b, _ => by
    change (if b = b then 0 else 1) +
      runsList (List.replicate (k + 1) b) = 1
    rw [if_pos rfl, Nat.zero_add]
    exact runsList_replicate (k + 1) b (Nat.succ_pos k)

lemma eq_replicate_of_runsList_eq_one :
    ∀ {l : List B}, runsList l = 1 →
      l = List.replicate l.length (leadBitList l)
  | [], h => by cases h
  | [_], _ => rfl
  | a :: b :: xs, h => by
    have hpos : 1 ≤ runsList (b :: xs) :=
      runsList_pos_of_ne_nil (List.cons_ne_nil b xs)
    change (if a = b then 0 else 1) + runsList (b :: xs) = 1 at h
    have hab : a = b := by
      by_contra hne
      rw [if_neg hne] at h
      omega
    subst hab
    rw [if_pos rfl, Nat.zero_add] at h
    have ih := eq_replicate_of_runsList_eq_one h
    dsimp [leadBitList] at ih ⊢
    exact congrArg (a :: ·) ih

/-- For `0 < n`, a vector `x : List.Vector B n` has `(dS x).card = 1` iff `x`
is one of the two constant monopoles `replicate n B.O` or `replicate n B.I`. -/
theorem dS_card_eq_one_iff_eq_replicate {n : Nat} (hn : 0 < n)
    (x : List.Vector B n) :
    (dS x).card = 1 ↔
      x = List.Vector.replicate n B.O ∨ x = List.Vector.replicate n B.I := by
  constructor
  · intro h1
    cases n with
    | zero => omega
    | succ m =>
      rw [dS_card_eq_runsList x] at h1
      have hrep := eq_replicate_of_runsList_eq_one h1
      rw [x.2] at hrep
      have hx : x = List.Vector.replicate (m + 1) (leadBit x) :=
        Subtype.ext hrep
      cases hb : leadBit x
      · left
        rw [hb] at hx
        exact hx
      · right
        rw [hb] at hx
        exact hx
  · rintro (rfl | rfl) <;>
      rw [dS_replicate_eq_singleton, Finset.card_singleton]

/-- Exact 2-element set of 1-run vectors in `{0, 1}^n` for `0 < n`. -/
lemma univ_filter_dS_card_eq_one {n : Nat} (hn : 0 < n) :
    (Finset.univ.filter (fun x : List.Vector B n => (dS x).card = 1)) =
      {List.Vector.replicate n B.O, List.Vector.replicate n B.I} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    dS_card_eq_one_iff_eq_replicate hn, Finset.mem_insert,
    Finset.mem_singleton]

lemma univ_card_dS_card_eq_one {n : Nat} (hn : 0 < n) :
    (Finset.univ.filter (fun x : List.Vector B n => (dS x).card = 1)).card =
      2 := by
  rw [univ_filter_dS_card_eq_one hn]
  exact Finset.card_pair (replicate_O_ne_replicate_I hn)

/-- **All-`n` 1-Run Stratum Ceiling:** every single-deletion-correcting code
`C ⊆ {0, 1}^n` (`0 < n`) contains at most `2` codewords of run count `1`. -/
theorem card_one_run_codewords_le_two {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (_hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card = 1)).card ≤ 2 := by
  have hsub : C.filter (fun x => (dS x).card = 1) ⊆
      Finset.univ.filter (fun x : List.Vector B n => (dS x).card = 1) :=
    Finset.filter_subset_filter _ (Finset.subset_univ C)
  rw [← univ_card_dS_card_eq_one hn]
  exact Finset.card_le_card hsub

/-- Canonical 2-run binary list of total length `m` with leading bit `b` and
first-run length `min k m`. -/
def twoRunList (m k : Nat) (b : B) : List B :=
  List.replicate (min k m) b ++ List.replicate (m - min k m) (B.flip b)

/-- Canonical 2-run binary vector of length `m` (`1 ≤ k < m` yields exact
2-run structure `b^k (flip b)^(m - k)`). -/
def twoRunVec (m k : Nat) (b : B) : List.Vector B m :=
  ⟨twoRunList m k b, by
    unfold twoRunList
    rw [List.length_append, List.length_replicate, List.length_replicate]
    omega⟩

lemma twoRunList_of_le {m k : Nat} (hk : k ≤ m) (b : B) :
    twoRunList m k b =
      List.replicate k b ++ List.replicate (m - k) (B.flip b) := by
  unfold twoRunList
  rw [Nat.min_eq_left hk]

private lemma b_ne_flip_local (b : B) : b ≠ B.flip b := by
  cases b <;> decide

private lemma eq_flip_of_ne {a c : B} (h : a ≠ c) : c = B.flip a := by
  cases a <;> cases c
  · exact False.elim (h rfl)
  · rfl
  · rfl
  · exact False.elim (h rfl)

lemma runsList_replicate_append_flip :
    ∀ (k r : Nat) (b : B), 1 ≤ k → 1 ≤ r →
      runsList (List.replicate k b ++ List.replicate r (B.flip b)) = 2
  | 0, _, _, hk, _ => by omega
  | 1, 0, _, _, hr => by omega
  | 1, r' + 1, b, _, _ => by
    change (if b = B.flip b then 0 else 1) +
      runsList (List.replicate (r' + 1) (B.flip b)) = 2
    rw [if_neg (b_ne_flip_local b),
      runsList_replicate (r' + 1) (B.flip b) (Nat.succ_pos r')]
  | k' + 2, r, b, _, hr => by
    have ih :=
      runsList_replicate_append_flip (k' + 1) r b (Nat.succ_pos k') hr
    change (if b = b then 0 else 1) +
      runsList (List.replicate (k' + 1) b ++
        List.replicate r (B.flip b)) = 2
    rw [if_pos rfl, Nat.zero_add]
    exact ih

lemma leadBitList_replicate_append {k : Nat} (hk : 1 ≤ k)
    (b : B) (ys : List B) :
    leadBitList (List.replicate k b ++ ys) = b := by
  cases k with
  | zero => omega
  | succ _ => rfl

lemma leadRunLen_replicate_append_flip :
    ∀ (k r : Nat) (b : B), 1 ≤ k → 1 ≤ r →
      leadRunLen (List.replicate k b ++ List.replicate r (B.flip b)) = k
  | 0, _, _, hk, _ => by omega
  | 1, 0, _, _, hr => by omega
  | 1, _ + 1, b, _, _ => by
    change (if b = B.flip b then _ else 1) = 1
    rw [if_neg (b_ne_flip_local b)]
  | k' + 2, r, b, _, hr => by
    have ih :=
      leadRunLen_replicate_append_flip (k' + 1) r b (Nat.succ_pos k') hr
    change (if b = b then
      1 + leadRunLen (List.replicate (k' + 1) b ++
        List.replicate r (B.flip b)) else 1) = k' + 2
    rw [if_pos rfl, ih]
    omega

/-- Exact constructive classification of 2-run binary lists: every `l : List B`
with `runsList l = 2` equals `twoRunList l.length (leadRunLen l) (leadBitList l)`
with `1 ≤ leadRunLen l < l.length`. -/
lemma eq_twoRunList_of_runsList_eq_two :
    ∀ {l : List B}, runsList l = 2 →
      1 ≤ leadRunLen l ∧ leadRunLen l < l.length ∧
        l = twoRunList l.length (leadRunLen l) (leadBitList l)
  | [], h => by cases h
  | [_], h => by cases h
  | a :: c :: xs, h => by
    change (if a = c then 0 else 1) + runsList (c :: xs) = 2 at h
    by_cases hac : a = c
    · subst hac
      rw [if_pos rfl, Nat.zero_add] at h
      obtain ⟨hk1, hk_lt, h_eq⟩ := eq_twoRunList_of_runsList_eq_two h
      have hlen_tail : (a :: xs).length = xs.length + 1 := rfl
      rw [hlen_tail] at hk_lt
      have h_rl : leadRunLen (a :: a :: xs) = 1 + leadRunLen (a :: xs) := by
        change (if a = a then 1 + leadRunLen (a :: xs) else 1) = _
        rw [if_pos rfl]
      refine ⟨by omega, ?_, ?_⟩
      · change leadRunLen (a :: a :: xs) < xs.length + 2
        omega
      · rw [h_rl]
        dsimp [leadBitList] at h_eq ⊢
        rw [twoRunList_of_le (by omega) a] at h_eq
        change a :: a :: xs =
          twoRunList (xs.length + 2) (1 + leadRunLen (a :: xs)) a
        rw [twoRunList_of_le (by omega) a]
        have hsub : (xs.length + 2) - (1 + leadRunLen (a :: xs)) =
            (xs.length + 1) - leadRunLen (a :: xs) := by omega
        rw [hsub, Nat.add_comm 1 (leadRunLen (a :: xs)),
          List.replicate_succ, List.cons_append]
        exact congrArg (a :: ·) h_eq
    · rw [if_neg hac] at h
      have hc1 : runsList (c :: xs) = 1 := by omega
      have hrep := eq_replicate_of_runsList_eq_one hc1
      have hc_flip : c = B.flip a := eq_flip_of_ne hac
      dsimp [leadBitList] at hrep
      have h_rl : leadRunLen (a :: c :: xs) = 1 := by
        change (if a = c then _ else 1) = 1
        rw [if_neg hac]
      refine ⟨by omega, ?_, ?_⟩
      · change leadRunLen (a :: c :: xs) < xs.length + 2
        omega
      · rw [h_rl]
        dsimp [leadBitList]
        change a :: (c :: xs) = twoRunList (xs.length + 2) 1 a
        rw [twoRunList_of_le (by omega) a]
        have hsub : (xs.length + 2) - 1 = (c :: xs).length := rfl
        rw [hsub]
        change a :: c :: xs = a :: List.replicate (c :: xs).length (B.flip a)
        rw [← hc_flip]
        exact congrArg (a :: ·) hrep

lemma dS_card_twoRunVec {m k : Nat} (hk1 : 1 ≤ k) (hkm : k < m) (b : B) :
    (dS (twoRunVec m k b)).card = 2 := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [dS_card_eq_runsList (twoRunVec (m' + 1) k b)]
    change runsList (twoRunList (m' + 1) k b) = 2
    rw [twoRunList_of_le (Nat.le_of_lt hkm)]
    exact runsList_replicate_append_flip k ((m' + 1) - k) b hk1 (by omega)

lemma leadBit_twoRunVec {m k : Nat} (hk1 : 1 ≤ k) (hkm : k < m) (b : B) :
    leadBit (twoRunVec m k b) = b := by
  unfold leadBit twoRunVec
  change leadBitList (twoRunList m k b) = b
  rw [twoRunList_of_le (Nat.le_of_lt hkm)]
  exact leadBitList_replicate_append hk1 b _

lemma leadRunLen_twoRunVec {m k : Nat} (hk1 : 1 ≤ k) (hkm : k < m) (b : B) :
    leadRunLen (twoRunVec m k b).val = k := by
  change leadRunLen (twoRunList m k b) = k
  rw [twoRunList_of_le (Nat.le_of_lt hkm)]
  exact leadRunLen_replicate_append_flip k (m - k) b hk1 (by omega)

/-- Exact count of 2-run vectors in `{0, 1}^m` (`1 ≤ m`) with prescribed
leading bit `b`: exactly `m - 1`. -/
lemma univ_card_two_run_with_leadBit {m : Nat} (hm : 1 ≤ m) (b : B) :
    (Finset.univ.filter (fun y : List.Vector B m =>
      (dS y).card = 2 ∧ leadBit y = b)).card = m - 1 := by
  have hbij :
      (Finset.univ.filter (fun y : List.Vector B m =>
        (dS y).card = 2 ∧ leadBit y = b)).card =
        (Finset.Ico 1 m).card := by
    symm
    apply Finset.card_bij (fun k _ => twoRunVec m k b)
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, dS_card_twoRunVec hk.1 hk.2 b,
        leadBit_twoRunVec hk.1 hk.2 b⟩
    · intro k₁ hk₁ k₂ hk₂ h_eq
      rw [Finset.mem_Ico] at hk₁ hk₂
      have hval := congrArg (fun v : List.Vector B m => leadRunLen v.val) h_eq
      dsimp only at hval
      rwa [leadRunLen_twoRunVec hk₁.1 hk₁.2 b,
        leadRunLen_twoRunVec hk₂.1 hk₂.2 b] at hval
    · intro y hy
      rw [Finset.mem_filter] at hy
      rcases hy with ⟨_, hy_runs, hy_lead⟩
      cases m with
      | zero => omega
      | succ m' =>
        rw [dS_card_eq_runsList y] at hy_runs
        obtain ⟨hk1, hk_lt, h_eq⟩ := eq_twoRunList_of_runsList_eq_two hy_runs
        rw [y.2] at hk_lt h_eq
        refine ⟨leadRunLen y.val, Finset.mem_Ico.mpr ⟨hk1, hk_lt⟩, ?_⟩
        apply Subtype.ext
        change twoRunList (m' + 1) (leadRunLen y.val) b = y.val
        rw [← hy_lead]
        exact h_eq.symm
  rw [hbij, Nat.card_Ico]

/-- Exact count of 2-run vectors in `{0, 1}^m` (`1 ≤ m`): `2 * (m - 1)`. -/
lemma univ_card_dS_card_eq_two {m : Nat} (hm : 1 ≤ m) :
    (Finset.univ.filter (fun y : List.Vector B m => (dS y).card = 2)).card =
      2 * (m - 1) := by
  let FO := Finset.univ.filter (fun y : List.Vector B m =>
    (dS y).card = 2 ∧ leadBit y = B.O)
  let FI := Finset.univ.filter (fun y : List.Vector B m =>
    (dS y).card = 2 ∧ leadBit y = B.I)
  have h_union :
      Finset.univ.filter (fun y : List.Vector B m => (dS y).card = 2) =
        FO ∪ FI := by
    ext y
    simp only [FO, FI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases leadBit y <;> simp
  have h_disj : Disjoint FO FI := by
    rw [Finset.disjoint_left]
    intro y hyO hyI
    rw [Finset.mem_filter] at hyO hyI
    rw [hyO.2.2] at hyI
    cases hyI.2.2
  rw [h_union, Finset.card_union_of_disjoint h_disj,
    univ_card_two_run_with_leadBit hm B.O,
    univ_card_two_run_with_leadBit hm B.I]
  omega

/-- Exact count of `≤ 2`-run vectors in `{0, 1}^m` (`1 ≤ m`): `2 * m`. -/
lemma univ_card_dS_card_le_two {m : Nat} (hm : 1 ≤ m) :
    (Finset.univ.filter (fun y : List.Vector B m => (dS y).card ≤ 2)).card =
      2 * m := by
  let F1 := Finset.univ.filter (fun y : List.Vector B m => (dS y).card = 1)
  let F2 := Finset.univ.filter (fun y : List.Vector B m => (dS y).card = 2)
  have h_union :
      Finset.univ.filter (fun y : List.Vector B m => (dS y).card ≤ 2) =
        F1 ∪ F2 := by
    ext y
    simp only [F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hpos : 0 < (dS y).card := dS_card_pos y
    omega
  have h_disj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter] at hy1 hy2
    omega
  rw [h_union, Finset.card_union_of_disjoint h_disj,
    univ_card_dS_card_eq_one hm, univ_card_dS_card_eq_two hm]
  omega

end LowRunClassification

section ThickRunShadowPreservation

/-- `inThickRunList l i` holds when deletion index `i < l.length` belongs to a
maximal contiguous run of length `≥ 2` in `l` (equivalently, `l[i]` agrees
with an adjacent bit in `l`). -/
def inThickRunList : List B → Nat → Prop
  | [], _ => False
  | [_], _ => False
  | a :: b :: _, 0 => a = b
  | a :: b :: xs, 1 => a = b ∨ inThickRunList (b :: xs) 0
  | _ :: b :: xs, j + 2 => inThickRunList (b :: xs) (j + 1)

/-- Vector-level predicate: position `i` of `x` belongs to a thick run
(length `≥ 2`). -/
def inThickRun {n : Nat} (x : List.Vector B n) (i : Nat) : Prop :=
  inThickRunList x.val i

/-- A vector `x` has all runs thick (every maximal run has length `≥ 2`) when
every deletion index `i < n` lies in a thick run. -/
def allRunsThick {n : Nat} (x : List.Vector B n) : Prop :=
  ∀ i < n, inThickRun x i

/-- **Thick-Run Deletion Preservation (List Form):** deleting any index `i`
from a run of length `≥ 2` preserves both the leading bit and the run count. -/
theorem thick_run_sDel_list :
    ∀ (l : List B) (i : Nat),
      inThickRunList l i →
      leadBitList (List.sDel l i) = leadBitList l ∧
        runsList (List.sDel l i) = runsList l
  | [], _, h => False.elim h
  | [_], _, h => False.elim h
  | a :: b :: xs, 0, h => by
    dsimp [inThickRunList] at h
    subst h
    exact ⟨rfl, by simp [List.sDel, runsList]⟩
  | a :: b :: xs, 1, h => by
    dsimp [inThickRunList] at h
    rcases h with rfl | h0
    · exact ⟨rfl, by cases xs <;> simp [List.sDel, runsList]⟩
    · cases xs with
      | nil => exact False.elim h0
      | cons c ys =>
        dsimp [inThickRunList] at h0
        subst h0
        exact ⟨rfl, by simp [List.sDel, runsList]⟩
  | _ :: [_], _ + 2, h => False.elim h
  | a :: b :: c :: xs, j + 2, h => by
    dsimp [inThickRunList] at h
    obtain ⟨h_lead, h_runs⟩ := thick_run_sDel_list (b :: c :: xs) (j + 1) h
    have h_sdel : List.sDel (a :: b :: c :: xs) (j + 2) =
        a :: List.sDel (b :: c :: xs) (j + 1) := rfl
    rw [h_sdel]
    refine ⟨rfl, ?_⟩
    cases h_sub : List.sDel (b :: c :: xs) (j + 1) with
    | nil =>
      have hlen := List.length_sDel (b :: c :: xs) (j + 1)
      rw [h_sub] at hlen
      simp at hlen
    | cons d zs =>
      rw [h_sub] at h_lead h_runs
      dsimp [leadBitList] at h_lead
      subst h_lead
      change (if a = d then 0 else 1) + runsList (d :: zs) =
        (if a = d then 0 else 1) + runsList (d :: c :: xs)
      rw [h_runs]

/-- **Thick-Run Shadow Preservation (`2 ≤ n`):** deleting position `i` from a
run of length `≥ 2` in `x : List.Vector B n` preserves both the leading bit
`leadBit` and the deletion-sphere cardinality `(dS ·).card`. -/
theorem thick_run_sDel_preserves_leadBit_and_runs {n : Nat} (hn : 2 ≤ n)
    (x : List.Vector B n) (i : Nat) (hThick : inThickRun x i) :
    leadBit (sDel x i) = leadBit x ∧
      (dS (sDel x i)).card = (dS x).card := by
  obtain ⟨h_lead, h_runs⟩ := thick_run_sDel_list x.val i hThick
  refine ⟨h_lead, ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      let y' : List.Vector B (m' + 1) := sDel x i
      have hx : (dS x).card = runsList x.val := dS_card_eq_runsList x
      have hy : (dS y').card = runsList y'.val := dS_card_eq_runsList y'
      change (dS y').card = (dS x).card
      rw [hx, hy]
      exact h_runs

/-- Every deletion shadow `y ∈ dS x` of an all-thick vector `x` (`allRunsThick x`,
`2 ≤ n`) preserves both the leading bit and run count of `x`. -/
theorem thick_run_mem_dS_preserves_leadBit_and_runs {n : Nat} (hn : 2 ≤ n)
    (x : List.Vector B n) (hAll : allRunsThick x)
    {y : List.Vector B (n - 1)} (hy : y ∈ dS x) :
    leadBit y = leadBit x ∧ (dS y).card = (dS x).card := by
  rw [List.Vector.mem_dS] at hy
  rcases hy with ⟨i, hi, rfl⟩
  exact thick_run_sDel_preserves_leadBit_and_runs hn x i (hAll i (by omega))

lemma inThickRunList_replicate_append :
    ∀ (k : Nat) (b : B) (ys : List B) (i : Nat),
      2 ≤ k → i < k → inThickRunList (List.replicate k b ++ ys) i
  | 0, _, _, _, hk, _ => by omega
  | 1, _, _, _, hk, _ => by omega
  | 2, _, _, 0, _, _ => rfl
  | 2, _, _, 1, _, _ => Or.inl rfl
  | 2, _, _, _ + 2, _, hi => by omega
  | _ + 3, _, _, 0, _, _ => rfl
  | _ + 3, _, _, 1, _, _ => Or.inl rfl
  | k' + 3, b, ys, j + 2, _, hi =>
    inThickRunList_replicate_append (k' + 2) b ys (j + 1) (by omega) (by omega)

lemma inThickRunList_prepend (a : B) :
    ∀ (xs : List B) (i : Nat),
      inThickRunList xs i → inThickRunList (a :: xs) (i + 1)
  | [], _, h => False.elim h
  | [_], _, h => False.elim h
  | _ :: _ :: _, 0, h => Or.inr h
  | _ :: _ :: _, 1, h => h
  | _ :: _ :: _, _ + 2, h => h

lemma inThickRunList_append_right :
    ∀ (us xs : List B) (j : Nat),
      inThickRunList xs j → inThickRunList (us ++ xs) (us.length + j)
  | [], _, _, h => by simpa using h
  | a :: us, xs, j, h => by
    have ih := inThickRunList_append_right us xs j h
    have hstep := inThickRunList_prepend a (us ++ xs) (us.length + j) ih
    have hidx : (a :: us).length + j = us.length + j + 1 := by
      simp [Nat.add_right_comm]
    rwa [hidx]

/-- Any 2-run vector `twoRunVec n k b` whose two runs both have length `≥ 2`
(`2 ≤ k` and `k + 2 ≤ n`) satisfies `allRunsThick`. -/
lemma allRunsThick_twoRunVec {n k : Nat} (hk2 : 2 ≤ k) (hkn2 : k + 2 ≤ n)
    (b : B) : allRunsThick (twoRunVec n k b) := by
  intro i hi
  unfold inThickRun twoRunVec
  change inThickRunList (twoRunList n k b) i
  rw [twoRunList_of_le (by omega)]
  by_cases hik : i < k
  · exact inThickRunList_replicate_append k b _ i hk2 hik
  · have h_tail : inThickRunList (List.replicate (n - k) (B.flip b) ++ [])
        (i - k) :=
      inThickRunList_replicate_append (n - k) (B.flip b) [] (i - k)
        (by omega) (by omega)
    rw [List.append_nil] at h_tail
    have h_app := inThickRunList_append_right (List.replicate k b)
      (List.replicate (n - k) (B.flip b)) (i - k) h_tail
    rw [List.length_replicate] at h_app
    have h_idx : k + (i - k) = i := by omega
    rwa [h_idx] at h_app

end ThickRunShadowPreservation

section StratumConservationAndPackingCeilings

lemma filter_le_two_eq_union {n : Nat} (C : Finset (List.Vector B n)) :
    C.filter (fun x => (dS x).card ≤ 2) =
      C.filter (fun x => (dS x).card = 1) ∪
        C.filter (fun x => (dS x).card = 2) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  have hpos : 0 < (dS x).card := dS_card_pos x
  constructor
  · rintro ⟨hx, hle⟩
    rcases ( by omega : (dS x).card = 1 ∨ (dS x).card = 2 ) with h1 | h2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h2⟩
  · rintro (⟨hx, h1⟩ | ⟨hx, h2⟩) <;> exact ⟨hx, by omega⟩

lemma card_filter_le_two_eq_add {n : Nat} (C : Finset (List.Vector B n)) :
    (C.filter (fun x => (dS x).card ≤ 2)).card =
      (C.filter (fun x => (dS x).card = 1)).card +
        (C.filter (fun x => (dS x).card = 2)).card := by
  rw [filter_le_two_eq_union C]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_filter] at hx1 hx2
  omega

/-- **Low-Run Stratum Shadow-Volume Conservation (`2 ≤ n`):**
For every single-deletion-correcting code `C ⊆ {0, 1}^n`, the disjoint deletion
spheres of `1`-run and `2`-run codewords pack inside the `2n - 2` shadows of
`{0, 1}^{n - 1}` having `≤ 2` runs, giving `|C₁| + 2 |C₂| ≤ 2n - 2`. -/
theorem low_run_shadow_volume_bound {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card = 1)).card +
      2 * (C.filter (fun x => (dS x).card = 2)).card ≤ 2 * n - 2 := by
  let C1 := C.filter (fun x => (dS x).card = 1)
  let C2 := C.filter (fun x => (dS x).card = 2)
  let Cle2 := C.filter (fun x => (dS x).card ≤ 2)
  have hCle2_opt : is_OptimalCodeCandidate Cle2 := by
    intro x hx y hy hne
    exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
  have h_disj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    omega
  have h_vol : (Cle2.biUnion dS).card = C1.card + 2 * C2.card := by
    rw [card_biUnion_dS_eq_run_sum Cle2 hCle2_opt]
    have h_eq : Cle2 = C1 ∪ C2 := filter_le_two_eq_union C
    rw [h_eq, Finset.sum_union h_disj12]
    have hs1 : (∑ x ∈ C1, (dS x).card) = C1.card := by
      have hcongr : (∑ x ∈ C1, (dS x).card) = ∑ _x ∈ C1, 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    have hs2 : (∑ x ∈ C2, (dS x).card) = 2 * C2.card := by
      have hcongr : (∑ x ∈ C2, (dS x).card) = ∑ _x ∈ C2, 2 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hs1, hs2]
  have h_sub : Cle2.biUnion dS ⊆
      Finset.univ.filter (fun y : List.Vector B (n - 1) => (dS y).card ≤ 2) := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨x, hx, hyx⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ y, le_trans (dS_card_le_of_mem_dS x hyx) hx.2⟩
  have h_le := Finset.card_le_card h_sub
  rw [h_vol, univ_card_dS_card_le_two (by omega : 1 ≤ n - 1)] at h_le
  change C1.card + 2 * C2.card ≤ 2 * n - 2
  omega

/-- **Exact All-`n` 2-Run Stratum Ceiling (`1 ≤ n`):**
Every single-deletion-correcting code `C ⊆ {0, 1}^n` contains at most `n - 1`
codewords of run count `2` (tight for every `n ≥ 1`). -/
theorem card_two_run_codewords_le {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card = 2)).card ≤ n - 1 := by
  by_cases hn2 : 2 ≤ n
  · have h := low_run_shadow_volume_bound hn2 C hC
    omega
  · have hn1 : n = 1 := by omega
    subst hn1
    have hempty : C.filter (fun x => (dS x).card = 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [dS_card_eq_runsList x]
      rcases x with ⟨_ | ⟨_, _ | _⟩, hlen⟩
      · simp at hlen
      · dsimp [runsList]
        omega
      · simp at hlen
    rw [hempty, Finset.card_empty]

/-- **All-`n` Combined 1-Run + 2-Run Ceiling (`≤ n`, Healing `Dream.lean`
Conjecture 3 at `r = 2`):**
Although `{0, 1}^n` contains `2n` words with `≤ 2` runs, every
single-deletion-correcting code `C ⊆ {0, 1}^n` (`1 ≤ n`) packs at most `n`
codewords with `(dS x).card ≤ 2`. -/
theorem card_le_two_run_codewords_le_n {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card ≤ 2)).card ≤ n := by
  by_cases hn2 : 2 ≤ n
  · rw [card_filter_le_two_eq_add C]
    have hvol := low_run_shadow_volume_bound hn2 C hC
    have h1 := card_one_run_codewords_le_two (by omega : 0 < n) C hC
    omega
  · have hn1 : n = 1 := by omega
    subst hn1
    have h1 : C.card ≤ ∑ x ∈ C, (dS x).card := by
      have hc : C.card = ∑ _x ∈ C, 1 := by simp
      rw [hc]
      exact Finset.sum_le_sum (fun x _ => one_le_card_dS x)
    have h2 : (∑ x ∈ C, (dS x).card) ≤ 1 := by
      have hv := run_sum_add_shadowDeficit_eq C hC
      omega
    exact le_trans (Finset.card_filter_le C _) (by omega)

private lemma twoRunVec_one_eq_headFlipVec (m : Nat) (b : B) :
    twoRunVec (m + 2) 1 b = headFlipVec m (B.flip b) := by
  apply Subtype.ext
  change twoRunList (m + 2) 1 b =
    B.flip (B.flip b) :: List.replicate (m + 1) (B.flip b)
  rw [twoRunList_of_le (by omega)]
  have hflip : B.flip (B.flip b) = b := by cases b <;> rfl
  rw [hflip]
  rfl

private lemma twoRunVec_last_eq_tailFlipVec (m : Nat) (b : B) :
    twoRunVec (m + 2) (m + 1) b = tailFlipVec m b := by
  apply Subtype.ext
  change twoRunList (m + 2) (m + 1) b =
    List.replicate (m + 1) b ++ [B.flip b]
  rw [twoRunList_of_le (by omega)]
  have hsub : (m + 2) - (m + 1) = 1 := by omega
  rw [hsub]
  rfl

/-- **Parity-Exact All-`n` 1-Run + 2-Run Packing Ceiling (`≤ 2 * (n / 2)`):**
For every `2 ≤ n` and every single-deletion-correcting code `C ⊆ {0, 1}^n`,
`(C.filter (fun x => (dS x).card ≤ 2)).card ≤ 2 * (n / 2)` (so `≤ n` for even
`n` and `≤ n - 1` for odd `n`, tight for every `n ≥ 2`). -/
theorem card_le_two_run_codewords_le_even_floor {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card ≤ 2)).card ≤ 2 * (n / 2) := by
  rw [card_filter_le_two_eq_add C]
  let C1 := C.filter (fun x => (dS x).card = 1)
  let C2 := C.filter (fun x => (dS x).card = 2)
  have hvol : C1.card + 2 * C2.card ≤ 2 * n - 2 :=
    low_run_shadow_volume_bound hn C hC
  have h1_le : C1.card ≤ 2 :=
    card_one_run_codewords_le_two (by omega : 0 < n) C hC
  by_cases h1_two : C1.card = 2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hsub1 : C1 ⊆
        {List.Vector.replicate (m + 2) B.O,
         List.Vector.replicate (m + 2) B.I} := by
      rw [← univ_filter_dS_card_eq_one (by omega : 0 < m + 2)]
      exact Finset.filter_subset_filter _ (Finset.subset_univ C)
    have hpair_card :
        ({List.Vector.replicate (m + 2) B.O,
          List.Vector.replicate (m + 2) B.I} :
          Finset (List.Vector B (m + 2))).card = 2 :=
      Finset.card_pair (replicate_O_ne_replicate_I (by omega : 1 ≤ m + 2))
    have hC1_eq : C1 =
        {List.Vector.replicate (m + 2) B.O,
         List.Vector.replicate (m + 2) B.I} :=
      Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have hmono_in : ∀ b : B, List.Vector.replicate (m + 2) b ∈ C := by
      intro b
      have hb : List.Vector.replicate (m + 2) b ∈ C1 := by
        rw [hC1_eq]
        cases b <;> simp
      exact (Finset.mem_filter.mp hb).1
    have h_thick_C2 : ∀ x ∈ C2, allRunsThick x := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxC, hx2⟩
      have hx_runs : runsList x.val = 2 := by
        rw [← dS_card_eq_runsList x]
        exact hx2
      obtain ⟨hk1, hk_lt, h_eq⟩ := eq_twoRunList_of_runsList_eq_two hx_runs
      rw [x.2] at hk_lt h_eq
      set k := leadRunLen x.val
      set b := leadBit x
      have hx_vec : x = twoRunVec (m + 2) k b := Subtype.ext h_eq
      have hk_ne_one : k ≠ 1 := by
        intro hk_one
        have hx_hf : x = headFlipVec m (B.flip b) := by
          rw [hx_vec, hk_one]
          exact twoRunVec_one_eq_headFlipVec m b
        have h_ne_mono : x ≠ List.Vector.replicate (m + 2) (B.flip b) := by
          intro h_eq_m
          rw [h_eq_m, dS_replicate_eq_singleton, Finset.card_singleton] at hx2
          omega
        have hdisj := hC x hxC (List.Vector.replicate (m + 2) (B.flip b))
          (hmono_in (B.flip b)) h_ne_mono
        have hy1 : List.Vector.replicate (m + 1) (B.flip b) ∈ dS x := by
          rw [hx_hf, dS_headFlipVec]
          exact Finset.mem_insert_self _ _
        have hy2 : List.Vector.replicate (m + 1) (B.flip b) ∈
            dS (List.Vector.replicate (m + 2) (B.flip b)) := by
          rw [dS_replicate_eq_singleton]
          exact Finset.mem_singleton_self _
        exact Finset.disjoint_left.mp hdisj hy1 hy2
      have hk_ne_last : k ≠ m + 1 := by
        intro hk_last
        have hx_tf : x = tailFlipVec m b := by
          rw [hx_vec, hk_last]
          exact twoRunVec_last_eq_tailFlipVec m b
        have h_ne_mono : x ≠ List.Vector.replicate (m + 2) b := by
          intro h_eq_m
          rw [h_eq_m, dS_replicate_eq_singleton, Finset.card_singleton] at hx2
          omega
        have hdisj := hC x hxC (List.Vector.replicate (m + 2) b)
          (hmono_in b) h_ne_mono
        have hy1 : List.Vector.replicate (m + 1) b ∈ dS x := by
          rw [hx_tf, dS_tailFlipVec]
          exact Finset.mem_insert_self _ _
        have hy2 : List.Vector.replicate (m + 1) b ∈
            dS (List.Vector.replicate (m + 2) b) := by
          rw [dS_replicate_eq_singleton]
          exact Finset.mem_singleton_self _
        exact Finset.disjoint_left.mp hdisj hy1 hy2
      rw [hx_vec]
      exact allRunsThick_twoRunVec (by omega) (by omega) b
    have h_half : ∀ b : B,
        2 * (C2.filter (fun x => leadBit x = b)).card ≤ m := by
      intro b
      let C2b := C2.filter (fun x => leadBit x = b)
      have hC2b_opt : is_OptimalCodeCandidate C2b := by
        intro x hx y hy hne
        exact hC x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 hne
      have hvol_b : (C2b.biUnion dS).card = 2 * C2b.card := by
        rw [card_biUnion_dS_eq_run_sum C2b hC2b_opt]
        have hcongr : (∑ x ∈ C2b, (dS x).card) = ∑ _x ∈ C2b, 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hsub_b : C2b.biUnion dS ⊆
          Finset.univ.filter (fun y : List.Vector B (m + 1) =>
            (dS y).card = 2 ∧ leadBit y = b) := by
        intro y hy
        rw [Finset.mem_biUnion] at hy
        rcases hy with ⟨x, hx, hyx⟩
        rcases Finset.mem_filter.mp hx with ⟨hxC2, hxb⟩
        obtain ⟨hy_lead, hy_runs⟩ :=
          thick_run_mem_dS_preserves_leadBit_and_runs
            (by omega : 2 ≤ m + 2) x (h_thick_C2 x hxC2) hyx
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ y,
          hy_runs.trans (Finset.mem_filter.mp hxC2).2,
          hy_lead.trans hxb⟩
      have hle_b : 2 * C2b.card ≤ (m + 1) - 1 :=
        le_trans (by rw [← hvol_b]; exact Finset.card_le_card hsub_b)
          (le_of_eq (univ_card_two_run_with_leadBit (Nat.succ_pos m) b))
      change 2 * C2b.card ≤ m
      omega
    have h_split_C2 : C2.card =
        (C2.filter (fun x => leadBit x = B.O)).card +
          (C2.filter (fun x => leadBit x = B.I)).card := by
      have h_u : C2 = C2.filter (fun x => leadBit x = B.O) ∪
          C2.filter (fun x => leadBit x = B.I) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        cases leadBit x <;> simp
      have h_d : Disjoint (C2.filter (fun x => leadBit x = B.O))
          (C2.filter (fun x => leadBit x = B.I)) := by
        rw [Finset.disjoint_left]
        intro x hxO hxI
        rw [Finset.mem_filter] at hxO hxI
        rw [hxO.2] at hxI
        cases hxI.2
      conv_lhs => rw [h_u]
      exact Finset.card_union_of_disjoint h_d
    have hO := h_half B.O
    have hI := h_half B.I
    change C1.card + C2.card ≤ 2 * ((m + 2) / 2)
    omega
  · change C1.card + C2.card ≤ 2 * (n / 2)
    omega

/-- **Low-Run-Deflated `r = 3` Global Sphere-Packing Bound (`2 ≤ n`):**
Combining `∑_{x ∈ C} |dS x| ≤ 2^(n - 1)` with `|C₁| ≤ 2` and the parity-exact
ceiling `|C_{≤2}| ≤ 2 * (n / 2)` yields
`3 * C.card ≤ 2 ^ (n - 1) + 2 + 2 * (n / 2)`. -/
theorem three_mul_card_le_two_pow_add_low_run_ceiling {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    3 * C.card ≤ 2 ^ (n - 1) + 2 + 2 * (n / 2) := by
  let C1 := C.filter (fun x => (dS x).card = 1)
  let C2 := C.filter (fun x => (dS x).card = 2)
  let Cle2 := C.filter (fun x => (dS x).card ≤ 2)
  let Cge3 := C.filter (fun x => 3 ≤ (dS x).card)
  have h_part : C = Cle2 ∪ Cge3 := by
    ext x
    simp only [Cle2, Cge3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases h2 : (dS x).card ≤ 2
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have h_disj : Disjoint Cle2 Cge3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    omega
  have h_card : C.card = C1.card + C2.card + Cge3.card := by
    conv_lhs => rw [h_part]
    rw [Finset.card_union_of_disjoint h_disj, card_filter_le_two_eq_add C]
  have h_sum_le : C1.card + 2 * C2.card + 3 * Cge3.card ≤ 2 ^ (n - 1) := by
    have h_vol : (∑ x ∈ C, (dS x).card) ≤ 2 ^ (n - 1) := by
      have h_eq := run_sum_add_shadowDeficit_eq C hC
      omega
    have h_split_sum : (∑ x ∈ C, (dS x).card) =
        (∑ x ∈ Cle2, (dS x).card) + (∑ x ∈ Cge3, (dS x).card) := by
      conv_lhs => rw [h_part]
      exact Finset.sum_union h_disj
    have h_disj12 : Disjoint C1 C2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      omega
    have h_le2_sum : (∑ x ∈ Cle2, (dS x).card) = C1.card + 2 * C2.card := by
      have h_eq12 : Cle2 = C1 ∪ C2 := filter_le_two_eq_union C
      rw [h_eq12, Finset.sum_union h_disj12]
      have hs1 : (∑ x ∈ C1, (dS x).card) = C1.card := by
        have hc : (∑ x ∈ C1, (dS x).card) = ∑ _x ∈ C1, 1 :=
          Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        rw [hc, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      have hs2 : (∑ x ∈ C2, (dS x).card) = 2 * C2.card := by
        have hc : (∑ x ∈ C2, (dS x).card) = ∑ _x ∈ C2, 2 :=
          Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        rw [hc, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [hs1, hs2]
    have h_ge3_sum : 3 * Cge3.card ≤ ∑ x ∈ Cge3, (dS x).card := by
      have hle : (∑ _x ∈ Cge3, 3) ≤ ∑ x ∈ Cge3, (dS x).card :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hle
      exact hle
    omega
  have h1 : C1.card ≤ 2 :=
    card_one_run_codewords_le_two (by omega : 0 < n) C hC
  have hle2 := card_le_two_run_codewords_le_even_floor hn C hC
  rw [card_filter_le_two_eq_add C] at hle2
  change C1.card + C2.card ≤ 2 * (n / 2) at hle2
  omega

end StratumConservationAndPackingCeilings
