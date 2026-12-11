/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Networkx
import VTlean.AlgebraicFractal

open B List.Vector Finset BigOperators

/-!
# Run-Count Deletion Stability, Kulkarni–Kiyavash Harmonic LYM Bound & Insertion-Nerve Duality

Formalizes Pillar 8's weighted LYM shadow-potential bounds and deletion-insertion nerve
1-skeleton equivalence with zero `sorry`:
1. `dS_card_eq_runsList`: For `x : List.Vector B (m + 1)`, `(dS x).card = runsList x.val`.
2. `dS_card_le_add_two_of_mem_dS` & `dS_card_le_of_mem_dS`: Two-sided run-count deletion
   stability `(dS y).card ≤ (dS x).card ≤ (dS y).card + 2` for every `y ∈ dS x`.
3. `kulkarni_kiyavash_upper_bound`: All-`n` Kulkarni–Kiyavash harmonic LYM upper bound
   `(C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), (1 : Rat) / ((dS y).card : Rat)`.
4. `perfect_code_add_two_lower_bound`: Dual perfect-code lower bound
   `∑ y : List.Vector B (n - 1), (1 : Rat) / (((dS y).card : Rat) + 2) ≤ (C.card : Rat)`
   powered directly by `dS_card_le_add_two_of_mem_dS`.
5. `r_alg_eq_dS_card` & `is_OptimalCodeCandidate_iff_disjoint_IS`: Connects
   `AlgebraicFractal.r_alg` to `(dS x).card` and proves deletion-insertion conflict equivalence.
-/

/-- Number of maximal contiguous runs of identical bits in a binary list. -/
def runsList : List B → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: xs => (if a = b then 0 else 1) + runsList (b :: xs)

lemma runsList_le_sDel_add_two :
    ∀ (l : List B) (i : Nat), runsList l ≤ runsList (List.sDel l i) + 2
  | [], _ => by simp [runsList, List.sDel]
  | [_], _ => by simp [runsList, List.sDel]
  | [a, b], 0 => by
    dsimp [runsList, List.sDel]
    split_ifs <;> omega
  | [a, b], _ + 1 => by
    dsimp [runsList, List.sDel]
    split_ifs <;> omega
  | a :: b :: c :: xs, 0 => by
    have h_sdel : List.sDel (a :: b :: c :: xs) 0 = b :: c :: xs := rfl
    rw [h_sdel]
    have h_runs : runsList (a :: b :: c :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: xs) := rfl
    rw [h_runs]
    split_ifs <;> omega
  | a :: b :: c :: xs, 1 => by
    have h_sdel : List.sDel (a :: b :: c :: xs) 1 = a :: c :: xs := rfl
    rw [h_sdel]
    dsimp [runsList]
    split_ifs <;> omega
  | a :: b :: c :: xs, j + 2 => by
    have ih := runsList_le_sDel_add_two (b :: c :: xs) (j + 1)
    have h_sub : List.sDel (b :: c :: xs) (j + 1) = b :: List.sDel (c :: xs) j := rfl
    have h_top : List.sDel (a :: b :: c :: xs) (j + 2) =
        a :: b :: List.sDel (c :: xs) j := rfl
    rw [h_top]
    rw [h_sub] at ih
    have h_lhs : runsList (a :: b :: c :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: xs) := rfl
    have h_rhs : runsList (a :: b :: List.sDel (c :: xs) j) =
        (if a = b then 0 else 1) + runsList (b :: List.sDel (c :: xs) j) := rfl
    rw [h_lhs, h_rhs]
    omega

lemma runsList_sDel_le :
    ∀ (l : List B) (i : Nat), runsList (List.sDel l i) ≤ runsList l
  | [], _ => by simp [runsList, List.sDel]
  | [_], _ => by simp [runsList, List.sDel]
  | [a, b], 0 => by
    dsimp [runsList, List.sDel]
    split_ifs <;> omega
  | [a, b], _ + 1 => by
    dsimp [runsList, List.sDel]
    split_ifs <;> omega
  | a :: b :: c :: xs, 0 => by
    have h_sdel : List.sDel (a :: b :: c :: xs) 0 = b :: c :: xs := rfl
    rw [h_sdel]
    have h_runs : runsList (a :: b :: c :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: xs) := rfl
    rw [h_runs]
    split_ifs <;> omega
  | a :: b :: c :: xs, 1 => by
    have h_sdel : List.sDel (a :: b :: c :: xs) 1 = a :: c :: xs := rfl
    rw [h_sdel]
    dsimp [runsList]
    cases a <;> cases b <;> cases c <;> simp <;> omega
  | a :: b :: c :: xs, j + 2 => by
    have ih := runsList_sDel_le (b :: c :: xs) (j + 1)
    have h_sub : List.sDel (b :: c :: xs) (j + 1) = b :: List.sDel (c :: xs) j := rfl
    have h_top : List.sDel (a :: b :: c :: xs) (j + 2) =
        a :: b :: List.sDel (c :: xs) j := rfl
    rw [h_top]
    rw [h_sub] at ih
    have h_lhs : runsList (a :: b :: List.sDel (c :: xs) j) =
        (if a = b then 0 else 1) + runsList (b :: List.sDel (c :: xs) j) := rfl
    have h_rhs : runsList (a :: b :: c :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: xs) := rfl
    rw [h_lhs, h_rhs]
    omega

/-- Single-deletion set of a binary list as a `Finset (List B)` (index-free). -/
def listDels : List B → Finset (List B)
  | [] => ∅
  | [_] => {[]}
  | a :: b :: xs => insert (b :: xs) ((listDels (b :: xs)).image (fun ys => a :: ys))

lemma cons_inj_B (a : B) : Function.Injective (fun ys : List B => a :: ys) := by
  intro u v h
  injection h

lemma mem_listDels_iff :
    ∀ (l : List B) (ys : List B),
      ys ∈ listDels l ↔ ∃ i < l.length, ys = List.sDel l i
  | [], ys => by simp [listDels]
  | [a], ys => by
    dsimp [listDels]
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
  | a :: b :: xs, ys => by
    dsimp [listDels]
    rw [Finset.mem_insert, Finset.mem_image]
    have ih := mem_listDels_iff (b :: xs)
    constructor
    · rintro (rfl | ⟨zs, hzs, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · rw [ih] at hzs
        rcases hzs with ⟨j, hj, rfl⟩
        exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero =>
        left
        rfl
      | succ j =>
        right
        have hj : j < (b :: xs).length := by
          simp only [List.length_cons] at hi ⊢
          omega
        refine ⟨List.sDel (b :: xs) j, ?_, rfl⟩
        rw [ih]
        exact ⟨j, hj, rfl⟩

lemma card_listDels_eq_runsList :
    ∀ (l : List B), (listDels l).card = runsList l
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by
    dsimp [listDels]
    have ih := card_listDels_eq_runsList (b :: xs)
    by_cases hab : a = b
    · subst hab
      have h_mem : (a :: xs) ∈ (listDels (a :: xs)).image (fun ys => a :: ys) := by
        rw [Finset.mem_image]
        refine ⟨List.sDel (a :: xs) 0, ?_, by cases xs <;> rfl⟩
        rw [mem_listDels_iff (a :: xs)]
        exact ⟨0, by simp, rfl⟩
      rw [Finset.card_insert_of_mem h_mem, Finset.card_image_of_injective _ (cons_inj_B a), ih]
      dsimp [runsList]
      simp
    · have h_not_mem : (b :: xs) ∉ (listDels (b :: xs)).image (fun ys => a :: ys) := by
        rw [Finset.mem_image]
        rintro ⟨ys, _, h_eq⟩
        injection h_eq with h_hd _
        exact hab h_hd
      rw [Finset.card_insert_of_notMem h_not_mem,
        Finset.card_image_of_injective _ (cons_inj_B a), ih]
      have h_runs : runsList (a :: b :: xs) =
          (if a = b then 0 else 1) + runsList (b :: xs) := rfl
      rw [h_runs, if_neg hab]
      omega

/-- The cardinality of the single-deletion sphere `dS x` equals the run count of `x`. -/
lemma dS_card_eq_runsList {m : Nat} (x : List.Vector B (m + 1)) :
    (dS x).card = runsList x.val := by
  rw [← card_listDels_eq_runsList x.val]
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    rw [List.Vector.mem_dS] at hy
    rcases hy with ⟨i, hi, rfl⟩
    rw [mem_listDels_iff x.val]
    have hlen : x.val.length = m + 1 := x.2
    exact ⟨i, by omega, rfl⟩
  · intro y₁ _ y₂ _ h_eq
    exact Subtype.ext h_eq
  · intro ys hys
    rw [mem_listDels_iff x.val] at hys
    rcases hys with ⟨i, hi, rfl⟩
    have hlen : x.val.length = m + 1 := x.2
    refine ⟨sDel x i, ?_, rfl⟩
    rw [List.Vector.mem_dS]
    exact ⟨i, by omega, rfl⟩

lemma dS_card_zero (z : List.Vector B 0) : (dS z).card = 1 := by
  have h_ds : dS z = {sDel z 0} := rfl
  rw [h_ds, Finset.card_singleton]

lemma dS_card_pos {n : Nat} (x : List.Vector B n) : 0 < (dS x).card := by
  rw [Finset.card_pos]
  refine ⟨sDel x 0, ?_⟩
  rw [List.Vector.mem_dS]
  exact ⟨0, by omega, rfl⟩

/-- **Run-Count Deletion Stability (Upper Bound):** deleting one symbol from `x` decreases
its run count (deletion-sphere cardinality) by at most `2`. -/
theorem dS_card_le_add_two_of_mem_dS {n : Nat} (x : List.Vector B n)
    {y : List.Vector B (n - 1)} (hy : y ∈ dS x) :
    (dS x).card ≤ (dS y).card + 2 := by
  cases n with
  | zero =>
    rw [dS_card_zero x, dS_card_zero y]
    omega
  | succ m =>
    cases m with
    | zero =>
      rw [dS_card_eq_runsList x, dS_card_zero y]
      rcases x with ⟨_ | ⟨a, _ | _⟩, hlen⟩
      · simp at hlen
      · dsimp [runsList]
        omega
      · simp at hlen
    | succ m' =>
      rw [List.Vector.mem_dS] at hy
      rcases hy with ⟨i, _, h_eq⟩
      rw [h_eq]
      have hx : (dS x).card = runsList x.val := dS_card_eq_runsList x
      let y' : List.Vector B (m' + 1) := sDel x i
      have hy' : (dS y').card = runsList y'.val := dS_card_eq_runsList y'
      change (dS x).card ≤ (dS y').card + 2
      rw [hx, hy']
      exact runsList_le_sDel_add_two x.val i

/-- **Run-Count Deletion Monotonicity (Lower Bound):** deleting one symbol from `x` never
increases its run count (deletion-sphere cardinality). -/
theorem dS_card_le_of_mem_dS {n : Nat} (x : List.Vector B n)
    {y : List.Vector B (n - 1)} (hy : y ∈ dS x) :
    (dS y).card ≤ (dS x).card := by
  cases n with
  | zero =>
    rw [dS_card_zero x, dS_card_zero y]
  | succ m =>
    cases m with
    | zero =>
      rw [dS_card_eq_runsList x, dS_card_zero y]
      rcases x with ⟨_ | ⟨a, _ | _⟩, hlen⟩
      · simp at hlen
      · rfl
      · simp at hlen
    | succ m' =>
      rw [List.Vector.mem_dS] at hy
      rcases hy with ⟨i, _, h_eq⟩
      rw [h_eq]
      have hx : (dS x).card = runsList x.val := dS_card_eq_runsList x
      let y' : List.Vector B (m' + 1) := sDel x i
      have hy' : (dS y').card = runsList y'.val := dS_card_eq_runsList y'
      change (dS y').card ≤ (dS x).card
      rw [hx, hy']
      exact runsList_sDel_le x.val i

/-- **Kulkarni–Kiyavash All-`n` Harmonic Analytical Upper Bound:**
For any single-deletion-correcting code `C ⊆ {0,1}^n`, weighting each shadow
`y ∈ {0,1}^{n-1}` by `1 / |dS y|` yields a valid fractional cover via `dS_card_le_of_mem_dS`. -/
theorem kulkarni_kiyavash_upper_bound {n : Nat} (_hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), (1 : Rat) / ((dS y).card : Rat) := by
  apply lp_fractional_cover_bound C hC (fun y => (1 : Rat) / ((dS y).card : Rat))
  · intro y
    have hpos : (0 : Rat) < ((dS y).card : Rat) := by exact_mod_cast dS_card_pos y
    positivity
  · intro x
    have hx_pos_nat : 0 < (dS x).card := dS_card_pos x
    have hx_pos : (0 : Rat) < ((dS x).card : Rat) := by exact_mod_cast hx_pos_nat
    have hx_ne : ((dS x).card : Rat) ≠ 0 := ne_of_gt hx_pos
    have h_each : ∀ y ∈ dS x,
        (1 : Rat) / ((dS x).card : Rat) ≤ (1 : Rat) / ((dS y).card : Rat) := by
      intro y hy
      have hy_pos : (0 : Rat) < ((dS y).card : Rat) := by exact_mod_cast dS_card_pos y
      have h_le : ((dS y).card : Rat) ≤ ((dS x).card : Rat) := by
        exact_mod_cast dS_card_le_of_mem_dS x hy
      exact one_div_le_one_div_of_le hy_pos h_le
    calc
      (1 : Rat) = ((dS x).card : Rat) * ((1 : Rat) / ((dS x).card : Rat)) := by
        field_simp [hx_ne]
      _ = ∑ _y ∈ dS x, (1 : Rat) / ((dS x).card : Rat) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ dS x, (1 : Rat) / ((dS y).card : Rat) := Finset.sum_le_sum h_each

/-- **Scaled `(r(y) + 2)`-Denominator Analytical Upper Bound:**
Since `1 ≤ |dS y| ≤ |dS x|` implies `|dS y| + 2 ≤ 3 |dS x|`, `3 / (|dS y| + 2)` forms a valid
all-`n` fractional cover with denominator `|dS y| + 2`. -/
theorem kulkarni_kiyavash_scaled_add_two_upper_bound {n : Nat} (_hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      ∑ y : List.Vector B (n - 1), (3 : Rat) / (((dS y).card : Rat) + 2) := by
  apply lp_fractional_cover_bound C hC
    (fun y => (3 : Rat) / (((dS y).card : Rat) + 2))
  · intro y
    positivity
  · intro x
    have hx_pos : (0 : Rat) < ((dS x).card : Rat) := by exact_mod_cast dS_card_pos x
    have hx_ne : ((dS x).card : Rat) ≠ 0 := ne_of_gt hx_pos
    have h_each : ∀ y ∈ dS x,
        (1 : Rat) / ((dS x).card : Rat) ≤ (3 : Rat) / (((dS y).card : Rat) + 2) := by
      intro y hy
      have h_le_nat : (dS y).card + 2 ≤ 3 * (dS x).card := by
        have h1 := dS_card_le_of_mem_dS x hy
        have h2 := dS_card_pos x
        omega
      have h_le : (((dS y).card : Rat) + 2) ≤ 3 * ((dS x).card : Rat) := by
        exact_mod_cast h_le_nat
      have hy2_pos : (0 : Rat) < ((dS y).card : Rat) + 2 := by positivity
      rw [div_le_div_iff₀ hx_pos hy2_pos]
      linarith
    calc
      (1 : Rat) = ((dS x).card : Rat) * ((1 : Rat) / ((dS x).card : Rat)) := by
        field_simp [hx_ne]
      _ = ∑ _y ∈ dS x, (1 : Rat) / ((dS x).card : Rat) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ dS x, (3 : Rat) / (((dS y).card : Rat) + 2) := Finset.sum_le_sum h_each

/-- **Dual `(r(y) + 2)` Perfect-Code Lower Bound (from `dS_card_le_add_two_of_mem_dS`):**
For any perfect single-deletion-correcting code `C` (`C.biUnion dS = Finset.univ`),
`(dS x).card ≤ (dS y).card + 2` yields the exact reciprocal lower bound on `C.card`. -/
theorem perfect_code_add_two_lower_bound {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (h_cov : C.biUnion dS = Finset.univ) :
    (∑ y : List.Vector B (n - 1), (1 : Rat) / (((dS y).card : Rat) + 2)) ≤
      (C.card : Rat) := by
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by
    intro x hx y hy hne
    exact hC x hx y hy hne
  have h_part :
      (∑ y : List.Vector B (n - 1), (1 : Rat) / (((dS y).card : Rat) + 2)) =
        ∑ x ∈ C, ∑ y ∈ dS x, (1 : Rat) / (((dS y).card : Rat) + 2) := by
    rw [← h_cov, Finset.sum_biUnion h_disj]
  rw [h_part]
  have h_card : (C.card : Rat) = ∑ _x ∈ C, (1 : Rat) := by simp
  rw [h_card]
  apply Finset.sum_le_sum
  intro x _
  have hx_pos : (0 : Rat) < ((dS x).card : Rat) := by exact_mod_cast dS_card_pos x
  have hx_ne : ((dS x).card : Rat) ≠ 0 := ne_of_gt hx_pos
  have h_each : ∀ y ∈ dS x,
      (1 : Rat) / (((dS y).card : Rat) + 2) ≤ (1 : Rat) / ((dS x).card : Rat) := by
    intro y hy
    have h_le : ((dS x).card : Rat) ≤ ((dS y).card : Rat) + 2 := by
      exact_mod_cast dS_card_le_add_two_of_mem_dS x hy
    exact one_div_le_one_div_of_le hx_pos h_le
  calc
    (∑ y ∈ dS x, (1 : Rat) / (((dS y).card : Rat) + 2))
      ≤ ∑ _y ∈ dS x, (1 : Rat) / ((dS x).card : Rat) := Finset.sum_le_sum h_each
    _ = ((dS x).card : Rat) * ((1 : Rat) / ((dS x).card : Rat)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by field_simp [hx_ne]

/-- Connects `AlgebraicFractal.r_alg` directly to `(dS x).card`. -/
lemma r_alg_eq_dS_card {n : Nat} (hn : 0 < n) (x : List.Vector B n) :
    r_alg x = (dS x).card := by
  unfold r_alg A_mat
  rw [cumulativeDels_self hn x]
  simp

/-- **Pillar 8 Deletion–Insertion Nerve 1-Skeleton Equivalence:**
Pairwise disjointness of deletion spheres `dS x` is equivalent to pairwise disjointness of
uniform size-`(n+2)` insertion spheres `IS x`. -/
theorem is_OptimalCodeCandidate_iff_disjoint_IS {n : Nat}
    (C : Finset (List.Vector B n)) :
    is_OptimalCodeCandidate C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (IS x) (IS y) := by
  unfold is_OptimalCodeCandidate
  constructor
  · intro hC x hx y hy hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact (List.Vector.IS_inter_empty_iff x y).mpr
      ((Finset.disjoint_iff_inter_eq_empty.mp (hC x hx y hy hne)))
  · intro hI x hx y hy hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact (List.Vector.IS_inter_empty_iff x y).mp
      ((Finset.disjoint_iff_inter_eq_empty.mp (hI x hx y hy hne)))
