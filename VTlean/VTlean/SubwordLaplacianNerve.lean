/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KulkarniKiyavash
import VTlean.RootDualCertificates

open B List.Vector Finset BigOperators

/-!
# Double-Counting Shadow-Degree, Pairwise Conflict Multiplicity & Nerve Hypergraph Packing

Formalizes Pillar 8's all-`n` bipartite shadow/insertion double-counting identities, pairwise
conflict-multiplicity quadratic conservation, and simplicial nerve 4-clique / odd-cycle /
odd-wheel hypergraph packing inequalities (completely axiom-free):

1. **Shadow & Insertion Sphere Double-Counting (`∀ n : Nat`):**
   - `run_sum_add_uncoveredShadows_card_eq`:
     `(∑ x ∈ C, (dS x).card) + (nerveUncoveredShadows C).card = 2 ^ (n - 1)`.
   - `IS_card_eq_add_two` & `ins_sum_add_uncoveredSuperwords_card_eq`:
     `(IS x).card = n + 2` and
     `(n + 2) * C.card + (nerveUncoveredSuperwords C).card = 2 ^ (n + 1)`.
   - `global_shadow_degree_double_count`:
     `(∑ x : List.Vector B n, (dS x).card) = (n + 1) * 2 ^ (n - 1)` for `0 < n`.
2. **Pairwise Conflict Multiplicity Quadratic Identity (`∀ n : Nat`):**
   - `pairwise_conflict_multiplicity_identity`:
     `∑ y, (S.filter (y ∈ dS ·)).card ^ 2` equals
     `∑_{x ∈ S} |dS x| + ∑_{x ∈ S} ∑_{x' ∈ S.erase x} |dS x ∩ dS x'|`.
   - `optimalCandidate_iff_zero_conflict_multiplicity` &
     `global_pairwise_conflict_multiplicity_sum` (`n * (n + 1) * 2 ^ (n - 1)`).
3. **Simplicial Nerve 4-Clique, Odd-Cycle (`≤ k`), & Odd-Wheel Packing (`∀ n, k`):**
   - `conflict_four_clique_card_le_one`: `(C ∩ {x₁, x₂, x₃, x₄}).card ≤ 1`.
   - `conflict_odd_cycle_sum_le` & `conflict_odd_cycle_card_le`:
     odd `(2k + 1)`-cycle packing `≤ k`.
   - `conflict_odd_wheel_sum_le`: odd wheel `k * 1_{hub ∈ C} + ∑_{i} 1_{cyc i ∈ C} ≤ k`.
-/

private lemma card_univ_vec_B (m : Nat) :
    (Finset.univ : Finset (List.Vector B m)).card = 2 ^ m := by
  rw [Finset.card_univ]
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin m]

/-- Set of length-`(n - 1)` shadows left uncovered by a code `C ⊆ {0, 1}^n`. -/
def nerveUncoveredShadows {n : Nat} (C : Finset (List.Vector B n)) :
    Finset (List.Vector B (n - 1)) :=
  Finset.univ \ C.biUnion dS

/-- Set of length-`(n + 1)` superwords left uncovered by the insertion balls `IS` of `C`. -/
def nerveUncoveredSuperwords {n : Nat} (C : Finset (List.Vector B n)) :
    Finset (List.Vector B (n + 1)) :=
  Finset.univ \ C.biUnion IS

/-- **All-`n` Shadow-Volume & Uncovered-Shadow Conservation:**
For any single-deletion-correcting code `C`, covered shadow degrees plus uncovered shadows
partition `{0, 1}^(n - 1)` of size `2^(n - 1)`. -/
theorem run_sum_add_uncoveredShadows_card_eq {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (∑ x ∈ C, (dS x).card) + (nerveUncoveredShadows C).card = 2 ^ (n - 1) := by
  unfold nerveUncoveredShadows
  have h_pw : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by
    intro x hx y hy hne
    exact hC x hx y hy hne
  rw [← Finset.card_biUnion h_pw]
  have h_disj : Disjoint (C.biUnion dS) (Finset.univ \ C.biUnion dS) :=
    Finset.disjoint_sdiff
  have h_union : C.biUnion dS ∪ (Finset.univ \ C.biUnion dS) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [← Finset.card_union_of_disjoint h_disj, h_union, card_univ_vec_B (n - 1)]

private lemma sum_A_mat_col_succ (m : Nat) (y : List.Vector B m) :
    (∑ z : List.Vector B (m + 1), A_mat (m + 1) (m + 1) z y) = m + 2 := by
  induction m with
  | zero =>
    revert y
    decide
  | succ k ih =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    let y' : List.Vector B k := (vectorAppendEquiv.symm y).1
    let by_ : B := (vectorAppendEquiv.symm y).2
    have hy_eq : appendBit_sub_add hk y' by_ = y := by
      have h_app : vectorAppendEquiv (y', by_) = y :=
        vectorAppendEquiv.apply_symm_apply y
      apply Subtype.ext
      exact congrArg Subtype.val h_app
    rw [← hy_eq, sum_appendBit]
    have h_step (bz : B) :
        (∑ z' : List.Vector B (k + 1),
          A_mat (k + 2) (k + 2) (appendBit z' bz) (appendBit_sub_add hk y' by_)) =
        if bz = by_ then k + 2 else 1 := by
      have h_rw : ∀ z' : List.Vector B (k + 1),
          A_mat (k + 2) (k + 2) (appendBit z' bz) (appendBit_sub_add hk y' by_) =
            (if bz = by_ then A_mat (k + 1) (k + 1) z' y' else 0) +
            (if z' = appendBit_sub_add hk y' by_ ∧ bz ≠ by_ then 1 else 0) := by
        intro z'
        rw [A_mat_n_plus_1_eq, A_mat_n_appendBit_eq hk z' bz y' by_,
          B_mat_n_plus_1_appendBit_eq hk z' bz y' by_]
      rw [Finset.sum_congr rfl (fun z' _ => h_rw z'), Finset.sum_add_distrib]
      by_cases hbz : bz = by_
      · simp [hbz, ih y']
      · simp [hbz]
    rw [h_step B.O, h_step B.I]
    cases by_ <;> first | rfl | (dsimp; omega)

lemma IS_eq_filter_mem_dS {n : Nat} (x : List.Vector B n) :
    IS x = Finset.univ.filter (fun z : List.Vector B (n + 1) => x ∈ dS z) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => List.Vector.mem_dS_of_mem_IS x z hz,
    fun hx => List.Vector.mem_IS_of_mem_dS z x hx⟩

/-- **Levenshtein's Uniform Single-Insertion Sphere Size (`∀ n : Nat`):**
Every binary vector `x : List.Vector B n` has `|IS x| = n + 2` single-insertion superwords. -/
theorem IS_card_eq_add_two {n : Nat} (x : List.Vector B n) :
    (IS x).card = n + 2 := by
  rw [IS_eq_filter_mem_dS x, ← sum_A_mat_col_succ n x]
  have h_eq : (∑ z : List.Vector B (n + 1), A_mat (n + 1) (n + 1) z x) =
      ∑ z : List.Vector B (n + 1), (if x ∈ dS z then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp [A_mat]
    rfl
  rw [h_eq]
  simp

/-- **All-`n` Uniform Insertion-Volume & Uncovered-Superword Conservation:**
For any single-deletion-correcting code `C`, its pairwise-disjoint `(n + 2)`-insertion spheres
plus `nerveUncoveredSuperwords C` partition `{0, 1}^(n + 1)` of size `2^(n + 1)`. -/
theorem ins_sum_add_uncoveredSuperwords_card_eq {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n + 2) * C.card + (nerveUncoveredSuperwords C).card = 2 ^ (n + 1) := by
  unfold nerveUncoveredSuperwords
  have hI := (is_OptimalCodeCandidate_iff_disjoint_IS C).mp hC
  have h_pw : (C : Set (List.Vector B n)).PairwiseDisjoint IS := by
    intro x hx y hy hne
    exact hI x hx y hy hne
  have h_bi : (C.biUnion IS).card = (n + 2) * C.card := by
    rw [Finset.card_biUnion h_pw]
    have h_const : ∑ x ∈ C, (IS x).card = ∑ _x ∈ C, (n + 2) :=
      Finset.sum_congr rfl (fun x _ => IS_card_eq_add_two x)
    rw [h_const, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← h_bi]
  have h_disj : Disjoint (C.biUnion IS) (Finset.univ \ C.biUnion IS) :=
    Finset.disjoint_sdiff
  have h_union : C.biUnion IS ∪ (Finset.univ \ C.biUnion IS) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [← Finset.card_union_of_disjoint h_disj, h_union, card_univ_vec_B (n + 1)]

/-- Every length-`(n - 1)` shadow `y` (`0 < n`) has exactly `n + 1` single-insertion parents. -/
theorem shadow_parent_degree_eq {n : Nat} (hn : 0 < n) (y : List.Vector B (n - 1)) :
    (Finset.univ.filter (fun x : List.Vector B n => y ∈ dS x)).card = n + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    let y' : List.Vector B m := y
    have h_eq : Finset.univ.filter (fun x : List.Vector B (m + 1) => y ∈ dS x) = IS y' := by
      ext x
      rw [IS_eq_filter_mem_dS y']
      simp [y']
    rw [h_eq]
    exact IS_card_eq_add_two y'

/-- **Global Bipartite Shadow-Degree Double-Counting Identity (`0 < n`):**
Summing variable deletion-sphere sizes `|dS x|` over `{0, 1}^n` equals `(n + 1) * 2^(n - 1)`. -/
theorem global_shadow_degree_double_count {n : Nat} (hn : 0 < n) :
    (∑ x : List.Vector B n, (dS x).card) = (n + 1) * 2 ^ (n - 1) := by
  have h_lhs : (∑ x : List.Vector B n, (dS x).card) =
      ∑ x : List.Vector B n, ∑ y : List.Vector B (n - 1), (if y ∈ dS x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    simp
  rw [h_lhs, Finset.sum_comm]
  have h_rhs :
      (∑ y : List.Vector B (n - 1),
        ∑ x : List.Vector B n, (if y ∈ dS x then 1 else 0)) =
      ∑ _y : List.Vector B (n - 1), (n + 1) := by
    apply Finset.sum_congr rfl
    intro y _
    have h_f : (∑ x : List.Vector B n, (if y ∈ dS x then 1 else 0)) =
        (Finset.univ.filter (fun x : List.Vector B n => y ∈ dS x)).card := by
      simp
    rw [h_f, shadow_parent_degree_eq hn y]
  rw [h_rhs, Finset.sum_const, card_univ_vec_B (n - 1), smul_eq_mul, Nat.mul_comm]

/-- **All-`n` Pairwise Conflict-Multiplicity Double-Counting Identity:**
For any subset `S ⊆ {0, 1}^n`, the sum of squared shadow degrees across `{0, 1}^(n - 1)`
decomposes into total run volume `∑_{x ∈ S} |dS x|` plus ordered pairwise shadow-overlap
multiplicities `∑_{x ∈ S} ∑_{x' ∈ S.erase x} |dS x ∩ dS x'|`. -/
theorem pairwise_conflict_multiplicity_identity {n : Nat}
    (S : Finset (List.Vector B n)) :
    (∑ y : List.Vector B (n - 1), (S.filter (fun x => y ∈ dS x)).card ^ 2) =
      (∑ x ∈ S, (dS x).card) +
        ∑ x ∈ S, ∑ x' ∈ S.erase x, (dS x ∩ dS x').card := by
  have h_sq : ∀ y : List.Vector B (n - 1),
      (S.filter (fun x => y ∈ dS x)).card ^ 2 =
        ∑ x ∈ S, ∑ x' ∈ S, (if y ∈ dS x ∩ dS x' then 1 else 0) := by
    intro y
    have h_card : (S.filter (fun x => y ∈ dS x)).card ^ 2 =
        ∑ _x ∈ S.filter (fun x => y ∈ dS x),
          ∑ _x' ∈ S.filter (fun x => y ∈ dS x), (1 : Nat) := by
      simp [sq, smul_eq_mul]
    rw [h_card, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : y ∈ dS x
    · rw [if_pos hx, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x' _
      simp [Finset.mem_inter, hx]
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro x' _
      simp [Finset.mem_inter, hx]
  rw [Finset.sum_congr rfl (fun y _ => h_sq y)]
  rw [Finset.sum_comm]
  have h_swap_inner :
      (∑ x ∈ S, ∑ y : List.Vector B (n - 1),
        ∑ x' ∈ S, (if y ∈ dS x ∩ dS x' then 1 else 0)) =
      ∑ x ∈ S, ∑ x' ∈ S, (dS x ∩ dS x').card := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    have h_boole (A : Finset (List.Vector B (n - 1))) :
        (∑ y : List.Vector B (n - 1), (if y ∈ A then 1 else 0)) = A.card := by
      simp
    exact h_boole (dS x ∩ dS x')
  rw [h_swap_inner, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.add_sum_erase S (fun x' => (dS x ∩ dS x').card) hx, Finset.inter_self]

/-- Characterization of `is_OptimalCodeCandidate` by vanishing pairwise conflict multiplicity. -/
theorem optimalCandidate_iff_zero_conflict_multiplicity {n : Nat}
    (C : Finset (List.Vector B n)) :
    is_OptimalCodeCandidate C ↔
      (∑ x ∈ C, ∑ x' ∈ C.erase x, (dS x ∩ dS x').card) = 0 := by
  unfold is_OptimalCodeCandidate
  simp only [Finset.sum_eq_zero_iff, Finset.mem_erase, Finset.card_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]
  constructor
  · intro h x hx x' hx'
    exact h x hx x' hx'.2 hx'.1.symm
  · intro h x hx x' hx' hne
    exact h x hx x' ⟨hne.symm, hx'⟩

/-- **Exact Global Ordered Pairwise Conflict-Multiplicity Sum (`0 < n`):**
Across the entire ambient cube `{0, 1}^n`, ordered distinct pairs `(x, x')` share a total of
`n * (n + 1) * 2 ^ (n - 1)` common single-deletion shadows. -/
theorem global_pairwise_conflict_multiplicity_sum {n : Nat} (hn : 0 < n) :
    (∑ x : List.Vector B n,
      ∑ x' ∈ (Finset.univ : Finset (List.Vector B n)).erase x,
        (dS x ∩ dS x').card) = n * (n + 1) * 2 ^ (n - 1) := by
  have h_id := pairwise_conflict_multiplicity_identity (Finset.univ : Finset (List.Vector B n))
  have h_lhs :
      (∑ y : List.Vector B (n - 1),
        ((Finset.univ : Finset (List.Vector B n)).filter (fun x => y ∈ dS x)).card ^ 2) =
      (n + 1) ^ 2 * 2 ^ (n - 1) := by
    have h_c :
        (∑ y : List.Vector B (n - 1),
          ((Finset.univ : Finset (List.Vector B n)).filter (fun x => y ∈ dS x)).card ^ 2) =
        ∑ _y : List.Vector B (n - 1), (n + 1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [shadow_parent_degree_eq hn y]
    rw [h_c, Finset.sum_const, card_univ_vec_B (n - 1), smul_eq_mul, Nat.mul_comm]
  rw [h_lhs, global_shadow_degree_double_count hn] at h_id
  have h_alg : (n + 1) ^ 2 * 2 ^ (n - 1) =
      (n + 1) * 2 ^ (n - 1) + n * (n + 1) * 2 ^ (n - 1) := by ring
  omega

/-- **Simplicial Nerve 4-Clique (`∂Δ^3 ≃ S^2` Tetrahedron) Packing Bound (`≤ 1`):**
Any 4 codewords with pairwise overlapping deletion spheres (even non-Helly `S^2` tetrahedra
with empty 4-way shadow intersection) intersect any SDECC `C` in at most `1` codeword. -/
theorem conflict_four_clique_card_le_one {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (x₁ x₂ x₃ x₄ : List.Vector B n)
    (h12 : x₁ ≠ x₂ → ¬ Disjoint (dS x₁) (dS x₂))
    (h13 : x₁ ≠ x₃ → ¬ Disjoint (dS x₁) (dS x₃))
    (h14 : x₁ ≠ x₄ → ¬ Disjoint (dS x₁) (dS x₄))
    (h23 : x₂ ≠ x₃ → ¬ Disjoint (dS x₂) (dS x₃))
    (h24 : x₂ ≠ x₄ → ¬ Disjoint (dS x₂) (dS x₄))
    (h34 : x₃ ≠ x₄ → ¬ Disjoint (dS x₃) (dS x₄)) :
    (C ∩ {x₁, x₂, x₃, x₄}).card ≤ 1 := by
  let K : Finset (List.Vector B n) := {x₁, x₂, x₃, x₄}
  have hK : IsConflictClique K := by
    intro u hu v hv hne
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h12 hne
    · exact h13 hne
    · exact h14 hne
    · exact fun hd => h12 hne.symm hd.symm
    · exact absurd rfl hne
    · exact h23 hne
    · exact h24 hne
    · exact fun hd => h13 hne.symm hd.symm
    · exact fun hd => h23 hne.symm hd.symm
    · exact absurd rfl hne
    · exact h34 hne
    · exact fun hd => h14 hne.symm hd.symm
    · exact fun hd => h24 hne.symm hd.symm
    · exact fun hd => h34 hne.symm hd.symm
    · exact absurd rfl hne
  have h_filt : C ∩ K = C.filter (· ∈ K) := by
    ext z
    simp
  rw [h_filt]
  exact conflict_clique_card_filter_le_one C K hC hK

/-- Cyclic successor `i ↦ (i + 1) mod (2k + 1)` on an odd cycle of length `2k + 1`. -/
def oddCycleNext {k : Nat} (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

private def oddCyclePrev {k : Nat} (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨(i.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

private def oddCycleShiftEquiv (k : Nat) : Fin (2 * k + 1) ≃ Fin (2 * k + 1) where
  toFun := oddCycleNext
  invFun := oddCyclePrev
  left_inv i := by
    apply Fin.ext
    dsimp [oddCycleNext, oddCyclePrev]
    rw [Nat.mod_add_mod]
    have h_eq : i.val + 1 + 2 * k = i.val + (2 * k + 1) := by omega
    rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    dsimp [oddCycleNext, oddCyclePrev]
    rw [Nat.mod_add_mod]
    have h_eq : i.val + 2 * k + 1 = i.val + (2 * k + 1) := by omega
    rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- **All-`k` Odd-Cycle Nerve 1-Homology Packing Inequality (`≤ k`):**
Along any odd `(2k + 1)`-cycle of pairwise-conflicting adjacent codewords, at most `k`
positions can belong to any single-deletion-correcting code `C`. -/
theorem conflict_odd_cycle_sum_le {n k : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (cyc : Fin (2 * k + 1) → List.Vector B n)
    (hAdj : ∀ i : Fin (2 * k + 1),
      cyc i ≠ cyc (oddCycleNext i) ∧
        ¬ Disjoint (dS (cyc i)) (dS (cyc (oddCycleNext i)))) :
    (∑ i : Fin (2 * k + 1), (if cyc i ∈ C then 1 else 0)) ≤ k := by
  let f : Fin (2 * k + 1) → Nat := fun i => if cyc i ∈ C then 1 else 0
  have h_edge : ∀ i : Fin (2 * k + 1), f i + f (oddCycleNext i) ≤ 1 := by
    intro i
    dsimp [f]
    by_cases h1 : cyc i ∈ C
    · by_cases h2 : cyc (oddCycleNext i) ∈ C
      · exfalso
        exact (hAdj i).2 (hC (cyc i) h1 (cyc (oddCycleNext i)) h2 (hAdj i).1)
      · simp [h1, h2]
    · by_cases h2 : cyc (oddCycleNext i) ∈ C <;> simp [h1, h2]
  have h_shift : (∑ i : Fin (2 * k + 1), f (oddCycleNext i)) =
      ∑ i : Fin (2 * k + 1), f i :=
    Equiv.sum_comp (oddCycleShiftEquiv k) f
  have h_sum_le :
      (∑ i : Fin (2 * k + 1), f i) + (∑ i : Fin (2 * k + 1), f (oddCycleNext i)) ≤
        2 * k + 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i : Fin (2 * k + 1), (f i + f (oddCycleNext i)))
        ≤ ∑ _i : Fin (2 * k + 1), 1 := Finset.sum_le_sum (fun i _ => h_edge i)
      _ = 2 * k + 1 := by simp
  rw [h_shift] at h_sum_le
  change (∑ i : Fin (2 * k + 1), f i) ≤ k
  omega

/-- Set-cardinality form of `conflict_odd_cycle_sum_le` for an embedded odd `(2k + 1)`-cycle
of length `≥ 3` (`0 < k`). -/
theorem conflict_odd_cycle_card_le {n k : Nat} (hk : 0 < k)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (cyc : Fin (2 * k + 1) ↪ List.Vector B n)
    (hAdj : ∀ i : Fin (2 * k + 1),
      ¬ Disjoint (dS (cyc i)) (dS (cyc (oddCycleNext i)))) :
    (C ∩ (Finset.univ.map cyc)).card ≤ k := by
  have hAdj' : ∀ i : Fin (2 * k + 1),
      cyc i ≠ cyc (oddCycleNext i) ∧
        ¬ Disjoint (dS (cyc i)) (dS (cyc (oddCycleNext i))) := by
    intro i
    refine ⟨?_, hAdj i⟩
    intro h_eq
    have hi_eq : i = oddCycleNext i := cyc.injective h_eq
    have h_val : i.val = (i.val + 1) % (2 * k + 1) := congrArg Fin.val hi_eq
    have h_lt : i.val < 2 * k + 1 := i.isLt
    by_cases h_wrap : i.val + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt h_wrap] at h_val
      omega
    · have h_top : i.val + 1 = 2 * k + 1 := by omega
      rw [h_top, Nat.mod_self] at h_val
      omega
  have h_sum := conflict_odd_cycle_sum_le C hC (fun i => cyc i) hAdj'
  have h_card_eq : (C ∩ (Finset.univ.map cyc)).card =
      ∑ i : Fin (2 * k + 1), (if cyc i ∈ C then 1 else 0) := by
    have h_comm : C ∩ (Finset.univ.map cyc) = (Finset.univ.map cyc).filter (· ∈ C) := by
      ext z
      simp [and_comm]
    rw [h_comm, Finset.card_filter, Finset.sum_map]
  rw [h_card_eq]
  exact h_sum

/-- **All-`k` Odd-Wheel Nerve Cone Inequality:**
If a central `hub` codeword conflicts with every vertex of an odd `(2k + 1)`-cycle `cyc`,
then `k` times the hub indicator plus the cycle indicators cannot exceed `k`. -/
theorem conflict_odd_wheel_sum_le {n k : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (hub : List.Vector B n)
    (cyc : Fin (2 * k + 1) → List.Vector B n)
    (hAdj : ∀ i : Fin (2 * k + 1),
      cyc i ≠ cyc (oddCycleNext i) ∧
        ¬ Disjoint (dS (cyc i)) (dS (cyc (oddCycleNext i))))
    (hHub : ∀ i : Fin (2 * k + 1),
      hub ≠ cyc i ∧ ¬ Disjoint (dS hub) (dS (cyc i))) :
    k * (if hub ∈ C then 1 else 0) +
      (∑ i : Fin (2 * k + 1), (if cyc i ∈ C then 1 else 0)) ≤ k := by
  by_cases h_in : hub ∈ C
  · have h_zero : (∑ i : Fin (2 * k + 1), (if cyc i ∈ C then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : cyc i ∈ C
      · exfalso
        exact (hHub i).2 (hC hub h_in (cyc i) hi (hHub i).1)
      · simp [hi]
    simp [h_in, h_zero]
  · simp only [h_in, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    exact conflict_odd_cycle_sum_le C hC cyc hAdj

