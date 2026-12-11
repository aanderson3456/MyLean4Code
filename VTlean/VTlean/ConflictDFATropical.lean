/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.TropicalProgressiveBellman

/-!
# Adjacent-Transposition Clique Packings & Run-Block Tropical Potentials

This Round-4 Pillar-6 module formalizes two all-`n`, `0-sorry` combinatorial-automaton
upper-bound mechanisms for binary single-deletion-correcting codes (`is_OptimalCodeCandidate C`):

1. **Adjacent-Transposition (`01 ↔ 10`) Twin-Shadow Conflict & Disjoint Clique Packings**:
   Every adjacent-transposition pair `p ++ a :: b :: s` and `p ++ b :: a :: s` (`a ≠ b`) shares
   two distinct single-deletion shadows (`p ++ b :: s` and `p ++ a :: s`), forcing
   `|C ∩ {x, y}| ≤ 1`. Consequently:
   - Any cover of `{0,1}^n` by adjacent-transposition pairs and singletons bounds `C.card` by
     `pairs.card + singletons.card` (`adj_trans_pairs_singletons_cover_bound` and
     `adj_trans_tile_cover_bound`).
   - Any pairwise-disjoint packing `pairs` of adjacent-transposition pairs forces the global
     defect bound `C.card + pairs.card ≤ (Finset.univ : Finset (List.Vector B n)).card`
     (`disjoint_adj_trans_packing_defect_bound`).

2. **Run-Block Min-Plus Tropical Potential Bound (`run_block_tropical_potential_bound`)**:
   Separates prefix positions into run-wall transitions (`isRunWall x k = true`) and run-interior
   continuations (`isRunWall x k = false`), using `delta_P_eq_zero` to annihilate interior shadow
   obligations and checking terminal Bellman gain `1 ≤ Φ n q - Φ 0 q0` purely on states `Q`.
-/

open B List.Vector Finset

section AdjacentTranspositionPacking

variable {n : Nat}

/-- Two binary vectors of length `n` form an adjacent-transposition pair (`01 ↔ 10`) if they
differ by swapping two adjacent distinct bits `a ≠ b` at some prefix `p` and suffix `s`. -/
def IsAdjTransPair (x y : List.Vector B n) : Prop :=
  ∃ (p s : List B) (a b : B),
    a ≠ b ∧ x.val = p ++ a :: b :: s ∧ y.val = p ++ b :: a :: s

lemma IsAdjTransPair.symm {x y : List.Vector B n} (h : IsAdjTransPair x y) :
    IsAdjTransPair y x := by
  rcases h with ⟨p, s, a, b, hab, hx, hy⟩
  exact ⟨p, s, b, a, hab.symm, hy, hx⟩

lemma IsAdjTransPair.ne {x y : List.Vector B n} (h : IsAdjTransPair x y) :
    x ≠ y := by
  rcases h with ⟨p, s, a, b, hab, hx, hy⟩
  intro hxy
  have hval : x.val = y.val := congrArg Subtype.val hxy
  rw [hx, hy] at hval
  have htail : a :: b :: s = b :: a :: s := List.append_cancel_left hval
  exact hab (List.cons.inj htail).1

private lemma list_sDel_two_zero (a b : B) (s : List B) :
    List.sDel (a :: b :: s) 0 = b :: s :=
  rfl

private lemma list_sDel_two_one (a b : B) (s : List B) :
    List.sDel (a :: b :: s) 1 = a :: s := by
  cases s <;> rfl

private lemma list_sDel_adjTrans_first (p s : List B) (a b : B) :
    List.sDel (p ++ a :: b :: s) p.length = p ++ b :: s := by
  rw [List.sDel_append_of_ge (p ++ a :: b :: s |> fun _ => p) (a :: b :: s) p.length
    (Nat.le_refl p.length) (List.cons_ne_nil a (b :: s))]
  rw [Nat.sub_self, list_sDel_two_zero]

private lemma list_sDel_adjTrans_second (p s : List B) (a b : B) :
    List.sDel (p ++ a :: b :: s) (p.length + 1) = p ++ a :: s := by
  rw [List.sDel_append_of_ge p (a :: b :: s) (p.length + 1)
    (Nat.le_succ p.length) (List.cons_ne_nil a (b :: s))]
  have hsub : p.length + 1 - p.length = 1 := by omega
  rw [hsub, list_sDel_two_one]

/-- Every adjacent-transposition pair `(p ++ ab ++ s, p ++ ba ++ s)` shares at least two distinct
deletion shadows (`p ++ b ++ s` and `p ++ a ++ s`) in `dS x ∩ dS y`. -/
theorem adjTrans_two_shared_shadows {x y : List.Vector B n} (h : IsAdjTransPair x y) :
    2 ≤ (dS x ∩ dS y).card := by
  rcases h with ⟨p, s, a, b, hab, hx, hy⟩
  have hlen : p.length + 2 + s.length = n := by
    have hxlen : x.val.length = n := x.property
    rw [hx, List.length_append] at hxlen
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hxlen
  have hi0 : p.length ≤ n - 1 := by omega
  have hi1 : p.length + 1 ≤ n - 1 := by omega
  let d1 : List.Vector B (n - 1) := sDel x p.length
  let d2 : List.Vector B (n - 1) := sDel x (p.length + 1)
  have hd1_val : d1.val = p ++ b :: s := by
    change List.sDel x.val p.length = p ++ b :: s
    rw [hx]
    exact list_sDel_adjTrans_first p s a b
  have hd2_val : d2.val = p ++ a :: s := by
    change List.sDel x.val (p.length + 1) = p ++ a :: s
    rw [hx]
    exact list_sDel_adjTrans_second p s a b
  have hd1_y : d1 = sDel y (p.length + 1) := by
    apply Subtype.ext
    rw [hd1_val]
    change p ++ b :: s = List.sDel y.val (p.length + 1)
    rw [hy]
    exact (list_sDel_adjTrans_second p s b a).symm
  have hd2_y : d2 = sDel y p.length := by
    apply Subtype.ext
    rw [hd2_val]
    change p ++ a :: s = List.sDel y.val p.length
    rw [hy]
    exact (list_sDel_adjTrans_first p s b a).symm
  have hd1_mem : d1 ∈ dS x ∩ dS y := by
    rw [Finset.mem_inter, mem_dS, mem_dS]
    exact ⟨⟨p.length, hi0, rfl⟩, ⟨p.length + 1, hi1, hd1_y⟩⟩
  have hd2_mem : d2 ∈ dS x ∩ dS y := by
    rw [Finset.mem_inter, mem_dS, mem_dS]
    exact ⟨⟨p.length + 1, hi1, rfl⟩, ⟨p.length, hi0, hd2_y⟩⟩
  have hd_ne : d1 ≠ d2 := by
    intro heq
    have hv : d1.val = d2.val := congrArg Subtype.val heq
    rw [hd1_val, hd2_val] at hv
    have htail : b :: s = a :: s := List.append_cancel_left hv
    exact hab (List.cons.inj htail).1.symm
  have hsub : ({d1, d2} : Finset (List.Vector B (n - 1))) ⊆ dS x ∩ dS y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hd1_mem
    · exact hd2_mem
  have hpair_card : ({d1, d2} : Finset (List.Vector B (n - 1))).card = 2 :=
    Finset.card_pair hd_ne
  calc
    2 = ({d1, d2} : Finset (List.Vector B (n - 1))).card := hpair_card.symm
    _ ≤ (dS x ∩ dS y).card := Finset.card_le_card hsub

/-- Adjacent-transposition pairs always have overlapping deletion spheres. -/
theorem adjTrans_not_disjoint_dS {x y : List.Vector B n} (h : IsAdjTransPair x y) :
    ¬ Disjoint (dS x) (dS y) := by
  intro hdisj
  have htwo := adjTrans_two_shared_shadows h
  rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
  rw [hdisj, Finset.card_empty] at htwo
  omega

/-- Any single-deletion-correcting code contains at most one member of an adjacent-transposition
pair `{x, y}`. -/
lemma code_inter_adjTransPair_card_le_one (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) {x y : List.Vector B n} (h : IsAdjTransPair x y) :
    (C ∩ ({x, y} : Finset (List.Vector B n))).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro u v hu hv
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hv
  by_contra huv
  have hdisj : Disjoint (dS u) (dS v) := hC u hu.1 v hv.1 huv
  rcases hu.2 with rfl | rfl <;> rcases hv.2 with rfl | rfl
  · exact huv rfl
  · exact adjTrans_not_disjoint_dS h hdisj
  · exact adjTrans_not_disjoint_dS h.symm hdisj
  · exact huv rfl

/-- Elementary tile in an adjacent-transposition + singleton cover of `{0,1}^n`. -/
inductive AdjTransTile (n : Nat)
  | singleton (x : List.Vector B n) : AdjTransTile n
  | adjPair (x y : List.Vector B n) : AdjTransTile n
  deriving DecidableEq

/-- Underlying vertex set `{x}` or `{x, y}` covered by an `AdjTransTile`. -/
def AdjTransTile.support : AdjTransTile n → Finset (List.Vector B n)
  | .singleton x => {x}
  | .adjPair x y => {x, y}

/-- Structural validity of an `AdjTransTile`: pairs must be genuine `01 ↔ 10` transpositions. -/
def AdjTransTile.Valid : AdjTransTile n → Prop
  | .singleton _ => True
  | .adjPair x y => IsAdjTransPair x y

lemma AdjTransTile.code_inter_card_le_one (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (t : AdjTransTile n) (ht : t.Valid) :
    (C ∩ t.support).card ≤ 1 := by
  cases t with
  | singleton x =>
    calc
      (C ∩ {x}).card ≤ ({x} : Finset (List.Vector B n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ = 1 := Finset.card_singleton x
  | adjPair x y =>
    exact code_inter_adjTransPair_card_le_one C hC ht

/-- **All-`n` Tile-Cover Upper Bound**: Any finite collection of valid adjacent-transposition
pairs and singletons covering `{0,1}^n` directly upper-bounds `C.card` for every `C`. -/
theorem adj_trans_tile_cover_bound (tiles : Finset (AdjTransTile n))
    (h_valid : ∀ t ∈ tiles, t.Valid)
    (h_cover : ∀ x : List.Vector B n, ∃ t ∈ tiles, x ∈ t.support)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ tiles.card := by
  have hsub : C ⊆ tiles.biUnion (fun t => C ∩ t.support) := by
    intro x hxC
    rcases h_cover x with ⟨t, ht, hxt⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_inter.mpr ⟨hxC, hxt⟩⟩
  calc
    C.card ≤ (tiles.biUnion (fun t => C ∩ t.support)).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ tiles, (C ∩ t.support).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ tiles, 1 :=
      Finset.sum_le_sum (fun t ht => t.code_inter_card_le_one C hC (h_valid t ht))
    _ = tiles.card := by simp

/-- **All-`n` Disjoint Pairs + Singletons Partition Bound**: Any cover of `{0,1}^n` by
adjacent-transposition pair-cliques `pairs` and residual `singletons` directly bounds
`C.card ≤ pairs.card + singletons.card` for every single-deletion-correcting code `C`. -/
theorem adj_trans_pairs_singletons_cover_bound
    (pairs : Finset (Finset (List.Vector B n)))
    (singletons : Finset (List.Vector B n))
    (h_pairs : ∀ e ∈ pairs, ∃ x y : List.Vector B n, IsAdjTransPair x y ∧ e = {x, y})
    (h_cover : (Finset.univ : Finset (List.Vector B n)) ⊆ pairs.biUnion id ∪ singletons)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ pairs.card + singletons.card := by
  have hC_sub : C ⊆ (pairs.biUnion (fun e => C ∩ e)) ∪ (C ∩ singletons) := by
    intro x hxC
    have hxU : x ∈ pairs.biUnion id ∪ singletons := h_cover (Finset.mem_univ x)
    rcases Finset.mem_union.mp hxU with hxP | hxS
    · rcases Finset.mem_biUnion.mp hxP with ⟨e, he, hxe⟩
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_inter.mpr ⟨hxC, hxe⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxC, hxS⟩)
  have h_pair_part : (pairs.biUnion (fun e => C ∩ e)).card ≤ pairs.card := by
    calc
      (pairs.biUnion (fun e => C ∩ e)).card ≤ ∑ e ∈ pairs, (C ∩ e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ pairs, 1 := by
        apply Finset.sum_le_sum
        intro e he
        rcases h_pairs e he with ⟨x, y, hxy, rfl⟩
        exact code_inter_adjTransPair_card_le_one C hC hxy
      _ = pairs.card := by simp
  have h_sing_part : (C ∩ singletons).card ≤ singletons.card :=
    Finset.card_le_card Finset.inter_subset_right
  calc
    C.card ≤ ((pairs.biUnion (fun e => C ∩ e)) ∪ (C ∩ singletons)).card :=
      Finset.card_le_card hC_sub
    _ ≤ (pairs.biUnion (fun e => C ∩ e)).card + (C ∩ singletons).card :=
      Finset.card_union_le _ _
    _ ≤ pairs.card + singletons.card := Nat.add_le_add h_pair_part h_sing_part

/-- **All-`n` Pairwise-Disjoint Adjacent-Transposition Packing Defect Bound**: Every
pairwise-disjoint family `pairs` of adjacent-transposition 2-cliques forces at least `pairs.card`
excluded strings, yielding `C.card + pairs.card ≤ 2^n`. -/
theorem disjoint_adj_trans_packing_defect_bound
    (pairs : Finset (Finset (List.Vector B n)))
    (h_pairs : ∀ e ∈ pairs, ∃ x y : List.Vector B n, IsAdjTransPair x y ∧ e = {x, y})
    (h_disj : (pairs : Set (Finset (List.Vector B n))).PairwiseDisjoint id)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card + pairs.card ≤ (Finset.univ : Finset (List.Vector B n)).card := by
  let singletons : Finset (List.Vector B n) := Finset.univ \ pairs.biUnion id
  have h_cover : (Finset.univ : Finset (List.Vector B n)) ⊆ pairs.biUnion id ∪ singletons := by
    intro x hx
    by_cases hxp : x ∈ pairs.biUnion id
    · exact Finset.mem_union_left _ hxp
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxp⟩)
  have h_bound := adj_trans_pairs_singletons_cover_bound pairs singletons h_pairs h_cover C hC
  have h_biUnion_card : (pairs.biUnion id).card = 2 * pairs.card := by
    rw [Finset.card_biUnion h_disj]
    have h_two : ∀ e ∈ pairs, (id e).card = 2 := by
      intro e he
      rcases h_pairs e he with ⟨x, y, hxy, rfl⟩
      exact Finset.card_pair hxy.ne
    rw [Finset.sum_congr rfl h_two, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h_sub_univ : pairs.biUnion id ⊆ Finset.univ := Finset.subset_univ _
  have h_sing_card :
      singletons.card + (pairs.biUnion id).card =
        (Finset.univ : Finset (List.Vector B n)).card :=
    Finset.card_sdiff_add_card_eq_card h_sub_univ
  rw [h_biUnion_card] at h_sing_card
  omega

end AdjacentTranspositionPacking

section RunBlockTropicalPotential

variable {n : Nat} {Q : Type*}

/-- Boolean predicate marking whether coordinate `k` initiates a new run block (`k = 0` or
`x[k] ≠ x[k - 1]`). Inside a contiguous run (`isRunWall x k = false`), no new deletion shadow
is emitted by `Progressive.cumulativeDels`. -/
def isRunWall (x : List.Vector B n) (k : Nat) : Bool :=
  (k == 0) || (x.val.getD k B.O != x.val.getD (k - 1) B.O)

/-- Inside any contiguous run block (`isRunWall x k = false`, `k < n`), the progressive deletion
potential increment `P x (k + 1) u - P x k u` vanishes identically. -/
lemma delta_P_eq_zero_of_not_isRunWall (x : List.Vector B n) (k : Nat) (hk : k < n)
    (h_wall : isRunWall x k = false) (u : List.Vector B (n - 1) → Rat) :
    P x (k + 1) u - P x k u = 0 := by
  unfold isRunWall at h_wall
  rw [Bool.or_eq_false_iff] at h_wall
  rcases h_wall with ⟨hk0, hneq⟩
  cases k with
  | zero =>
    simp at hk0
  | succ k' =>
    have h_eq : x.val.getD (k' + 1) B.O = x.val.getD k' B.O := by
      have h_bne : x.val.getD (k' + 1) B.O = x.val.getD (k' + 1 - 1) B.O :=
        bne_eq_false_iff_eq.mp hneq
      simpa [Nat.add_sub_cancel] using h_bne
    exact delta_P_eq_zero x k' hk h_eq u

/-- **All-`n` Run-Block Min-Plus Tropical Potential Bound**: If a stage-indexed automaton potential
`Φ : Nat → Q → Rat` satisfies:
1. non-increasing potential (`Φ (k + 1) q' ≤ Φ k q`) on every run-interior step
   (`isRunWall x k = false`),
2. run-wall minorization (`Φ (k + 1) q' - Φ k q ≤ P x (k + 1) u - P x k u`) solely at run starts
   (`isRunWall x k = true`), and
3. state-level terminal gain `1 ≤ Φ n q - Φ 0 q0` across reachable states `q : Q`,
then `(C.card : Rat) ≤ ∑ y, u y` holds for every single-deletion-correcting code `C`. -/
theorem run_block_tropical_potential_bound (hn : 0 < n) (step : Q → B → Q) (q0 : Q)
    (u : List.Vector B (n - 1) → Rat) (Φ : Nat → Q → Rat)
    (hu_nonneg : ∀ y : List.Vector B (n - 1), 0 ≤ u y)
    (h_interior : ∀ x : List.Vector B n, ∀ k < n, isRunWall x k = false →
      Φ (k + 1) (runState step q0 x (k + 1)) ≤ Φ k (runState step q0 x k))
    (h_wall : ∀ x : List.Vector B n, ∀ k < n, isRunWall x k = true →
      Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k) ≤
        P x (k + 1) u - P x k u)
    (h_term_state : ∀ q : Q, 1 ≤ Φ n q - Φ 0 q0)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u y := by
  refine tropical_bellman_cover_bound hn step q0 u Φ hu_nonneg ?_ ?_ C hC
  · intro x k hk
    cases h_rw : isRunWall x k
    · have h_le := h_interior x k hk h_rw
      have h_zero := delta_P_eq_zero_of_not_isRunWall x k hk h_rw u
      linarith
    · exact h_wall x k hk h_rw
  · intro x
    exact h_term_state (runState step q0 x n)

end RunBlockTropicalPotential
