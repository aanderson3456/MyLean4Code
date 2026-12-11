/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import VTlean.B
import VTlean.InsDel
import VTlean.DelCode
import VTlean.VTCode
import VTlean.FractalSlice
-- import VTlean.MixedChecksum
import VTlean.Networkx
import VTlean.PerfectUpperBridge
import VTlean.RootDualCertificates
import VTlean.C2Canonical
import VTlean.PrefixShadowClosure
import VTlean.WalshIsingConservation
import VTlean.KleinianD2Theta
import VTlean.TropicalProgressiveBellman
import VTlean.KulkarniKiyavash
import VTlean.EigenFantasyBridge
import VTlean.WalshMomentHierarchy
import VTlean.ConflictDFATropical
import VTlean.EigenRound4Wormholes
import VTlean.AlbertNoK2Prefix
import VTlean.SubwordLaplacianNerve
import VTlean.D2OrbitQuotient
import VTlean.KernelNullspaceBridge
import VTlean.C2ReverseObstruction
import VTlean.RootDualN9
import VTlean.VT0CosetExtremality
import VTlean.ThickRunStratumBounds
import VTlean.SuperShadowKempeInflation
import VTlean.ExactRunCountBinomial
import VTlean.LevenshteinAsymptoticOptimality
import VTlean.InductiveSliceStepBounds
import VTlean.DegreeOneNoGoAndCliqueDual
import VTlean.KulkarniKiyavashClosedForm
import VTlean.EigenRound5Wormholes
import VTlean.DyadicHammingEquidistribution
import VTlean.AllStrataThickRunBounds
import VTlean.KempeComponentDecomposition
import VTlean.SuperwordNonHellyCliques
import VTlean.QuantitativeAsymptoticRate
import VTlean.LevenshteinInsertionEquivalence
import VTlean.CliqueNoGoN9AndPackingCuts
import VTlean.SecondOrderHarmonicBound
import VTlean.EigenRound6Wormholes


open B List.Vector Finset

/-!
# Dream.lean: The Absolute Optimality of VT Codes

This file contains formalized conjecture statements toward proving the absolute
optimality of the Varshamov-Tenengolts (VT) codes for single-deletion correction.

## The Sloane Hypergraph
The "Sloane Hypergraph" models the deletion channel.
- The **vertices** are all binary strings of length n-1.
- The **hyperedges** are the deletion spheres `dS x` for each string `x` of length n.
- A **single-deletion correcting code** is a set of mutually disjoint hyperedges (a matching).

The ultimate dream is to prove that VT_0 forms the maximum possible matching.
-/

variable {n : Nat}





lemma mod_helper {A m : Nat} (hm : 0 < m) : (A + m - A % m) % m = 0 := by {
  have h_div : A = m * (A / m) + A % m := (Nat.div_add_mod A m).symm
  nth_rewrite 1 [h_div]
  have h_rw : m * (A / m) + A % m + m - A % m = m * (A / m) + m := by omega
  rw [h_rw]
  have h_mul : m * (A / m) + m = m * (A / m + 1) := by ring
  rw [h_mul]
  exact Nat.mul_mod_right m _
}

lemma sub_mod_add_moment_helper {A a m : Nat} (hm : 0 < m) :
  (A + (a + (m - A % m) % m)) % m = a % m := by {
  have h1 : (a + (m - A % m) % m) % m = (a + (m - A % m)) % m := by {
    rw [Nat.add_mod, Nat.mod_mod, ←Nat.add_mod]}
  have h2 : (A + (a + (m - A % m) % m)) % m = (A + (a + (m - A % m))) % m := by {
    rw [Nat.add_mod, h1, ←Nat.add_mod]}
  rw [h2]
  have h_lt : A % m < m := Nat.mod_lt A hm
  have h3 : A + (a + (m - A % m)) = a + (A + m - A % m) := by omega
  rw [h3, Nat.add_mod, mod_helper hm, Nat.add_zero, Nat.mod_mod]
}

lemma sub_mod_add_moment_eq_a_mod (m a : Nat) (hm : 0 < m) (X : List B) :
  (List.moment X + List.sub_mod m a X) % m = a % m := by
  unfold List.sub_mod
  cases Decidable.em (List.moment X < a) with
  | inl hlt =>
    rw [if_pos hlt]
    rw [Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  | inr hnlt =>
    rw [if_neg hnlt]
    have h_sub : List.moment X = List.moment X - a + a := by
      exact (Nat.sub_add_cancel (Nat.ge_of_not_lt hnlt)).symm
    nth_rewrite 1 [h_sub]
    rw [Nat.add_assoc]
    exact sub_mod_add_moment_helper hm

lemma sub_mod_lt (m a : Nat) (X : List B) (hm : 0 < m) : List.sub_mod m a X < m := by {
  unfold List.sub_mod
  cases Decidable.em (List.moment X < a) with
  | inl hlt =>
    rw [if_pos hlt]
    exact Nat.mod_lt _ hm
  | inr hnlt =>
    rw [if_neg hnlt]
    exact Nat.mod_lt _ hm
}

lemma max_num_RIs_le_length (X : List B) (i : Nat) : List.max_num_RIs X i ≤ List.length X := by {
  induction X generalizing i with
  | nil =>
    unfold List.max_num_RIs
    exact Nat.le_refl _
  | cons x xs ih =>
    unfold List.max_num_RIs
    have h_len : List.length (x :: xs) = List.length xs + 1 := rfl
    cases x
    · split
      · have h := ih i; omega
      · have h := ih i; omega
    · split
      · have h := ih i; omega
      · have h := ih i; omega
}

lemma min_num_LOs_le_length (X : List B) (i : Nat) : List.min_num_LOs X i ≤ List.length X := by {
  induction X generalizing i with
  | nil =>
    unfold List.min_num_LOs
    exact Nat.zero_le _
  | cons x xs ih =>
    have h_len : List.length (x :: xs) = List.length xs + 1 := rfl
    cases x
    · cases i with
      | zero => exact Nat.zero_le _
      | succ n =>
        unfold List.min_num_LOs
        have h := ih n
        omega
    · cases i with
      | zero => exact Nat.zero_le _
      | succ n =>
        unfold List.min_num_LOs
        have h := ih (n + 1)
        omega
}

lemma decoding_alg_is_insertion (n a : Nat) (y : List.Vector B (n - 1)) (hn : 0 < n) :
  y ∈ dS (decoding_alg n a y) := by {
  unfold decoding_alg
  rw [mem_dS]
  cases Decidable.em (List.length y.val = n) with
  | inl hlen =>
    have h_len : List.length y.val = n - 1 := y.property
    omega
  | inr hnlen =>
    cases Decidable.em (List.sub_mod (n + 1) a y.val ≤ List.num_Is y.val) with
    | inl hle =>
      use List.max_num_RIs y.val (List.sub_mod (n + 1) a y.val)
      constructor
      · have h_bound := max_num_RIs_le_length y.val (List.sub_mod (n + 1) a y.val)
        have h_len : List.length y.val = n - 1 := y.property
        omega
      · apply Subtype.ext
        change y.val = List.sDel (List.decoding_alg n a y.val) _
        unfold List.decoding_alg
        rw [if_neg hnlen, if_pos hle]
        exact (List.sDel_sIns_id _ _ _).symm
    | inr hnle =>
      use List.min_num_LOs y.val (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1)
      constructor
      · have h_bound :=
          min_num_LOs_le_length y.val (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1)
        have h_len : List.length y.val = n - 1 := y.property
        omega
      · apply Subtype.ext
        change y.val = List.sDel (List.decoding_alg n a y.val) _
        unfold List.decoding_alg
        rw [if_neg hnlen, if_neg hnle]
        exact (List.sDel_sIns_id _ _ _).symm
}


lemma moment_decoding_alg (n a : Nat) (y : List.Vector B (n - 1)) (hn : 0 < n) :
  moment (decoding_alg n a y) % (n + 1) = a % (n + 1) := by {
  unfold decoding_alg moment
  change List.moment (List.decoding_alg n a y.val) % (n + 1) = a % (n + 1)
  unfold List.decoding_alg
  cases Decidable.em (List.length y.val = n) with
  | inl hlen =>
    have h_len : List.length y.val = n - 1 := y.property
    omega
  | inr hnlen =>
    rw [if_neg hnlen]
    cases Decidable.em (List.sub_mod (n + 1) a y.val ≤ List.num_Is y.val) with
    | inl hle =>
      rw [if_pos hle]
      rw [List.moment_sIns_zero]
      rw [List.num_RIs_max_num_RIs y.val _ hle]
      apply sub_mod_add_moment_eq_a_mod (n + 1) a (by omega)
    | inr hnle =>
      rw [if_neg hnle]
      rw [List.moment_sIns_one]
      have h_bound :
          List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1 ≤ List.num_Os y.val := by {
        have h_sub_mod := sub_mod_lt (n + 1) a y.val (by omega)
        have h_num_Os : List.num_Os y.val = n - 1 - List.num_Is y.val := by {
          have h1 : List.num_Os y.val + List.num_Is y.val = List.length y.val :=
            List.num_Os_add_num_Is y.val
          have h2 : List.length y.val = n - 1 := y.property
          omega }
        omega }
      rw [List.num_LOs_min_num_LOs y.val _ h_bound]
      have h_eq :
          List.moment y.val + (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1) +
            List.num_Is y.val + 1 =
          List.moment y.val + List.sub_mod (n + 1) a y.val := by {
        have h_gt : List.num_Is y.val < List.sub_mod (n + 1) a y.val := Nat.lt_of_not_ge hnle
        omega }
      rw [h_eq]
      apply sub_mod_add_moment_eq_a_mod (n + 1) a (by omega)
}

/-- Conjecture 1: The VT codes perfectly partition the hypergraph vertices.
Every string of length n-1 is the deletion of exactly one word in VT_a.
Thus, VT_a forms a *perfect hypergraph matching* covering all 2^{n-1} vertices. -/
theorem vt_perfect_partition (a : Nat) (hn : 0 < n) :
  (Finset.VTCode n a).biUnion dS = (Finset.univ : Finset (List.Vector B (n - 1))) := by {
  apply Finset.Subset.antisymm
  · exact Finset.subset_univ _
  · intro y _
    rw [Finset.mem_biUnion]
    use decoding_alg n a y
    constructor
    · rw [Finset.mem_VTCode]
      exact moment_decoding_alg n a y hn
    · exact decoding_alg_is_insertion n a y hn
}

lemma card_vector_B_eq (m : Nat) : Fintype.card (List.Vector B m) = 2^m := by {
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  have h2 : Fintype.card (Fin m → B) = Fintype.card B ^ Fintype.card (Fin m) := Fintype.card_fun
  have h3 : Fintype.card B = 2 := B.card_B
  have h4 : Fintype.card (Fin m) = m := Fintype.card_fin m
  rw [h1, h2, h3, h4]
}

/-- Conjecture 2: The Canonical Volume Constraint.
Because the hyperedges are disjoint, the sum of their sizes (the number of runs r(x))
is strictly bounded by the total number of vertices in the hypergraph. -/
theorem volume_constraint (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
  ∑ x ∈ C, (dS x).card ≤ 2^(n - 1) := by {
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by {
    intro x hx y hy hne
    exact hC x hx y hy hne}
  have h_sum := Finset.card_biUnion h_disj
  rw [← h_sum]
  have h_sub : C.biUnion dS ⊆ (Finset.univ : Finset (List.Vector B (n - 1))) := Finset.subset_univ _
  have h_le := Finset.card_le_card h_sub
  have h_card := card_vector_B_eq (n - 1)
  have h_univ_card :
      (Finset.univ : Finset (List.Vector B (n - 1))).card =
        Fintype.card (List.Vector B (n - 1)) := Finset.card_univ
  rw [h_univ_card, h_card] at h_le
  exact h_le
}

/-- Conjecture 3: Run-Length Lexicographic Domination.
To maximize the number of words |C| within the volume constraint, a code must pack
hyperedges of small size (words with few runs). We conjecture that VT_0 packs the
absolute topological maximum number of small-run words possible. -/
def num_words_with_runs (C : Finset (List.Vector B n)) (r : Nat) : Nat :=
  (C.filter (fun x => (dS x).card = r)).card

def counterexample_C : Finset (List.Vector B 5) :=
  { ⟨[B.O, B.O, B.O, B.O, B.O], rfl⟩,
    ⟨[B.O, B.O, B.O, B.I, B.I], rfl⟩,
    ⟨[B.O, B.I, B.I, B.O, B.I], rfl⟩,
    ⟨[B.I, B.O, B.O, B.I, B.O], rfl⟩,
    ⟨[B.I, B.I, B.I, B.O, B.O], rfl⟩,
    ⟨[B.I, B.I, B.I, B.I, B.I], rfl⟩ }

theorem run_length_domination_false :
  ¬ (∀ {n : Nat} (C : Finset (List.Vector B n)) (_hC : is_OptimalCodeCandidate C) (r : Nat),
    ∑ i ∈ Finset.Icc 1 r, num_words_with_runs C i ≤
      ∑ i ∈ Finset.Icc 1 r, num_words_with_runs (Finset.VTCode n 0) i) := by {
  intro h
  have h_spec := h counterexample_C (by decide) 1
  revert h_spec
  decide
}

/-- Predicate form of Conjecture 4 (THE BIG DREAM — Absolute Optimality at length `n`):
no single-deletion-correcting code of length `n` exceeds the cardinality of `VT_0(n)`. -/
def AbsoluteOptimalityDream (n : Nat) : Prop :=
  ∀ C : Finset (List.Vector B n), is_OptimalCodeCandidate C →
    C.card ≤ (Finset.VTCode n 0).card

/-- Predicate form of Conjecture 5 (VT Optimality among Perfect Codes at length `n`),
using the canonical `is_PerfectCodeCandidate` imported from `VTlean.Progressive`. -/
def PerfectCodeOptimality (n : Nat) : Prop :=
  ∀ C : Finset (List.Vector B n), is_PerfectCodeCandidate C →
    C.card ≤ (Finset.VTCode n 0).card

/-- Unconditional formal proof of `AbsoluteOptimalityDream` for all block lengths `n ≤ 8`,
discharged via pure-kernel `Nat` LP-dual and non-Helly `QSTAB(7)` certificates
in `VTlean.RootDualCertificates` (covering the entire sporadic Kempe window `n ∈ {4,5,6,7}`). -/
theorem dream_optimal_up_to_8 (hn : n ≤ 8)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_up_to_8 hn C hC

/-- Unconditional formal proof of `AbsoluteOptimalityDream` for all block lengths `n ≤ 9`,
extending `dream_optimal_up_to_8` across `n = 9` (`|VT_0(9)| = 52`) via the Kleinian
`D_2`-quotient 81-node `Nat` LP+clique certificate tree in `VTlean.RootDualN9`. -/
theorem dream_optimal_up_to_9 (hn : n ≤ 9)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_up_to_9 hn C hC

/-- Perfect-code `VT_0(n)` optimality assuming only the one-sided `PerfectUpperBridge n`
hypothesis from `VTlean.PerfectUpperBridge`. -/
theorem perfect_code_optimality_of_upper_bridge (hUpper : PerfectUpperBridge n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  vt0_is_optimal_perfect_of_upper hUpper C hC

/-- Perfect-code `VT_0(n)` optimality assuming `PerfectSizeBridge n`
(via `PerfectSizeBridge_imp_PerfectUpperBridge`, zero `sorry`). -/
theorem perfect_code_optimality (hBridge : PerfectSizeBridge n)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  perfect_code_optimality_of_upper_bridge
    (PerfectSizeBridge_imp_PerfectUpperBridge hBridge) C hC

/-- Unconditional perfect-code optimality for all block lengths `n ≤ 8`. -/
theorem perfect_code_optimality_up_to_8 (hn : n ≤ 8)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  dream_optimal_up_to_8 hn C hC.1

/-- Unconditional perfect-code optimality for all block lengths `n ≤ 9`. -/
theorem perfect_code_optimality_up_to_9 (hn : n ≤ 9)
    (C : Finset (List.Vector B n)) (hC : is_PerfectCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  dream_optimal_up_to_9 hn C hC.1

/-- Split-Regime Master Closure Theorem (`Highway 1` upgraded across the `n ≤ 9` shield):
- For `n ≤ 9` (including all sporadic non-VT exact-cover and Kempe-island dimensions
  `n ∈ {4, 5, 6, 7}` plus `n = 8, 9`), `VT_0(n)` optimality holds **unconditionally** via
  `dream_optimal_up_to_9`.
- For `10 ≤ n`, combining `AsymptoticReverseC2Completion n` (`VTlean.C2Canonical`) with
  `PerfectUpperBridge n` (`VTlean.PerfectUpperBridge`) yields `C.card ≤ |VT_0(n)|`. -/
theorem absolute_optimality_split_regime
    (hRev : 10 ≤ n → AsymptoticReverseC2Completion n)
    (hUpper : 10 ≤ n → PerfectUpperBridge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  by_cases hn : n ≤ 9
  · exact dream_optimal_up_to_9 hn C hC
  · have hn10 : 10 ≤ n := by omega
    have hn8 : 8 ≤ n := by omega
    exact asymptotic_reverse_c2_card_le_vt0 hn8 (hRev hn10)
      (perfect_code_optimality_of_upper_bridge (hUpper hn10)) C hC

/-- Wormhole `W10` Trans-Horizon Closure (`VTlean.EigenRound4Wormholes`) instantiated with
our unconditional `n ≤ 9` shield `dream_optimal_up_to_9`. -/
theorem absolute_optimality_wormhole_W10
    (hKempe10 : VTlean.EigenRound4Wormholes.InteriorReverseKempeClosure n)
    (hMaj10 : 10 ≤ n → VTlean.EigenRound4Wormholes.FreeSignRowMajorantBridge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  VTlean.EigenRound4Wormholes.wormhole_W10_trans_horizon_n10_master_closure
    (fun hn9 C' hC' => dream_optimal_up_to_9 hn9 C' hC') hKempe10 hMaj10 C hC

/-- Round-4 Reduced-Gate Master Theorem (Row-Span Equality Dual Variant):
combines unconditional `n ≤ 9` optimality (`dream_optimal_up_to_9`) with `10 ≤ n`
`InteriorReverseKempeClosure n` (`VTlean.C2ReverseObstruction`) and
`ConstantPotentialInRowSpan n` (`VTlean.KernelNullspaceBridge`). -/
theorem absolute_optimality_round4_row_span
    (hKempe : 10 ≤ n → InteriorReverseKempeClosure n)
    (hRow : 10 ≤ n → ConstantPotentialInRowSpan n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_split_regime
    (fun hn10 => interior_reverse_kempe_imp_asymptotic_completion (hKempe hn10))
    (fun hn10 => ConstantPotentialInRowSpan_imp_PerfectUpperBridge (hRow hn10))
    C hC

/-- Round-4 Reduced-Gate Master Theorem (Exact-Cover Nullspace Charge Variant):
combines unconditional `n ≤ 9` optimality (`dream_optimal_up_to_9`) with `10 ≤ n`
`InteriorReverseKempeClosure n` and `NonposKernelCharge n` (`VTlean.KernelNullspaceBridge`). -/
theorem absolute_optimality_round4_kernel_charge
    (hKempe : 10 ≤ n → InteriorReverseKempeClosure n)
    (hCharge : 10 ≤ n → NonposKernelCharge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_split_regime
    (fun hn10 => interior_reverse_kempe_imp_asymptotic_completion (hKempe hn10))
    (fun hn10 => NonposKernelCharge_iff_PerfectUpperBridge.mp (hCharge hn10))
    C hC

/-- Round-4 Reduced-Gate Master Closure Theorem (`10 ≤ n` Super-Harmonic Free-Sign Dual):
preserved for historical completeness; superseded in Round 5 by `absolute_optimality_round5`
after `not_subVT0RowPotential_seven` exposed the degree-1 fractional exact-cover glass ceiling. -/
theorem absolute_optimality_round4
    (hKempe : 10 ≤ n → InteriorReverseKempeClosure n)
    (hPotential : 10 ≤ n → SubVT0RowPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_split_regime
    (fun hn10 => interior_reverse_kempe_imp_asymptotic_completion (hKempe hn10))
    (fun hn10 => SubVT0RowPotential_imp_PerfectUpperBridge (hPotential hn10))
    C hC

/-! ### Round 5 General-`n` Breakthroughs, Degree-1 No-Go Theorem & Repaired Clique Duals -/

/-- Formal No-Go Theorem (`428 / 25 ≥ 17` Fractional Exact-Cover Obstruction at `n = 7`):
pure degree-1 shadow potentials `SubVT0RowPotential n` (even with unrestricted signs!) cannot
hold for all `n` (`VTlean.DegreeOneNoGoAndCliqueDual`). -/
theorem dream_degree_one_potential_no_go_seven : ¬ SubVT0RowPotential 7 :=
  not_subVT0RowPotential_seven

/-- Universal falsification of pure degree-1 free-sign shadow potentials across `7 ≤ m`. -/
theorem dream_degree_one_potential_false :
    ¬ (∀ m : Nat, 7 ≤ m → SubVT0RowPotential m) :=
  not_forall_subVT0RowPotential

/-- Strict homological separation at `n = 7`: pure degree-1 `SubVT0RowPotential 7` fails
(`428 / 25 ≥ 17`), whereas non-Helly `CliqueAugmentedRowPotential 7` holds (`662 / 39 < 17`). -/
theorem dream_degree_one_vs_clique_separation_seven :
    ¬ SubVT0RowPotential 7 ∧ CliqueAugmentedRowPotential 7 :=
  degree_one_vs_clique_separation_seven

/-- Healing Conjecture 3 at `r = 2` (`VTlean.ThickRunStratumBounds`): although `{0, 1}^n` has
`2 * n` words of `≤ 2` runs, every SDECC `C` (`2 ≤ n`) packs at most `2 * (n / 2)` (`≤ n`). -/
theorem dream_low_run_r2_ceiling (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card ≤ 2)).card ≤ 2 * (n / 2) :=
  card_le_two_run_codewords_le_even_floor hn C hC

/-- Exact all-`n` Binomial Run-Count Spectrum (`VTlean.ExactRunCountBinomial`):
`|{x ∈ {0, 1}^n : |dS(x)| = r}| = 2 * (n - 1).choose (r - 1)`. -/
theorem dream_binomial_run_spectrum {r : Nat} (hn : 0 < n) (hr : 1 ≤ r) :
    (Finset.univ.filter (fun x : List.Vector B n => (dS x).card = r)).card =
      2 * Nat.choose (n - 1) (r - 1) :=
  card_words_with_runs_eq_two_mul_choose hn hr

/-- Odd-`n` Twin Optimal Exact-Cover VT Cosets (`VTlean.VT0CosetExtremality`): for every odd
length `2 * k + 1`, `VT_0` and `VT_{k+1} = flipCode VT_0` are disjoint exact-cover codes both
attaining the maximum VT coset cardinality `|VT_0(2 * k + 1)|`. -/
theorem dream_odd_twin_optimal_vt_cosets (k : Nat) :
    Disjoint (Finset.VTCode (2 * k + 1) 0) (Finset.VTCode (2 * k + 1) (k + 1)) ∧
      (Finset.VTCode (2 * k + 1) (k + 1)).card = (Finset.VTCode (2 * k + 1) 0).card := by
  obtain ⟨_, _, hDisj, _, hCard, _⟩ := twin_optimal_vt_cosets_odd k
  exact ⟨hDisj, hCard⟩

/-- Unconditional prefix-slice inductive bound at `n = 10` (`VTlean.InductiveSliceStepBounds`). -/
theorem dream_inductive_slice_n10
    (C : Finset (List.Vector B 10)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 104 :=
  unconditional_slice_bound_n10 C hC

/-- Unconditional Closed-Form Kulkarni–Kiyavash (2013) Upper Bound for ALL `2 ≤ n`
(`VTlean.KulkarniKiyavashClosedForm`, zero open hypotheses): `(n - 1) * |C| ≤ 2^n - 2`. -/
theorem dream_kulkarni_kiyavash_closed_form (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n - 1) * C.card ≤ 2 ^ n - 2 :=
  kulkarni_kiyavash_closed_form hn C hC

/-- Unconditional Endpoint-Sharpened Closed-Form Upper Bound for ALL `4 ≤ n`
(`VTlean.KulkarniKiyavashClosedForm`): strictly beats `2^n - 2` via `(n - 1) * |C| ≤ 2^n - 4`. -/
theorem dream_kulkarni_kiyavash_endpoint_sharpened (hn : 4 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n - 1) * C.card ≤ 2 ^ n - 4 :=
  kulkarni_kiyavash_endpoint_sharpened hn C hC

/-- **Unconditional Asymptotic `(1 + ε)` Optimality of `VT_0(n)` as `n → ∞`**
(`VTlean.LevenshteinAsymptoticOptimality`, zero open hypotheses, zero `sorry`):
for every `ε > 0`, there exists `N` such that for all `m ≥ N` and every single-deletion code `C`,
`|C| ≤ (1 + ε) * |VT_0(m)|`. -/
theorem dream_levenshtein_asymptotic_optimality :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m : Nat, N ≤ m →
      ∀ C : Finset (List.Vector B m), is_OptimalCodeCandidate C →
        (C.card : Rat) ≤ (1 + ε) * ((Finset.VTCode m 0).card : Rat) :=
  levenshtein_vt0_asymptotically_optimal

/-- Wormhole `W16` Repaired Trans-Horizon Closure (`VTlean.EigenRound5Wormholes`) instantiated
with our unconditional `n ≤ 9` shield `dream_optimal_up_to_9`. -/
theorem absolute_optimality_wormhole_W16
    (hSplit10 : VTlean.EigenRound4Wormholes.InteriorReverseKempeClosure n)
    (hClique10 : 10 ≤ n → VTlean.EigenRound5Wormholes.EigenCliqueAugmentedRowPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  VTlean.EigenRound5Wormholes.wormhole_W16c_round5_repaired_master_closure
    (fun hn9 C' hC' => dream_optimal_up_to_9 hn9 C' hC') hSplit10 hClique10 C hC

/-- **Round-5 Repaired Non-Vacuous Master Closure Theorem (`10 ≤ n`)**:
preserved for historical lineage; superseded in Round 6 by `absolute_optimality_round6`
after `not_cliqueAugmentedRowPotential_nine` exposed the Level-2 rank-1 clique ceiling
`QSTAB_eq(9) ≥ 53` and `PackingCutAugmentedPotential_iff_PerfectUpperBridge` established
100% complete packing-cut exact-cover duality. -/
theorem absolute_optimality_round5
    (hSplit : 10 ≤ n → StrictlySplitKempeClosure n)
    (hCliquePotential : 10 ≤ n → CliqueAugmentedRowPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_split_regime
    (fun hn10 => strictly_split_imp_asymptotic_completion (hSplit hn10))
    (fun hn10 => CliqueAugmentedRowPotential_imp_PerfectUpperBridge (hCliquePotential hn10))
    C hC

/-! ### Round 6 Level-2 `QSTAB(9)` No-Go, Complete Packing Cuts, Dyadic Flat Bands & Rates -/

/-- Level-2 Formal No-Go Theorem (`QSTAB_eq(9) ≥ 53.0489 ≥ 53 = |VT_0(9)| + 1`):
even rank-1 conflict-clique augmented row potentials fail at `n = 9` without Chvátal–Gomory
odd-hole / packing cuts (`VTlean.CliqueNoGoN9AndPackingCuts`). -/
theorem dream_clique_potential_no_go_nine : ¬ CliqueAugmentedRowPotential 9 :=
  not_cliqueAugmentedRowPotential_nine

/-- Strict Level-2 vs. Complete Packing-Cut Separation at `n = 9`:
`CliqueAugmentedRowPotential 9` fails, whereas `PackingCutAugmentedPotential 9` holds. -/
theorem dream_clique_vs_packing_cut_separation_nine :
    ¬ CliqueAugmentedRowPotential 9 ∧ PackingCutAugmentedPotential 9 :=
  clique_vs_packing_cut_separation_nine

/-- **100% Mathematically Complete Packing-Cut Duality (`∀ n : Nat`)**:
`PackingCutAugmentedPotential n` is logically equivalent to `PerfectUpperBridge n` and can
never encounter a higher-level No-Go obstruction (`VTlean.CliqueNoGoN9AndPackingCuts`). -/
theorem dream_packing_cut_iff_perfect_upper_bridge :
    PackingCutAugmentedPotential n ↔ PerfectUpperBridge n :=
  PackingCutAugmentedPotential_iff_PerfectUpperBridge

/-- Constructive Dyadic Hamming VT Equidistribution (`VTlean.DyadicHammingEquidistribution`):
at every dyadic block length `2^k - 1` (`1 ≤ k`), all `2^k` syndrome cosets `VT_a(2^k - 1)`
have identical cardinality `2^(2^k - 1 - k)` (zero complex numbers or Euler totients). -/
theorem dream_dyadic_vt_equidistribution (k : Nat) (hk : 1 ≤ k) (a : Nat) :
    (Finset.VTCode (2 ^ k - 1) a).card = 2 ^ (2 ^ k - 1 - k) :=
  dyadic_vt_equidistribution k hk a

/-- Exact Dyadic Characterization of VT Equidistribution (`∀ m : Nat`):
`(m + 1) * |VT_0(m)| = 2^m` holds if and only if `m + 1` is a power of two. -/
theorem dream_vt0_equidistributed_iff_dyadic (m : Nat) :
    (m + 1) * (Finset.VTCode m 0).card = 2 ^ m ↔ ∃ k : Nat, m + 1 = 2 ^ k :=
  vt0_equidistributed_iff_dyadic m

/-- All-Strata Thick-Run Half-Cube Ceiling (`VTlean.AllStrataThickRunBounds`):
for every run count `1 ≤ r ≤ n - 1`, every SDECC `C` packs at most `2 * C(n - 2, r - 1)`
codewords of `r` runs (compressing the ambient `2 * C(n - 1, r - 1)` stratum by
`(n - r) / (n - 1)`). -/
theorem dream_all_strata_thick_run_ceiling {r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => (dS x).card = r)).card ≤ 2 * Nat.choose (n - 2) (r - 1) :=
  card_stratum_codewords_le_two_mul_choose hr1 hrn C hC

/-- Levenshtein's 1966 Single-Deletion `↔` Single-Insertion Equivalence & Uniform `(n + 2)`
Insertion-Sphere Volume (`VTlean.LevenshteinInsertionEquivalence`). -/
theorem dream_levenshtein_insertion_equivalence (C : Finset (List.Vector B n)) :
    (is_OptimalCodeCandidate C ↔ (C : Set (List.Vector B n)).PairwiseDisjoint iS) ∧
      ∀ x : List.Vector B n, (iS x).card = n + 2 :=
  ⟨levenshtein_insertion_equivalence C, fun x => card_iS x⟩

/-- Non-Helly Superword Conflict Cliques of Arbitrarily Large Size `n + 1` (`3 ≤ n`,
`VTlean.SuperwordNonHellyCliques`): `nonHellySuperClique n` is a pairwise-conflicting clique of
cardinality `n + 1` whose global deletion-shadow intersection is empty. -/
theorem dream_superword_non_helly_clique (hn : 3 ≤ n) :
    IsConflictClique (nonHellySuperClique n) ∧
      (nonHellySuperClique n).card = n + 1 ∧
      ¬ ∃ y : List.Vector B (n - 1), ∀ x ∈ nonHellySuperClique n, y ∈ dS x :=
  exists_size_succ_nonHelly_conflictClique hn

/-- **Explicit Non-Asymptotic All-`n` Fifth-Root Relative-Gap Rate (`∀ 1 ≤ n`, zero `∃ N`)**
(`VTlean.QuantitativeAsymptoticRate`): `|C| ≤ (1 + 3 / ⌊n^{1/5}⌋) * |VT_0(n)|`. -/
theorem dream_quantitative_asymptotic_optimality (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (1 + (quantitativeRateC0 : Rat) / (fifthRootFloor n : Rat)) *
        ((Finset.VTCode n 0).card : Rat) :=
  quantitative_vt0_asymptotic_rate hn C hC

/-- **Explicit Non-Asymptotic `O(1 / n)` Kulkarni–Kiyavash Relative-Gap Rate (`∀ 2 ≤ n`)**
(`VTlean.QuantitativeAsymptoticRate`): `|C| ≤ (1 + 2 / (n - 1)) * |VT_0(n)|`. -/
theorem dream_quantitative_linear_kk_rate (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (1 + (2 : Rat) / ((n - 1 : Nat) : Rat)) * ((Finset.VTCode n 0).card : Rat) :=
  quantitative_vt0_linear_kk_rate hn C hC

/-- **Second-Order Interior-Singleton Harmonic Bound (`∀ 8 ≤ n`)**
(`VTlean.SecondOrderHarmonicBound`): strictly beats `(2^n - 4) / (n - 1)` across all `8 ≤ n`
via an exponentially growing `Ω(2^n / n^3)` interior-singleton potential saving. -/
theorem dream_second_order_harmonic_bound (hn : 8 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u2Potential y ∧
      (∑ y : List.Vector B (n - 1), u2Potential y) <
        ((2 ^ n - 4 : Nat) : Rat) / ((n - 1 : Nat) : Rat) :=
  second_order_harmonic_bound hn C hC

/-- Closed-Form Exponential Second-Order Harmonic Upper Bound (`∀ 6 ≤ n`):
`|C| ≤ (2^n - 2)/(n - 1) - 2^(n - 3)/((n - 1) * n * (n + 1))`. -/
theorem dream_second_order_harmonic_closed_form (hn : 6 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      ((2 ^ n - 2 : Nat) : Rat) / ((n - 1 : Nat) : Rat) -
        ((2 ^ (n - 3) : Nat) : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) :=
  second_order_harmonic_closed_form_bound hn C hC

/-- Wormhole `W20` Complete Packing-Cut Closure (`VTlean.EigenRound6Wormholes`) instantiated
with our unconditional `n ≤ 9` shield `dream_optimal_up_to_9`. -/
theorem absolute_optimality_wormhole_W20
    (hKempe10 : VTlean.EigenRound4Wormholes.InteriorReverseKempeClosure n)
    (hComplete10 : 10 ≤ n → VTlean.EigenRound6Wormholes.EigenCompletePackingPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  VTlean.EigenRound6Wormholes.wormhole_W20_complete_packing_closure
    (fun hn9 C' hC' => dream_optimal_up_to_9 hn9 C' hC') hKempe10 hComplete10 C hC

/-- **Round-6 Mathematically Complete Trans-Horizon Master Closure Theorem (`10 ≤ n`)**:
- Unconditional for all `n ≤ 9` via `dream_optimal_up_to_9` (`RootDualCertificates` + `RootDualN9`).
- For `10 ≤ n`, decomposes Open Gate #1 to connected Kempe islands via `LocalKempeIslandBalance n`
  (`VTlean.KempeComponentDecomposition`) and expresses Open Gate #2 via the 100% complete
  exact-cover packing-cut potential `PackingCutAugmentedPotential n`
  (`PackingCutAugmentedPotential n ↔ PerfectUpperBridge n`). -/
theorem absolute_optimality_round6
    (hLocal : 10 ≤ n → LocalKempeIslandBalance n)
    (hPacking : 10 ≤ n → PackingCutAugmentedPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_split_regime
    (fun hn10 => LocalKempeIslandBalance_imp_AsymptoticReverseC2Completion (hLocal hn10))
    (fun hn10 => PackingCutAugmentedPotential_imp_PerfectUpperBridge (hPacking hn10))
    C hC

/-- Conjecture 4 (`THE BIG DREAM` — complete Round-6 trans-horizon theorem with zero `sorry`):
`VT_0(n)` is globally optimal among all binary single-deletion-correcting codes,
unconditionally for `n ≤ 9` and conditional for `10 ≤ n` on connected `LocalKempeIslandBalance n`
and the mathematically complete `PackingCutAugmentedPotential n`. -/
theorem absolute_optimality_dream
    (hLocal : 10 ≤ n → LocalKempeIslandBalance n)
    (hPacking : 10 ≤ n → PackingCutAugmentedPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card :=
  absolute_optimality_round6 hLocal hPacking C hC
