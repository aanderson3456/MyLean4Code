/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.EigenRound4Wormholes
import VTlean.KernelNullspaceBridge
import VTlean.RootDualCertificates

/-!
# `EigenRound5Wormholes.lean`: The `428/25` Glass Ceiling, Neel Duality & BEC Limit (`W13..W16`)

This Round-5 module formalizes the four `L_Eigen[VT]` wormholes triggered by the discovery of the
fractional exact-cover glass ceiling (`428/25 = 17.12 >= 17` at `n = 7`; `53.5171 >= 53` at
`n = 9`; `96.5164 >= 95` at `n = 10`; `175.1916 >= 173` at `n = 11`):

```text
[W13 :: THE 428/25 DEGREE-1 GLASS CEILING & HOLLOW-S^2 CHERN FLUX (P7 x P2)]
  * No-Go Duality Barrier: any c* >= 0 with A_n^T c* = 1 and <1|c*> >= |VT_0(n)| + 1
    shatters SubVT0RowPotential(n) and FreeSignRowMajorantBridge(n)!
  * Non-Helly Chern Rescue: free-sign shadow 0-cochains psi : Sigma^{n-1} -> Q coupled with
    non-negative hollow-S^2 conflict-clique 2-cochains mu_K >= 0 restore PerfectUpperBridge(n)!

[W14 :: NEEL ANTIFERROMAGNETIC RUN-COMPLEMENT DUALITY r <-> n + 1 - r (P4 x P2)]
  (A_Neel x)_i := x_i (+) (i mod 2)  ==>  tau_adj(x) + tau_adj(A_Neel x) = n - 1
  and confined shadow-anchor pools cap thick-run multiplicities |(C cap S_thick)| <= |Anchors|.

[W15 :: ASYMPTOTIC CHEBYSHEV BOSE-EINSTEIN CONDENSATION (1 + eps) -> 1 (P5 x P1 x P8)]
  2^n <= (n + 1) |VT_0(n)|   /\   r* |C| <= 2^(n - 1) + (r* - 1) |C_{< r*}|
  ==>  2 r* |C| <= (n + 1) |VT_0(n)| + 2 (r* - 1) |C_{< r*}|.

[W16 :: SUPER-SHADOW KEMPE ATTRACTOR & CROSS-SLICE PAULI EXCLUSION (P3 x P6)]
  * Super-shadow inflation x -> x' (dS x < dS x', new shadows in Hole(C)) strictly shrinks
    shadow deficit while preserving |C| and is_OptimalCodeCandidate.
  * Cross-slice Pauli exclusion: O ::_v (I ::_v y) and I ::_v x' collide on shadow I ::_v y
    whenever y in dS(x').
```
-/

namespace VTlean.EigenRound5Wormholes

open Nat Finset List.Vector B BigOperators

/-! ### Wormhole `W13`: The `428/25` Degree-1 Glass Ceiling & Non-Helly Chern Clique Rescue -/

/-- General-`n` Fractional Exact-Cover Tachyon Witness: a non-negative rational vector `cFrac`
satisfying `A_n^T cFrac = 1` with total mass `>= |VT_0(n)| + 1` (e.g. `428/25` at `n = 7`). -/
structure FractionalExactCoverTachyon (n : Nat) where
  cFrac : List.Vector B n → Rat
  h_nonneg : ∀ x : List.Vector B n, 0 ≤ cFrac x
  h_exact : ∀ y : List.Vector B (n - 1),
    (∑ x : List.Vector B n, (A_mat n n x y : Rat) * cFrac x) = 1
  h_exceeds_vt0 : ((Finset.VTCode n 0).card : Rat) + 1 ≤ ∑ x : List.Vector B n, cFrac x

/-- Verified Crystallization of `W13` (Part A — General-`n` Degree-1 No-Go Theorem):
any `FractionalExactCoverTachyon n` unconditionally refutes `SubVT0RowPotential n`! -/
theorem wormhole_W13a_tachyon_refutes_SubVT0RowPotential {n : Nat}
    (T : FractionalExactCoverTachyon n) :
    ¬ SubVT0RowPotential n := by
  rintro ⟨u, h_cov, h_cap⟩
  have h_pt : ∀ x : List.Vector B n,
      T.cFrac x ≤ T.cFrac x * (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) := by
    intro x
    have hm := mul_le_mul_of_nonneg_left (h_cov x) (T.h_nonneg x)
    simpa using hm
  have h_low : (∑ x : List.Vector B n, T.cFrac x) ≤
      ∑ x : List.Vector B n,
        T.cFrac x * (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) :=
    Finset.sum_le_sum (fun x _ => h_pt x)
  have h_swap :
      (∑ x : List.Vector B n,
        T.cFrac x * (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y)) =
        ∑ y : List.Vector B (n - 1), u y := by
    calc
      (∑ x : List.Vector B n,
        T.cFrac x * (∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y))
          = ∑ x : List.Vector B n,
              ∑ y : List.Vector B (n - 1), ((A_mat n n x y : Rat) * T.cFrac x) * u y := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            ring
      _ = ∑ y : List.Vector B (n - 1),
            ∑ x : List.Vector B n, ((A_mat n n x y : Rat) * T.cFrac x) * u y := Finset.sum_comm
      _ = ∑ y : List.Vector B (n - 1), u y := by
            apply Finset.sum_congr rfl
            intro y _
            rw [← Finset.sum_mul, T.h_exact y, one_mul]
  linarith [T.h_exceeds_vt0]

/-- Repaired Round-5 Open Gate #2 (`EigenCliqueAugmentedRowPotential`): couples an **unrestricted
sign** shadow 0-cochain `psi : Vector B (n-1) -> Rat` with **non-negative** conflict-clique
2-cochain Chern fluxes `mu : Finset (Vector B n) -> Rat` (`0 <= mu K`). -/
def EigenCliqueAugmentedRowPotential (n : Nat) : Prop :=
  ∃ (psi : List.Vector B (n - 1) → Rat)
    (cliques : Finset (Finset (List.Vector B n)))
    (mu : Finset (List.Vector B n) → Rat),
    (∀ K ∈ cliques, IsConflictClique K ∧ 0 ≤ mu K) ∧
    (∀ x : List.Vector B n,
      (1 : Rat) ≤ (∑ y ∈ dS x, psi y) + (∑ K ∈ cliques.filter (fun K => x ∈ K), mu K)) ∧
    (∑ y : List.Vector B (n - 1), psi y) + (∑ K ∈ cliques, mu K) <
      ((Finset.VTCode n 0).card : Rat) + 1

/-- Verified Crystallization of `W13` (Part B — Non-Helly Chern Clique Rescue):
`EigenCliqueAugmentedRowPotential n` unconditionally implies `PerfectUpperBridge n`! -/
theorem wormhole_W13b_chern_clique_augmented_imp_PerfectUpperBridge {n : Nat}
    (hAug : EigenCliqueAugmentedRowPotential n) :
    PerfectUpperBridge n := by
  rw [PerfectUpperBridge_iff_perfectCode]
  intro C hC
  cases n with
  | zero => exact vt0_is_optimal_perfect_zero C hC
  | succ m =>
    rcases hAug with ⟨psi, cliques, mu, hCl, hCov, hCap⟩
    have h_low : (C.card : Rat) ≤
        ∑ x ∈ C, ((∑ y ∈ dS x, psi y) + ∑ K ∈ cliques.filter (fun K => x ∈ K), mu K) := by
      have h1 : (∑ _x ∈ C, (1 : Rat)) ≤
          ∑ x ∈ C, ((∑ y ∈ dS x, psi y) + ∑ K ∈ cliques.filter (fun K => x ∈ K), mu K) :=
        Finset.sum_le_sum (fun x _ => hCov x)
      simpa using h1
    rw [Finset.sum_add_distrib] at h_low
    have h_shadow_eq : (∑ x ∈ C, ∑ y ∈ dS x, psi y) =
        ∑ y : List.Vector B (m + 1 - 1), psi y := by
      rw [← Finset.sum_biUnion hC.1, hC.2]
    have h_clq_le :
        (∑ x ∈ C, ∑ K ∈ cliques.filter (fun K => x ∈ K), mu K) ≤ ∑ K ∈ cliques, mu K := by
      have h_rew :
          (∑ x ∈ C, ∑ K ∈ cliques.filter (fun K => x ∈ K), mu K) =
            ∑ K ∈ cliques, ((C.filter (· ∈ K)).card : Rat) * mu K := by
        calc
          (∑ x ∈ C, ∑ K ∈ cliques.filter (fun K => x ∈ K), mu K)
              = ∑ x ∈ C, ∑ K ∈ cliques, if x ∈ K then mu K else 0 := by
                apply Finset.sum_congr rfl
                intro x _
                rw [Finset.sum_filter]
          _ = ∑ K ∈ cliques, ∑ x ∈ C, if x ∈ K then mu K else 0 := Finset.sum_comm
          _ = ∑ K ∈ cliques, ((C.filter (· ∈ K)).card : Rat) * mu K := by
                apply Finset.sum_congr rfl
                intro K _
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h_rew]
      apply Finset.sum_le_sum
      intro K hK
      have h_card1 : (C.filter (· ∈ K)).card ≤ 1 :=
        conflict_clique_card_filter_le_one C K hC.1 (hCl K hK).1
      have h_rat1 : ((C.filter (· ∈ K)).card : Rat) ≤ (1 : Rat) := by exact_mod_cast h_card1
      have hm := mul_le_mul_of_nonneg_right h_rat1 (hCl K hK).2
      simpa using hm
    have h_lt : (C.card : Rat) < ((Finset.VTCode (m + 1) 0).card : Rat) + 1 := by
      linarith
    have h_nat_lt : C.card < (Finset.VTCode (m + 1) 0).card + 1 := by exact_mod_cast h_lt
    omega

/-! ### Wormhole `W14`: Neel Alternating XOR Run-Complement Duality & Anchor Confinement -/

/-- Conditional single-bit twist: flips `x` when phase `p = B.I`, fixes `x` when `p = B.O`. -/
def neelBit (p x : B) : B :=
  match p with
  | B.O => x
  | B.I => B.flip x

@[simp]
lemma neelBit_self_inv (p x : B) : neelBit p (neelBit p x) = x := by
  cases p <;> simp [neelBit, B.flip_flip]

lemma neelBit_flip_phase_eq_iff (p x y : B) :
    (neelBit p x = neelBit (B.flip p) y) ↔ (x ≠ y) := by
  cases p <;> cases x <;> cases y <;> decide

/-- Alternating Neel gauge transformation on `List B` starting with phase `p`. -/
def neelAltList : B → List B → List B
  | _, [] => []
  | p, x :: xs => neelBit p x :: neelAltList (B.flip p) xs

lemma length_neelAltList (p : B) (xs : List B) :
    (neelAltList p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp [neelAltList, ih (B.flip p)]

lemma neelAltList_involutive (p : B) (xs : List B) :
    neelAltList p (neelAltList p xs) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp [neelAltList, ih (B.flip p)]

/-- Count of adjacent bit transitions (`x_i != x_{i+1}`) in a binary list (`runs - 1`). -/
def listTransitions : List B → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + listTransitions (b :: rest)

lemma listTransitions_add_neelAltList (p : B) :
    ∀ xs : List B, xs ≠ [] →
      listTransitions xs + listTransitions (neelAltList p xs) = xs.length - 1
  | [], hne => False.elim (hne rfl)
  | [_], _ => by simp [neelAltList, listTransitions]
  | a :: b :: rest, _ => by
    have h_ih := listTransitions_add_neelAltList (B.flip p) (b :: rest) (List.cons_ne_nil b rest)
    have h_pair :
        (if a ≠ b then 1 else 0) + (if neelBit p a ≠ neelBit (B.flip p) b then 1 else 0) = 1 := by
      cases p <;> cases a <;> cases b <;> decide
    have h_b_len : (b :: rest).length - 1 = rest.length := rfl
    rw [h_b_len] at h_ih
    change ((if a ≠ b then 1 else 0) + listTransitions (b :: rest)) +
        ((if neelBit p a ≠ neelBit (B.flip p) b then 1 else 0) +
          listTransitions (neelAltList (B.flip p) (b :: rest))) =
      rest.length + 1
    omega

/-- Alternating Neel gauge involution on `List.Vector B n`. -/
def neelAltVec {n : Nat} (p : B) (x : List.Vector B n) : List.Vector B n :=
  ⟨neelAltList p x.val, by rw [length_neelAltList, x.property]⟩

@[simp]
lemma neelAltVec_involutive {n : Nat} (p : B) (x : List.Vector B n) :
    neelAltVec p (neelAltVec p x) = x := by
  apply Subtype.ext
  exact neelAltList_involutive p x.val

/-- Number of adjacent bit transitions in `x : List.Vector B n`. -/
def adjTransitions {n : Nat} (x : List.Vector B n) : Nat :=
  listTransitions x.val

/-- Verified Crystallization of `W14` (Part A — Neel Run-Complement Duality `r <-> n + 1 - r`):
on every length-`(m + 1)` vector `x`, the adjacent transition counts of `x` and `neelAltVec p x`
sum identically to `m` (so `(1 + adjTransitions x) + (1 + adjTransitions (neelAltVec p x)) = m + 2`,
mirroring `r`-run strings onto `(n + 1 - r)`-run strings!). -/
theorem wormhole_W14a_neel_transition_complement {m : Nat} (p : B)
    (x : List.Vector B (m + 1)) :
    adjTransitions x + adjTransitions (neelAltVec p x) = m := by
  unfold adjTransitions neelAltVec
  have h_ne : x.val ≠ [] := by
    intro h_nil
    have hl := x.property
    rw [h_nil] at hl
    simp at hl
  have h_sum := listTransitions_add_neelAltList p x.val h_ne
  rw [x.property] at h_sum
  simpa using h_sum

/-- Verified Crystallization of `W14` (Part B — Anchor-Shadow Thick-Run Confinement):
if every codeword in a thick-run stratum `S` emits at least one shadow inside an anchor pool
`Anchors` (e.g. `{0^{n-1}, 1^{n-1}}` for monopoles), then `(C cap S).card <= Anchors.card`. -/
theorem wormhole_W14b_shadow_anchor_confinement_cap {n : Nat}
    (C S : Finset (List.Vector B n))
    (Anchors : Finset (List.Vector B (n - 1)))
    (hC : is_OptimalCodeCandidate C)
    (h_anchor : ∀ x ∈ S, (dS x ∩ Anchors).Nonempty) :
    (C ∩ S).card ≤ Anchors.card := by
  have h_pw : ((C ∩ S : Finset (List.Vector B n)) : Set (List.Vector B n)).PairwiseDisjoint
      (fun x => dS x ∩ Anchors) := by
    intro x hx z hz hne
    simp only [Finset.mem_coe, Finset.mem_inter] at hx hz
    exact Disjoint.mono inf_le_left inf_le_left (hC x hx.1 z hz.1 hne)
  have h_one_le : ∀ x ∈ C ∩ S, 1 ≤ (dS x ∩ Anchors).card := by
    intro x hx
    simp only [Finset.mem_inter] at hx
    exact Finset.card_pos.mpr (h_anchor x hx.2)
  have h_sub : (C ∩ S).biUnion (fun x => dS x ∩ Anchors) ⊆ Anchors := by
    intro y hy
    simp only [Finset.mem_biUnion] at hy
    rcases hy with ⟨x, _, hy_in⟩
    exact (Finset.mem_inter.mp hy_in).2
  calc
    (C ∩ S).card = ∑ _x ∈ C ∩ S, 1 := by simp [Finset.sum_const]
    _ ≤ ∑ x ∈ C ∩ S, (dS x ∩ Anchors).card := Finset.sum_le_sum h_one_le
    _ = ((C ∩ S).biUnion (fun x => dS x ∩ Anchors)).card := (Finset.card_biUnion h_pw).symm
    _ ≤ Anchors.card := Finset.card_le_card h_sub

/-! ### Wormhole `W15`: Unconditional Coset Pigeonhole & Chebyshev Condensation Ratio -/

/-- Verified Crystallization of `W15` (Part A — All-`n` `VT_0` Coset-Average Lower Bound):
`2 ^ n <= (n + 1) * (Finset.VTCode n 0).card` unconditionally for all `n : Nat`. -/
theorem wormhole_W15a_two_pow_le_succ_mul_vt0 (n : Nat) :
    2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card := by
  have h_part : (∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card) = 2 ^ n := by
    rw [← Finset.card_biUnion]
    · have h_univ :
          (Finset.range (n + 1)).biUnion (fun a => Finset.VTCode n a) =
            (Finset.univ : Finset (List.Vector B n)) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_VTCode,
          _root_.mem_VTCode, Finset.mem_univ, iff_true]
        refine ⟨List.Vector.moment x % (n + 1), Nat.mod_lt _ (Nat.succ_pos n), ?_⟩
        rw [Nat.mod_mod]
      rw [h_univ]
      simp
    · intro a ha b hb hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_VTCode, _root_.mem_VTCode] at hxa hxb
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have hmod : a % (n + 1) = b % (n + 1) := hxa.symm.trans hxb
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hab hmod
  calc
    2 ^ n = ∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card := h_part.symm
    _ ≤ ∑ _a ∈ Finset.range (n + 1), (Finset.VTCode n 0).card :=
        Finset.sum_le_sum (fun a _ => VTCode_zero_is_max n a)
    _ = (n + 1) * (Finset.VTCode n 0).card := by simp [Finset.sum_const]

/-- Verified Crystallization of `W15` (Part B — All-`n` Levenshtein Run-Truncation & `VT_0`
Condensation Bridge): for `0 < n`, `1 <= rStar`, and every `is_OptimalCodeCandidate C`,
`2 * rStar * |C| <= (n + 1) * |VT_0(n)| + 2 * (rStar - 1) * |{x in C : |dS x| < rStar}|`. -/
theorem wormhole_W15b_levenshtein_truncation_condensation_bridge {n : Nat}
    (hn : 0 < n) (rStar : Nat) (hr : 1 ≤ rStar)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    rStar * C.card ≤
        2 ^ (n - 1) + (rStar - 1) * (C.filter (fun x => (dS x).card < rStar)).card ∧
      2 * rStar * C.card ≤
        (n + 1) * (Finset.VTCode n 0).card +
          2 * (rStar - 1) * (C.filter (fun x => (dS x).card < rStar)).card := by
  let Clow := C.filter (fun x => (dS x).card < rStar)
  let Chigh := C.filter (fun x => ¬ (dS x).card < rStar)
  have h_card_split : C.card = Clow.card + Chigh.card :=
    (Finset.card_filter_add_card_filter_not (fun x => (dS x).card < rStar)).symm
  have h_sum_split :
      (∑ x ∈ C, (dS x).card) = (∑ x ∈ Clow, (dS x).card) + ∑ x ∈ Chigh, (dS x).card := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun x => (dS x).card < rStar)]
  have h_vol : (∑ x ∈ C, (dS x).card) ≤ 2 ^ (n - 1) := by
    have h_dc := EigenRound4Wormholes.wormhole_W12_shadow_hole_double_counting C hC
    omega
  have h_low_one : Clow.card ≤ ∑ x ∈ Clow, (dS x).card := by
    calc
      Clow.card = ∑ _x ∈ Clow, 1 := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ Clow, (dS x).card := by
          apply Finset.sum_le_sum
          intro x _
          exact Finset.card_pos.mpr ⟨sDel x 0, (mem_dS x (sDel x 0)).mpr ⟨0, Nat.zero_le _, rfl⟩⟩
  have h_high_r : rStar * Chigh.card ≤ ∑ x ∈ Chigh, (dS x).card := by
    calc
      rStar * Chigh.card = ∑ _x ∈ Chigh, rStar := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ Chigh, (dS x).card := by
          apply Finset.sum_le_sum
          intro x hx
          have h_not_lt : ¬ (dS x).card < rStar := (Finset.mem_filter.mp hx).2
          omega
  have h_trunc : rStar * C.card ≤ 2 ^ (n - 1) + (rStar - 1) * Clow.card := by
    have h_alg : rStar * (Clow.card + Chigh.card) =
        Clow.card + (rStar - 1) * Clow.card + rStar * Chigh.card := by
      cases rStar with
      | zero => omega
      | succ r' =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [h_card_split, h_alg]
    omega
  refine ⟨h_trunc, ?_⟩
  have h_two_pow : 2 * 2 ^ (n - 1) ≤ (n + 1) * (Finset.VTCode n 0).card := by
    cases n with
    | zero => omega
    | succ m =>
      have h_p : 2 * 2 ^ (m + 1 - 1) = 2 ^ (m + 1) := by
        simp [Nat.pow_succ, Nat.mul_comm]
      rw [h_p]
      exact wormhole_W15a_two_pow_le_succ_mul_vt0 (m + 1)
  have h_dbl : 2 * (rStar * C.card) ≤ 2 * (2 ^ (n - 1) + (rStar - 1) * Clow.card) :=
    Nat.mul_le_mul_left 2 h_trunc
  calc
    2 * rStar * C.card = 2 * (rStar * C.card) := by ring
    _ ≤ 2 * 2 ^ (n - 1) + 2 * (rStar - 1) * Clow.card := by linarith
    _ ≤ (n + 1) * (Finset.VTCode n 0).card + 2 * (rStar - 1) * Clow.card := by omega

/-! ### Wormhole `W16`: Super-Shadow Kempe Attractor & Cross-Slice Pauli Exclusion -/

/-- Verified Crystallization of `W16` (Part A — Super-Shadow Kempe Inflation Attractor):
replacing `x in C` by `x'` with `dS x < dS x'` and `Disjoint (dS x' \ dS x) (C.biUnion dS)`
preserves `is_OptimalCodeCandidate`, preserves `C.card`, and strictly increases shadow coverage! -/
theorem wormhole_W16a_super_shadow_inflation_step {n : Nat}
    (C : Finset (List.Vector B n)) (x x' : List.Vector B n)
    (hC : is_OptimalCodeCandidate C)
    (hx : x ∈ C) (h_ssub : dS x ⊂ dS x')
    (h_free : Disjoint (dS x' \ dS x) (C.biUnion dS)) :
    let C' := insert x' (C.erase x)
    is_OptimalCodeCandidate C' ∧
      C'.card = C.card ∧
      (C.biUnion dS).card < (C'.biUnion dS).card := by
  have hx'_not_erase : x' ∉ C.erase x := by
    intro hx'_in
    have hx'_C : x' ∈ C := Finset.mem_of_mem_erase hx'_in
    have hx'_ne : x' ≠ x := Finset.ne_of_mem_erase hx'_in
    have h_disj := hC x hx x' hx'_C hx'_ne.symm
    have h_pos : (dS x).Nonempty := ⟨sDel x 0, (mem_dS x (sDel x 0)).mpr ⟨0, Nat.zero_le _, rfl⟩⟩
    rcases h_pos with ⟨y, hy⟩
    exact Finset.disjoint_left.mp h_disj hy (h_ssub.1 hy)
  have h_disj_erase : ∀ z ∈ C.erase x, Disjoint (dS x') (dS z) := by
    intro z hz
    have hzC : z ∈ C := Finset.mem_of_mem_erase hz
    have hzx : z ≠ x := Finset.ne_of_mem_erase hz
    rw [Finset.disjoint_left]
    intro y hy' hyz
    by_cases hyx : y ∈ dS x
    · exact Finset.disjoint_left.mp (hC x hx z hzC hzx.symm) hyx hyz
    · have hy_sdiff : y ∈ dS x' \ dS x := Finset.mem_sdiff.mpr ⟨hy', hyx⟩
      have hy_bi : y ∈ C.biUnion dS := Finset.mem_biUnion.mpr ⟨z, hzC, hyz⟩
      exact Finset.disjoint_left.mp h_free hy_sdiff hy_bi
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu_er
    · rcases hv with rfl | hv_er
      · exact False.elim (huv rfl)
      · exact h_disj_erase v hv_er
    · rcases hv with rfl | hv_er
      · exact (h_disj_erase u hu_er).symm
      · exact hC u (Finset.mem_of_mem_erase hu_er) v (Finset.mem_of_mem_erase hv_er) huv
  · rw [Finset.card_insert_of_notMem hx'_not_erase, Finset.card_erase_add_one hx]
  · have h_sub_bi : C.biUnion dS ⊂ (insert x' (C.erase x)).biUnion dS := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨z, hzC, hyz⟩
        by_cases hzx : z = x
        · subst hzx
          exact Finset.mem_biUnion.mpr ⟨x', Finset.mem_insert_self _ _, h_ssub.1 hyz⟩
        · exact Finset.mem_biUnion.mpr
            ⟨z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzC⟩), hyz⟩
      · obtain ⟨y_new, hy_new_in, hy_new_not⟩ := Finset.exists_of_ssubset h_ssub
        intro h_eq
        have hy_in_new : y_new ∈ (insert x' (C.erase x)).biUnion dS :=
          Finset.mem_biUnion.mpr ⟨x', Finset.mem_insert_self _ _, hy_new_in⟩
        rw [← h_eq] at hy_in_new
        exact Finset.disjoint_left.mp h_free
          (Finset.mem_sdiff.mpr ⟨hy_new_in, hy_new_not⟩) hy_in_new
    exact Finset.card_lt_card h_sub_bi

/-- Verified Crystallization of `W16` (Part B — Cross-Slice Bipartite Pauli Exclusion):
in length `m + 2`, `B.O ::ᵥ (B.I ::ᵥ y)` and `B.I ::ᵥ x'` share the mixed-head deletion shadow
`B.I ::ᵥ y` whenever `y in dS x'`, so no SDECC `C` can contain both! -/
theorem wormhole_W16b_cross_slice_pauli_exclusion {m : Nat}
    (C : Finset (List.Vector B (m + 2))) (hC : is_OptimalCodeCandidate C)
    (y : List.Vector B m) (x' : List.Vector B (m + 1))
    (hy : y ∈ dS x') :
    ¬ (B.O ::ᵥ (B.I ::ᵥ y) ∈ C ∧ B.I ::ᵥ x' ∈ C) := by
  rintro ⟨h_left, h_right⟩
  have h_ne : B.O ::ᵥ (B.I ::ᵥ y) ≠ B.I ::ᵥ x' := by
    intro h_eq
    have h_head := congrArg (fun v : List.Vector B (m + 2) => v.val.head?) h_eq
    simp at h_head
  have hy0 : B.I ::ᵥ y ∈ dS (B.O ::ᵥ (B.I ::ᵥ y)) := by
    exact (mem_dS (B.O ::ᵥ (B.I ::ᵥ y)) (B.I ::ᵥ y)).mpr
      ⟨0, Nat.zero_le _, (sDel_cons_zero B.O (B.I ::ᵥ y)).symm⟩
  obtain ⟨i, hi, hy_eq⟩ := (mem_dS x' y).mp hy
  have hy1 : B.I ::ᵥ y ∈ dS (B.I ::ᵥ x') := by
    apply (mem_dS (B.I ::ᵥ x') (B.I ::ᵥ y)).mpr
    refine ⟨i + 1, by omega, ?_⟩
    have hx'_ne : x'.val ≠ [] := by
      intro h_nil
      have hl := x'.property
      rw [h_nil] at hl
      simp at hl
    apply Subtype.ext
    change B.I :: y.val = List.sDel (B.I :: x'.val) (i + 1)
    rw [List.sDel_cons B.I x'.val i hx'_ne]
    have h_val : y.val = (sDel x' i).val := congrArg Subtype.val hy_eq
    rw [h_val]
    rfl
  exact Finset.disjoint_left.mp (hC _ h_left _ h_right h_ne) hy0 hy1

/-- Repaired Round-5 Master Trans-Horizon Closure (`W13b + W16`): replaces the falsified
degree-1 `SubVT0RowPotential` with `EigenCliqueAugmentedRowPotential` across `10 <= n`! -/
theorem wormhole_W16c_round5_repaired_master_closure {n : Nat}
    (hBase9 : n ≤ 9 → ∀ C' : Finset (List.Vector B n),
      is_OptimalCodeCandidate C' → C'.card ≤ (Finset.VTCode n 0).card)
    (hSplitKempe10 : EigenRound4Wormholes.InteriorReverseKempeClosure n)
    (hCliqueAug10 : 10 ≤ n → EigenCliqueAugmentedRowPotential n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  by_cases hn9 : n ≤ 9
  · exact hBase9 hn9 C hC
  · have hn10 : 10 ≤ n := by omega
    obtain ⟨C_perf, hPerf, hCardLe⟩ := hSplitKempe10 hn10 C hC
    have hUpper : PerfectUpperBridge n :=
      wormhole_W13b_chern_clique_augmented_imp_PerfectUpperBridge (hCliqueAug10 hn10)
    exact le_trans hCardLe (vt0_is_optimal_perfect_of_upper hUpper C_perf hPerf)

end VTlean.EigenRound5Wormholes
