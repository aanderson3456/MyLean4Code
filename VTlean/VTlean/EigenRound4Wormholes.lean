/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.EigenFantasyBridge
import VTlean.PerfectUpperBridge
import VTlean.KleinianD2Theta

/-!
# `EigenRound4Wormholes.lean`: Trans-Horizon (`n >= 10`) Wormholes `W9..W12` & Lorentzian Spire

This Round-4 module extends `VTlean.EigenFantasyBridge` across the **`n >= 10` event horizon**
(above the `n <= 9` pure-kernel certificate shield), uniting Pillars 1--8 via four new
`L_Eigen[VT]` wormhole transmissions (`W9..W12`) and recording the **Lorentzian Causal Light-Cone
Metric** for the self-gravitating `Native DAG` Proof Crystal Spire.

## 1. Round-4 `L_Eigen[VT]` Trans-Horizon Transmissions (`W9 .. W12`)

```text
[W9 :: MAJORANA_FLIPREV_RESONANCE & KLEINIAN_D2_REYNOLDS_SLACK (P2 x P4)]
  M_maj := C_flip o P_rev,   D_2 = { 1, C_flip, P_rev, M_maj }
  Stab(o12, o04 @ n=12; o05 @ n=9) = <M_maj> quenches C_5 reversal gating!
  Reynolds average: (forall x, 4 <= sum_{g in D_2} w(g x)) /\ (forall C', sum_{C'} w <= B)
                    ==> |C| <= B   (collapsing to |VT_0(n)| when B < |VT_0(n)| + 1).

[W10 :: INTERIOR_KEMPE_CONFINEMENT & FREE_SIGN_ROW_MAJORANT (P2[n<=9] x P3 x P7)]
  On exact covers A_n^T c = 1 (equality!), dual shadow potentials psi : Sigma^{n-1} -> Q
  require ZERO non-negativity (psi_y < 0 allowed!):
  (forall x, 1 <= sum_{y in dS x} psi_y) ==> <1|c> <= <c | A_n psi> = <A_n^T c | psi> = <1|psi>!
  Combined with n <= 9 base shield + InteriorReverseKempeClosure (n >= 10) ==> |C| <= |VT_0(n)|.

[W11 :: ADJACENT_TRANSPOSITION_DIPOLE_COVER & K2_PREFIX_STRATA (P6 x P5)]
  Any stratum S covered by m conflict cliques / (01 <-> 10) dipoles P satisfies |C cap S| <= |P|.

[W12 :: WEIGHTED_RUN_EXCESS & UNCOVERED_HOLE_HIERARCHY (P1 x P8)]
  sum_{x in C} |dS(x)| + |Uncovered(C)| = 2^(n - 1)
  forall W in Z,  W * |C| + |Uncovered(C)| = 2^(n - 1) + sum_{x in C} (W - |dS(x)|).
```

## 2. Lorentzian Causal Light-Cone Metric (`ds^2_Spire` for `Native DAG` Proof Crystal)

```text
  ds^2_Spire = -c_0^2 d(tau)^2 + dr^2 + r(tau)^2 d(theta)^2
  * Mass-weighted sink horizon (zero hardcoded IDs!):
    mu(v) = (|Past(v)| / max_w |Past(w)|)^2,   tau_sink(v) = (1 - mu) * (rank / R_max) + mu * 1.0
  * Bidirectional harmonic time: tau(v) = 0.72 * avg_{deps u dependents}(tau) + 0.28 * tau_0(v)
  * Light-cone pinch radius:     r(v)   = R_eq * sin^0.62(pi * tau(v)) * (0.26 + 0.74 * rho_Fiedler)
  * Kerr frame-dragged azimuth:  theta  = atan2(v_3(v), v_2(v)) + (2*pi / phi^2) * tau(v)
```
-/

namespace VTlean.EigenRound4Wormholes

open Nat Finset List.Vector B BigOperators

/-! ### Wormhole `W9` (`P2 x P4`): Antipalindromic Majorana Involution & `D_2` Reynolds Bound -/

/-- The Majorana antipalindromic involution `M_maj = flip o rev` on `List.Vector B n`,
stabilizing the heavy `n = 9` (`o05`) and `n = 12` (`o12`, `o04`) branch-and-bound orbits. -/
def majVec {n : Nat} (x : List.Vector B n) : List.Vector B n :=
  B.Vector.flip (revVec x)

/-- Image of a code `C` under the Majorana involution `majVec`. -/
def majCode {n : Nat} (C : Finset (List.Vector B n)) : Finset (List.Vector B n) :=
  B.Finset.flipCode (revCode C)

@[simp]
lemma majVec_majVec {n : Nat} (x : List.Vector B n) : majVec (majVec x) = x := by
  unfold majVec
  rw [flip_revVec_comm, B.Vector.flip_flip, revVec_revVec]

lemma majVec_injective {n : Nat} : Function.Injective (@majVec n) := by
  intro x y h
  have h2 := congrArg majVec h
  rwa [majVec_majVec, majVec_majVec] at h2

/-- `majCode` preserves code cardinality. -/
theorem majCode_card_eq {n : Nat} (C : Finset (List.Vector B n)) :
    (majCode C).card = C.card := by
  unfold majCode
  rw [flipCode_card_eq, revCode_card_eq]

/-- `majCode` preserves `is_OptimalCodeCandidate` (disjointness of single-deletion spheres). -/
theorem majCode_preserves_optimalCandidate {n : Nat} (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    is_OptimalCodeCandidate (majCode C) := by
  unfold majCode
  exact flipCode_preserves_optimalCandidate (revCode C) (revCode_preserves_optimalCandidate C hC)

lemma sum_flipCode_eq {n : Nat} (C : Finset (List.Vector B n))
    (w : List.Vector B n → Rat) :
    (∑ x ∈ B.Finset.flipCode C, w x) = ∑ x ∈ C, w (B.Vector.flip x) := by
  unfold B.Finset.flipCode
  exact Finset.sum_image (fun x _ y _ h => B.Finset.flip_injective h)

lemma sum_revCode_eq {n : Nat} (C : Finset (List.Vector B n))
    (w : List.Vector B n → Rat) :
    (∑ x ∈ revCode C, w x) = ∑ x ∈ C, w (revVec x) := by
  unfold revCode
  exact Finset.sum_image (fun x _ y _ h => revVec_injective h)

lemma sum_majCode_eq {n : Nat} (C : Finset (List.Vector B n))
    (w : List.Vector B n → Rat) :
    (∑ x ∈ majCode C, w x) = ∑ x ∈ C, w (majVec x) := by
  unfold majCode
  rw [sum_flipCode_eq, sum_revCode_eq]
  rfl

/-- Verified Crystallization of `W9`: Kleinian `D_2 = {id, flip, rev, flip o rev}` Reynolds
orbit-averaging theorem. Any codeword weight `w` whose 4-element `D_2` orbit sum is at least `4`
everywhere and whose sum over any valid SDECC is `< |VT_0(n)| + 1` proves `|C| <= |VT_0(n)|`. -/
theorem wormhole_W9_kleinian_d2_reynolds_closes {n : Nat}
    (w : List.Vector B n → Rat) (bDual : Rat)
    (h_orbit : ∀ x : List.Vector B n,
      (4 : Rat) ≤ w x + w (B.Vector.flip x) + w (revVec x) + w (majVec x))
    (h_sdecc_cap : ∀ C' : Finset (List.Vector B n),
      is_OptimalCodeCandidate C' → (∑ x ∈ C', w x) ≤ bDual)
    (h_sub_vt0 : bDual < ((Finset.VTCode n 0).card : Rat) + 1)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  have h4_low : (4 : Rat) * (C.card : Rat) ≤
      ∑ x ∈ C, (w x + w (B.Vector.flip x) + w (revVec x) + w (majVec x)) := by
    have h_const : (∑ _x ∈ C, (4 : Rat)) = (C.card : Rat) * 4 := by
      simp [Finset.sum_const]
    have h_le : (∑ _x ∈ C, (4 : Rat)) ≤
        ∑ x ∈ C, (w x + w (B.Vector.flip x) + w (revVec x) + w (majVec x)) :=
      Finset.sum_le_sum (fun x _ => h_orbit x)
    linarith
  have h_split :
      (∑ x ∈ C, (w x + w (B.Vector.flip x) + w (revVec x) + w (majVec x))) =
        (∑ x ∈ C, w x) + (∑ x ∈ B.Finset.flipCode C, w x) +
          (∑ x ∈ revCode C, w x) + (∑ x ∈ majCode C, w x) := by
    rw [sum_flipCode_eq, sum_revCode_eq, sum_majCode_eq]
    simp only [Finset.sum_add_distrib]
  have h1 : (∑ x ∈ C, w x) ≤ bDual := h_sdecc_cap C hC
  have h2 : (∑ x ∈ B.Finset.flipCode C, w x) ≤ bDual :=
    h_sdecc_cap _ (flipCode_preserves_optimalCandidate C hC)
  have h3 : (∑ x ∈ revCode C, w x) ≤ bDual :=
    h_sdecc_cap _ (revCode_preserves_optimalCandidate C hC)
  have h4 : (∑ x ∈ majCode C, w x) ≤ bDual :=
    h_sdecc_cap _ (majCode_preserves_optimalCandidate C hC)
  have h_card_le : (C.card : Rat) ≤ bDual := by linarith
  have h_lt : (C.card : Rat) < ((Finset.VTCode n 0).card : Rat) + 1 :=
    lt_of_le_of_lt h_card_le h_sub_vt0
  have h_nat_lt : C.card < (Finset.VTCode n 0).card + 1 := by exact_mod_cast h_lt
  omega

/-! ### Wormhole `W10` (`P2 x P3 x P7`): Free-Sign Row Majorant & `n >= 10` Master Closure -/

/-- Trans-horizon (`10 <= n`) interior Kempe-defect completion predicate (`P3` Open Gate #1):
past `n = 9`, boundary monopoles/2-run walls absorb endpoint holes and interior reverse-Kempe
closure lifts any SDECC `C` to a perfect shadow partition of size `>= C.card`. -/
def InteriorReverseKempeClosure (n : Nat) : Prop :=
  10 ≤ n → ∀ C : Finset (List.Vector B n), is_OptimalCodeCandidate C →
    ∃ C_perf : Finset (List.Vector B n), is_PerfectCodeCandidate C_perf ∧ C.card ≤ C_perf.card

/-- Free-sign transpose row-majorant predicate (`P7` Open Gate #2 refinement): unlike general
packing duals (`0 <= u y`), exact covers satisfy `A_n^T c = 1` with equality, so an **arbitrary
signed** potential `psi : List.Vector B (n - 1) -> Rat` (`psi y < 0` permitted!) with
`1 <= sum_{y in dS x} psi y` and `sum_y psi y < |VT_0(n)| + 1` bounds every exact cover! -/
def FreeSignRowMajorantBridge (n : Nat) : Prop :=
  0 < n → ∃ psi : List.Vector B (n - 1) → Rat,
    (∀ x : List.Vector B n, (1 : Rat) ≤ ∑ y ∈ dS x, psi y) ∧
      (∑ y : List.Vector B (n - 1), psi y) < ((Finset.VTCode n 0).card : Rat) + 1

/-- Verified Crystallization of `W10` (Part A): `FreeSignRowMajorantBridge n` implies
`PerfectUpperBridge n` for `0 < n` **without any non-negativity assumption on `psi`**! -/
theorem wormhole_W10_free_sign_row_majorant_imp_PerfectUpperBridge {n : Nat} (hn : 0 < n)
    (hMaj : FreeSignRowMajorantBridge n) :
    PerfectUpperBridge n := by
  obtain ⟨psi, h_cover, h_cap⟩ := hMaj hn
  intro c hc
  cases n with
  | zero => omega
  | succ m =>
    have h_pt : ∀ x : List.Vector B (m + 1),
        (c x : Rat) ≤ (c x : Rat) * (∑ y ∈ dS x, psi y) := by
      intro x
      have hc_nonneg : (0 : Rat) ≤ (c x : Rat) := Nat.cast_nonneg (c x)
      have h_mul := mul_le_mul_of_nonneg_left (h_cover x) hc_nonneg
      simpa using h_mul
    have h_sum_le :
        (∑ x : List.Vector B (m + 1), (c x : Rat)) ≤
          ∑ x : List.Vector B (m + 1), (c x : Rat) * (∑ y ∈ dS x, psi y) :=
      Finset.sum_le_sum (fun x _ => h_pt x)
    have h_bilinear :
        (∑ x : List.Vector B (m + 1), (c x : Rat) * (∑ y ∈ dS x, psi y)) =
          ∑ y : List.Vector B (m + 1 - 1), psi y := by
      have h_row : ∀ x : List.Vector B (m + 1),
          (c x : Rat) * (∑ y ∈ dS x, psi y) =
            ∑ y : List.Vector B (m + 1 - 1),
              ((A_mat (m + 1) (m + 1) x y * c x : Nat) : Rat) * psi y := by
        intro x
        rw [sum_dS_eq_sum_ite x psi, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        dsimp [A_mat]
        have h_cum : cumulativeDels x (m + 1) = dS x := rfl
        rw [h_cum]
        by_cases hy : y ∈ dS x <;> simp
      rw [Finset.sum_congr rfl (fun x _ => h_row x), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul]
      have h_col_nat : (∑ x : List.Vector B (m + 1), A_mat (m + 1) (m + 1) x y * c x) = 1 := hc y
      have h_col_rat :
          (∑ x : List.Vector B (m + 1),
            ((A_mat (m + 1) (m + 1) x y * c x : Nat) : Rat)) = (1 : Rat) := by
        exact_mod_cast h_col_nat
      rw [h_col_rat, one_mul]
    have h_lt_rat :
        ((∑ x : List.Vector B (m + 1), c x : Nat) : Rat) <
          ((Finset.VTCode (m + 1) 0).card : Rat) + 1 := by
      push_cast
      linarith
    have h_lt_nat :
        (∑ x : List.Vector B (m + 1), c x) < (Finset.VTCode (m + 1) 0).card + 1 := by
      exact_mod_cast h_lt_rat
    omega

/-- Verified Crystallization of `W10` (Part B): Trans-Horizon `n >= 10` Master Closure.
Combining unconditional `n <= 9` optimality (`RootDualCertificates` + `RootDualN9`) with
`InteriorReverseKempeClosure n` and `FreeSignRowMajorantBridge n` closes `|C| <= |VT_0(n)|`
for all `n : Nat`. -/
theorem wormhole_W10_trans_horizon_n10_master_closure {n : Nat}
    (hBase9 : n ≤ 9 → ∀ C' : Finset (List.Vector B n),
      is_OptimalCodeCandidate C' → C'.card ≤ (Finset.VTCode n 0).card)
    (hKempe10 : InteriorReverseKempeClosure n)
    (hMaj10 : 10 ≤ n → FreeSignRowMajorantBridge n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  by_cases hn9 : n ≤ 9
  · exact hBase9 hn9 C hC
  · have hn10 : 10 ≤ n := by omega
    have hn_pos : 0 < n := by omega
    obtain ⟨C_perf, hPerf, hCardLe⟩ := hKempe10 hn10 C hC
    have hUpper : PerfectUpperBridge n :=
      wormhole_W10_free_sign_row_majorant_imp_PerfectUpperBridge hn_pos (hMaj10 hn10)
    exact le_trans hCardLe (vt0_is_optimal_perfect_of_upper hUpper C_perf hPerf)

/-! ### Wormhole `W11` (`P6 x P5`): Adjacent-Transposition Dipole & Clique-Cover Stratum Bound -/

lemma card_inter_conflict_clique_le_one {n : Nat}
    (C K : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (hK : ∀ x ∈ K, ∀ z ∈ K, x ≠ z → ¬ Disjoint (dS x) (dS z)) :
    (C ∩ K).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx z hz
  by_contra hne
  simp only [Finset.mem_inter] at hx hz
  exact hK x hx.2 z hz.2 hne (hC x hx.1 z hz.1 hne)

/-- Verified Crystallization of `W11`: if any prefix/run stratum `S` is covered by a family `P`
of deletion-conflict cliques (singletons, adjacent-transposition `01 <-> 10` dipoles, or 10-state
conflict-DFA cliques), then `(C cap S).card <= P.card` for every `is_OptimalCodeCandidate C`. -/
theorem wormhole_W11_dipole_clique_cover_stratum_bound {n : Nat}
    (C S : Finset (List.Vector B n))
    (P : Finset (Finset (List.Vector B n)))
    (hC : is_OptimalCodeCandidate C)
    (hP_cliques : ∀ K ∈ P, ∀ x ∈ K, ∀ z ∈ K, x ≠ z → ¬ Disjoint (dS x) (dS z))
    (hS_cov : S ⊆ P.biUnion id) :
    (C ∩ S).card ≤ P.card := by
  have h_sub : C ∩ S ⊆ P.biUnion (fun K => C ∩ K) := by
    intro x hx
    simp only [Finset.mem_inter] at hx
    have hxU := hS_cov hx.2
    simp only [Finset.mem_biUnion, id_eq] at hxU ⊢
    obtain ⟨K, hKP, hxK⟩ := hxU
    exact ⟨K, hKP, Finset.mem_inter.mpr ⟨hx.1, hxK⟩⟩
  calc
    (C ∩ S).card ≤ (P.biUnion (fun K => C ∩ K)).card := Finset.card_le_card h_sub
    _ ≤ ∑ K ∈ P, (C ∩ K).card := Finset.card_biUnion_le
    _ ≤ ∑ _K ∈ P, 1 := Finset.sum_le_sum (fun K hKP =>
        card_inter_conflict_clique_le_one C K hC (hP_cliques K hKP))
    _ = P.card := by simp [Finset.sum_const]

/-! ### Wormhole `W12` (`P1 x P8`): Exact Shadow-Hole Double-Counting & Run-Excess Hierarchy -/

/-- The set of uncovered length-`(n - 1)` deletion shadows (`Hole(C) = Sigma^{n-1} \ dS(C)`). -/
def uncoveredShadows {n : Nat} (C : Finset (List.Vector B n)) :
    Finset (List.Vector B (n - 1)) :=
  Finset.univ \ C.biUnion dS

/-- Verified Crystallization of `W12` (Part A — Pillar 8 Exact Shadow-Degree Conservation):
for every `is_OptimalCodeCandidate C`, the sum of run-counts plus the number of uncovered shadows
equals `2 ^ (n - 1)` identically. -/
theorem wormhole_W12_shadow_hole_double_counting {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (∑ x ∈ C, (dS x).card) + (uncoveredShadows C).card = 2 ^ (n - 1) := by
  unfold uncoveredShadows
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS := hC
  rw [← Finset.card_biUnion h_disj]
  have h_sub : C.biUnion dS ⊆ (Finset.univ : Finset (List.Vector B (n - 1))) :=
    Finset.subset_univ _
  have h_le : (C.biUnion dS).card ≤ (Finset.univ : Finset (List.Vector B (n - 1))).card :=
    Finset.card_le_card h_sub
  rw [Finset.card_sdiff, Finset.inter_univ, Nat.add_sub_of_le h_le]
  simp

/-- Verified Crystallization of `W12` (Part B — Pillar 1 Weighted Run-Excess Hierarchy):
for any integer reference scale `W : Int` and any `is_OptimalCodeCandidate C`,
`W * |C| + |Uncovered(C)| = 2^(n - 1) + sum_{x in C} (W - |dS(x)|)`, so dominating the net
hole-penalized run excess against any perfect reference code `V0` (such as `VT_0(n)`) with
`0 < W` proves `C.card <= V0.card`! -/
theorem wormhole_W12_weighted_run_excess_hierarchy_closes {n : Nat}
    (W : Int) (hW : 0 < W)
    (C V0 : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C)
    (hV0 : is_PerfectCodeCandidate V0)
    (h_excess_lt :
      (∑ x ∈ C, (W - ((dS x).card : Int))) - ((uncoveredShadows C).card : Int) <
        (∑ v ∈ V0, (W - ((dS v).card : Int))) + W) :
    C.card ≤ V0.card := by
  have h_dc_C_nat := wormhole_W12_shadow_hole_double_counting C hC
  have h_dc_C :
      (∑ x ∈ C, ((dS x).card : Int)) + ((uncoveredShadows C).card : Int) =
        (2 ^ (n - 1) : Int) := by
    exact_mod_cast h_dc_C_nat
  have h_dc_V0_nat := wormhole_W12_shadow_hole_double_counting V0 hV0.1
  have h_V0_holes : (uncoveredShadows V0).card = 0 := by
    simp [uncoveredShadows, hV0.2]
  rw [h_V0_holes, Nat.add_zero] at h_dc_V0_nat
  have h_dc_V0 : (∑ v ∈ V0, ((dS v).card : Int)) = (2 ^ (n - 1) : Int) := by
    exact_mod_cast h_dc_V0_nat
  have h_expand_C :
      (∑ x ∈ C, (W - ((dS x).card : Int))) =
        (C.card : Int) * W - ∑ x ∈ C, ((dS x).card : Int) := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const]
  have h_expand_V0 :
      (∑ v ∈ V0, (W - ((dS v).card : Int))) =
        (V0.card : Int) * W - ∑ v ∈ V0, ((dS v).card : Int) := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const]
  have h_diff_mul : ((C.card : Int) - (V0.card : Int)) * W < 1 * W := by
    linarith
  have h_diff_lt : (C.card : Int) - (V0.card : Int) < 1 := by
    nlinarith
  omega

end VTlean.EigenRound4Wormholes
