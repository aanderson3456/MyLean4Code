/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Progressive

/-!
# Min-Plus Tropical Bellman Cover Bounds over Progressive Deletion Potentials

This module formalizes Pillar 6 of the VT Optimality Proof DAG: certifying fractional
shadow-cover lower bounds `1 ≤ ∑ y ∈ dS x, u y` (and hence global code cardinality bounds
`(C.card : Rat) ≤ ∑ y, u y` for every single-deletion-correcting code `C`) via a finite-state
prefix automaton `runState` and a min-plus tropical Bellman potential `Φ`.

Because `Progressive.delta_P_eq_zero` proves that the progressive deletion potential `P x k u`
has zero increment inside contiguous runs, the Bellman step obligation reduces inside every run
to simple state-potential monotonicity `Φ (k + 2) q' ≤ Φ (k + 1) q`.
-/

open B List.Vector Finset

section RunStateBellman

variable {n : Nat} {Q : Type*}

/-- Deterministic finite-state prefix runner scanning `x : List.Vector B n` up to prefix `k`. -/
def runState (step : Q → B → Q) (q0 : Q) (x : List.Vector B n) : Nat → Q
  | 0 => q0
  | k + 1 => step (runState step q0 x k) (x.val.getD k B.O)

@[simp]
lemma runState_zero (step : Q → B → Q) (q0 : Q) (x : List.Vector B n) :
    runState step q0 x 0 = q0 :=
  rfl

@[simp]
lemma runState_succ (step : Q → B → Q) (q0 : Q) (x : List.Vector B n) (k : Nat) :
    runState step q0 x (k + 1) = step (runState step q0 x k) (x.val.getD k B.O) :=
  rfl

/-- Inside any contiguous run (`x[k'+1] = x[k']`), the progressive shadow increment vanishes
by `delta_P_eq_zero`, so any valid Bellman potential step is non-increasing. -/
lemma bellman_step_inside_run_le (step : Q → B → Q) (q0 : Q)
    (u : List.Vector B (n - 1) → Rat) (Φ : Nat → Q → Rat)
    (x : List.Vector B n) (k' : Nat) (hk : k' + 1 < n)
    (h_eq : x.val.getD (k' + 1) B.O = x.val.getD k' B.O)
    (h_step : ∀ k < n,
      Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k) ≤
        P x (k + 1) u - P x k u) :
    Φ (k' + 2) (runState step q0 x (k' + 2)) ≤
      Φ (k' + 1) (runState step q0 x (k' + 1)) := by
  have h_bound := h_step (k' + 1) hk
  have h_zero := delta_P_eq_zero x k' hk h_eq u
  linarith

/-- Telescoping the Bellman step inequality up to any prefix `m ≤ n` bounds the automaton
potential gain `Φ m (runState step q0 x m) - Φ 0 q0` by the progressive potential `P x m u`. -/
lemma tropical_bellman_prefix_le_P (step : Q → B → Q) (q0 : Q)
    (u : List.Vector B (n - 1) → Rat) (Φ : Nat → Q → Rat)
    (x : List.Vector B n) (m : Nat) (hm : m ≤ n)
    (h_step : ∀ k < n,
      Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k) ≤
        P x (k + 1) u - P x k u) :
    Φ m (runState step q0 x m) - Φ 0 q0 ≤ P x m u := by
  have h_tel_phi :
      (∑ k ∈ Finset.range m,
        (Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k))) =
      Φ m (runState step q0 x m) - Φ 0 q0 :=
    sum_range_telescope (fun k => Φ k (runState step q0 x k)) m
  have h_tel_P :
      (∑ k ∈ Finset.range m, (P x (k + 1) u - P x k u)) = P x m u := by
    have h1 := sum_range_telescope (fun k => P x k u) m
    rw [P_zero, sub_zero] at h1
    exact h1
  have h_sum_le :
      (∑ k ∈ Finset.range m,
        (Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k))) ≤
      ∑ k ∈ Finset.range m, (P x (k + 1) u - P x k u) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk_lt_m : k < m := Finset.mem_range.mp hk
    exact h_step k (Nat.lt_of_lt_of_le hk_lt_m hm)
  linarith

/-- Pointwise fractional-cover certificate: if the Bellman potential gains at least `1` across
length `n` (`0 < n`), then every codeword's deletion sphere `dS x` accumulates weight `≥ 1`. -/
lemma tropical_bellman_pointwise_cover (hn : 0 < n) (step : Q → B → Q) (q0 : Q)
    (u : List.Vector B (n - 1) → Rat) (Φ : Nat → Q → Rat)
    (h_step : ∀ x : List.Vector B n, ∀ k < n,
      Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k) ≤
        P x (k + 1) u - P x k u)
    (h_term : ∀ x : List.Vector B n, 1 ≤ Φ n (runState step q0 x n) - Φ 0 q0)
    (x : List.Vector B n) :
    1 ≤ ∑ y ∈ dS x, u y := by
  have h_le_P : Φ n (runState step q0 x n) - Φ 0 q0 ≤ P x n u :=
    tropical_bellman_prefix_le_P step q0 u Φ x n (Nat.le_refl n) (h_step x)
  have h_one := h_term x
  rw [P_n_eq_sum_dS x hn u] at h_le_P
  linarith

/-- **Min-Plus Tropical Bellman Cover Bound**: Any non-negative shadow potential `u` certified
along prefix automaton trajectories `runState step q0 x` by a Bellman minorant `Φ` with terminal
gain `≥ 1` upper-bounds `(C.card : Rat)` by `∑ y, u y` for every single-deletion code `C`. -/
theorem tropical_bellman_cover_bound (hn : 0 < n) (step : Q → B → Q) (q0 : Q)
    (u : List.Vector B (n - 1) → Rat) (Φ : Nat → Q → Rat)
    (hu_nonneg : ∀ y : List.Vector B (n - 1), 0 ≤ u y)
    (h_step : ∀ x : List.Vector B n, ∀ k < n,
      Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k) ≤
        P x (k + 1) u - P x k u)
    (h_term : ∀ x : List.Vector B n, 1 ≤ Φ n (runState step q0 x n) - Φ 0 q0)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u y := by
  apply lp_fractional_cover_bound C hC u hu_nonneg
  intro x
  exact tropical_bellman_pointwise_cover hn step q0 u Φ h_step h_term x

/-- Fractional `C_2`-dominance monotonicity: whenever `dS v ⊆ dS w` and `u ≥ 0`, any shadow
cover threshold satisfied at `v` transfers automatically to the dominated word `w`. -/
lemma P_le_P_of_dS_subset (hn : 0 < n) (u : List.Vector B (n - 1) → Rat)
    (hu_nonneg : ∀ y : List.Vector B (n - 1), 0 ≤ u y)
    {v w : List.Vector B n} (h_sub : dS v ⊆ dS w) :
    P v n u ≤ P w n u := by
  rw [P_n_eq_sum_dS v hn u, P_n_eq_sum_dS w hn u]
  exact Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun y _ _ => hu_nonneg y)

/-- Bundled min-plus tropical progressive automaton certificate on `List.Vector B n`. -/
structure TropicalProgressiveAutomaton (n : Nat) (Q : Type*) where
  /-- Prefix state transition function over the binary alphabet `B`. -/
  step : Q → B → Q
  /-- Initial automaton state at prefix `k = 0`. -/
  q0 : Q
  /-- Non-negative rational dual shadow weight on `{0,1}^{n-1}`. -/
  u : List.Vector B (n - 1) → Rat
  /-- Stage-indexed min-plus Bellman potential minorizing `Progressive.P`. -/
  Φ : Nat → Q → Rat
  /-- Pointwise non-negativity of the dual shadow potential. -/
  u_nonneg : ∀ y : List.Vector B (n - 1), 0 ≤ u y
  /-- Stepwise Bellman minorization of progressive deletion increments. -/
  step_minorant : ∀ x : List.Vector B n, ∀ k < n,
    Φ (k + 1) (runState step q0 x (k + 1)) - Φ k (runState step q0 x k) ≤
      P x (k + 1) u - P x k u
  /-- Terminal coverage threshold `≥ 1` across all words of length `n`. -/
  terminal_cover : ∀ x : List.Vector B n, 1 ≤ Φ n (runState step q0 x n) - Φ 0 q0

/-- Bundled cardinality bound induced by any `TropicalProgressiveAutomaton`. -/
theorem TropicalProgressiveAutomaton.card_le_sum_u {n : Nat} {Q : Type*} (hn : 0 < n)
    (A : TropicalProgressiveAutomaton n Q)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), A.u y :=
  tropical_bellman_cover_bound hn A.step A.q0 A.u A.Φ
    A.u_nonneg A.step_minorant A.terminal_cover C hC

end RunStateBellman
