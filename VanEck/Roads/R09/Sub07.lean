/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 09.07 — Collatz–Wielandt Positive-Eigenvector Path Counting & Topological Entropy
Upper Bounds for Clamped-Age 2-Free Automata (`A_2`, `A_3`).
-/
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R09Sub07

open Road09

/-!
## Section 1: Collatz–Wielandt Positive-Eigenvector Path Counting Toolkit
-/

/-- All valid `L`-step label words from `s` over `lbls` under deterministic next-state `next`. -/
def validWords {S Lbl : Type*} (next : S → Lbl → Option S) (lbls : List Lbl) :
    ℕ → S → List (List Lbl)
  | 0, _ => [[]]
  | L + 1, s =>
    lbls.flatMap (fun a =>
      match next s a with
      | none => []
      | some s' => (validWords next lbls L s').map (fun word => a :: word))

/-- Outgoing transfer operator summing `w s'` across all `a ∈ lbls` with `next s a = some s'`. -/
def stepSum {S Lbl : Type*} (next : S → Lbl → Option S) (lbls : List Lbl)
    (w : S → ℕ) (s : S) : ℕ :=
  ((lbls.filterMap (next s)).map w).sum

/-- Observed `L`-step label word `[lbl start, ..., lbl (start + L - 1)]` along a trajectory. -/
def walkWord {Lbl : Type*} (lbl : ℕ → Lbl) : ℕ → ℕ → List Lbl
  | _, 0 => []
  | start, L + 1 => lbl start :: walkWord lbl (start + 1) L

/-- Step identity for `validWords` and linear-scaling monotonicity of `stepSum`. -/
lemma validWords_step_and_mono {S Lbl : Type*} (next : S → Lbl → Option S)
    (lbls : List Lbl) (L c d : ℕ) (f g : S → ℕ) (s : S) :
    (validWords next lbls (L + 1) s).length =
        stepSum next lbls (fun s' => (validWords next lbls L s').length) s ∧
      ((∀ s', c * f s' ≤ d * g s') →
        c * stepSum next lbls f s ≤ d * stepSum next lbls g s) := by {
  have h_gen : ∀ (as : List Lbl),
      (as.flatMap (fun a =>
        match next s a with
        | none => []
        | some s' => (validWords next lbls L s').map (fun word => a :: word))).length =
        ((as.filterMap (next s)).map (fun s' => (validWords next lbls L s').length)).sum ∧
      ((∀ s', c * f s' ≤ d * g s') →
        c * ((as.filterMap (next s)).map f).sum ≤ d * ((as.filterMap (next s)).map g).sum) := by {
    intro as
    induction as with
    | nil => simp
    | cons a rest ih =>
      rcases ih with ⟨ih_len, ih_mono⟩
      cases hn : next s a with
      | none =>
        simp only [List.flatMap_cons, List.filterMap_cons, hn, List.nil_append]
        exact ⟨ih_len, ih_mono⟩
      | some s' =>
        simp only [List.flatMap_cons, List.filterMap_cons, hn, List.length_append,
          List.length_map, List.map_cons, List.sum_cons]
        refine ⟨by { rw [ih_len] }, fun hfg => ?_⟩
        have hs' := hfg s'
        have hrest := ih_mono hfg
        rw [Nat.mul_add, Nat.mul_add]
        omega
  }
  exact h_gen lbls
}

/-- **Collatz–Wielandt Positive-Eigenvector Path-Counting Theorem**:
any positive weight `1 ≤ w s ≤ W_max` satisfying `q * ∑_{a : valid} w(next s a) ≤ p * w s`
bounds `L`-step valid words from `s` by `q^L * |validWords L s| ≤ p^L * w s ≤ W_max * p^L`. -/
theorem collatz_wielandt_word_bound {S Lbl : Type*}
    (next : S → Lbl → Option S) (lbls : List Lbl) (w : S → ℕ) (W_max p q : ℕ)
    (hw_pos : ∀ s, 1 ≤ w s) (hw_max : ∀ s, w s ≤ W_max)
    (h_cw : ∀ s, q * stepSum next lbls w s ≤ p * w s) (L : ℕ) (s : S) :
    q ^ L * (validWords next lbls L s).length ≤ p ^ L * w s ∧
      q ^ L * (validWords next lbls L s).length ≤ W_max * p ^ L := by {
  have h_main : ∀ k x, q ^ k * (validWords next lbls k x).length ≤ p ^ k * w x := by {
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Nat.pow_zero, validWords, List.length_singleton, Nat.one_mul]
      exact hw_pos x
    | succ n ih =>
      intro x
      rcases validWords_step_and_mono next lbls n (q ^ n) (p ^ n)
        (fun s' => (validWords next lbls n s').length) w x with ⟨h_len, h_mono⟩
      have h1 := Nat.mul_le_mul_left q (h_mono ih)
      have h2 := Nat.mul_le_mul_left (p ^ n) (h_cw x)
      rw [Nat.pow_succ', Nat.mul_assoc, h_len]
      refine le_trans h1 ?_
      have h_comm : q * (p ^ n * stepSum next lbls w x) =
          p ^ n * (q * stepSum next lbls w x) := by { ring }
      have h_pow : p ^ n * (p * w x) = p ^ (n + 1) * w x := by { ring }
      rw [h_comm, ← h_pow]
      exact h2
  }
  have hs := h_main L s
  refine ⟨hs, le_trans hs ?_⟩
  rw [Nat.mul_comm W_max (p ^ L)]
  exact Nat.mul_le_mul_left (p ^ L) (hw_max s)
}

/-- **Rational Collatz–Wielandt Exponential Word-Count Corollary**:
for `1 ≤ q`, `|validWords L s| ≤ w(s) * (p / q)^L ≤ W_max * (p / q)^L` over `ℚ`. -/
theorem collatz_wielandt_word_bound_rat {S Lbl : Type*}
    (next : S → Lbl → Option S) (lbls : List Lbl) (w : S → ℕ) (W_max p q : ℕ)
    (hq : 1 ≤ q) (hw_pos : ∀ s, 1 ≤ w s) (hw_max : ∀ s, w s ≤ W_max)
    (h_cw : ∀ s, q * stepSum next lbls w s ≤ p * w s) (L : ℕ) (s : S) :
    ((validWords next lbls L s).length : ℚ) ≤ (w s : ℚ) * ((p : ℚ) / (q : ℚ)) ^ L ∧
      ((validWords next lbls L s).length : ℚ) ≤ (W_max : ℚ) * ((p : ℚ) / (q : ℚ)) ^ L := by {
  rcases collatz_wielandt_word_bound next lbls w W_max p q hw_pos hw_max h_cw L s with ⟨h1, h2⟩
  have hq_pos : (0 : ℚ) < (q : ℚ) ^ L := pow_pos (by { exact_mod_cast hq }) L
  have hc1 : (((q ^ L * (validWords next lbls L s).length : ℕ)) : ℚ) ≤
      (((p ^ L * w s : ℕ)) : ℚ) := by { exact_mod_cast h1 }
  have hc2 : (((q ^ L * (validWords next lbls L s).length : ℕ)) : ℚ) ≤
      (((W_max * p ^ L : ℕ)) : ℚ) := by { exact_mod_cast h2 }
  push_cast at hc1 hc2
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨(le_div_iff₀ hq_pos).mpr (by { linarith }),
    (le_div_iff₀ hq_pos).mpr (by { linarith })⟩
}

/-- Every valid `L`-step deterministic trajectory realizes `walkWord lbl start L ∈ validWords`,
and symbol projection commutes with `walkWord`. -/
lemma walkWord_mem_and_map {S Lbl Lbl2 : Type*} (next : S → Lbl → Option S)
    (lbls : List Lbl) (proj : Lbl → Lbl2) (st : ℕ → S) (lbl : ℕ → Lbl)
    (lbl2 : ℕ → Lbl2) (start L : ℕ)
    (h_walk : ∀ t < L, lbl (start + t) ∈ lbls ∧ proj (lbl (start + t)) = lbl2 (start + t) ∧
      next (st (start + t)) (lbl (start + t)) = some (st (start + t + 1))) :
    walkWord lbl start L ∈ validWords next lbls L (st start) ∧
      (walkWord lbl start L).map proj = walkWord lbl2 start L := by {
  induction L generalizing start with
  | zero =>
    simp [walkWord, validWords]
  | succ n ih =>
    have h0 := h_walk 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero] at h0
    have h_sub := ih (start + 1) (fun t ht => by {
      have h_t := h_walk (t + 1) (Nat.succ_lt_succ ht)
      have ha1 : start + (t + 1) = start + 1 + t := by { omega }
      rwa [ha1] at h_t
    })
    refine ⟨List.mem_flatMap.mpr ⟨lbl start, h0.1, ?_⟩, ?_⟩
    · rw [h0.2.2]
      exact List.mem_map.mpr ⟨walkWord lbl (start + 1) n, h_sub.1, rfl⟩
    · simp only [walkWord, List.map_cons, h0.2.1, h_sub.2]
}

/-!
## Section 2: Deterministic Action Lifting of `A_H` & Pure-Constructor `WTree` Verifier
-/

/-- Pure-constructor binary tree storing positive integer Perron–Frobenius weights. -/
inductive WTree where
  | emp : WTree
  | lf : ℕ → WTree
  | br : WTree → WTree → WTree

/-- `O(d)` weight lookup in `WTree` (defaulting to `1` outside `wroot`). -/
def wAt : ℕ → WTree → ℕ → ℕ
  | 0, .lf w, _ => w
  | d + 1, .br l r, k => if k % 2 = 0 then wAt d l (k / 2) else wAt d r (k / 2)
  | _, _, _ => 1

/-- Extract `(SymState, dstIds)` from a depth-`d` `MTree` leaf at `k`. -/
def mGetOuts : ℕ → MTree → ℕ → Option (SymState × List ℕ)
  | 0, .leaf s dsts _, _ => some (s, dsts)
  | d + 1, .br l r, k => if k % 2 = 0 then mGetOuts d l (k / 2) else mGetOuts d r (k / 2)
  | _, _, _ => none

/-- Deterministic micro-label `(lbl.1, s'.2.2)` and coarse projection back to `StepLbl`. -/
def microLbl (s' : SymState) (lbl : StepLbl) : StepLbl := (lbl.1, s'.2.2)
def coarseLbl (H : ℕ) (a : StepLbl) : StepLbl := if a.1 = 2 then (2, H + 1) else a
def obsMicro (g : ℕ → ℕ) (H A t : ℕ) : StepLbl :=
  microLbl (observeNorm g H A (t + 1)) (observeLbl g H (A + t))

/-- Enumerate `(kind, start), ..., (kind, start + rem - 1)`. -/
def rangeLbls (kind : ℕ) : ℕ → ℕ → List StepLbl
  | _, 0 => []
  | start, rem + 1 => (kind, start) :: rangeLbls kind (start + 1) rem

/-- Deterministic `(2H + 1)`-symbol micro-label alphabet of `A_H` (excluding local gap `2`). -/
def actLbls (H : ℕ) : List StepLbl :=
  [(1, 0)] ++ ((rangeLbls 0 1 H).filter (fun a => a.2 != 2)) ++ rangeLbls 2 0 (H + 1)

/-- Scan zipped `(stepOutNorm H s)` and `dsts` for micro-label `a` using primitive `==`. -/
def findNextId (a : StepLbl) : List (SymState × StepLbl) → List ℕ → Option ℕ
  | (s', lbl) :: restS, dstId :: restI =>
    if microLbl s' lbl == a then some dstId else findNextId a restS restI
  | _, _ => none

/-- Deterministic next-state transition function on `MTree` IDs for horizon `H`. -/
def nextAutoId (H d : ℕ) (root : MTree) (id : ℕ) (a : StepLbl) : Option ℕ :=
  match mGetOuts d root id with
  | none => none
  | some (s, dsts) => findNextId a (stepOutNorm H s) dsts

/-- Zero-proof-term `Bool` check that every outgoing edge of `(s, dsts)` resolves in `root`. -/
def zipCheckOuts (H d : ℕ) (root : MTree) (allOuts : List (SymState × StepLbl))
    (allDsts : List ℕ) : List (SymState × StepLbl) → List ℕ → Bool
  | [], [] => true
  | (s', lbl) :: restS, dstId :: restI =>
    let a := microLbl s' lbl
    (actLbls H).contains a && (coarseLbl H a == lbl) &&
      (findNextId a allOuts allDsts == some dstId) &&
      (match mGetOuts d root dstId with
        | none => false
        | some (s_dst, _) => s_dst == s') &&
      zipCheckOuts H d root allOuts allDsts restS restI
  | _, _ => false

/-- Zero-proof-term `Bool` check at a single `(MTree, WTree)` leaf. -/
def checkCWLeaf (H d W_max p q : ℕ) (root : MTree) (wroot : WTree)
    (w : ℕ) (dsts : List ℕ) (outs : List (SymState × StepLbl)) : Bool :=
  let outSum := (((actLbls H).filterMap (fun a => findNextId a outs dsts)).map (wAt d wroot)).sum
  Nat.ble 1 w && Nat.ble w W_max && Nat.ble (q * outSum) (p * w) &&
    zipCheckOuts H d root outs dsts outs dsts

/-- Traverse `MTree` and `WTree` in lockstep verifying positive-eigenvector and edge invariants. -/
def verifyCWSub (H d W_max p q : ℕ) (root : MTree) (wroot : WTree) : MTree → WTree → Bool
  | .empty, .emp => true
  | .leaf s dsts _, .lf w => checkCWLeaf H d W_max p q root wroot w dsts (stepOutNorm H s)
  | .br l r, .br wl wr =>
    verifyCWSub H d W_max p q root wroot l wl && verifyCWSub H d W_max p q root wroot r wr
  | _, _ => false

/-- Zero-proof-term `Bool` check of initial states `initStates H` against `initIds`. -/
def zipCheckInits (d : ℕ) (root : MTree) : List SymState → List ℕ → Bool
  | [], [] => true
  | s :: restS, id :: restI =>
    (match mGetOuts d root id with
      | none => false
      | some (s_st, _) => s_st == s) && zipCheckInits d root restS restI
  | _, _ => false

/-- Full Collatz–Wielandt positive-eigenvector certificate verifier at horizon `H`. -/
def verifyCWCert (H d W_max p q : ℕ) (root : MTree) (wroot : WTree) (initIds : List ℕ) : Bool :=
  Nat.ble 1 W_max && zipCheckInits d root (initStates H) initIds &&
    verifyCWSub H d W_max p q root wroot root wroot

/-- All `L`-step coarse `StepLbl` words generated from `initIds` in `A_H`. -/
def horizonWords (H d : ℕ) (root : MTree) (initIds : List ℕ) (L : ℕ) : List (List StepLbl) :=
  initIds.flatMap (fun id0 =>
    (validWords (nextAutoId H d root) (actLbls H) L id0).map (List.map (coarseLbl H)))

/-- Extract initial state lookup from `zipCheckInits`. -/
lemma zipCheckInits_mem (d : ℕ) (root : MTree) :
    ∀ ss ids s0, zipCheckInits d root ss ids = true → s0 ∈ ss →
      ∃ id0 ∈ ids, ∃ d0, mGetOuts d root id0 = some (s0, d0) := by {
  intro ss
  induction ss with
  | nil =>
    intro _ _ _ hm
    nomatch hm
  | cons x rS ih =>
    intro ids s0 hv hm
    cases ids with
    | nil => nomatch hv
    | cons id0 rI =>
      simp only [zipCheckInits, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hm with rfl | htl
      · cases hg : mGetOuts d root id0 with
        | none =>
          rw [hg] at hv
          nomatch hv.1
        | some p0 =>
          rcases p0 with ⟨s_st, d0⟩
          rw [hg, beq_iff_eq] at hv
          exact ⟨id0, List.mem_cons_self, d0, hv.1 ▸ hg⟩
      · rcases ih rI s0 hv.2 htl with ⟨i1, hi1, d1, hg1⟩
        exact ⟨i1, List.mem_cons_of_mem _ hi1, d1, hg1⟩
}

/-- Extract deterministic outgoing edge resolution from `zipCheckOuts`. -/
lemma zipCheckOuts_mem (H d : ℕ) (root : MTree) (allO : List (SymState × StepLbl))
    (allD : List ℕ) :
    ∀ outs ids s' lbl, zipCheckOuts H d root allO allD outs ids = true → (s', lbl) ∈ outs →
      ∃ id' d', mGetOuts d root id' = some (s', d') ∧ microLbl s' lbl ∈ actLbls H ∧
        coarseLbl H (microLbl s' lbl) = lbl ∧
        findNextId (microLbl s' lbl) allO allD = some id' := by {
  intro outs
  induction outs with
  | nil =>
    intro _ _ _ _ hm
    nomatch hm
  | cons pair rS ih =>
    intro ids s' lbl hv hm
    cases ids with
    | nil => nomatch hv
    | cons dstId rI =>
      rcases pair with ⟨sx, lx⟩
      simp only [zipCheckOuts, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hv
      rcases List.mem_cons.mp hm with heq | htl
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        cases hg : mGetOuts d root dstId with
        | none =>
          rw [hg] at hv
          nomatch hv.1.2
        | some pd =>
          rcases pd with ⟨sd, dd⟩
          rw [hg, beq_iff_eq] at hv
          exact ⟨dstId, dd, hv.1.2 ▸ hg, hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2⟩
      · exact ih rI s' lbl hv.2 htl
}

/-- Trivial Collatz–Wielandt bound at out-of-tree nodes (`wAt = 1`, `mGetOuts = none`). -/
lemma cw_out_of_tree_bound (H d W_max p q m : ℕ) (root sub : MTree) (wroot wsub : WTree) (k : ℕ)
    (hW : 1 ≤ W_max) (hw : wAt m wsub k = 1) (hn : mGetOuts m sub k = none) :
    (1 ≤ wAt m wsub k ∧ wAt m wsub k ≤ W_max) ∧
      q * stepSum (nextAutoId H m sub) (actLbls H) (wAt d wroot) k ≤ p * wAt m wsub k ∧
      ∀ s dsts, mGetOuts m sub k = some (s, dsts) →
        zipCheckOuts H d root (stepOutNorm H s) dsts (stepOutNorm H s) dsts = true := by {
  have h0 : stepSum (nextAutoId H m sub) (actLbls H) (wAt d wroot) k = 0 := by {
    simp [stepSum, nextAutoId, hn]
  }
  rw [h0, hw]
  exact ⟨⟨le_rfl, hW⟩, Nat.zero_le _, fun _ _ hg => by { cases hn.symm.trans hg }⟩
}

/-- Soundness of `verifyCWSub`: yields global `wAt` eigenvector bounds and leaf edge resolution. -/
lemma verifyCWSub_sound (H d W_max p q : ℕ) (root : MTree) (wroot : WTree) (hW : 1 ≤ W_max) :
    ∀ (m : ℕ) (sub : MTree) (wsub : WTree) (k : ℕ),
      verifyCWSub H d W_max p q root wroot sub wsub = true →
      (1 ≤ wAt m wsub k ∧ wAt m wsub k ≤ W_max) ∧
        q * stepSum (nextAutoId H m sub) (actLbls H) (wAt d wroot) k ≤ p * wAt m wsub k ∧
        ∀ s dsts, mGetOuts m sub k = some (s, dsts) →
          zipCheckOuts H d root (stepOutNorm H s) dsts (stepOutNorm H s) dsts = true := by {
  have hdef := cw_out_of_tree_bound H d W_max p q
  intro m
  induction m with
  | zero =>
    intro sub wsub k
    match sub, wsub with
    | .empty, .emp => exact fun _ => hdef 0 root .empty wroot .emp k hW rfl rfl
    | .br l r, .br wl wr => exact fun _ => hdef 0 root (.br l r) wroot (.br wl wr) k hW rfl rfl
    | .leaf s dsts _, .lf w =>
      intro hv
      simp only [verifyCWSub, checkCWLeaf, Bool.and_eq_true, Nat.ble_eq] at hv
      refine ⟨hv.1.1, hv.1.2, fun s1 d1 hg => ?_⟩
      simp only [mGetOuts, Option.some.injEq, Prod.mk.injEq] at hg
      exact hg.1 ▸ hg.2 ▸ hv.2
    | .empty, .lf _ | .empty, .br _ _ | .leaf _ _ _, .emp
    | .leaf _ _ _, .br _ _ | .br _ _, .emp | .br _ _, .lf _ => exact fun hv => by { nomatch hv }
  | succ n ih =>
    intro sub wsub k
    match sub, wsub with
    | .empty, .emp => exact fun _ => hdef (n + 1) root .empty wroot .emp k hW rfl rfl
    | .leaf s dsts pl, .lf w =>
      exact fun _ => hdef (n + 1) root (.leaf s dsts pl) wroot (.lf w) k hW rfl rfl
    | .br l r, .br wl wr =>
      intro hv
      simp only [verifyCWSub, Bool.and_eq_true] at hv
      by_cases hk : k % 2 = 0
      · have hs : stepSum (nextAutoId H (n + 1) (.br l r)) (actLbls H) (wAt d wroot) k =
          stepSum (nextAutoId H n l) (actLbls H) (wAt d wroot) (k / 2) := by {
            simp [stepSum, nextAutoId, mGetOuts, hk] }
        simp only [wAt, mGetOuts, if_pos hk, hs]
        exact ih l wl (k / 2) hv.1
      · have hs : stepSum (nextAutoId H (n + 1) (.br l r)) (actLbls H) (wAt d wroot) k =
          stepSum (nextAutoId H n r) (actLbls H) (wAt d wroot) (k / 2) := by {
            simp [stepSum, nextAutoId, mGetOuts, hk] }
        simp only [wAt, mGetOuts, if_neg hk, hs]
        exact ih r wr (k / 2) hv.2
    | .empty, .lf _ | .empty, .br _ _ | .leaf _ _ _, .emp
    | .leaf _ _ _, .br _ _ | .br _ _, .emp | .br _ _, .lf _ => exact fun hv => by { nomatch hv }
}

/-- Trajectory soundness: every `2`-free, `(1, 1)`-free, post-`≤ H`-birth window `[A, A + L + 1]`
realizes `walkWord (fun t => observeLbl g H (A + t)) 0 L ∈ horizonWords H d root initIds L`. -/
lemma verifyCWCert_traj_mem (g : ℕ → ℕ) (M_0 H d W_max p q A L : ℕ)
    (root : MTree) (wroot : WTree) (initIds : List ℕ)
    (hH : 1 ≤ H) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hcert : verifyCWCert H d W_max p q root wroot initIds = true)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) :
    walkWord (fun t => observeLbl g H (A + t)) 0 L ∈ horizonWords H d root initIds L := by {
  simp only [verifyCWCert, Bool.and_eq_true, Nat.ble_eq] at hcert
  suffices h_walk : ∀ k ≤ L, ∃ ids : ℕ → ℕ, ids 0 ∈ initIds ∧
      (∃ dk, mGetOuts d root (ids k) = some (observeNorm g H A k, dk)) ∧
      ∀ t < k, obsMicro g H A t ∈ actLbls H ∧
        coarseLbl H (obsMicro g H A t) = observeLbl g H (A + t) ∧
        nextAutoId H d root (ids t) (obsMicro g H A t) = some (ids (t + 1)) by {
    rcases h_walk L le_rfl with ⟨ids, hid0, _, hsteps⟩
    rcases walkWord_mem_and_map (nextAutoId H d root) (actLbls H) (coarseLbl H)
      ids (obsMicro g H A) (fun t => observeLbl g H (A + t)) 0 L
      (fun t ht => by { simpa only [Nat.zero_add] using hsteps t ht }) with ⟨hm, hmp⟩
    exact List.mem_flatMap.mpr ⟨ids 0, hid0, List.mem_map.mpr ⟨_, hm, hmp⟩⟩
  }
  intro k hkL
  induction k with
  | zero =>
    rcases zipCheckInits_mem d root _ _ _ hcert.1.2
      (observeNorm_zero_mem_initStates g H A hH (hno2 A le_rfl (by { omega }))) with
      ⟨id0, hid0, d0, hg0⟩
    exact ⟨fun _ => id0, hid0, ⟨d0, hg0⟩, fun _ ht => by { omega }⟩
  | succ n ih =>
    rcases ih (by { omega }) with ⟨ids, hid0, ⟨dn, hgn⟩, hsteps⟩
    have hmem := observeNorm_mem_stepOutNorm g M_0 H A n h_rec hA
      (hno2 (A + n + 1) (by { omega }) (by { omega }))
      (hno2 (A + n + 2) (by { omega }) (by { omega }))
      (hno11 (A + n) (by { omega }) (by { omega })) (hpost n (by { omega }))
    have hzip := (verifyCWSub_sound H d W_max p q root wroot hcert.1.1 d root wroot (ids n)
      hcert.2).2.2 _ dn hgn
    rcases zipCheckOuts_mem H d root _ _ _ _ _ _ hzip hmem with
      ⟨id_nxt, d_nxt, hg_nxt, ha_mem, ha_crs, hfn⟩
    refine ⟨fun t => if t ≤ n then ids t else id_nxt, by { simp [hid0] },
      ⟨d_nxt, by { simp [hg_nxt] }⟩, fun t ht => ?_⟩
    dsimp only
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
    · rw [if_pos (Nat.le_of_lt hlt), if_pos (Nat.succ_le_of_lt hlt)]
      exact hsteps t hlt
    · rw [if_pos le_rfl, if_neg (by { omega })]
      exact ⟨ha_mem, ha_crs, by { simp [nextAutoId, hgn, obsMicro, hfn] }⟩
}

/-- Sum Collatz–Wielandt word bounds across a list of initial state IDs `ids`. -/
lemma horizonWords_length_le (H d p q L : ℕ) (root : MTree) (wroot : WTree) (ids : List ℕ)
    (hcw : ∀ id, q ^ L * (validWords (nextAutoId H d root) (actLbls H) L id).length ≤
      p ^ L * wAt d wroot id) :
    q ^ L * (horizonWords H d root ids L).length ≤ p ^ L * (ids.map (wAt d wroot)).sum := by {
  induction ids with
  | nil => simp [horizonWords]
  | cons id0 rest ih =>
    unfold horizonWords at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
      List.sum_cons, Nat.mul_add]
    have h0 := hcw id0
    omega
}

/-- **Master Certified Collatz–Wielandt Horizon Bridge**:
packages per-state `validWords` bounds, initial-language caps, and `IsVanEckFrom` factor bounds. -/
theorem verified_cw_horizon_bounds (H d W_max p q L : ℕ)
    (root : MTree) (wroot : WTree) (initIds : List ℕ)
    (hH : 1 ≤ H) (hcert : verifyCWCert H d W_max p q root wroot initIds = true) :
    (∀ id : ℕ,
      q ^ L * (validWords (nextAutoId H d root) (actLbls H) L id).length ≤
        p ^ L * wAt d wroot id ∧
      q ^ L * (validWords (nextAutoId H d root) (actLbls H) L id).length ≤ W_max * p ^ L) ∧
    q ^ L * (horizonWords H d root initIds L).length ≤
      p ^ L * (initIds.map (wAt d wroot)).sum ∧
    ∀ F : Finset (List StepLbl),
      (∀ w ∈ F, ∃ (g : ℕ → ℕ) (M_0 A : ℕ), IsVanEckFrom g M_0 ∧ M_0 ≤ A ∧
        (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) ∧
        (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
        (∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) ∧
        w = walkWord (fun t => observeLbl g H (A + t)) 0 L) →
      q ^ L * F.card ≤ p ^ L * (initIds.map (wAt d wroot)).sum := by {
  have hcert0 := hcert
  simp only [verifyCWCert, Bool.and_eq_true, Nat.ble_eq] at hcert0
  have hsub := fun id => verifyCWSub_sound H d W_max p q root wroot hcert0.1.1 d root wroot id
    hcert0.2
  have hcw := fun id => collatz_wielandt_word_bound (nextAutoId H d root) (actLbls H)
    (wAt d wroot) W_max p q (fun x => (hsub x).1.1) (fun x => (hsub x).1.2)
    (fun x => (hsub x).2.1) L id
  have hlang := horizonWords_length_le H d p q L root wroot initIds (fun id => (hcw id).1)
  refine ⟨hcw, hlang, fun F hF => ?_⟩
  classical
  have h_sub : F ⊆ (horizonWords H d root initIds L).toFinset := fun w hw => by {
    rcases hF w hw with ⟨g, M_0, A, h_rec, hA, hno2, hno11, hpost, rfl⟩
    exact List.mem_toFinset.mpr (verifyCWCert_traj_mem g M_0 H d W_max p q A L root wroot
      initIds hH h_rec hA hcert hno2 hno11 hpost)
  }
  exact le_trans (Nat.mul_le_mul_left (q ^ L) (le_trans (Finset.card_le_card h_sub)
    (List.toFinset_card_le _))) hlang
}

/-!
## Section 3: Perron–Frobenius Certificates (`H = 2, 3`) & Factor-Complexity Bounds
-/

/-- Optimal positive integer eigenvector for `A_2` at `p / q = 86 / 49 ≈ 1.755102`
(`λ_2 = ρ_plastic^2 ≈ 1.754878`, root of `λ^3 - 2λ^2 + λ - 1 = 0`). -/
def wtree_H2 : WTree :=
  .br
    (.br
      (.br (.br (.br (.lf 2013) (.lf 1519)) (.br (.lf 866) .emp))
        (.br (.br (.lf 2013) .emp) (.br (.lf 866) .emp)))
      (.br (.br (.br (.lf 3532) .emp) (.br (.lf 2666) .emp))
        (.br (.br (.lf 1147) .emp) (.br (.lf 1147) .emp))))
    (.br
      (.br (.br (.br (.lf 1519) .emp) (.br (.lf 2666) .emp))
        (.br (.br (.lf 2666) .emp) (.br (.lf 2666) .emp)))
      (.br (.br (.br (.lf 1519) .emp) (.br (.lf 1) .emp))
        (.br (.br (.lf 1519) .emp) (.br (.lf 2013) .emp))))

/-- Left half (`even` IDs) of the optimal positive integer eigenvector for `A_3` (`36 / 19`). -/
def wtree_H3_l : WTree :=
  .br
    (.br
      (.br
        (.br (.br (.br (.lf 2881) (.lf 1148)) (.br (.lf 2077) .emp))
          (.br (.br (.lf 3758) (.lf 1)) (.br (.lf 3358) .emp)))
        (.br (.br (.br (.lf 3253) (.lf 1230)) (.br (.lf 1107) .emp))
          (.br (.br (.lf 2639) (.lf 606)) (.br (.lf 150) .emp))))
      (.br
        (.br (.br (.br (.lf 1800) (.lf 910)) (.br (.lf 626) .emp))
          (.br (.br (.lf 1694) (.lf 606)) (.br (.lf 1148) .emp)))
        (.br (.br (.br (.lf 1852) (.lf 1927)) (.br (.lf 1771) .emp))
          (.br (.br (.lf 1432) (.lf 606)) (.br (.lf 538) .emp)))))
    (.br
      (.br
        (.br (.br (.br (.lf 2053) (.lf 2752)) (.br (.lf 1060) .emp))
          (.br (.br (.lf 2303) (.lf 1)) (.br (.lf 2095) .emp)))
        (.br (.br (.br (.lf 538) (.lf 284)) (.br (.lf 538) .emp))
          (.br (.br (.lf 2095) (.lf 1107)) (.br (.lf 626) .emp))))
      (.br
        (.br (.br (.br (.lf 2480) (.lf 1724)) (.br (.lf 1179) .emp))
          (.br (.br (.lf 1432) (.lf 2033)) (.br (.lf 2432) .emp)))
        (.br (.br (.br (.lf 1432) (.lf 284)) (.br (.lf 1432) .emp))
          (.br (.br (.lf 3038) (.lf 606)) (.br (.lf 1186) .emp)))))

/-- Right half (`odd` IDs) of the optimal positive integer eigenvector for `A_3` (`36 / 19`). -/
def wtree_H3_r : WTree :=
  .br
    (.br
      (.br
        (.br (.br (.br (.lf 2302) (.lf 626)) (.br (.lf 1018) .emp))
          (.br (.br (.lf 1107) (.lf 1694)) (.br (.lf 1) .emp)))
        (.br (.br (.br (.lf 1097) (.lf 910)) (.br (.lf 2853) .emp))
          (.br (.br (.lf 1) (.lf 150)) (.br (.lf 1) .emp))))
      (.br
        (.br (.br (.br (.lf 1178) (.lf 895)) (.br (.lf 2582) .emp))
          (.br (.br (.lf 1) (.lf 626)) (.br (.lf 309) .emp)))
        (.br (.br (.br (.lf 2090) (.lf 284)) (.br (.lf 1703) .emp))
          (.br (.br (.lf 309) (.lf 1)) (.br (.lf 2174) .emp)))))
    (.br
      (.br
        (.br (.br (.br (.lf 5314) (.lf 1)) (.br (.lf 1) .emp))
          (.br (.br (.lf 538) (.lf 1148)) (.br (.lf 473) .emp)))
        (.br (.br (.br (.lf 2254) (.lf 1)) (.br (.lf 2174) .emp))
          (.br (.br (.lf 1383) (.lf 2247)) (.br (.lf 2432) .emp))))
      (.br
        (.br (.br (.br (.lf 1107) (.lf 585)) (.br (.lf 2330) .emp))
          (.br (.br (.lf 626) (.lf 1)) (.br (.lf 1018) .emp)))
        (.br (.br (.br (.lf 935) (.lf 538)) (.br (.lf 626) .emp))
          (.br (.br (.lf 1) .emp) (.br (.lf 473) .emp)))))

/-- Full 95-state positive eigenvector for `A_3` (`36 / 19 ≈ 1.894737`, `λ_3 ≈ 1.894322`). -/
def wtree_H3 : WTree := .br wtree_H3_l wtree_H3_r

/-- Kernel `rfl` verification of the `H = 2` (`86 / 49`) and `H = 3` (`36 / 19`) certificates. -/
theorem cw_certs_H2_H3_ok :
    verifyCWCert 2 5 3532 86 49 mtree_H2 wtree_H2 initIds_H2 = true ∧
      verifyCWCert 3 7 5314 36 19 mtree_H3 wtree_H3 initIds_H3 = true := by {
  exact ⟨rfl, rfl⟩
}

/-- Helper converting integer `q^L * N ≤ C * p^L` into rational `N ≤ C * (p / q)^L`. -/
lemma nat_pow_mul_le_to_rat (N C p q L : ℕ) (hq : 1 ≤ q) (h : q ^ L * N ≤ C * p ^ L) :
    (N : ℚ) ≤ (C : ℚ) * ((p : ℚ) / (q : ℚ)) ^ L := by {
  have hq_pos : (0 : ℚ) < (q : ℚ) ^ L := pow_pos (by { exact_mod_cast hq }) L
  have hc : (((q ^ L * N : ℕ)) : ℚ) ≤ (((C * p ^ L : ℕ)) : ℚ) := by { exact_mod_cast h }
  push_cast at hc
  rw [div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ hq_pos).mpr (by { linarith })
}

/-- **Certified Exponential Word-Count Caps for Clamped-Age Automata `A_2` and `A_3`**:
every state `id` satisfies `|validWords L id| ≤ 3532 * (86/49)^L` in `A_2` and
`|validWords L id| ≤ 5314 * (36/19)^L` (`36/19 < 1.895 < 2.9`) in `A_3`. -/
theorem horizon_H2_H3_path_and_entropy_bounds (L id : ℕ) :
    49 ^ L * (validWords (nextAutoId 2 5 mtree_H2) (actLbls 2) L id).length ≤
        86 ^ L * wAt 5 wtree_H2 id ∧
      ((validWords (nextAutoId 2 5 mtree_H2) (actLbls 2) L id).length : ℚ) ≤
        3532 * ((86 : ℚ) / 49) ^ L ∧
      19 ^ L * (validWords (nextAutoId 3 7 mtree_H3) (actLbls 3) L id).length ≤
        36 ^ L * wAt 7 wtree_H3 id ∧
      ((validWords (nextAutoId 3 7 mtree_H3) (actLbls 3) L id).length : ℚ) ≤
        5314 * ((36 : ℚ) / 19) ^ L := by {
  have h2 := (verified_cw_horizon_bounds 2 5 3532 86 49 L mtree_H2 wtree_H2 initIds_H2
    (by { omega }) cw_certs_H2_H3_ok.1).1 id
  have h3 := (verified_cw_horizon_bounds 3 7 5314 36 19 L mtree_H3 wtree_H3 initIds_H3
    (by { omega }) cw_certs_H2_H3_ok.2).1 id
  have hr2 := nat_pow_mul_le_to_rat _ 3532 86 49 L (by { omega }) h2.2
  have hr3 := nat_pow_mul_le_to_rat _ 5314 36 19 L (by { omega }) h3.2
  norm_num at hr2 hr3
  exact ⟨h2.1, hr2, h3.1, hr3⟩
}

/-- Predicate that `w` is an `L`-step horizon-`H` gap-class word realized on a `2`-free window
`[A, A + L + 1]` (`A ≥ 66`) of `vanEckNthTerm`. -/
def IsRealizedVanEckWord (H L : ℕ) (w : List StepLbl) : Prop :=
  ∃ A ≥ 66, (∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) ∧
    w = walkWord (fun t => observeLbl vanEckNthTerm H (A + t)) 0 L

/-- **Unconditional `2`-Free Factor-Complexity & Topological-Entropy Squeeze on `vanEckNthTerm`**:
bounds realized `2`-free gap-class words by `7064 * (86/49)^L` (`H = 2`) and `12550 * (36/19)^L`
(`H = 3`), and proves super-`(36/19)^L` tail complexity forces `InfiniteTwos`. -/
theorem vanEck_two_free_factor_complexity_bounds (L : ℕ)
    (F2 F3 : Finset (List StepLbl))
    (hF2 : ∀ w ∈ F2, IsRealizedVanEckWord 2 L w)
    (hF3 : ∀ w ∈ F3, IsRealizedVanEckWord 3 L w) :
    (49 ^ L * F2.card ≤ 7064 * 86 ^ L ∧ (F2.card : ℚ) ≤ 7064 * ((86 : ℚ) / 49) ^ L) ∧
      (19 ^ L * F3.card ≤ 12550 * 36 ^ L ∧ (F3.card : ℚ) ≤ 12550 * ((36 : ℚ) / 19) ^ L) ∧
      ((∀ N_0, ∃ K, ∃ F : Finset (List StepLbl),
        (∀ w ∈ F, ∃ A ≥ max N_0 66 + 1,
          w = walkWord (fun t => observeLbl vanEckNthTerm 3 (A + t)) 0 K) ∧
        12550 * 36 ^ K < 19 ^ K * F.card) → InfiniteTwos) := by {
  have h_lift : ∀ H ≤ 8, ∀ K (F : Finset (List StepLbl)),
      (∀ w ∈ F, IsRealizedVanEckWord H K w) →
      ∀ w ∈ F, ∃ (g : ℕ → ℕ) (M_0 A : ℕ), IsVanEckFrom g M_0 ∧ M_0 ≤ A ∧
        (∀ j, A ≤ j → j ≤ A + K + 1 → g j ≠ 2) ∧
        (∀ j, A ≤ j → j < A + K → ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
        (∀ t < K, g (A + t) ≤ H → g (A + t + 1) ≠ 0) ∧
        w = walkWord (fun t => observeLbl g H (A + t)) 0 K := by {
    intro H hH8 K F hF w hw
    rcases hF w hw with ⟨A, hA66, hno2, hw_eq⟩
    exact ⟨vanEckNthTerm, 0, A, vanEckNthTerm_isVanEckFrom 0, Nat.zero_le A, hno2,
      fun j _ _ => vanEck_no_consecutive_ones j,
      fun t _ hle => vanEckNthTerm_post_small_births_le_eight (A + t)
        (by { omega }) (le_trans hle hH8), hw_eq⟩
  }
  have hb2 := (verified_cw_horizon_bounds 2 5 3532 86 49 L mtree_H2 wtree_H2 initIds_H2
    (by { omega }) cw_certs_H2_H3_ok.1).2.2 F2 (h_lift 2 (by { omega }) L F2 hF2)
  have hb3 := (verified_cw_horizon_bounds 3 7 5314 36 19 L mtree_H3 wtree_H3 initIds_H3
    (by { omega }) cw_certs_H2_H3_ok.2).2.2 F3 (h_lift 3 (by { omega }) L F3 hF3)
  change 49 ^ L * F2.card ≤ 86 ^ L * 7064 at hb2
  change 19 ^ L * F3.card ≤ 36 ^ L * 12550 at hb3
  rw [Nat.mul_comm (86 ^ L) 7064] at hb2
  rw [Nat.mul_comm (36 ^ L) 12550] at hb3
  have hr2 := nat_pow_mul_le_to_rat F2.card 7064 86 49 L (by { omega }) hb2
  have hr3 := nat_pow_mul_le_to_rat F3.card 12550 36 19 L (by { omega }) hb3
  norm_num at hr2 hr3
  refine ⟨⟨hb2, hr2⟩, ⟨hb3, hr3⟩, fun h_exc N_0 => ?_⟩
  by_contra h_fin
  push Not at h_fin
  rcases h_exc N_0 with ⟨K, F, hFA, hgt⟩
  have hFK := (verified_cw_horizon_bounds 3 7 5314 36 19 K mtree_H3 wtree_H3 initIds_H3
    (by { omega }) cw_certs_H2_H3_ok.2).2.2 F (h_lift 3 (by { omega }) K F (fun w hw => by {
      rcases hFA w hw with ⟨A, hA, hw_eq⟩
      exact ⟨A, by { omega }, fun j hj1 _ => h_fin j (by { omega }), hw_eq⟩
    }))
  change 19 ^ K * F.card ≤ 36 ^ K * 12550 at hFK
  rw [Nat.mul_comm (36 ^ K) 12550] at hFK
  omega
}

end R09Sub07
