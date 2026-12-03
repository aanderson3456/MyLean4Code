/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 09 — Clamped-Age Finite-Horizon Automata, Karp Minimum Cycle Mean & Escape-Density
Certificates for 2-Free Van Eck Tails.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

namespace Road09

/-!
## Section 1: General Potential-Certified Transition Systems & Telescoping Laws
-/

lemma walk_potential_telescope_lb {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (U : S → ℕ) (p q : ℕ) (cost : Lbl → ℕ) (st : ℕ → S) (lbl : ℕ → Lbl)
    (h_pot : ∀ s a s', Step s a s' → p + U s ≤ q * cost a + U s') :
    ∀ L : ℕ, (∀ t < L, Step (st t) (lbl t) (st (t + 1))) →
      L * p + U (st 0) ≤ q * (∑ t ∈ Finset.range L, cost (lbl t)) + U (st L) := by {
  intro L
  induction L with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro h_walk
    have h_prev := ih (fun t ht => h_walk t (Nat.lt_succ_of_lt ht))
    have h_step := h_pot (st n) (lbl n) (st (n + 1)) (h_walk n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.succ_mul]
    omega
}

/-- **General Integer Telescoping Lower-Bound Potential Theorem**:
if `p + U(s) ≤ q * cost(a) + U(s')` on every valid transition and `U ≤ maxU`, then every
`L`-step walk satisfies `L * p ≤ q * ∑ cost + maxU`. -/
theorem potential_lower_bound_walk {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (U : S → ℕ) (maxU p q : ℕ) (cost : Lbl → ℕ) (st : ℕ → S) (lbl : ℕ → Lbl) (L : ℕ)
    (h_bdd : ∀ s, U s ≤ maxU)
    (h_pot : ∀ s a s', Step s a s' → p + U s ≤ q * cost a + U s')
    (h_walk : ∀ t < L, Step (st t) (lbl t) (st (t + 1))) :
    L * p ≤ q * (∑ t ∈ Finset.range L, cost (lbl t)) + maxU := by {
  have h_tel := walk_potential_telescope_lb Step U p q cost st lbl h_pot L h_walk
  have h_end := h_bdd (st L)
  omega
}

/-- **Rational Karp Minimum Cycle Mean Lower-Bound Corollary**:
for `1 ≤ q`, `L * (p / q) - maxU / q ≤ ∑_{t < L} cost(lbl t)` over `ℚ`. -/
theorem potential_lower_bound_rat {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (U : S → ℕ) (maxU p q : ℕ) (hq : 1 ≤ q) (cost : Lbl → ℕ)
    (st : ℕ → S) (lbl : ℕ → Lbl) (L : ℕ)
    (h_bdd : ∀ s, U s ≤ maxU)
    (h_pot : ∀ s a s', Step s a s' → p + U s ≤ q * cost a + U s')
    (h_walk : ∀ t < L, Step (st t) (lbl t) (st (t + 1))) :
    (L : ℚ) * ((p : ℚ) / (q : ℚ)) - (maxU : ℚ) / (q : ℚ) ≤
      ∑ t ∈ Finset.range L, (cost (lbl t) : ℚ) := by {
  have h_nat := potential_lower_bound_walk Step U maxU p q cost st lbl L h_bdd h_pot h_walk
  have h_qpos : (0 : ℚ) < (q : ℚ) := by { exact_mod_cast hq }
  have h_cast : ((L * p : ℕ) : ℚ) ≤
      ((q * (∑ t ∈ Finset.range L, cost (lbl t)) + maxU : ℕ) : ℚ) := by {
    exact_mod_cast h_nat
  }
  push_cast at h_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← sub_mul]
  refine (mul_inv_le_iff₀ h_qpos).mpr ?_
  linarith
}

lemma walk_potential_telescope_ub {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (U : S → ℕ) (p q : ℕ) (cost : Lbl → ℕ) (st : ℕ → S) (lbl : ℕ → Lbl)
    (h_pot : ∀ s a s', Step s a s' → q * cost a + U s ≤ p + U s') :
    ∀ L : ℕ, (∀ t < L, Step (st t) (lbl t) (st (t + 1))) →
      q * (∑ t ∈ Finset.range L, cost (lbl t)) + U (st 0) ≤ L * p + U (st L) := by {
  intro L
  induction L with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro h_walk
    have h_prev := ih (fun t ht => h_walk t (Nat.lt_succ_of_lt ht))
    have h_step := h_pot (st n) (lbl n) (st (n + 1)) (h_walk n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.succ_mul]
    omega
}

/-- **General Integer Telescoping Upper-Bound Potential Theorem**:
if `q * cost(a) + U(s) ≤ p + U(s')` on every valid transition and `U ≤ maxU`, then every
`L`-step walk satisfies `q * ∑ cost ≤ L * p + maxU`. -/
theorem potential_upper_bound_walk {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (U : S → ℕ) (maxU p q : ℕ) (cost : Lbl → ℕ) (st : ℕ → S) (lbl : ℕ → Lbl) (L : ℕ)
    (h_bdd : ∀ s, U s ≤ maxU)
    (h_pot : ∀ s a s', Step s a s' → q * cost a + U s ≤ p + U s')
    (h_walk : ∀ t < L, Step (st t) (lbl t) (st (t + 1))) :
    q * (∑ t ∈ Finset.range L, cost (lbl t)) ≤ L * p + maxU := by {
  have h_tel := walk_potential_telescope_ub Step U p q cost st lbl h_pot L h_walk
  have h_end := h_bdd (st L)
  omega
}

lemma walk_ranking_descent {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (rk : S → ℕ) (isEsc : Lbl → Bool) (st : ℕ → S) (lbl : ℕ → Lbl)
    (h_rk : ∀ s a s', Step s a s' → isEsc a = false → rk s' + 1 ≤ rk s) :
    ∀ L : ℕ, (∀ t < L, Step (st t) (lbl t) (st (t + 1)) ∧ isEsc (lbl t) = false) →
      rk (st L) + L ≤ rk (st 0) := by {
  intro L
  induction L with
  | zero =>
    intro _
    omega
  | succ n ih =>
    intro h_walk
    have h_prev := ih (fun t ht => h_walk t (Nat.lt_succ_of_lt ht))
    have hn := h_walk n (Nat.lt_succ_self n)
    have h_step := h_rk (st n) (lbl n) (st (n + 1)) hn.1 hn.2
    omega
}

/-- **Escape-Free DAG Ranking Theorem**:
if `rk(s') + 1 ≤ rk(s)` on every non-escape transition and `rk(s_0) ≤ maxR`, then any
escape-free walk has length `L ≤ maxR`. -/
theorem ranking_escape_free_walk_bound {S Lbl : Type*} (Step : S → Lbl → S → Prop)
    (rk : S → ℕ) (maxR : ℕ) (isEsc : Lbl → Bool) (st : ℕ → S) (lbl : ℕ → Lbl) (L : ℕ)
    (h_init : rk (st 0) ≤ maxR)
    (h_rk : ∀ s a s', Step s a s' → isEsc a = false → rk s' + 1 ≤ rk s)
    (h_walk : ∀ t < L, Step (st t) (lbl t) (st (t + 1)) ∧ isEsc (lbl t) = false) :
    L ≤ maxR := by {
  have h_desc := walk_ranking_descent Step rk isEsc st lbl h_rk L h_walk
  omega
}

/-!
## Section 2: Small-Value Birth Finiteness & Concrete Prefix Stabilization
-/

/-- Post-cut zero-emitting indices `m ≥ M_0` carry pairwise distinct values `g m`. -/
lemma isVanEckFrom_birth_val_inj (g : ℕ → ℕ) (M_0 m_1 m_2 : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm1 : M_0 ≤ m_1) (hm2 : M_0 ≤ m_2)
    (hz1 : g (m_1 + 1) = 0) (hz2 : g (m_2 + 1) = 0) (heq : g m_1 = g m_2) :
    m_1 = m_2 := by {
  rcases lt_trichotomy m_1 m_2 with hlt | h_eq | hgt
  · have h_first := (isVanEckFrom_zero_iff_first_occ g M_0 m_2 h_rec hm2).mp hz2
    exact False.elim (h_first m_1 hlt heq)
  · exact h_eq
  · have h_first := (isVanEckFrom_zero_iff_first_occ g M_0 m_1 h_rec hm1).mp hz1
    exact False.elim (h_first m_2 hgt heq.symm)
}

/-- Across ANY post-cut window `[A, N)` (`M_0 ≤ A`), at most `H + 1` steps can satisfy
`g m ≤ H ∧ g (m + 1) = 0`. -/
theorem isVanEckFrom_small_births_card_le (g : ℕ → ℕ) (M_0 H A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ((Finset.Ico A N).filter (fun m => g m ≤ H ∧ g (m + 1) = 0)).card ≤ H + 1 := by {
  let B := (Finset.Ico A N).filter (fun m => g m ≤ H ∧ g (m + 1) = 0)
  have h_sub : B.image g ⊆ Finset.range (H + 1) := by {
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    have hm_f := Finset.mem_filter.mp hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm_f.2.1)
  }
  have h_inj : Set.InjOn g B := by {
    intro m_1 hm_1 m_2 hm_2 heq
    have f1 := Finset.mem_filter.mp hm_1
    have f2 := Finset.mem_filter.mp hm_2
    have i1 := Finset.mem_Ico.mp f1.1
    have i2 := Finset.mem_Ico.mp f2.1
    exact isVanEckFrom_birth_val_inj g M_0 m_1 m_2 h_rec
      (by { omega }) (by { omega }) f1.2.2 f2.2.2 heq
  }
  have h_card : B.card = (B.image g).card := (Finset.card_image_of_injOn h_inj).symm
  have h_le : (B.image g).card ≤ (Finset.range (H + 1)).card := Finset.card_le_card h_sub
  rw [Finset.card_range] at h_le
  exact h_card ▸ h_le
}

/-- Every `IsVanEckFrom g M_0` sequence has a finite stabilization cut `M_H ≥ M_0` beyond which
no small value `g m ≤ H` ever emits `0` (`g (m + 1) ≠ 0`). -/
theorem exists_post_small_births_cut (g : ℕ → ℕ) (M_0 H : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∃ M_H ≥ M_0, ∀ m ≥ M_H, g m ≤ H → g (m + 1) ≠ 0 := by {
  classical
  let P : Fin (H + 1) → Prop := fun v => ∃ m ≥ M_0, g m = v.val ∧ g (m + 1) = 0
  let f : Fin (H + 1) → ℕ := fun v => if hv : P v then Nat.find hv + 1 else M_0
  let M_H := max M_0 (Finset.univ.sup f)
  refine ⟨M_H, Nat.le_max_left _ _, ?_⟩
  intro m hm hle hz
  have hm0 : M_0 ≤ m := le_trans (Nat.le_max_left _ _) hm
  let v : Fin (H + 1) := ⟨g m, Nat.lt_succ_of_le hle⟩
  have hv : P v := ⟨m, hm0, rfl, hz⟩
  have h_spec := Nat.find_spec hv
  have h_eq : Nat.find hv = m := isVanEckFrom_birth_val_inj g M_0 (Nat.find hv) m h_rec
    h_spec.1 hm0 h_spec.2.2 hz h_spec.2.1
  have h_fv : f v = m + 1 := by {
    dsimp only [f]
    rw [dif_pos hv, h_eq]
  }
  have h_sup : f v ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ v)
  have h_mH : f v ≤ M_H := le_trans h_sup (Nat.le_max_right _ _)
  omega
}

lemma vanEck_eval_via_trie (i v : ℕ) (hi : i ≤ 128)
    (heval : (fastTwosRun 7 i (0, 0, .empty, 0)).2.1 = v) :
    vanEckNthTerm i = v := by {
  have hv0 : ValidTwosState 7 (0, 0, .empty, 0) :=
    ⟨rfl, fun w _ => trieGet_empty 7 w, rfl⟩
  have hrun := fastTwosRun_valid 7 i (0, 0, .empty, 0) (by { omega }) hv0
  have h1 := hrun.2.1
  have h0 : (0, 0, VanEckTrie.empty, 0).1 + i = i := Nat.zero_add i
  rw [hrun.1, h0] at h1
  exact h1.symm.trans heval
}

set_option maxRecDepth 20000 in
lemma vanEckNthTerm_seen_le_eight :
    ∀ v ≤ 8, ∃ i < 66, vanEckNthTerm i = v := by {
  intro v hv
  interval_cases v
  · exact ⟨0, by { omega }, vanEck_eval_via_trie 0 0 (by { omega }) rfl⟩
  · exact ⟨2, by { omega }, vanEck_eval_via_trie 2 1 (by { omega }) rfl⟩
  · exact ⟨4, by { omega }, vanEck_eval_via_trie 4 2 (by { omega }) rfl⟩
  · exact ⟨19, by { omega }, vanEck_eval_via_trie 19 3 (by { omega }) rfl⟩
  · exact ⟨16, by { omega }, vanEck_eval_via_trie 16 4 (by { omega }) rfl⟩
  · exact ⟨11, by { omega }, vanEck_eval_via_trie 11 5 (by { omega }) rfl⟩
  · exact ⟨9, by { omega }, vanEck_eval_via_trie 9 6 (by { omega }) rfl⟩
  · exact ⟨65, by { omega }, vanEck_eval_via_trie 65 7 (by { omega }) rfl⟩
  · exact ⟨46, by { omega }, vanEck_eval_via_trie 46 8 (by { omega }) rfl⟩
}

/-- Constructive prefix stabilization for `vanEckNthTerm`: every value `≤ 8` occurs in `[0, 66)`,
so for ALL `m ≥ 66`, `vanEckNthTerm m ≤ 8 → vanEckNthTerm (m + 1) ≠ 0`. -/
theorem vanEckNthTerm_post_small_births_le_eight (m : ℕ) (hm : 66 ≤ m)
    (hle : vanEckNthTerm m ≤ 8) :
    vanEckNthTerm (m + 1) ≠ 0 := by {
  intro hz
  rcases vanEckNthTerm_seen_le_eight (vanEckNthTerm m) hle with ⟨i, hi_lt, hi_eq⟩
  have h_first := (isVanEckFrom_zero_iff_first_occ vanEckNthTerm 0 m
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le m)).mp hz
  exact h_first i (by { omega }) hi_eq
}

/-!
## Section 3: Clamped-Age Finite-Horizon Automaton & Soundness Invariant
-/

/-- Symbolic horizon-`H` state `(slots, ck, cv)`:
`slots` encodes the `L ≤ H` post-cut history positions (`0` = DEAD, `v + 1` = small `v ≤ H`,
`H + 2` = LARGE); `ck = true` means `g m = cv ≤ H`, `ck = false` means `g m > H` with window
match `cv = 0` (none) or `cv = i + 1` (slot `i`). -/
abbrev SymState : Type := List ℕ × Bool × ℕ

/-- Transition label `(kind, val)`: `kind = 0` for local `d ∈ [1, H]`, `kind = 1` for `0`,
`kind = 2` for `> H` (with conservative lower bound `val = H + 1`). -/
abbrev StepLbl : Type := ℕ × ℕ

/-- Find the first index (offset from `idx`) equal to `target` in `slots`. -/
def findSlotIdx (target : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | x :: xs, idx => if x = target then some idx else findSlotIdx target xs (idx + 1)

/-- Clear `matchIdx` to `0` (DEAD) and append `lastVal` at the end. -/
def clearAndSnoc (matchIdx : Option ℕ) (lastVal : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [lastVal]
  | x :: xs, idx =>
    (if matchIdx = some idx then 0 else x) :: clearAndSnoc matchIdx lastVal xs (idx + 1)

/-- Normalize `slots[0]` when `slots.length ≥ H`: `slots[0]` is dropped on the next step and
is only ever tested for `ck ∧ slots[0] = cv + 1`. -/
def normS0 (H : ℕ) (slots : List ℕ) (ck : Bool) (cv : ℕ) : SymState :=
  if slots.length < H then (slots, ck, cv)
  else match slots with
    | [] => ([], ck, cv)
    | s0 :: rest => ((if ck && decide (s0 = cv + 1) then cv + 1 else 0) :: rest, ck, cv)

/-- Burn-in transitions emitting a pre-cut small gap `d ∈ [L + 1, H]` when `L < H`. -/
def burnInLoop (H : ℕ) (ck : Bool) (cv : ℕ) (newSlots : List ℕ) :
    ℕ → ℕ → List (SymState × StepLbl)
  | _, 0 => []
  | d, rem + 1 =>
    let rest := burnInLoop H ck cv newSlots (d + 1) rem
    if decide (d = 2) || (ck && decide (cv = 1) && decide (d = 1)) then rest
    else (normS0 H newSlots true d, (0, d)) :: rest

/-- Transitions emitting `> H` matching an existing `LARGE` (`H + 2`) slot `k` (`L_new - k ≠ 2`). -/
def largeHitLoop (H L_new : ℕ) (newSlots : List ℕ) :
    List ℕ → ℕ → List (SymState × StepLbl)
  | [], _ => []
  | x :: xs, k =>
    let rest := largeHitLoop H L_new newSlots xs (k + 1)
    if decide (x = H + 2) && decide (L_new - k ≠ 2) then
      (normS0 H newSlots false (k + 1), (2, H + 1)) :: rest
    else rest

/-- Valid 1-step transitions `(nextState, label)` from symbolic state `st` at horizon `H`. -/
def stepOutNorm (H : ℕ) (st : SymState) : List (SymState × StepLbl) :=
  let L := st.1.length
  let matchIdx := if st.2.1 then findSlotIdx (st.2.2 + 1) st.1 0
    else if st.2.2 = 0 then none else some (st.2.2 - 1)
  let lastVal := if st.2.1 then st.2.2 + 1 else H + 2
  let grown := clearAndSnoc matchIdx lastVal st.1 0
  let newSlots := if L < H then grown else grown.tail
  let L_new := newSlots.length
  match matchIdx with
  | some i =>
    let d := L - i
    if decide (d = 2) || (st.2.1 && decide (st.2.2 = 1) && decide (d = 1)) then []
    else [(normS0 H newSlots true d, (0, d))]
  | none =>
    let zOut := if !st.2.1 then [(normS0 H newSlots true 0, (1, 0))] else []
    let bOut := if L < H then burnInLoop H st.2.1 st.2.2 newSlots (L + 1) (H - L) else []
    let lOut := largeHitLoop H L_new newSlots newSlots 0
    zOut ++ bOut ++ lOut ++ [(normS0 H newSlots false 0, (2, H + 1))]

/-- Initial states at `t = 0` (`m = A`, empty history `slots = []`). -/
def initSmallLoop : ℕ → ℕ → List SymState
  | _, 0 => []
  | v, rem + 1 =>
    let rest := initSmallLoop (v + 1) rem
    if v = 2 then rest else ([], true, v) :: rest

/-- All valid initial symbolic states at horizon `H` (for `2`-free `g A`). -/
def initStates (H : ℕ) : List SymState :=
  initSmallLoop 0 (H + 1) ++ [([], false, 0)]

/-- Executable check whether `v` occurs in `g` on `[p, p + len)`. -/
def hasOccIn (g : ℕ → ℕ) (v : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | p, len + 1 => decide (g p = v) || hasOccIn g v (p + 1) len

/-- Clamped dead-eliminated slot code for position `p` viewed from `m`. -/
def slotCode (g : ℕ → ℕ) (H p m : ℕ) : ℕ :=
  if hasOccIn g (g p) (p + 1) (m - (p + 1)) then 0
  else if g p ≤ H then g p + 1
  else H + 2

/-- Build the `len`-element slot list starting at `p` viewed from `m`. -/
def buildSlots (g : ℕ → ℕ) (H m : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | p, len + 1 => slotCode g H p m :: buildSlots g H m (p + 1) len

/-- Find the unique last occurrence of `v` in `[p, p + len)` (when `p + len = m`), returning
its offset `idx + offset`. -/
def findLastWinIdx (g : ℕ → ℕ) (v m : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, _ => none
  | p, len + 1, idx =>
    if decide (g p = v) && !hasOccIn g v (p + 1) (m - (p + 1)) then some idx
    else findLastWinIdx g v m (p + 1) len (idx + 1)

/-- Unnormalized symbolic state observed along `g` at step `t` (`m = A + t`). -/
def observeRaw (g : ℕ → ℕ) (H A t : ℕ) : SymState :=
  if g (A + t) ≤ H then
    (buildSlots g H (A + t) (A + t - min t H) (min t H), true, g (A + t))
  else
    (buildSlots g H (A + t) (A + t - min t H) (min t H), false,
      match findLastWinIdx g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 with
      | none => 0
      | some i => i + 1)

/-- Normalized symbolic state observed along `g` at step `t` (`m = A + t`). -/
def observeNorm (g : ℕ → ℕ) (H A t : ℕ) : SymState :=
  normS0 H (observeRaw g H A t).1 (observeRaw g H A t).2.1 (observeRaw g H A t).2.2

/-- Transition label observed along `g` on step `m → m + 1`. -/
def observeLbl (g : ℕ → ℕ) (H m : ℕ) : StepLbl :=
  let nxt := g (m + 1)
  if nxt = 0 then (1, 0)
  else if nxt ≤ H then (0, nxt)
  else (2, H + 1)

/-- Relational step predicate for `stepOutNorm H`. -/
def ValidAutoStep (H : ℕ) (s : SymState) (lbl : StepLbl) (s' : SymState) : Prop :=
  (s', lbl) ∈ stepOutNorm H s

lemma stepOutNorm_normS0 (H : ℕ) (slots : List ℕ) (ck : Bool) (cv : ℕ) :
    stepOutNorm H (normS0 H slots ck cv) = stepOutNorm H (slots, ck, cv) := by {
  unfold normS0
  split_ifs with hlt
  · rfl
  · cases slots with
    | nil => rfl
    | cons s0 rest =>
      have hmatch : (if ck then
            findSlotIdx (cv + 1)
              ((if ck && decide (s0 = cv + 1) then cv + 1 else 0) :: rest) 0
          else if cv = 0 then none else some (cv - 1)) =
          (if ck then findSlotIdx (cv + 1) (s0 :: rest) 0
          else if cv = 0 then none else some (cv - 1)) := by {
        cases ck with
        | false => rfl
        | true =>
          simp only [↓reduceIte, Bool.true_and, findSlotIdx]
          by_cases hs : s0 = cv + 1
          · simp [hs]
          · simp [hs]
      }
      have hlen : ((if ck && decide (s0 = cv + 1) then cv + 1 else 0) :: rest).length =
          (s0 :: rest).length := rfl
      have htail : ∀ (mi : Option ℕ) (lv : ℕ),
          (clearAndSnoc mi lv
              ((if ck && decide (s0 = cv + 1) then cv + 1 else 0) :: rest) 0).tail =
            (clearAndSnoc mi lv (s0 :: rest) 0).tail := fun _ _ => rfl
      unfold stepOutNorm
      dsimp only
      simp only [hlen, hmatch, hlt, ↓reduceIte, htail]
}

lemma hasOccIn_iff (g : ℕ → ℕ) (v p len : ℕ) :
    hasOccIn g v p len = true ↔ ∃ q, p ≤ q ∧ q < p + len ∧ g q = v := by {
  induction len generalizing p with
  | zero =>
    simp only [hasOccIn, Bool.false_eq_true, false_iff, not_exists]
    intro q ⟨hpq, hqp, _⟩
    omega
  | succ n ih =>
    simp only [hasOccIn, Bool.or_eq_true, decide_eq_true_eq, ih (p + 1)]
    constructor
    · rintro ( rfl | ⟨q, hp1, hqn, hq⟩ )
      · exact ⟨p, le_rfl, by { omega }, rfl⟩
      · exact ⟨q, by { omega }, by { omega }, hq⟩
    · rintro ⟨q, hpq, hqn, hq⟩
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact Or.inl hq
      · exact Or.inr ⟨q, by { omega }, by { omega }, hq⟩
}

lemma buildSlots_length (g : ℕ → ℕ) (H m p len : ℕ) :
    (buildSlots g H m p len).length = len := by {
  induction len generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [buildSlots, List.length_cons, ih (p + 1)]
}

lemma findSlotIdx_buildSlots_eq (g : ℕ → ℕ) (H v m p len idx : ℕ) (hv : v ≤ H) :
    findSlotIdx (v + 1) (buildSlots g H m p len) idx =
      findLastWinIdx g v m p len idx := by {
  induction len generalizing p idx with
  | zero => rfl
  | succ n ih =>
    simp only [buildSlots, findSlotIdx, findLastWinIdx, ih (p + 1) (idx + 1)]
    have h_iff : (slotCode g H p m = v + 1) ↔
        (decide (g p = v) && !hasOccIn g v (p + 1) (m - (p + 1))) = true := by {
      unfold slotCode
      cases hocc : hasOccIn g (g p) (p + 1) (m - (p + 1)) with
      | true =>
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        constructor
        · intro h0
          omega
        · rintro ⟨hgp, hno⟩
          rw [← hgp, hocc] at hno
          nomatch hno
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true']
        by_cases hle : g p ≤ H
        · rw [if_pos hle]
          constructor
          · intro heq
            have hgp : g p = v := by { omega }
            exact ⟨hgp, hgp ▸ hocc⟩
          · rintro ⟨hgp, _⟩
            omega
        · rw [if_neg hle]
          constructor
          · intro heq
            omega
          · rintro ⟨hgp, _⟩
            omega
    }
    by_cases hc : slotCode g H p m = v + 1
    · rw [if_pos hc, if_pos (h_iff.mp hc)]
    · have hnc : ¬ ((decide (g p = v) && !hasOccIn g v (p + 1) (m - (p + 1))) = true) :=
        fun h => hc (h_iff.mpr h)
      rw [if_neg hc, if_neg hnc]
}

lemma findLastWinIdx_ge (g : ℕ → ℕ) (v m p len idx r : ℕ)
    (h : findLastWinIdx g v m p len idx = some r) : idx ≤ r ∧ r < idx + len := by {
  induction len generalizing p idx with
  | zero => simp [findLastWinIdx] at h
  | succ n ih =>
    simp only [findLastWinIdx] at h
    split_ifs at h with hc
    · injection h with hr
      omega
    · have h_sub := ih (p + 1) (idx + 1) h
      omega
}

lemma findLastWinIdx_some_spec (g : ℕ → ℕ) (v m p len idx r : ℕ) (hm : p + len = m)
    (h : findLastWinIdx g v m p len idx = some r) :
    g (p + (r - idx)) = v ∧ ∀ q, p + (r - idx) < q → q < m → g q ≠ v := by {
  induction len generalizing p idx with
  | zero => simp [findLastWinIdx] at h
  | succ n ih =>
    simp only [findLastWinIdx] at h
    split_ifs at h with hc
    · injection h with hr
      subst hr
      simp only [Nat.sub_self, Nat.add_zero]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      refine ⟨hc.1, fun q hq1 hq2 hqv => ?_⟩
      have h_occ : hasOccIn g v (p + 1) (m - (p + 1)) = true :=
        (hasOccIn_iff g v (p + 1) (m - (p + 1))).mpr ⟨q, by { omega }, by { omega }, hqv⟩
      rw [h_occ] at hc
      nomatch hc.2
    · have hge := findLastWinIdx_ge g v m (p + 1) n (idx + 1) r h
      have hsub := ih (p + 1) (idx + 1) (by { omega }) h
      have hidx : p + 1 + (r - (idx + 1)) = p + (r - idx) := by { omega }
      rw [hidx] at hsub
      exact hsub
}

lemma findLastWinIdx_eq_none_iff (g : ℕ → ℕ) (v m p len idx : ℕ) (hm : p + len = m) :
    findLastWinIdx g v m p len idx = none ↔ ∀ q, p ≤ q → q < m → g q ≠ v := by {
  induction len generalizing p idx with
  | zero =>
    simp only [findLastWinIdx, true_iff]
    intro q hpq hqm
    omega
  | succ n ih =>
    simp only [findLastWinIdx]
    split_ifs with hc
    · simp only [false_iff, not_forall]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨p, le_rfl, by { omega }, not_not.mpr hc.1⟩
    · rw [ih (p + 1) (idx + 1) (by { omega })]
      constructor
      · intro h_tail q hpq hqm hqv
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · have hocc_t : hasOccIn g v (p + 1) (m - (p + 1)) = true := by {
            by_contra hnf
            have hct : (decide (g p = v) && !hasOccIn g v (p + 1) (m - (p + 1))) = true := by {
              have hf : hasOccIn g v (p + 1) (m - (p + 1)) = false :=
                Bool.eq_false_iff.mpr hnf
              rw [hf]
              simp [hqv]
            }
            exact hc hct
          }
          rcases (hasOccIn_iff g v (p + 1) (m - (p + 1))).mp hocc_t with ⟨r, hr1, hr2, hrv⟩
          exact h_tail r hr1 (by { omega }) hrv
        · exact h_tail q (by { omega }) hqm hqv
      · exact fun h_all q hq1 hq2 => h_all q (by { omega }) hq2
}

lemma hasOccIn_extend_one (g : ℕ → ℕ) (v p k : ℕ) :
    hasOccIn g v p (k + 1) = (hasOccIn g v p k || decide (g (p + k) = v)) := by {
  induction k generalizing p with
  | zero =>
    simp [hasOccIn]
  | succ n ih =>
    conv_lhs => rw [hasOccIn, ih (p + 1)]
    conv_rhs => rw [hasOccIn]
    have hidx : p + 1 + n = p + (n + 1) := by { omega }
    rw [hidx, Bool.or_assoc]
}

lemma slotCode_step_eq (g : ℕ → ℕ) (H p m : ℕ) (hpm : p < m) :
    slotCode g H p (m + 1) =
      if !hasOccIn g (g p) (p + 1) (m - (p + 1)) && decide (g p = g m) then 0
      else slotCode g H p m := by {
  have hlen : m + 1 - (p + 1) = (m - (p + 1)) + 1 := by { omega }
  have hp_end : p + 1 + (m - (p + 1)) = m := by { omega }
  unfold slotCode
  rw [hlen, hasOccIn_extend_one, hp_end]
  cases hocc : hasOccIn g (g p) (p + 1) (m - (p + 1)) with
  | true => simp
  | false =>
    by_cases hgm : g p = g m
    · simp [hgm]
    · have hmg : ¬ (g m = g p) := Ne.symm hgm
      simp [hgm, hmg]
}

lemma clearAndSnoc_buildSlots_of_lt (g : ℕ → ℕ) (H m p len idx : ℕ) (hm : p + len = m)
    (matchIdx : Option ℕ) (h_lt : ∀ r, matchIdx = some r → r < idx)
    (h_no : ∀ q, p ≤ q → q < m → g q ≠ g m) :
    clearAndSnoc matchIdx (if g m ≤ H then g m + 1 else H + 2)
      (buildSlots g H m p len) idx = buildSlots g H (m + 1) p (len + 1) := by {
  induction len generalizing p idx with
  | zero =>
    rw [Nat.add_zero] at hm
    subst hm
    rw [buildSlots, clearAndSnoc, buildSlots, buildSlots, slotCode, Nat.sub_self, hasOccIn]
    rfl
  | succ n ih =>
    rw [buildSlots, clearAndSnoc]
    conv_rhs => rw [buildSlots]
    have hne_idx : matchIdx ≠ some idx := fun heq => Nat.lt_irrefl idx (h_lt idx heq)
    have hgp_ne : g p ≠ g m := h_no p le_rfl (by { omega })
    have hhead : slotCode g H p (m + 1) = slotCode g H p m := by {
      rw [slotCode_step_eq g H p m (by { omega })]
      simp [hgp_ne]
    }
    rw [if_neg hne_idx, ← hhead, ih (p + 1) (idx + 1) (by { omega })
      (fun r hr => Nat.lt_succ_of_lt (h_lt r hr))
      (fun q hq1 hq2 => h_no q (by { omega }) hq2)]
}

lemma slotCode_unchanged_of_not_last (g : ℕ → ℕ) (H p m : ℕ) (hpm : p < m)
    (hc : ¬ (decide (g p = g m) && !hasOccIn g (g m) (p + 1) (m - (p + 1))) = true) :
    slotCode g H p (m + 1) = slotCode g H p m := by {
  rw [slotCode_step_eq g H p m hpm]
  by_cases hgp : g p = g m
  · have hocc_t : hasOccIn g (g p) (p + 1) (m - (p + 1)) = true := by {
      by_contra hnf
      have hf := Bool.eq_false_iff.mpr hnf
      rw [hgp] at hf
      exact hc (by { simp [hgp, hf] })
    }
    simp [hocc_t]
  · simp [hgp]
}

lemma clearAndSnoc_buildSlots_eq (g : ℕ → ℕ) (H m p len idx : ℕ) (hm : p + len = m) :
    clearAndSnoc (findLastWinIdx g (g m) m p len idx)
      (if g m ≤ H then g m + 1 else H + 2) (buildSlots g H m p len) idx =
      buildSlots g H (m + 1) p (len + 1) := by {
  induction len generalizing p idx with
  | zero =>
    rw [Nat.add_zero] at hm
    subst hm
    rw [buildSlots, clearAndSnoc, buildSlots, buildSlots, slotCode, Nat.sub_self, hasOccIn]
    rfl
  | succ n ih =>
    rw [buildSlots, findLastWinIdx, clearAndSnoc]
    conv_rhs => rw [buildSlots]
    by_cases hc : (decide (g p = g m) && !hasOccIn g (g m) (p + 1) (m - (p + 1))) = true
    · rw [if_pos hc, if_pos rfl]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      have hhead : slotCode g H p (m + 1) = 0 := by {
        rw [slotCode_step_eq g H p m (by { omega }), hc.1]
        simp [hc.2]
      }
      have hno_tail : ∀ q, p + 1 ≤ q → q < m → g q ≠ g m := fun q hq1 hq2 hqm => by {
        rw [(hasOccIn_iff g (g m) (p + 1) (m - (p + 1))).mpr ⟨q, hq1, by { omega }, hqm⟩] at hc
        nomatch hc.2
      }
      have hlt_idx : ∀ r, (some idx : Option ℕ) = some r → r < idx + 1 := fun r hr => by {
        injection hr with h
        omega
      }
      rw [hhead, clearAndSnoc_buildSlots_of_lt g H m (p + 1) n (idx + 1) (by { omega })
        (some idx) hlt_idx hno_tail]
    · have hne_idx : findLastWinIdx g (g m) m (p + 1) n (idx + 1) ≠ some idx := fun heq => by {
        have hge := (findLastWinIdx_ge g (g m) m (p + 1) n (idx + 1) idx heq).1
        omega
      }
      rw [if_neg hc, if_neg hne_idx, ← slotCode_unchanged_of_not_last g H p m (by { omega }) hc,
        ih (p + 1) (idx + 1) (by { omega })]
}

lemma mem_initSmallLoop (v rem x : ℕ) (hx_ge : v ≤ x) (hx_lt : x < v + rem) (hx_ne2 : x ≠ 2) :
    (([], true, x) : SymState) ∈ initSmallLoop v rem := by {
  induction rem generalizing v with
  | zero => omega
  | succ r ih =>
    simp only [initSmallLoop]
    rcases eq_or_lt_of_le hx_ge with rfl | hgt
    · rw [if_neg hx_ne2]
      exact List.mem_cons_self
    · have hsub := ih (v + 1) (by { omega }) (by { omega })
      split_ifs
      · exact hsub
      · exact List.mem_cons_of_mem _ hsub
}

/-- Initial state soundness: for `1 ≤ H` and `g A ≠ 2`, `observeNorm g H A 0 ∈ initStates H`. -/
theorem observeNorm_zero_mem_initStates (g : ℕ → ℕ) (H A : ℕ) (hH : 1 ≤ H) (hno2 : g A ≠ 2) :
    observeNorm g H A 0 ∈ initStates H := by {
  unfold observeNorm observeRaw
  simp only [Nat.add_zero, Nat.zero_min, Nat.sub_zero, buildSlots, findLastWinIdx]
  by_cases hle : g A ≤ H
  · rw [if_pos hle]
    dsimp only [normS0, List.length_nil]
    rw [if_pos (by { omega })]
    exact List.mem_append_left _ (mem_initSmallLoop 0 (H + 1) (g A) (Nat.zero_le _)
      (by { omega }) hno2)
  · rw [if_neg hle]
    dsimp only [normS0, List.length_nil]
    rw [if_pos (by { omega })]
    exact List.mem_append_right _ (List.mem_singleton_self _)
}

lemma mem_burnInLoop (H : ℕ) (ck : Bool) (cv : ℕ) (newSlots : List ℕ)
    (start rem d : ℕ) (hd_ge : start ≤ d) (hd_lt : d < start + rem)
    (hd_ne2 : d ≠ 2) (h_no11 : ¬ (ck = true ∧ cv = 1 ∧ d = 1)) :
    (normS0 H newSlots true d, (0, d)) ∈ burnInLoop H ck cv newSlots start rem := by {
  induction rem generalizing start with
  | zero => omega
  | succ r ih =>
    simp only [burnInLoop]
    have hnot_cond : (decide (d = 2) || (ck && decide (cv = 1) && decide (d = 1))) = false := by {
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨hd_ne2, ?_⟩
      by_contra ht
      have ht' := Bool.eq_true_of_not_eq_false ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
      exact h_no11 ⟨ht'.1.1, ht'.1.2, ht'.2⟩
    }
    rcases eq_or_lt_of_le hd_ge with rfl | hgt
    · rw [hnot_cond]
      exact List.mem_cons_self
    · have hsub := ih (start + 1) (by { omega }) (by { omega })
      split_ifs
      · exact hsub
      · exact List.mem_cons_of_mem _ hsub
}

lemma mem_largeHitLoop (H L_new : ℕ) (newSlots xs : List ℕ) (k idx : ℕ)
    (hidx_ge : k ≤ idx) (hidx_lt : idx < k + xs.length)
    (hslot : xs[idx - k]'(by { omega }) = H + 2) (hne2 : L_new - idx ≠ 2) :
    (normS0 H newSlots false (idx + 1), (2, H + 1)) ∈
      largeHitLoop H L_new newSlots xs k := by {
  induction xs generalizing k with
  | nil =>
    simp at hidx_lt
    omega
  | cons x rest ih =>
    simp only [largeHitLoop]
    rcases eq_or_lt_of_le hidx_ge with rfl | hgt
    · simp only [Nat.sub_self, List.getElem_cons_zero] at hslot
      have hcond : (decide (x = H + 2) && decide (L_new - k ≠ 2)) = true := by {
        simp [hslot, hne2]
      }
      rw [if_pos hcond]
      exact List.mem_cons_self
    · have hlen_lt : idx < k + 1 + rest.length := by {
        simp only [List.length_cons] at hidx_lt
        omega
      }
      have hslot_rest : rest[idx - (k + 1)]'(by { omega }) = H + 2 := by {
        have h_eq : idx - k = (idx - (k + 1)) + 1 := by { omega }
        simpa [h_eq] using hslot
      }
      have hsub := ih (k + 1) (by { omega }) hlen_lt hslot_rest
      split_ifs
      · exact List.mem_cons_of_mem _ hsub
      · exact hsub
}

lemma buildSlots_getElem (g : ℕ → ℕ) (H m p len i : ℕ) (hi : i < (buildSlots g H m p len).length) :
    (buildSlots g H m p len)[i] = slotCode g H (p + i) m := by {
  induction len generalizing p i with
  | zero => simp [buildSlots] at hi
  | succ n ih =>
    cases i with
    | zero => simp [buildSlots]
    | succ j =>
      simp only [buildSlots, List.length_cons] at hi
      simp only [buildSlots, List.getElem_cons_succ, ih (p + 1) j (Nat.lt_of_succ_lt_succ hi)]
      have hidx : p + 1 + j = p + (j + 1) := by { omega }
      rw [hidx]
}

lemma newSlots_eq_next_window (g : ℕ → ℕ) (H A t : ℕ) :
    let m := A + t
    let L := min t H
    let L' := min (t + 1) H
    let grown := buildSlots g H (m + 1) (m - L) (L + 1)
    (if L < H then grown else grown.tail) = buildSlots g H (m + 1) (m + 1 - L') L' := by {
  dsimp only
  by_cases hlt : min t H < H
  · have ht : t < H := by { omega }
    have hL : min t H = t := Nat.min_eq_left (Nat.le_of_lt ht)
    have hL' : min (t + 1) H = t + 1 := Nat.min_eq_left ht
    rw [if_pos hlt, hL, hL']
    have hsub : A + t + 1 - (t + 1) = A + t - t := by { omega }
    rw [hsub]
  · have ht : H ≤ t := by { omega }
    have hL : min t H = H := Nat.min_eq_right ht
    have hL' : min (t + 1) H = H := Nat.min_eq_right (by { omega })
    rw [if_neg hlt, hL, hL', buildSlots, List.tail_cons]
    have hsub : A + t - H + 1 = A + t + 1 - H := by { omega }
    rw [hsub]
}

lemma observeRaw_slots_and_last (g : ℕ → ℕ) (H A t : ℕ) :
    (observeRaw g H A t).1 = buildSlots g H (A + t) (A + t - min t H) (min t H) ∧
      (observeRaw g H A t).1.length = min t H ∧
      (if (observeRaw g H A t).2.1 then (observeRaw g H A t).2.2 + 1 else H + 2) =
        (if g (A + t) ≤ H then g (A + t) + 1 else H + 2) ∧
      (if (observeRaw g H A t).2.1 then
          findSlotIdx ((observeRaw g H A t).2.2 + 1) (observeRaw g H A t).1 0
        else if (observeRaw g H A t).2.2 = 0 then none else some ((observeRaw g H A t).2.2 - 1)) =
        findLastWinIdx g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 := by {
  have hlen := buildSlots_length g H (A + t) (A + t - min t H) (min t H)
  unfold observeRaw
  by_cases hle : g (A + t) ≤ H
  · rw [if_pos hle]
    refine ⟨rfl, hlen, ?_, ?_⟩
    · simp [hle]
    · exact findSlotIdx_buildSlots_eq g H (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 hle
  · rw [if_neg hle]
    refine ⟨rfl, hlen, ?_, ?_⟩
    · simp [hle]
    · dsimp only
      cases findLastWinIdx g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 with
      | none => simp
      | some i => simp
}

lemma local_cond_false_of_valid (g : ℕ → ℕ) (H A t d : ℕ)
    (hd_ne2 : d ≠ 2) (hnot11 : ¬ (g (A + t) = 1 ∧ d = 1)) :
    (decide (d = 2) ||
      ((observeRaw g H A t).2.1 && decide ((observeRaw g H A t).2.2 = 1) &&
        decide (d = 1))) = false := by {
  unfold observeRaw
  by_cases hle_c : g (A + t) ≤ H
  · rw [if_pos hle_c]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨hd_ne2, ?_⟩
    by_cases h1 : g (A + t) = 1
    · have hd_ne1 : d ≠ 1 := fun hd1 => hnot11 ⟨h1, hd1⟩
      simp [h1, hd_ne1]
    · simp [h1]
  · rw [if_neg hle_c]
    simp [hd_ne2]
}

lemma step_local_branch_mem (g : ℕ → ℕ) (M_0 H A t i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2_1 : g (A + t + 1) ≠ 2) (hno11_t : ¬ (g (A + t) = 1 ∧ g (A + t + 1) = 1))
    (hfind : findLastWinIdx g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 = some i) :
    let ns := buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)
    let st := observeRaw g H A t
    (observeNorm g H A (t + 1), observeLbl g H (A + t)) ∈
      (if decide (min t H - i = 2) ||
          (st.2.1 && decide (st.2.2 = 1) && decide (min t H - i = 1)) then []
        else [(normS0 H ns true (min t H - i), (0, min t H - i))]) := by {
  have hge := findLastWinIdx_ge g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 i hfind
  have hle_m : min t H ≤ A + t := le_trans (Nat.min_le_left t H) (Nat.le_add_left t A)
  have hsp := findLastWinIdx_some_spec g (g (A + t)) (A + t) (A + t - min t H) (min t H)
    0 i (by { omega }) hfind
  simp only [Nat.sub_zero] at hsp
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (A + t - min t H + i) (A + t) h_rec
    (by { omega }) (by { omega }) hsp.1 hsp.2
  have hd_eq : A + t - (A + t - min t H + i) = min t H - i := by { omega }
  rw [hd_eq] at hgap
  have hd_le : min t H - i ≤ H := le_trans (Nat.sub_le _ _) (Nat.min_le_right t H)
  have hcond_f := local_cond_false_of_valid g H A t (min t H - i)
    (fun h2 => hno2_1 (hgap.trans h2)) (fun ⟨h1, hd1⟩ => hno11_t ⟨h1, hgap.trans hd1⟩)
  dsimp only
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  have hm1 : A + (t + 1) = A + t + 1 := by { omega }
  have hn1 : observeNorm g H A (t + 1) =
      normS0 H (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H))
        true (min t H - i) := by {
    unfold observeNorm observeRaw
    rw [hm1, hgap, if_pos hd_le]
  }
  have hl1 : observeLbl g H (A + t) = (0, min t H - i) := by {
    unfold observeLbl
    rw [hgap, if_neg (by { omega }), if_pos hd_le]
  }
  rw [hn1, hl1]
  exact List.mem_singleton_self _
}

lemma large_hit_slot_eq (g : ℕ → ℕ) (H A t k : ℕ) (hnle : ¬ g (A + t + 1) ≤ H)
    (hfind2 : findLastWinIdx g (g (A + t + 1)) (A + t + 1)
      (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 = some k) :
    let ns := buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)
    ∃ hk : k < ns.length, ns[k]'hk = H + 2 := by {
  have hle_m1 : min (t + 1) H ≤ A + t + 1 :=
    le_trans (Nat.min_le_left (t + 1) H) (Nat.le_add_left (t + 1) A)
  have hge2 := findLastWinIdx_ge g (g (A + t + 1)) (A + t + 1)
    (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 k hfind2
  have hsp2 := findLastWinIdx_some_spec g (g (A + t + 1)) (A + t + 1)
    (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 k (by { omega }) hfind2
  simp only [Nat.sub_zero] at hsp2
  have hlen := buildSlots_length g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)
  have hk_lt : k < (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H)
      (min (t + 1) H)).length := by {
    rw [hlen]
    omega
  }
  refine ⟨hk_lt, ?_⟩
  rw [buildSlots_getElem]
  let pk := A + t + 1 - min (t + 1) H + k
  change slotCode g H pk (A + t + 1) = H + 2
  unfold slotCode
  have hno_occ : hasOccIn g (g pk) (pk + 1) (A + t + 1 - (pk + 1)) = false := by {
    by_contra ht
    rcases (hasOccIn_iff g (g pk) (pk + 1) (A + t + 1 - (pk + 1))).mp
      (Bool.eq_true_of_not_eq_false ht) with ⟨q, hq1, hq2, hq_eq⟩
    exact hsp2.2 q (by { omega }) (by { omega }) (hq_eq.trans hsp2.1)
  }
  have hgpk_nle : ¬ g pk ≤ H := hsp2.1.symm ▸ hnle
  rw [hno_occ, if_neg (by { decide }), if_neg hgpk_nle]
}

lemma large_hit_ne_step2 (g : ℕ → ℕ) (M_0 H A t k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hno2_2 : g (A + t + 2) ≠ 2)
    (hfind2 : findLastWinIdx g (g (A + t + 1)) (A + t + 1)
      (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 = some k) :
    (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)).length - k ≠ 2 := by {
  have hle_m1 : min (t + 1) H ≤ A + t + 1 :=
    le_trans (Nat.min_le_left (t + 1) H) (Nat.le_add_left (t + 1) A)
  have hge2 := findLastWinIdx_ge g (g (A + t + 1)) (A + t + 1)
    (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 k hfind2
  have hsp2 := findLastWinIdx_some_spec g (g (A + t + 1)) (A + t + 1)
    (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 k (by { omega }) hfind2
  simp only [Nat.sub_zero] at hsp2
  rw [buildSlots_length]
  intro h2
  have hgap2 := isVanEckFrom_eq_gap_of_consec g M_0
    (A + t + 1 - min (t + 1) H + k) (A + t + 1) h_rec (by { omega }) (by { omega }) hsp2.1 hsp2.2
  have hd2 : A + t + 1 - (A + t + 1 - min (t + 1) H + k) = 2 := by { omega }
  exact hno2_2 (hgap2.trans hd2)
}

lemma step_large_branch_mem (g : ℕ → ℕ) (M_0 H A t : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hno2_2 : g (A + t + 2) ≠ 2)
    (hz : g (A + t + 1) ≠ 0) (hnle : ¬ g (A + t + 1) ≤ H) :
    let ns := buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)
    (observeNorm g H A (t + 1), observeLbl g H (A + t)) ∈
      largeHitLoop H ns.length ns ns 0 ++ [(normS0 H ns false 0, (2, H + 1))] := by {
  dsimp only
  have hm1 : A + (t + 1) = A + t + 1 := by { omega }
  have hl1 : observeLbl g H (A + t) = (2, H + 1) := by {
    unfold observeLbl
    rw [if_neg hz, if_neg hnle]
  }
  rw [hl1]
  cases hfind2 : findLastWinIdx g (g (A + t + 1)) (A + t + 1)
      (A + t + 1 - min (t + 1) H) (min (t + 1) H) 0 with
  | none =>
    have hn1 : observeNorm g H A (t + 1) =
        normS0 H (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H))
          false 0 := by {
      unfold observeNorm observeRaw
      rw [hm1, if_neg hnle, hfind2]
    }
    rw [hn1]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | some k =>
    have hn1 : observeNorm g H A (t + 1) =
        normS0 H (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H))
          false (k + 1) := by {
      unfold observeNorm observeRaw
      rw [hm1, if_neg hnle, hfind2]
    }
    rw [hn1]
    rcases large_hit_slot_eq g H A t k hnle hfind2 with ⟨hk_lt, hslot_k⟩
    have hne2 := large_hit_ne_step2 g M_0 H A t k h_rec hA hno2_2 hfind2
    exact List.mem_append_left _ (mem_largeHitLoop H _ _ _ 0 k (Nat.zero_le k)
      (by { omega }) (by { simpa only [Nat.sub_zero] using hslot_k }) hne2)
}

lemma step_burnIn_branch_mem (g : ℕ → ℕ) (M_0 H A t : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2_1 : g (A + t + 1) ≠ 2) (hno11_t : ¬ (g (A + t) = 1 ∧ g (A + t + 1) = 1))
    (hno_win : ∀ q, A + t - min t H ≤ q → q < A + t → g q ≠ g (A + t))
    (hz : g (A + t + 1) ≠ 0) (hle_H : g (A + t + 1) ≤ H) :
    let ns := buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)
    let st := observeRaw g H A t
    (observeNorm g H A (t + 1), observeLbl g H (A + t)) ∈
      if min t H < H then burnInLoop H st.2.1 st.2.2 ns (min t H + 1) (H - min t H) else [] := by {
  have hlink := isVanEckFrom_pos_link g M_0 (A + t) h_rec (by { omega }) (Nat.pos_of_ne_zero hz)
  have hgt_L : min t H < g (A + t + 1) := by {
    by_contra hle_L
    exact hno_win (A + t - g (A + t + 1)) (by { omega }) (by { omega }) hlink.2.1
  }
  have hL_lt_H : min t H < H := lt_of_lt_of_le hgt_L hle_H
  have hnot11 : ¬ ((observeRaw g H A t).2.1 = true ∧
      (observeRaw g H A t).2.2 = 1 ∧ g (A + t + 1) = 1) := by {
    unfold observeRaw
    by_cases hle_c : g (A + t) ≤ H
    · rw [if_pos hle_c]
      exact fun ⟨_, h1, hd1⟩ => hno11_t ⟨h1, hd1⟩
    · rw [if_neg hle_c]
      rintro ⟨hf, _, _⟩
      nomatch hf
  }
  have hm1 : A + (t + 1) = A + t + 1 := by { omega }
  have hn1 : observeNorm g H A (t + 1) =
      normS0 H (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H))
        true (g (A + t + 1)) := by {
    unfold observeNorm observeRaw
    rw [hm1, if_pos hle_H]
  }
  have hl1 : observeLbl g H (A + t) = (0, g (A + t + 1)) := by {
    unfold observeLbl
    rw [if_neg hz, if_pos hle_H]
  }
  dsimp only
  rw [if_pos hL_lt_H, hn1, hl1]
  exact mem_burnInLoop H _ _ _ (min t H + 1) (H - min t H) (g (A + t + 1))
    (by { omega }) (by { omega }) hno2_1 hnot11
}

lemma step_escape_branch_mem (g : ℕ → ℕ) (M_0 H A t : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2_1 : g (A + t + 1) ≠ 2) (hno2_2 : g (A + t + 2) ≠ 2)
    (hno11_t : ¬ (g (A + t) = 1 ∧ g (A + t + 1) = 1))
    (h_post_t : g (A + t) ≤ H → g (A + t + 1) ≠ 0)
    (hfind : findLastWinIdx g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 = none) :
    let ns := buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H)
    let st := observeRaw g H A t
    (observeNorm g H A (t + 1), observeLbl g H (A + t)) ∈
      (if !st.2.1 then [(normS0 H ns true 0, (1, 0))] else []) ++
        (if min t H < H then burnInLoop H st.2.1 st.2.2 ns (min t H + 1) (H - min t H) else []) ++
        largeHitLoop H ns.length ns ns 0 ++ [(normS0 H ns false 0, (2, H + 1))] := by {
  have hle_m : min t H ≤ A + t := le_trans (Nat.min_le_left t H) (Nat.le_add_left t A)
  have hno_win := (findLastWinIdx_eq_none_iff g (g (A + t)) (A + t)
    (A + t - min t H) (min t H) 0 (by { omega })).mp hfind
  dsimp only
  by_cases hz : g (A + t + 1) = 0
  · have hgt : ¬ g (A + t) ≤ H := fun hle => h_post_t hle hz
    have hck : (!(observeRaw g H A t).2.1) = true := by {
      unfold observeRaw
      rw [if_neg hgt]
      rfl
    }
    have hm1 : A + (t + 1) = A + t + 1 := by { omega }
    have hn1 : observeNorm g H A (t + 1) =
        normS0 H (buildSlots g H (A + t + 1) (A + t + 1 - min (t + 1) H) (min (t + 1) H))
          true 0 := by {
      unfold observeNorm observeRaw
      rw [hm1, hz, if_pos (Nat.zero_le H)]
    }
    have hl1 : observeLbl g H (A + t) = (1, 0) := by {
      unfold observeLbl
      rw [if_pos hz]
    }
    simp only [hck, ↓reduceIte, hn1, hl1, List.mem_append, List.mem_singleton, true_or]
  · by_cases hle_H : g (A + t + 1) ≤ H
    · have hmemB := step_burnIn_branch_mem g M_0 H A t h_rec hA hno2_1 hno11_t hno_win hz hle_H
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmemB))
    · have hmemL := step_large_branch_mem g M_0 H A t h_rec hA hno2_2 hz hle_H
      rw [List.append_assoc]
      exact List.mem_append_right _ hmemL
}

/-- **Master Soundness Theorem of the Horizon-`H` Clamped-Age Automaton**:
any step `m = A + t` with `g(m+1), g(m+2) ≠ 2`, `¬(g m = 1 ∧ g(m+1) = 1)`, and
`g m ≤ H → g(m+1) ≠ 0` transitions inside `stepOutNorm H`. -/
theorem observeNorm_mem_stepOutNorm (g : ℕ → ℕ) (M_0 H A t : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2_1 : g (A + t + 1) ≠ 2) (hno2_2 : g (A + t + 2) ≠ 2)
    (hno11_t : ¬ (g (A + t) = 1 ∧ g (A + t + 1) = 1))
    (h_post_t : g (A + t) ≤ H → g (A + t + 1) ≠ 0) :
    ValidAutoStep H (observeNorm g H A t) (observeLbl g H (A + t))
      (observeNorm g H A (t + 1)) := by {
  unfold ValidAutoStep observeNorm
  rw [stepOutNorm_normS0]
  rcases observeRaw_slots_and_last g H A t with ⟨hs_slots, hs_len, hs_last, hm_idx⟩
  have hle_m : min t H ≤ A + t := le_trans (Nat.min_le_left t H) (Nat.le_add_left t A)
  have hgrown := clearAndSnoc_buildSlots_eq g H (A + t) (A + t - min t H) (min t H) 0
    (by { omega })
  have hnew := newSlots_eq_next_window g H A t
  unfold stepOutNorm
  dsimp only
  rw [hm_idx, hs_len, hs_last, hs_slots, hgrown, hnew, ← observeNorm]
  cases hfind : findLastWinIdx g (g (A + t)) (A + t) (A + t - min t H) (min t H) 0 with
  | some i => exact step_local_branch_mem g M_0 H A t i h_rec hA hno2_1 hno11_t hfind
  | none => exact step_escape_branch_mem g M_0 H A t h_rec hA hno2_1 hno2_2 hno11_t h_post_t hfind
}

/-!
## Section 4: Zero-Thunk Multi-Metric Tree Verifier (`MTree`) & Certificates (`H = 2..5`)
-/

/-- Cost functions on `StepLbl` (`0`/`> H`, `> H`, `g`, `g^2`, `{0,1}`, `0`, `1`). -/
def costEsc (lbl : StepLbl) : ℕ := if lbl.1 = 0 then 0 else 1
def costGtH (lbl : StepLbl) : ℕ := if lbl.1 = 2 then 1 else 0
def costGap (lbl : StepLbl) : ℕ := lbl.2
def costGapSq (lbl : StepLbl) : ℕ := lbl.2 * lbl.2
def cost01 (lbl : StepLbl) : ℕ := if lbl.1 = 1 || (lbl.1 = 0 && lbl.2 = 1) then 1 else 0
def cost0 (lbl : StepLbl) : ℕ := if lbl.1 = 1 then 1 else 0
def cost1 (lbl : StepLbl) : ℕ := if lbl.1 = 0 && lbl.2 = 1 then 1 else 0

/-- 8-tuple of non-negative integer potentials and local DAG rank stored at each `MTree` leaf. -/
structure Pots8 where
  esc : ℕ
  gtH : ℕ
  eg : ℕ
  eg2 : ℕ
  ub01 : ℕ
  ub0 : ℕ
  ub1 : ℕ
  rk : ℕ

/-- Parameters `(p, q, maxU)` for all 7 cycle-mean potentials plus `mRk` for local DAG rank. -/
structure CertSpec where
  pEsc : ℕ
  qEsc : ℕ
  mEsc : ℕ
  pGtH : ℕ
  qGtH : ℕ
  mGtH : ℕ
  pEg : ℕ
  qEg : ℕ
  mEg : ℕ
  pEg2 : ℕ
  qEg2 : ℕ
  mEg2 : ℕ
  p01 : ℕ
  q01 : ℕ
  m01 : ℕ
  p0 : ℕ
  q0 : ℕ
  m0 : ℕ
  p1 : ℕ
  q1 : ℕ
  m1 : ℕ
  mRk : ℕ

/-- Pure-constructor binary tree indexed by dense sequential state IDs `0 .. N - 1`. -/
inductive MTree where
  | empty : MTree
  | leaf : SymState → List ℕ → Pots8 → MTree
  | br : MTree → MTree → MTree

/-- `O(d)` constructor lookup in `MTree` (zero thunk re-evaluation in the kernel). -/
def mGet : ℕ → MTree → ℕ → Option (SymState × Pots8)
  | 0, .leaf s _ p, _ => some (s, p)
  | d + 1, .br l r, k => if k % 2 = 0 then mGet d l (k / 2) else mGet d r (k / 2)
  | _, _, _ => none

/-- Extract `Pots8` at `idx` (defaulting to zeros outside `root`). -/
def potAt (d : ℕ) (root : MTree) (idx : ℕ) : Pots8 :=
  match mGet d root idx with
  | some (_, p) => p
  | none => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Check all 8 potential upper caps at a node. -/
def potsBounded (sp : CertSpec) (p : Pots8) : Bool :=
  decide (p.esc ≤ sp.mEsc) && decide (p.gtH ≤ sp.mGtH) &&
    decide (p.eg ≤ sp.mEg) && decide (p.eg2 ≤ sp.mEg2) &&
    decide (p.ub01 ≤ sp.m01) && decide (p.ub0 ≤ sp.m0) &&
    decide (p.ub1 ≤ sp.m1) && decide (p.rk ≤ sp.mRk)

/-- Check all 8 one-step potential/ranking inequalities across an edge `(p, lbl, p')`. -/
def all8EdgeOk (sp : CertSpec) (p : Pots8) (lbl : StepLbl) (p' : Pots8) : Bool :=
  decide (sp.pEsc + p.esc ≤ sp.qEsc * costEsc lbl + p'.esc) &&
    decide (sp.pGtH + p.gtH ≤ sp.qGtH * costGtH lbl + p'.gtH) &&
    decide (sp.pEg + p.eg ≤ sp.qEg * costGap lbl + p'.eg) &&
    decide (sp.pEg2 + p.eg2 ≤ sp.qEg2 * costGapSq lbl + p'.eg2) &&
    decide (sp.q01 * cost01 lbl + p.ub01 ≤ sp.p01 + p'.ub01) &&
    decide (sp.q0 * cost0 lbl + p.ub0 ≤ sp.p0 + p'.ub0) &&
    decide (sp.q1 * cost1 lbl + p.ub1 ≤ sp.p1 + p'.ub1) &&
    if lbl.1 = 0 then decide (p'.rk + 1 ≤ p.rk) else true

/-- Verify outgoing transitions of `s` against pre-indexed `dstIds` in `root`. -/
def zipVerifyOuts (d : ℕ) (sp : CertSpec) (root : MTree) (p : Pots8) :
    List (SymState × StepLbl) → List ℕ → Bool
  | [], [] => true
  | (s', lbl) :: restS, dstId :: restI =>
    (match mGet d root dstId with
      | none => false
      | some (s_st, p') =>
        decide (s_st = s') && potsBounded sp p' && all8EdgeOk sp p lbl p') &&
      zipVerifyOuts d sp root p restS restI
  | _, _ => false

/-- Traverse every leaf of `sub` and verify all outgoing edges in `root`. -/
def verifyMSub (H d : ℕ) (sp : CertSpec) (root : MTree) : MTree → Bool
  | .empty => true
  | .leaf s dsts p =>
    potsBounded sp p && zipVerifyOuts d sp root p (stepOutNorm H s) dsts
  | .br l r => verifyMSub H d sp root l && verifyMSub H d sp root r

/-- Verify that `initIds` bijects `initStates H` to bounded leaves in `root`. -/
def zipVerifyInits (d : ℕ) (sp : CertSpec) (root : MTree) :
    List SymState → List ℕ → Bool
  | [], [] => true
  | s :: restS, idx :: restI =>
    (match mGet d root idx with
      | none => false
      | some (s_st, p) => decide (s_st = s) && potsBounded sp p) &&
      zipVerifyInits d sp root restS restI
  | _, _ => false

/-- Full 8-metric certificate check at horizon `H`. -/
def verifyMCert (H d : ℕ) (sp : CertSpec) (root : MTree) (initIds : List ℕ) : Bool :=
  zipVerifyInits d sp root (initStates H) initIds && verifyMSub H d sp root root

/-- Relational step on node IDs induced by a verified `MTree`. -/
def ValidIdStep (d : ℕ) (sp : CertSpec) (root : MTree) (id : ℕ) (lbl : StepLbl) (id' : ℕ) : Prop :=
  potsBounded sp (potAt d root id) = true ∧
    potsBounded sp (potAt d root id') = true ∧
    all8EdgeOk sp (potAt d root id) lbl (potAt d root id') = true

lemma zipVerifyInits_mem (d : ℕ) (sp : CertSpec) (root : MTree) :
    ∀ (ss : List SymState) (ids : List ℕ) (s : SymState),
      zipVerifyInits d sp root ss ids = true → s ∈ ss →
      ∃ idx p, mGet d root idx = some (s, p) ∧ potsBounded sp p = true := by {
  intro ss
  induction ss with
  | nil =>
    intro _ _ _ hmem
    nomatch hmem
  | cons x restS ih =>
    intro ids s hv hmem
    cases ids with
    | nil => nomatch hv
    | cons idx restI =>
      simp only [zipVerifyInits, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hmem with rfl | htail
      · cases hg : mGet d root idx with
        | none =>
          rw [hg] at hv
          nomatch hv.1
        | some pair =>
          rw [hg] at hv
          rcases pair with ⟨s_st, p⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rcases hv.1 with ⟨rfl, hbdd⟩
          exact ⟨idx, p, hg, hbdd⟩
      · exact ih restI s hv.2 htail
}

lemma zipVerifyOuts_mem (d : ℕ) (sp : CertSpec) (root : MTree) (p : Pots8) :
    ∀ (outs : List (SymState × StepLbl)) (ids : List ℕ) (s' : SymState) (lbl : StepLbl),
      zipVerifyOuts d sp root p outs ids = true → (s', lbl) ∈ outs →
      ∃ dstId p', mGet d root dstId = some (s', p') ∧
        potsBounded sp p' = true ∧ all8EdgeOk sp p lbl p' = true := by {
  intro outs
  induction outs with
  | nil =>
    intro _ _ _ _ hmem
    nomatch hmem
  | cons pair restS ih =>
    intro ids s' lbl hv hmem
    cases ids with
    | nil => nomatch hv
    | cons dstId restI =>
      rcases pair with ⟨sx, lx⟩
      simp only [zipVerifyOuts, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hmem with heq | htail
      · injection heq with hs hl
        subst hs
        subst hl
        cases hg : mGet d root dstId with
        | none =>
          rw [hg] at hv
          nomatch hv.1
        | some rpair =>
          rw [hg] at hv
          rcases rpair with ⟨s_st, p'⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rcases hv.1 with ⟨⟨rfl, hbdd'⟩, hedge⟩
          exact ⟨dstId, p', hg, hbdd', hedge⟩
      · exact ih restI s' lbl hv.2 htail
}

lemma verifyMSub_lookup (H d : ℕ) (sp : CertSpec) (root : MTree) :
    ∀ (m : ℕ) (sub : MTree) (k : ℕ) (s : SymState) (p : Pots8),
      verifyMSub H d sp root sub = true → mGet m sub k = some (s, p) →
      potsBounded sp p = true ∧
        ∃ dsts, zipVerifyOuts d sp root p (stepOutNorm H s) dsts = true := by {
  intro m
  induction m with
  | zero =>
    intro sub k s p hv hg
    cases sub with
    | empty => simp [mGet] at hg
    | br _ _ => simp [mGet] at hg
    | leaf sl dsts pl =>
      simp only [mGet, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      simp only [verifyMSub, Bool.and_eq_true] at hv
      exact ⟨hv.1, dsts, hv.2⟩
  | succ n ih =>
    intro sub k s p hv hg
    cases sub with
    | empty => simp [mGet] at hg
    | leaf _ _ _ => simp [mGet] at hg
    | br l r =>
      simp only [verifyMSub, Bool.and_eq_true] at hv
      simp only [mGet] at hg
      by_cases hk : k % 2 = 0
      · rw [if_pos hk] at hg
        exact ih l (k / 2) s p hv.1 hg
      · rw [if_neg hk] at hg
        exact ih r (k / 2) s p hv.2 hg
}

lemma extend_id_walk_one_step (H d A n : ℕ) (g : ℕ → ℕ) (sp : CertSpec) (root : MTree)
    (ids : ℕ → ℕ) (pn p_next : Pots8) (id_next : ℕ)
    (hgn : mGet d root (ids n) = some (observeNorm g H A n, pn)) (hbn : potsBounded sp pn = true)
    (hb0 : potsBounded sp (potAt d root (ids 0)) = true)
    (hwalk : ∀ t < n, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1)))
    (hg_next : mGet d root id_next = some (observeNorm g H A (n + 1), p_next))
    (hb_next : potsBounded sp p_next = true)
    (hedge : all8EdgeOk sp pn (observeLbl g H (A + n)) p_next = true) :
    ∃ ids' : ℕ → ℕ,
      (∃ pL, mGet d root (ids' (n + 1)) = some (observeNorm g H A (n + 1), pL) ∧
        potsBounded sp pL = true) ∧
      potsBounded sp (potAt d root (ids' 0)) = true ∧
      ∀ t < n + 1, ValidIdStep d sp root (ids' t) (observeLbl g H (A + t)) (ids' (t + 1)) := by {
  let ids' : ℕ → ℕ := fun t => if t ≤ n then ids t else id_next
  have h_end : ¬ (n + 1 ≤ n) := by { omega }
  refine ⟨ids', ⟨p_next, ?_, hb_next⟩, ?_, ?_⟩
  · dsimp only [ids']
    rw [if_neg h_end]
    exact hg_next
  · dsimp only [ids']
    rw [if_pos (Nat.zero_le n)]
    exact hb0
  · intro t ht
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
    · dsimp only [ids']
      have hlt1 : t + 1 ≤ n := hlt
      rw [if_pos (Nat.le_of_lt hlt), if_pos hlt1]
      exact hwalk t hlt
    · dsimp only [ids']
      rw [if_pos le_rfl, if_neg h_end]
      refine ⟨?_, ?_, ?_⟩
      · unfold potAt
        rw [hgn]
        exact hbn
      · unfold potAt
        rw [hg_next]
        exact hb_next
      · unfold potAt
        rw [hgn, hg_next]
        exact hedge
}

/-- **Windowed Trajectory Soundness of `verifyMCert`**:
on ANY finite `2`-free, `(1, 1)`-free window `[A, A + L + 1]` (`M_0 ≤ A`), a verified `MTree`
produces a valid ID walk `ids` satisfying all 8 potential/ranking step conditions simultaneously. -/
theorem exists_id_walk_of_verifyMCert (g : ℕ → ℕ) (M_0 H d A L : ℕ)
    (sp : CertSpec) (root : MTree) (initIds : List ℕ)
    (hH : 1 ≤ H) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hcert : verifyMCert H d sp root initIds = true)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) :
    ∃ ids : ℕ → ℕ,
      potsBounded sp (potAt d root (ids 0)) = true ∧
      ∀ t < L, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1)) := by {
  suffices h_full : ∀ k ≤ L, ∃ ids : ℕ → ℕ,
      (∃ pk, mGet d root (ids k) = some (observeNorm g H A k, pk) ∧
        potsBounded sp pk = true) ∧
      potsBounded sp (potAt d root (ids 0)) = true ∧
      ∀ t < k, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1)) by {
    rcases h_full L le_rfl with ⟨ids, _, hb0, hw⟩
    exact ⟨ids, hb0, hw⟩
  }
  simp only [verifyMCert, Bool.and_eq_true] at hcert
  intro k hkL
  induction k with
  | zero =>
    have hmem0 := observeNorm_zero_mem_initStates g H A hH (hno2 A le_rfl (by { omega }))
    rcases zipVerifyInits_mem d sp root (initStates H) initIds _ hcert.1 hmem0 with
      ⟨id0, p0, hg0, hb0⟩
    refine ⟨fun _ => id0, ⟨p0, hg0, hb0⟩, ?_, fun _ ht => by { omega }⟩
    unfold potAt
    rw [hg0]
    exact hb0
  | succ n ih =>
    rcases ih (by { omega }) with ⟨ids, ⟨pn, hgn, hbn⟩, hb0, hwalk⟩
    have hstep := observeNorm_mem_stepOutNorm g M_0 H A n h_rec hA
      (hno2 (A + n + 1) (by { omega }) (by { omega }))
      (hno2 (A + n + 2) (by { omega }) (by { omega }))
      (hno11 (A + n) (by { omega }) (by { omega }))
      (hpost n (by { omega }))
    rcases (verifyMSub_lookup H d sp root d root (ids n) _ pn hcert.2 hgn).2 with ⟨dsts, hzip⟩
    rcases zipVerifyOuts_mem d sp root pn _ dsts _ _ hzip hstep with
      ⟨id_next, p_next, hg_next, hb_next, hedge⟩
    exact extend_id_walk_one_step H d A n g sp root ids pn p_next id_next
      hgn hbn hb0 hwalk hg_next hb_next hedge
}

/-! ### Exact `MTree` Certificate Data for `H = 2` -/

def mtree_H2 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([],true,0) [3,4] ⟨0,0,0,0,0,2,0,1⟩)
            (.leaf ([0,4],true,1) [10] ⟨2,3,1,23,3,1,2,0⟩))
          (.br (.leaf ([4],false,1) [16] ⟨0,0,0,0,0,2,0,1⟩) .empty))
        (.br
          (.br (.leaf ([1],false,0) [11,12,13] ⟨1,2,1,17,2,1,1,0⟩) .empty)
          (.br (.leaf ([0,4],false,2) [16] ⟨0,0,0,0,0,2,0,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([],false,0) [6,7,8,9] ⟨0,0,0,0,0,0,0,1⟩) .empty)
          (.br (.leaf ([0,2],false,0) [14,12,13] ⟨1,1,0,6,1,0,1,0⟩) .empty))
        (.br
          (.br (.leaf ([4],true,0) [15] ⟨2,4,2,34,4,2,2,0⟩) .empty)
          (.br (.leaf ([0,4],true,0) [15] ⟨2,4,2,34,4,2,2,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([],true,1) [5] ⟨2,3,1,23,3,1,2,0⟩) .empty)
          (.br (.leaf ([4],false,0) [14,12,13] ⟨1,1,0,6,1,0,1,0⟩) .empty))
        (.br
          (.br (.leaf ([2],false,0) [14,12,13] ⟨1,1,0,6,1,0,1,0⟩) .empty)
          (.br (.leaf ([0,4],false,0) [14,12,13] ⟨1,1,0,6,1,0,1,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1],true,1) [10] ⟨2,3,1,23,3,1,2,0⟩) .empty)
          (.br (.leaf ([1,4],true,0) [] ⟨0,5,3,45,5,3,0,0⟩) .empty))
        (.br
          (.br (.leaf ([4],true,1) [10] ⟨2,3,1,23,3,1,2,0⟩) .empty)
          (.br (.leaf ([0,1],false,0) [11,12,13] ⟨1,2,1,17,2,1,1,0⟩) .empty))))

def initIds_H2 : List ℕ := [0, 1, 2]

/-! ### Exact `MTree` Certificate Data for `H = 3` -/

def mtree_H3_n0 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,0) [4,5,6] ⟨1,3,3,3,0,5,0,5⟩)
          (.leaf ([0,5,5],true,3) [93,61] ⟨15,17,28,160,3,2,4,0⟩))
        (.br (.leaf ([4,2],false,0) [73,74,53,54] ⟨1,5,10,76,1,0,3,3⟩) .empty))
      (.br
        (.br
          (.leaf ([5],false,0) [45,46,47,48] ⟨1,0,0,0,1,0,2,3⟩)
          (.leaf ([0,1,4],false,1) [57] ⟨43,25,51,234,7,10,7,1⟩))
        (.br (.leaf ([5,5],false,0) [72,64,94,65,66] ⟨7,10,10,76,1,0,2,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2],false,0) [27,28,29,30] ⟨1,0,0,0,1,0,3,3⟩)
          (.leaf ([0,5,5],true,0) [92,70] ⟨14,14,36,168,4,5,4,0⟩))
        (.br (.leaf ([5,2],true,3) [49,87,50] ⟨27,17,28,160,3,2,4,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,5],false,0) [63,64,65,66] ⟨7,0,0,0,1,1,2,1⟩)
          (.leaf ([0,2,5],false,1) [64] ⟨7,13,35,167,4,4,6,1⟩))
        (.br (.leaf ([1,4,5],true,0) [77] ⟨1,5,27,93,4,7,4,3⟩) .empty)))

def mtree_H3_n1 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,1) [17,18] ⟨14,7,18,84,3,3,5,4⟩)
          (.leaf ([0,4,5],true,0) [70] ⟨21,14,36,168,4,5,4,0⟩))
        (.br (.leaf ([4,5],false,2) [62] ⟨13,13,13,79,0,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,4],false,0) [56,57,58,59] ⟨8,1,1,1,1,2,2,1⟩)
          (.leaf ([0,1,5],false,1) [64] ⟨7,13,35,167,4,4,6,1⟩))
        (.br (.leaf ([0,2,5],true,3) [61] ⟨15,17,28,160,3,2,4,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5],true,0) [38,39] ⟨1,4,26,92,4,5,4,3⟩)
          (.leaf ([0,4,2],false,0) [73,53,54] ⟨18,10,10,76,1,0,3,0⟩))
        (.br (.leaf ([0,5],true,1) [90,91] ⟨19,13,28,160,3,2,5,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5],true,3) [60,61] ⟨9,9,20,86,2,2,2,2⟩)
          (.leaf ([0,5,1],false,1) [83] ⟨7,13,35,167,4,4,6,1⟩))
        (.br (.leaf ([0,5,4],true,3) [55] ⟨17,13,13,79,0,4,0,1⟩) .empty)))

def mtree_H3_n2 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,3) [9,10,11] ⟨0,8,13,79,0,2,0,3⟩)
          (.leaf ([0,5,5],false,0) [72,94,65,66] ⟨14,10,10,76,1,0,2,0⟩))
        (.br (.leaf ([4,5],true,0) [77,70] ⟨1,5,27,93,4,5,4,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,2],false,0) [51,52,53,54] ⟨7,0,0,0,1,1,3,1⟩)
          (.leaf ([0,1,5],true,0) [] ⟨51,29,44,227,5,8,5,0⟩))
        (.br (.leaf ([0,2,4],false,0) [68,58,59] ⟨20,10,10,76,1,0,2,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4],true,3) [33] ⟨17,13,13,79,0,4,0,2⟩)
          (.leaf ([4,2,5],true,3) [60] ⟨9,9,20,86,2,6,2,2⟩))
        (.br (.leaf ([5,4],true,3) [55] ⟨17,13,13,79,0,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4],false,0) [68,57,58,59] ⟨20,10,10,76,1,0,2,1⟩)
          (.leaf ([0,5,2],true,3) [87,50] ⟨27,17,28,160,3,2,4,0⟩))
        (.br (.leaf ([0,4,5],false,3) [62] ⟨13,13,13,79,0,4,0,1⟩) .empty)))

def mtree_H3_n3 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],false,0) [21,22,23,24] ⟨1,5,18,84,2,3,2,3⟩)
          (.leaf ([0,5,1],false,0) [82,84,85,86] ⟨14,7,18,84,2,3,2,0⟩))
        (.br (.leaf ([5,1],true,3) [79,80,81] ⟨9,8,19,85,2,4,2,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,5],true,3) [60,61] ⟨9,9,20,86,2,2,2,2⟩)
          (.leaf ([0,1,5],false,0) [63,65,66] ⟨14,0,0,0,1,1,2,0⟩))
        (.br (.leaf ([0,2,5],false,0) [72,65,66] ⟨20,10,10,76,1,0,2,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5],true,3) [42,43] ⟨9,9,20,86,2,2,2,2⟩)
          (.leaf ([4,5,5],true,3) [60] ⟨9,9,20,86,2,6,2,2⟩))
        (.br (.leaf ([5,5],true,3) [60,93,61] ⟨9,9,20,86,2,2,2,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5],false,0) [72,64,65,66] ⟨7,10,10,76,1,0,2,1⟩)
          (.leaf ([0,5,5],false,1) [64] ⟨7,13,35,167,4,4,6,1⟩))
        (.br (.leaf ([0,0,5],true,1) [91] ⟨21,17,28,160,3,2,5,0⟩) .empty)))

def mtree_H3_n4 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,1) [7,8] ⟨8,7,18,84,3,2,5,4⟩)
          (.leaf ([0,5,5],false,3) [62] ⟨13,13,13,79,0,4,0,1⟩))
        (.br (.leaf ([0,4],true,1) [75,76] ⟨25,17,28,160,3,2,5,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,2],true,3) [49,50] ⟨27,17,28,160,3,2,4,3⟩)
          (.leaf ([0,1,4],false,0) [56,58,59] ⟨8,1,1,1,1,2,2,0⟩))
        (.br (.leaf ([0,2,4],true,3) [67] ⟨35,21,36,153,4,12,2,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4],true,1) [31,32] ⟨8,12,28,160,3,2,5,1⟩)
          (.leaf ([0,2,5],true,0) [70] ⟨21,14,36,168,4,5,4,0⟩))
        (.br (.leaf ([5,2],false,0) [73,52,88,53,54] ⟨7,10,10,76,1,0,3,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4],true,3) [67] ⟨35,21,36,153,4,12,2,2⟩)
          (.leaf ([0,4,5],false,1) [78] ⟨1,5,27,93,4,7,4,3⟩))
        (.br (.leaf ([0,4,5],true,3) [] ⟨51,29,44,227,5,8,5,0⟩) .empty)))

def mtree_H3_n5 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,3) [19,20] ⟨9,8,19,85,2,4,2,2⟩)
          (.leaf ([0,5,1],true,3) [80,81] ⟨15,8,19,85,3,4,4,0⟩))
        (.br (.leaf ([4,5],false,0) [72,78,65,66] ⟨1,5,10,76,1,0,2,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,5],true,0) [] ⟨51,29,44,227,5,8,5,0⟩)
          (.leaf ([0,1,5],false,3) [62] ⟨13,13,13,79,0,4,0,1⟩))
        (.br (.leaf ([0,2,5],false,3) [71] ⟨11,9,20,86,1,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5],true,1) [40,41] ⟨14,13,28,160,3,2,5,4⟩)
          (.leaf ([4,5,1],true,3) [79] ⟨9,9,20,86,2,6,2,2⟩))
        (.br (.leaf ([5,5],true,0) [69,92,70] ⟨7,4,26,92,4,5,4,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5],false,2) [71] ⟨11,9,20,86,1,6,1,2⟩)
          (.leaf ([0,5,4],false,1) [57] ⟨43,25,51,234,7,10,7,1⟩))
        (.br (.leaf ([0,5,4],false,0) [68,89,58,59] ⟨8,10,10,76,1,0,2,0⟩) .empty)))

def mtree_H3_n6 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],false,0) [12,13,14,15,16] ⟨1,0,0,0,0,0,0,5⟩)
          (.leaf ([2,0,4],true,1) [75] ⟨43,25,51,234,7,10,7,1⟩))
        (.br (.leaf ([4,5],true,3) [] ⟨51,29,44,227,5,8,5,0⟩) .empty))
      (.br
        (.br
          (.leaf ([1,4],true,3) [55] ⟨17,13,13,79,0,4,0,1⟩)
          (.leaf ([0,1,5],true,3) [61] ⟨15,17,28,160,3,2,4,0⟩))
        (.br (.leaf ([1,2,5],true,0) [69] ⟨7,4,26,92,4,6,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4],false,0) [34,35,36,37] ⟨8,1,1,1,1,0,2,1⟩)
          (.leaf ([0,4,2],true,3) [] ⟨51,29,44,227,5,8,5,0⟩))
        (.br (.leaf ([5,4],false,0) [68,57,89,58,59] ⟨8,10,10,76,1,0,2,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5],true,0) [69,70] ⟨7,4,26,92,4,5,4,1⟩)
          (.leaf ([0,5,2],false,0) [73,88,53,54] ⟨14,10,10,76,1,0,3,0⟩))
        (.br (.leaf ([0,4,5],false,0) [72,65,66] ⟨20,10,10,76,1,0,2,0⟩) .empty)))

def mtree_H3_n7 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],true,3) [25,26] ⟨27,17,28,160,3,2,4,3⟩)
          (.leaf ([2,0,5],true,1) [90] ⟨19,13,35,167,4,4,6,1⟩))
        (.br (.leaf ([5,1],false,0) [82,83,84,85,86] ⟨7,7,18,84,2,3,2,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,5],false,2) [62] ⟨13,13,13,79,0,4,0,1⟩)
          (.leaf ([0,2,4],false,1) [57] ⟨43,25,51,234,7,10,7,1⟩))
        (.br (.leaf ([0,0,4],true,1) [76] ⟨25,17,28,160,3,2,5,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5],false,1) [44] ⟨11,9,13,79,0,4,0,2⟩)
          (.leaf ([0,1,4],true,3) [55] ⟨17,13,13,79,0,4,0,1⟩))
        (.br (.leaf ([5,5],false,2) [62] ⟨13,13,13,79,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([4,2],true,3) [] ⟨51,29,44,227,5,8,5,0⟩) .empty)
        (.br (.leaf ([1,5,5],true,0) [69] ⟨7,4,26,92,4,6,6,1⟩) .empty)))

def mtree_H3 : MTree :=
  .br
    (.br
      (.br mtree_H3_n0 mtree_H3_n1)
      (.br mtree_H3_n2 mtree_H3_n3))
    (.br
      (.br mtree_H3_n4 mtree_H3_n5)
      (.br mtree_H3_n6 mtree_H3_n7))

def initIds_H3 : List ℕ := [0, 1, 2, 3]

/-! ### Exact `MTree` Certificate Data for `H = 4` -/

def mtree_H4_n0 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,0) [5,6,7,8] ⟨14,14,6,30,0,5,0,6⟩)
          (.leaf ([0,4,6,6],false,1) [380] ⟨29,27,50,313,4,4,9,1⟩))
        (.br (.leaf ([6,4,5],false,1) [507] ⟨24,24,32,138,4,7,6,3⟩) .empty))
      (.br
        (.br (.leaf ([1,0,6],true,1) [369,370] ⟨26,26,45,313,3,2,8,1⟩) .empty)
        (.br (.leaf ([0,0,4,2],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([5,2],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br
          (.leaf ([0,2,6,6],false,0) [418,381,382,383] ⟨36,21,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([4,6,6],true,3) [434] ⟨28,28,29,167,2,6,3,2⟩) .empty)
        (.br (.leaf ([0,5,2,6],true,0) [422] ⟨36,33,50,294,4,5,6,0⟩) .empty)))

def mtree_H4_n1 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],true,3) [113,114,115] ⟨27,27,29,167,2,4,3,2⟩)
          (.leaf ([0,6,6,5],false,1) [365] ⟨44,44,72,536,7,10,12,1⟩))
        (.br (.leaf ([6,6,5],false,1) [539] ⟨26,24,48,284,4,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5],false,0) [412,365,366,367,368] ⟨36,26,20,166,1,0,3,1⟩)
          .empty)
        (.br
          (.leaf ([0,6,6,1],false,0) [404,534,406,407,408] ⟨36,26,25,147,2,3,3,0⟩)
          .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,5],true,3) [304,305] ⟨36,36,45,313,3,2,6,1⟩) .empty)
        (.br (.leaf ([0,6,4,5],true,4) [323] ⟨32,32,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([5,6,6],false,0) [418,461,381,382,383] ⟨23,21,20,166,1,0,3,3⟩)
          .empty)
        (.br (.leaf ([0,1,5,6],false,4) [346] ⟨32,24,26,196,0,4,0,1⟩) .empty)))

def mtree_H4_n2 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,1) [63,64,65] ⟨26,26,45,284,3,2,8,4⟩)
          (.leaf ([0,6,2,6],false,2) [504] ⟨32,24,48,284,4,4,9,1⟩))
        (.br (.leaf ([6,5,6],false,1) [518] ⟨32,24,48,284,4,4,9,1⟩) .empty))
      (.br
        (.br (.leaf ([2,5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,6,1,4],false,0) [467,469,470,471] ⟨31,20,2,10,1,2,3,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2],false,0) [247,248,249,250,251,252] ⟨23,18,9,67,1,0,5,4⟩)
          .empty)
        (.br (.leaf ([0,5,0,4],true,1) [322] ⟨36,36,45,313,3,2,8,0⟩) .empty))
      (.br
        (.br (.leaf ([5,4,6],false,3) [331] ⟨32,24,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([0,1,4,5],false,1) [325] ⟨44,44,72,536,7,10,12,1⟩) .empty)))

def mtree_H4_n3 : MTree :=
  .br
    mtree_H4_n2
    (.br
      (.br
        (.br
          (.br (.leaf ([2,6],true,4) [158,159,160] ⟨32,32,45,284,3,2,6,3⟩) .empty)
          (.br (.leaf ([0,2,5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
        (.br
          (.br (.leaf ([0,4,2],true,4) [425,426] ⟨24,24,43,215,3,2,5,3⟩) .empty)
          (.br (.leaf ([0,6,1,4],true,3) [462] ⟨32,32,26,196,0,4,0,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,4,6],false,0) [332,333,334,335] ⟨29,18,9,67,1,0,3,1⟩) .empty)
          (.br
            (.leaf ([0,6,5,6],false,0) [397,519,349,350] ⟨30,24,20,166,1,0,3,0⟩)
            .empty))
        (.br
          (.br (.leaf ([6,2,4],true,4) [298,495,299] ⟨36,36,45,313,3,2,6,3⟩) .empty)
          (.br (.leaf ([0,2,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))))

def mtree_H4_n4 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],false,0) [35,36,37,38,39] ⟨20,18,25,138,2,3,3,4⟩)
          (.leaf ([0,6,2,4],true,4) [495,299] ⟨36,36,45,313,3,2,6,0⟩))
        (.br (.leaf ([6,5,4],true,3) [336] ⟨32,32,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([2,4,5],true,4) [385] ⟨40,40,53,419,4,12,4,2⟩) .empty)
        (.br (.leaf ([0,5,4,6],true,0) [388] ⟨36,33,50,294,4,5,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,4,6,1],true,3) [432] ⟨28,28,29,167,2,6,3,2⟩) .empty))
      (.br
        (.br (.leaf ([5,2,6],true,3) [439,313] ⟨24,24,45,292,3,2,6,3⟩) .empty)
        (.br (.leaf ([5,6,4,6],true,4) [329] ⟨27,27,40,244,2,6,3,2⟩) .empty)))

def mtree_H4_n5 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([2,4],true,3) [134] ⟨40,40,42,342,4,12,4,2⟩) .empty)
        (.br
          (.leaf ([6,6,6],false,0) [418,380,546,381,382,383] ⟨29,21,20,166,1,0,3,1⟩)
          .empty))
      (.br
        (.br (.leaf ([4,2,5],true,4) [306] ⟨28,28,29,167,1,6,2,2⟩) .empty)
        (.br (.leaf ([0,2,6,6],true,0) [415,416] ⟨36,28,50,294,4,5,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,0,4],true,1) [321,322] ⟨26,26,45,313,3,2,8,1⟩) .empty)
        (.br (.leaf ([0,6,5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
      (.br
        (.br (.leaf ([6,1,5],false,0) [477,478,479,480,481] ⟨26,19,0,0,1,1,3,1⟩) .empty)
        (.br (.leaf ([0,1,6,6],true,3) [373,374] ⟨36,28,45,313,3,2,6,0⟩) .empty)))

def mtree_H4_n6 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([6],false,1) [87] ⟨16,16,26,146,0,4,0,5⟩)
            (.leaf ([0,6,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩))
          (.br (.leaf ([6,6,1],false,1) [533] ⟨32,21,37,185,4,4,9,1⟩) .empty))
        (.br
          (.br (.leaf ([2,6,1],true,3) [398,399,400] ⟨29,18,27,157,3,4,6,1⟩) .empty)
          (.br (.leaf ([0,6,1,6],false,0) [490,492,493,494] ⟨36,19,0,0,1,1,3,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([6,6],true,0) [278,279,280,281] ⟨24,14,30,128,4,5,6,3⟩) .empty)
          (.br (.leaf ([0,5,6,4],true,4) [455] ⟨44,44,61,459,7,10,12,1⟩) .empty))
        (.br
          (.br (.leaf ([5,6,4],true,3) [351] ⟨32,32,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,1,5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([4,5],true,4) [178] ⟨32,32,26,196,0,4,0,2⟩) .empty)
          (.br (.leaf ([0,2,6,4],true,4) [353,354] ⟨31,31,45,285,3,2,6,0⟩) .empty))
        (.br
          (.br (.leaf ([4,6,1],true,3) [432] ⟨28,28,29,167,2,6,3,2⟩) .empty)
          (.br (.leaf ([0,2,6,5],true,3) [361,362] ⟨36,36,45,313,3,2,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,5,6],false,3) [346] ⟨32,24,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,6,6,5],false,2) [539] ⟨26,24,48,284,4,4,9,1⟩) .empty))
        (.br
          (.br (.leaf ([6,2,6],true,3) [312,502,313] ⟨27,27,45,313,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,2,6,6],true,3) [373,374] ⟨36,28,45,313,3,2,6,0⟩) .empty))))

def mtree_H4_n7 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],false,0) [20,21,22,23,24,25] ⟨14,10,0,0,0,0,0,6⟩)
          (.leaf ([0,5,6,1],false,1) [454] ⟨23,23,50,292,4,7,6,3⟩))
        (.br (.leaf ([6,4,6],true,4) [329,510,330] ⟨27,27,40,244,2,2,3,2⟩) .empty))
      (.br
        (.br (.leaf ([1,6,6],false,3) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty)
        (.br
          (.leaf ([0,4,6,1],false,0) [404,406,407,408] ⟨36,26,25,147,2,3,3,0⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4],false,0) [205,206,207,208,209] ⟨20,20,20,164,1,0,3,4⟩)
          .empty)
        (.br (.leaf ([1,4,5,6],true,0) [394] ⟨19,19,50,313,4,7,10,2⟩) .empty))
      (.br
        (.br (.leaf ([5,2,4],true,3) [297] ⟨40,40,42,342,4,12,4,2⟩) .empty)
        (.br (.leaf ([5,6,1,4],true,4) [463] ⟨28,28,40,244,2,6,3,2⟩) .empty)))

def mtree_H4_n8 : MTree :=
  .br
    mtree_H4_n7
    (.br
      (.br
        (.br
          (.br (.leaf ([1,6],true,3) [122,123,124] ⟨24,24,29,167,2,2,3,3⟩) .empty)
          (.br (.leaf ([6,6,6],true,3) [372,543,373,374] ⟨27,27,45,313,3,2,6,1⟩) .empty))
        (.br
          (.br (.leaf ([2,6,6],true,4) [375,376,377] ⟨27,27,40,244,2,2,3,2⟩) .empty)
          (.br (.leaf ([0,2,5,6],true,0) [395] ⟨36,33,50,294,4,5,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,2,6],true,3) [312,313] ⟨27,27,45,313,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,6,4,6],true,4) [510,330] ⟨36,33,45,313,3,2,6,0⟩) .empty))
        (.br
          (.br
            (.leaf ([6,1,4],false,0) [467,468,469,470,471] ⟨31,20,2,10,1,2,3,1⟩)
            .empty)
          (.br
            (.leaf ([0,1,6,4],false,0) [355,357,358,359] ⟨31,18,9,67,1,0,3,0⟩)
            .empty))))

def mtree_H4_n9 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([6],true,0) [75,76,77] ⟨19,14,30,128,4,5,6,4⟩)
            (.leaf ([0,6,1,5],false,1) [478] ⟨44,44,72,536,7,10,12,1⟩))
          (.br (.leaf ([0,6,2],true,4) [523,524,525] ⟨24,24,43,215,3,2,5,3⟩) .empty))
        (.br
          (.br (.leaf ([2,5,6],true,3) [344,345] ⟨36,28,45,313,3,2,6,2⟩) .empty)
          (.br (.leaf ([0,6,1,6],true,0) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([6,5],true,3) [264,265,266,267] ⟨27,27,29,167,2,2,3,2⟩) .empty)
          (.br (.leaf ([0,5,4,6],false,0) [390,334,335] ⟨36,24,20,166,1,0,3,0⟩) .empty))
        (.br
          (.br
            (.leaf ([0,5,2],false,0) [448,449,450,451] ⟨28,28,20,166,1,0,5,2⟩)
            .empty)
          (.br (.leaf ([0,1,4,6],true,4) [330] ⟨36,33,45,313,3,2,6,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([4,2],true,4) [167,168,169] ⟨8,8,37,88,3,2,5,7⟩) .empty)
          (.br (.leaf ([0,2,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
        (.br
          (.br (.leaf ([4,5,6],true,3) [431] ⟨28,28,29,167,2,6,3,2⟩) .empty)
          (.br (.leaf ([0,2,4,6],true,0) [388] ⟨36,33,50,294,4,5,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,0,5],true,1) [341,342] ⟨36,36,45,313,3,2,8,1⟩) .empty)
          (.br (.leaf ([0,6,6,4],true,4) [535,353,354] ⟨31,31,45,285,3,2,6,0⟩) .empty))
        (.br
          (.br (.leaf ([6,2,5],true,4) [306] ⟨28,28,29,167,1,6,2,2⟩) .empty)
          (.br (.leaf ([0,2,5,6],false,1) [348] ⟨19,19,50,313,4,6,10,2⟩) .empty))))

def mtree_H4_n10 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([4],true,1) [51,52,53] ⟨4,4,34,136,3,2,8,8⟩)
            (.leaf ([0,6,2,5],false,2) [499] ⟨32,24,48,284,4,4,9,1⟩))
          (.br (.leaf ([6,0,5],true,1) [341,515,342] ⟨35,35,45,313,3,2,8,1⟩) .empty))
        (.br
          (.br (.leaf ([2,4,6],true,4) [329,330] ⟨27,27,40,244,2,2,3,2⟩) .empty)
          (.br (.leaf ([2,5,0,6],true,1) [457] ⟨20,20,50,263,4,7,8,4⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([6,1],true,4) [229,230,231,232] ⟨23,23,25,147,2,3,3,2⟩) .empty)
          (.br (.leaf ([1,4,6,6],true,0) [414] ⟨29,22,39,195,4,5,9,1⟩) .empty))
        (.br
          (.br (.leaf ([5,0,4],true,1) [442,322] ⟨20,20,45,263,3,2,8,4⟩) .empty)
          (.br (.leaf ([0,6,6,5],true,3) [538,361,362] ⟨27,27,45,313,3,2,6,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([2,5],true,4) [146] ⟨28,28,29,167,1,6,2,2⟩) .empty)
          (.br (.leaf ([1,2,4,6],true,0) [387] ⟨29,22,39,195,4,5,9,1⟩) .empty))
        (.br
          (.br (.leaf ([4,2,6],true,4) [314,315] ⟨36,33,45,313,3,2,6,3⟩) .empty)
          (.br (.leaf ([0,4,2,6],true,4) [315] ⟨36,33,45,313,3,2,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,4,6],true,0) [328] ⟨24,24,32,138,4,7,6,3⟩) .empty)
          (.br (.leaf ([1,6,5,6],true,0) [394] ⟨19,19,50,313,4,7,10,2⟩) .empty))
        (.br
          (.br (.leaf ([6,1,6],false,1) [488] ⟨32,24,48,284,4,4,9,1⟩) .empty)
          (.br (.leaf ([0,1,6,6],false,1) [380] ⟨29,27,50,313,4,4,9,1⟩) .empty))))

def mtree_H4_n11 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2],false,0) [99,100,101,102,103] ⟨23,19,0,0,1,1,5,4⟩)
          (.leaf ([0,6,5,6],false,1) [348] ⟨19,19,50,313,4,6,10,2⟩))
        (.br (.leaf ([6,6,4],false,1) [536] ⟨44,44,61,459,7,10,12,1⟩) .empty))
      (.br
        (.br (.leaf ([2,6,4],true,4) [352,353,354] ⟨28,28,40,244,2,2,3,2⟩) .empty)
        (.br (.leaf ([0,6,5,6],true,0) [516,395] ⟨30,30,50,294,4,5,6,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,6],false,0) [291,292,293,294,295,296] ⟨23,18,9,67,1,0,3,3⟩)
          .empty)
        (.br (.leaf ([0,5,6,6],true,4) [460] ⟨23,23,48,284,4,4,9,1⟩) .empty))
      (.br
        (.br (.leaf ([5,6,6],true,0) [458,415,416] ⟨24,24,50,292,4,5,6,3⟩) .empty)
        (.br (.leaf ([0,1,5,6],true,3) [345] ⟨36,28,45,313,3,2,6,0⟩) .empty)))

def mtree_H4_n12 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([4,6],true,4) [187,188,189] ⟨24,24,32,138,2,2,3,3⟩) .empty)
        (.br (.leaf ([0,2,0,6],true,1) [413] ⟨32,32,48,284,4,4,10,1⟩) .empty))
      (.br
        (.br (.leaf ([4,6,5],true,4) [363] ⟨31,31,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([0,4,6,5],true,3) [433] ⟨28,28,29,167,2,6,3,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([1,6,4],false,0) [355,356,357,358,359] ⟨31,18,9,67,1,0,3,1⟩)
          .empty)
        (.br (.leaf ([0,6,6,6],true,4) [544,376,377] ⟨33,31,45,313,3,2,6,0⟩) .empty))
      (.br
        (.br
          (.leaf ([6,2,6],false,0) [424,318,505,319,320] ⟨29,24,20,166,1,0,4,1⟩)
          .empty)
        (.br (.leaf ([0,4,5,6],false,1) [348] ⟨19,19,50,313,4,6,10,2⟩) .empty)))

def mtree_H4_n13 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H4_n0 mtree_H4_n1)
        mtree_H4_n3)
      (.br
        (.br mtree_H4_n4 mtree_H4_n5)
        mtree_H4_n6))
    (.br
      (.br mtree_H4_n8 mtree_H4_n9)
      (.br
        mtree_H4_n10
        (.br mtree_H4_n11 mtree_H4_n12)))

def mtree_H4_n14 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],false,0) [117,118,119,120,121] ⟨26,19,0,0,1,1,3,3⟩)
          (.leaf ([0,6,6,6],false,1) [380] ⟨29,27,50,313,4,4,9,1⟩))
        (.br (.leaf ([6,0,6],true,1) [369,541,370] ⟨26,26,45,313,3,2,8,1⟩) .empty))
      (.br
        (.br (.leaf ([2,6,6],true,0) [414,415,416] ⟨29,22,39,195,4,5,6,1⟩) .empty)
        (.br (.leaf ([0,6,6,6],true,0) [542,415,416] ⟨36,25,50,294,4,5,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,5],false,0) [307,308,309,310] ⟨23,15,20,185,1,2,3,1⟩) .empty)
        (.br
          (.leaf ([0,6,4,5],false,0) [386,508,326,327] ⟨26,26,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([6,1,4],true,4) [463,464,465] ⟨28,22,40,244,2,4,3,2⟩) .empty)
        (.br (.leaf ([0,1,6,4],true,4) [353,354] ⟨31,31,45,285,3,2,6,0⟩) .empty)))

def mtree_H4_n15 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([],true,3) [12,13,14,15] ⟨0,0,15,19,0,2,0,9⟩)
            (.leaf ([0,5,4,6],false,1) [445] ⟨23,23,50,292,4,7,6,3⟩))
          (.br (.leaf ([6,4,6],true,0) [387,509,388] ⟨29,22,39,195,4,5,6,1⟩) .empty))
        (.br
          (.br (.leaf ([1,6,6],true,3) [372,373,374] ⟨27,27,45,313,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,4,5,6],true,0) [395] ⟨36,33,50,294,4,5,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([5,4],true,3) [204] ⟨16,16,26,146,0,4,0,5⟩) .empty)
          (.br (.leaf ([0,0,4,2],false,0) [427,429,430] ⟨35,29,20,166,1,0,5,0⟩) .empty))
        (.br
          (.br (.leaf ([4,6,6],false,3) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,5,2,6],false,4) [316] ⟨28,28,29,167,1,6,2,2⟩) .empty))))
    mtree_H4_n14

def mtree_H4_n16 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,4) [69] ⟨28,28,26,167,0,4,0,4⟩)
          (.leaf ([0,6,2,6],false,0) [424,505,319,320] ⟨29,24,20,166,1,0,4,0⟩))
        (.br
          (.leaf ([6,5,6],false,0) [397,348,519,349,350] ⟨19,19,20,166,1,0,3,2⟩)
          .empty))
      (.br
        (.br (.leaf ([2,0,5],true,1) [393] ⟨32,32,48,284,4,4,10,1⟩) .empty)
        (.br (.leaf ([0,6,1,5],false,2) [476] ⟨32,24,48,284,4,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([6,4],true,4) [254,255,256,257] ⟨28,28,40,244,2,2,3,2⟩) .empty)
        (.br (.leaf ([0,5,4,6],true,4) [444] ⟨24,24,32,138,4,7,6,3⟩) .empty))
      (.br
        (.br (.leaf ([0,5,2],true,3) [446,447] ⟨36,36,45,313,3,2,7,2⟩) .empty)
        (.br (.leaf ([0,1,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)))

def mtree_H4_n17 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([2,6],false,0) [162,163,164,165,166] ⟨23,18,9,67,1,0,4,3⟩) .empty)
        (.br (.leaf ([0,2,0,5],true,1) [393] ⟨32,32,48,284,4,4,10,1⟩) .empty))
      (.br
        (.br (.leaf ([4,0,5],true,1) [341,342] ⟨36,36,45,313,3,2,8,1⟩) .empty)
        (.br (.leaf ([0,6,6,4],true,3) [351] ⟨32,32,26,196,0,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br
          (.leaf ([0,0,6,2],false,0) [526,528,529,530] ⟨35,21,20,166,1,0,5,0⟩)
          .empty))
      (.br
        (.br
          (.leaf ([6,2,4],false,0) [436,301,497,302,303] ⟨29,29,20,166,1,0,4,1⟩)
          .empty)
        (.br (.leaf ([0,2,5,4],false,1) [338] ⟨20,20,46,186,4,7,9,4⟩) .empty)))

def mtree_H4_n18 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],true,4) [43,44,45] ⟨8,8,37,88,3,2,5,7⟩)
          (.leaf ([0,6,2,4],false,0) [436,497,302,303] ⟨29,29,20,166,1,0,4,0⟩))
        (.br (.leaf ([6,5,4],false,1) [513] ⟨44,44,61,459,7,10,12,1⟩) .empty))
      (.br
        (.br (.leaf ([2,4,6],true,0) [387,388] ⟨29,22,39,195,4,5,6,1⟩) .empty)
        (.br (.leaf ([0,5,6,1],true,4) [453] ⟨23,23,48,282,4,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6],false,0) [220,221,222,223,224] ⟨19,19,20,164,1,0,3,4⟩)
          .empty)
        (.br
          (.leaf ([0,4,6,5],false,0) [412,366,367,368] ⟨36,26,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([5,2,6],false,3) [316] ⟨28,28,29,167,1,6,2,2⟩) .empty)
        (.br (.leaf ([5,6,6,1],true,4) [401] ⟨28,28,40,244,2,6,3,2⟩) .empty)))

def mtree_H4_n19 : MTree :=
  .br
    mtree_H4_n18
    (.br
      (.br
        (.br
          (.br
            (.leaf ([2,4],false,0) [138,139,140,141,142] ⟨23,18,9,67,1,0,4,3⟩)
            .empty)
          (.br (.leaf ([0,2,4,5],true,4) [385] ⟨40,40,53,419,4,12,4,2⟩) .empty))
        (.br
          (.br (.leaf ([4,2,6],true,0) [421,422] ⟨29,22,39,195,4,5,6,1⟩) .empty)
          (.br (.leaf ([0,4,2,5],false,0) [420,309,310] ⟨23,23,20,166,1,0,3,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,4,5],true,4) [323] ⟨32,32,26,196,0,4,0,1⟩) .empty)
          (.br
            (.leaf ([0,6,5,4],false,0) [392,514,339,340] ⟨30,29,20,166,1,0,3,0⟩)
            .empty))
        (.br
          (.br (.leaf ([6,1,6],true,3) [482,483,484] ⟨27,25,34,214,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,1,6,6],true,0) [371] ⟨32,23,30,128,4,6,9,1⟩) .empty))))

def mtree_H4_n20 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2],true,3) [93,94,95] ⟨32,25,34,214,3,2,7,4⟩)
          (.leaf ([0,6,5,4],false,1) [338] ⟨20,20,46,186,4,7,9,4⟩))
        (.br (.leaf ([6,6,4],true,3) [351] ⟨32,32,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,1],false,0) [404,405,406,407,408] ⟨29,18,25,147,2,3,3,1⟩)
          .empty)
        (.br (.leaf ([0,6,4,6],true,0) [509,388] ⟨36,25,50,294,4,5,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([6,6],true,4) [286,287,288,289] ⟨23,23,40,244,2,2,3,2⟩) .empty)
        (.br (.leaf ([0,5,0,6],true,1) [370] ⟨36,28,45,313,3,2,8,0⟩) .empty))
      (.br
        (.br
          (.leaf ([5,6,4],false,0) [410,456,357,358,359] ⟨23,21,20,166,1,0,3,3⟩)
          .empty)
        (.br (.leaf ([0,1,5,4],false,0) [337,339,340] ⟨31,20,20,164,1,2,3,0⟩) .empty)))

def mtree_H4_n21 : MTree :=
  .br
    mtree_H4_n20
    (.br
      (.br
        (.br
          (.br (.leaf ([4,6],true,0) [184,185,186] ⟨24,22,32,138,4,5,6,3⟩) .empty)
          (.br (.leaf ([0,2,6,5],true,4) [411] ⟨40,40,53,419,4,12,4,2⟩) .empty))
        (.br
          (.br
            (.leaf ([4,6,1],false,0) [404,405,406,407,408] ⟨29,18,25,147,2,3,3,1⟩)
            .empty)
          (.br (.leaf ([5,0,4,2],true,4) [425] ⟨24,24,43,215,3,7,5,3⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,6,4],true,3) [351] ⟨32,32,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,6,0,6],true,1) [541,370] ⟨36,28,45,313,3,2,8,0⟩) .empty))
        (.br
          (.br (.leaf ([6,2,6],false,1) [504] ⟨32,24,48,284,4,4,9,1⟩) .empty)
          (.br (.leaf ([0,0,4,2],false,1) [428] ⟨32,29,50,313,4,4,9,1⟩) .empty))))

def mtree_H4_n22 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([1,6],false,2) [128] ⟨22,22,26,196,0,4,0,2⟩) .empty)
        (.br (.leaf ([6,6,6],false,1) [545] ⟨32,24,48,284,4,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,6],false,0) [418,380,381,382,383] ⟨29,21,20,166,1,0,3,1⟩)
          .empty)
        (.br
          (.leaf ([0,2,6,1],false,0) [404,406,407,408] ⟨36,26,25,147,2,3,3,0⟩)
          .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,6],false,3) [316] ⟨28,28,29,167,1,6,2,2⟩) .empty)
        (.br (.leaf ([0,6,4,6],false,4) [331] ⟨32,24,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([6,1,5],true,4) [475] ⟨32,32,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([0,1,6,5],false,1) [365] ⟨44,44,72,536,7,10,12,1⟩) .empty)))

def mtree_H4_n23 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([1],true,3) [29,30,31] ⟨18,18,27,157,2,4,3,3⟩)
            (.leaf ([0,5,6,6],true,3) [373,374] ⟨36,28,45,313,3,2,6,0⟩))
          (.br (.leaf ([6,4,6],false,3) [331] ⟨32,24,26,196,0,4,0,1⟩) .empty))
        (.br
          (.br (.leaf ([2,0,4],true,1) [384] ⟨44,44,61,459,7,10,12,1⟩) .empty)
          (.br (.leaf ([0,4,6,6],true,0) [415,416] ⟨36,28,50,294,4,5,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([5,6],true,0) [213,214,215] ⟨19,19,30,128,4,5,6,4⟩) .empty)
          (.br (.leaf ([0,4,5,6],false,4) [346] ⟨32,24,26,196,0,4,0,1⟩) .empty))
        (.br
          (.br
            (.leaf ([5,2,4],false,0) [436,437,302,303] ⟨23,23,20,166,1,0,4,3⟩)
            .empty)
          (.br (.leaf ([5,6,1,6],true,4) [485] ⟨27,27,40,244,2,6,3,2⟩) .empty))))
    mtree_H4_n22

def mtree_H4_n24 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,3) [81,82,83] ⟨18,18,29,167,2,2,3,3⟩)
          (.leaf ([0,6,1,6],false,1) [491] ⟨29,27,50,313,4,4,9,1⟩))
        (.br (.leaf ([6,6,1],true,3) [398,531,399,400] ⟨29,18,27,157,3,4,6,1⟩) .empty))
      (.br
        (.br (.leaf ([2,5,6],false,3) [396] ⟨16,16,31,146,1,7,0,5⟩) .empty)
        (.br (.leaf ([0,6,1,6],false,2) [488] ⟨32,24,48,284,4,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5],false,0) [269,270,271,272,273,274] ⟨26,15,20,166,1,0,3,3⟩)
          .empty)
        (.br (.leaf ([0,0,5,2],false,0) [448,450,451] ⟨35,29,20,166,1,0,5,0⟩) .empty))
      (.br
        (.br (.leaf ([5,6,1],true,4) [453] ⟨23,23,48,282,4,6,9,1⟩) .empty)
        (.br (.leaf ([0,1,4,6],false,4) [331] ⟨32,24,26,196,0,4,0,1⟩) .empty)))

def mtree_H4_n25 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([0,4],true,1) [175,176,177] ⟨20,20,45,263,3,2,8,4⟩) .empty)
        (.br (.leaf ([0,2,5,6],false,0) [397,349,350] ⟨36,24,20,166,1,0,3,0⟩) .empty))
      (.br
        (.br (.leaf ([4,5,6],false,3) [346] ⟨32,24,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([5,2,6,1],true,4) [401] ⟨28,28,40,244,2,6,3,2⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,5,6],true,3) [344,345] ⟨36,28,45,313,3,2,6,2⟩) .empty)
        (.br
          (.leaf ([0,6,6,4],false,0) [410,537,357,358,359] ⟨31,21,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br
          (.leaf ([6,2,5],false,0) [420,308,500,309,310] ⟨23,23,20,166,1,0,3,1⟩)
          .empty)
        (.br (.leaf ([0,2,6,4],false,1) [356] ⟨32,29,50,313,4,4,9,1⟩) .empty)))

def mtree_H4_n26 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],true,4) [55,56,57] ⟨28,22,40,244,2,2,3,3⟩)
          (.leaf ([0,6,2,6],true,0) [501,422] ⟨36,25,50,294,4,5,6,0⟩))
        (.br (.leaf ([6,5,6],true,3) [344,517,345] ⟨30,28,45,313,3,2,6,2⟩) .empty))
      (.br
        (.br (.leaf ([2,4,6],false,0) [390,333,334,335] ⟨29,24,20,166,1,0,3,1⟩) .empty)
        (.br (.leaf ([0,6,1,4],true,4) [464,465] ⟨33,22,45,313,3,4,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([6,2],true,3) [239,240,241,242] ⟨32,32,45,313,3,2,7,4⟩) .empty)
        (.br (.leaf ([0,4,6,6],false,4) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([5,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,1,0,4],true,1) [322] ⟨36,36,45,313,3,2,8,0⟩) .empty)))

def mtree_H4_n27 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([2,6],true,0) [152,153,154] ⟨24,14,30,128,4,5,6,3⟩) .empty)
        (.br (.leaf ([0,2,4,6],false,4) [389] ⟨22,22,31,196,1,6,1,2⟩) .empty))
      (.br
        (.br (.leaf ([4,2,6],false,0) [424,318,319,320] ⟨29,24,20,166,1,0,4,1⟩) .empty)
        (.br (.leaf ([0,4,2,6],false,0) [424,319,320] ⟨29,24,20,166,1,0,4,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,4,6],true,4) [329,330] ⟨27,27,40,244,2,2,3,2⟩) .empty)
        (.br (.leaf ([0,6,5,6],false,2) [518] ⟨32,24,48,284,4,4,9,1⟩) .empty))
      (.br
        (.br (.leaf ([6,1,6],false,0) [490,491,492,493,494] ⟨29,19,0,0,1,1,3,1⟩) .empty)
        (.br (.leaf ([0,1,6,6],false,0) [379,381,382,383] ⟨36,18,9,67,1,0,3,0⟩) .empty)))

def mtree_H4_n28 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4],true,4) [105,106,107] ⟨28,22,40,244,2,4,3,2⟩)
          (.leaf ([0,6,6,1],false,1) [405] ⟨29,18,50,313,4,6,9,1⟩))
        (.br (.leaf ([6,6,5],true,3) [360,538,361,362] ⟨27,27,45,313,3,2,6,1⟩) .empty))
      (.br
        (.br (.leaf ([2,6,5],true,3) [360,361,362] ⟨36,36,45,313,3,2,6,1⟩) .empty)
        (.br (.leaf ([0,6,6,1],true,4) [532,402,403] ⟨33,26,25,147,3,3,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,4],true,4) [298,299] ⟨36,36,45,313,3,2,6,3⟩) .empty)
        (.br
          (.leaf ([0,5,6,6],false,0) [418,381,382,383] ⟨36,21,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([5,6,6],true,4) [460] ⟨23,23,48,284,4,4,9,1⟩) .empty)
        (.br (.leaf ([0,1,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)))

def mtree_H4_n29 : MTree :=
  .br
    mtree_H4_n28
    (.br
      (.br
        (.br
          (.br
            (.leaf ([4,6],false,0) [191,192,193,194,195] ⟨23,18,9,67,1,0,3,3⟩)
            .empty)
          (.br (.leaf ([0,2,6,6],true,4) [376,377] ⟨33,31,45,313,3,2,6,0⟩) .empty))
        (.br
          (.br (.leaf ([4,0,6],true,1) [369,370] ⟨26,26,45,313,3,2,8,1⟩) .empty)
          (.br (.leaf ([0,5,2,4],true,4) [435] ⟨44,44,61,459,7,10,12,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,6,5],true,4) [363] ⟨31,31,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,6,6,6],false,4) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty))
        (.br
          (.br (.leaf ([6,4,5],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([0,4,6,5],false,1) [365] ⟨44,44,72,536,7,10,12,1⟩) .empty))))

def mtree_H4_n30 : MTree :=
  .br
    (.br
      (.br
        mtree_H4_n15
        (.br mtree_H4_n16 mtree_H4_n17))
      (.br mtree_H4_n19 mtree_H4_n21))
    (.br
      (.br
        mtree_H4_n23
        (.br mtree_H4_n24 mtree_H4_n25))
      (.br
        (.br mtree_H4_n26 mtree_H4_n27)
        mtree_H4_n29))

def mtree_H4_n31 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,1) [9,10,11] ⟨4,4,25,136,3,2,8,8⟩)
          (.leaf ([0,5,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩))
        (.br
          (.leaf ([6,4,5],false,0) [386,325,508,326,327] ⟨26,26,20,166,1,0,3,1⟩)
          .empty))
      (.br
        (.br (.leaf ([1,6,6],true,0) [371] ⟨32,23,30,128,4,6,9,1⟩) .empty)
        (.br (.leaf ([2,4,0,5],true,1) [341] ⟨44,44,72,536,7,10,12,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2],false,0) [199,200,201,202,203] ⟨20,20,20,164,1,0,5,4⟩)
          .empty)
        (.br (.leaf ([0,0,4,2],true,4) [426] ⟨30,30,45,313,3,2,6,0⟩) .empty))
      (.br
        (.br (.leaf ([4,6,6],true,4) [375,376,377] ⟨27,27,40,244,2,2,3,2⟩) .empty)
        (.br (.leaf ([0,5,2,6],true,4) [440] ⟨32,32,48,284,4,4,9,1⟩) .empty)))

def mtree_H4_n32 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],true,4) [116] ⟨32,32,26,196,0,4,0,2⟩)
          (.leaf ([0,6,6,6],true,3) [543,373,374] ⟨36,28,45,313,3,2,6,0⟩))
        (.br
          (.leaf ([6,6,5],false,0) [412,365,540,366,367,368] ⟨26,26,20,166,1,0,3,1⟩)
          .empty))
      (.br
        (.br (.leaf ([2,0,6],true,1) [413] ⟨32,32,48,284,4,4,10,1⟩) .empty)
        (.br (.leaf ([2,6,0,6],true,1) [369] ⟨26,26,50,313,4,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,5],true,4) [306] ⟨28,28,29,167,1,6,2,2⟩) .empty)
        (.br (.leaf ([0,6,4,5],false,2) [507] ⟨24,24,32,138,4,7,6,3⟩) .empty))
      (.br
        (.br (.leaf ([6,1,4],true,3) [462] ⟨32,32,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([0,1,5,6],false,0) [347,349,350] ⟨31,20,20,164,1,2,3,0⟩) .empty)))

def mtree_H4_n33 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,3) [66,67,68] ⟨12,12,29,117,2,2,3,6⟩)
          (.leaf ([0,6,2,6],false,4) [316] ⟨28,28,29,167,1,6,2,2⟩))
        (.br (.leaf ([6,5,6],false,3) [346] ⟨32,24,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([2,5,4],false,0) [392,338,339,340] ⟨20,20,20,166,1,0,3,4⟩) .empty)
        (.br (.leaf ([0,6,1,5],true,4) [475] ⟨32,32,26,196,0,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([6,4],true,3) [253] ⟨22,22,26,196,0,4,0,2⟩) .empty)
        (.br (.leaf ([1,5,4,6],true,0) [443] ⟨24,24,50,292,4,7,6,3⟩) .empty))
      (.br
        (.br (.leaf ([5,4,6],false,0) [390,445,334,335] ⟨23,23,20,166,1,0,3,3⟩) .empty)
        (.br (.leaf ([0,1,4,5],false,0) [324,326,327] ⟨26,15,20,185,1,2,3,0⟩) .empty)))

def mtree_H4_n34 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([2,6],false,2) [161] ⟨28,28,29,167,1,6,2,2⟩) .empty)
        (.br (.leaf ([0,2,5,4],false,0) [392,339,340] ⟨36,29,20,166,1,0,3,0⟩) .empty))
      (.br
        (.br (.leaf ([0,4,2],false,0) [427,428,429,430] ⟨32,29,20,166,1,0,5,1⟩) .empty)
        (.br (.leaf ([0,6,5,4],true,3) [336] ⟨32,32,26,196,0,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,5,4],true,3) [336] ⟨32,32,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([0,0,6,2],true,4) [524,525] ⟨30,30,45,313,3,2,6,0⟩) .empty))
      (.br
        (.br (.leaf ([6,2,4],false,1) [496] ⟨44,44,61,459,7,10,12,1⟩) .empty)
        (.br (.leaf ([0,2,4,6],false,1) [333] ⟨29,27,50,313,4,4,9,1⟩) .empty)))

def mtree_H4_n35 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],true,3) [40,41,42] ⟨30,25,34,214,3,2,7,4⟩)
          (.leaf ([0,6,2,4],false,2) [496] ⟨44,44,61,459,7,10,12,1⟩))
        (.br (.leaf ([6,5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
      (.br
        (.br (.leaf ([2,4,5],false,0) [386,325,326,327] ⟨36,29,20,166,1,0,3,1⟩) .empty)
        (.br (.leaf ([0,0,5,2],true,3) [447] ⟨36,36,45,313,3,2,7,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([5,6],false,2) [219] ⟨16,16,26,146,0,4,0,5⟩) .empty)
        (.br (.leaf ([0,4,6,5],true,4) [363] ⟨31,31,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([5,2,6],true,4) [440] ⟨32,32,48,284,4,4,9,1⟩) .empty)
        (.br (.leaf ([5,0,6,2],true,4) [523] ⟨24,24,43,215,3,7,5,3⟩) .empty)))

def mtree_H4_n36 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([2,4],true,4) [135,136,137] ⟨36,36,45,313,3,2,6,3⟩) .empty)
        (.br (.leaf ([0,2,0,4],true,1) [384] ⟨44,44,61,459,7,10,12,1⟩) .empty))
      (.br
        (.br (.leaf ([4,2,5],false,0) [420,308,309,310] ⟨23,23,20,166,1,0,3,1⟩) .empty)
        (.br (.leaf ([0,4,2,5],true,4) [306] ⟨28,28,29,167,1,6,2,2⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,4,5],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,6,5,4],false,2) [513] ⟨44,44,61,459,7,10,12,1⟩) .empty))
      (.br
        (.br (.leaf ([6,1,6],true,0) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,1,0,6],true,1) [370] ⟨36,28,45,313,3,2,8,0⟩) .empty)))

def mtree_H4_n37 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],false,0) [88,89,90,91,92] ⟨19,10,0,0,1,0,3,4⟩)
          (.leaf ([0,6,4,6],false,1) [333] ⟨29,27,50,313,4,4,9,1⟩))
        (.br
          (.leaf ([6,6,1],false,0) [404,405,534,406,407,408] ⟨29,18,25,147,2,3,3,1⟩)
          .empty))
      (.br
        (.br (.leaf ([2,6,1],true,4) [401,402,403] ⟨28,26,25,147,2,3,3,2⟩) .empty)
        (.br (.leaf ([2,6,0,4],true,1) [321] ⟨26,26,50,313,4,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([6,6],true,3) [282,283,284,285] ⟨24,24,29,167,2,2,3,3⟩) .empty)
        (.br
          (.leaf ([0,5,6,4],false,0) [410,357,358,359] ⟨31,21,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([5,6,4],true,4) [455] ⟨44,44,61,459,7,10,12,1⟩) .empty)
        (.br (.leaf ([0,1,5,4],false,1) [338] ⟨20,20,46,186,4,7,9,4⟩) .empty)))

def mtree_H4_n38 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,5],false,0) [179,180,181,182,183] ⟨24,15,20,138,1,0,3,3⟩)
          .empty)
        (.br
          (.leaf ([0,2,6,4],false,0) [410,357,358,359] ⟨31,21,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([4,6,1],true,4) [401,402,403] ⟨28,26,25,147,2,3,3,2⟩) .empty)
        (.br (.leaf ([5,2,6,6],true,4) [375] ⟨27,27,40,244,2,6,3,2⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,5,6],false,0) [347,348,349,350] ⟨19,19,20,164,1,2,3,2⟩) .empty)
        (.br
          (.leaf ([0,6,6,5],false,0) [412,540,366,367,368] ⟨26,26,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([6,2,6],true,4) [314,503,315] ⟨36,33,45,313,3,2,6,3⟩) .empty)
        (.br (.leaf ([0,2,6,6],false,1) [380] ⟨29,27,50,313,4,4,9,1⟩) .empty)))

def mtree_H4_n39 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([1],true,1) [26,27,28] ⟨20,18,25,147,3,3,8,5⟩)
            (.leaf ([0,5,6,4],false,1) [456] ⟨23,23,50,292,4,7,6,3⟩))
          (.br (.leaf ([6,4,6],false,1) [511] ⟨24,24,32,138,4,7,6,3⟩) .empty))
        (.br
          (.br
            (.leaf ([1,6,6],false,0) [379,380,381,382,383] ⟨29,18,9,67,1,0,3,1⟩)
            .empty)
          (.br (.leaf ([2,4,0,6],true,1) [369] ⟨26,26,50,313,4,4,9,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([0,5],true,1) [210,211,212] ⟨32,32,45,284,3,2,8,3⟩) .empty)
          (.br (.leaf ([0,4,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
        (.br
          (.br (.leaf ([5,2,4],true,4) [435] ⟨44,44,61,459,7,10,12,1⟩) .empty)
          (.br (.leaf ([0,6,1,5],true,3) [473,474] ⟨27,27,45,311,3,4,6,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([1,6],true,4) [125,126,127] ⟨27,22,40,244,2,4,3,2⟩) .empty)
          (.br (.leaf ([6,6,6],true,4) [375,544,376,377] ⟨27,27,40,244,2,2,3,2⟩) .empty))
        (.br
          (.br (.leaf ([2,6,6],false,3) [417] ⟨22,22,31,196,1,6,1,2⟩) .empty)
          (.br (.leaf ([0,2,6,1],true,4) [402,403] ⟨33,26,25,147,3,3,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,2,6],true,4) [314,315] ⟨36,33,45,313,3,2,6,3⟩) .empty)
          (.br (.leaf ([0,6,4,6],false,2) [511] ⟨24,24,32,138,4,7,6,3⟩) .empty))
        (.br
          (.br (.leaf ([6,1,5],true,3) [472,473,474] ⟨27,27,45,311,3,4,6,1⟩) .empty)
          (.br (.leaf ([0,1,6,5],true,4) [363] ⟨31,31,26,196,0,4,0,1⟩) .empty))))

def mtree_H4_n40 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,1) [78,79,80] ⟨19,19,34,214,3,2,8,5⟩)
          (.leaf ([0,6,1,6],true,3) [483,484] ⟨36,25,34,214,3,2,6,0⟩))
        (.br
          (.leaf ([0,6,2],false,0) [526,527,528,529,530] ⟨32,21,20,166,1,0,5,1⟩)
          .empty))
      (.br
        (.br (.leaf ([2,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,6,1,6],true,4) [486,487] ⟨33,22,45,313,3,4,6,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([6,5],true,4) [268] ⟨31,31,26,196,0,4,0,2⟩) .empty)
        (.br (.leaf ([0,0,5,2],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
      (.br
        (.br (.leaf ([5,6,1],true,3) [452,399,400] ⟨24,24,27,157,3,4,6,3⟩) .empty)
        (.br (.leaf ([0,1,4,6],false,1) [333] ⟨29,27,50,313,4,4,9,1⟩) .empty)))

def mtree_H4_n41 : MTree :=
  .br
    mtree_H4_n40
    (.br
      (.br
        (.br
          (.br
            (.leaf ([4,2],false,0) [170,171,172,173,174] ⟨14,14,9,67,1,0,5,4⟩)
            .empty)
          (.br (.leaf ([0,2,5,6],false,4) [396] ⟨16,16,31,146,1,7,0,5⟩) .empty))
        (.br
          (.br (.leaf ([4,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([5,2,4,6],true,4) [329] ⟨27,27,40,244,2,6,3,2⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,5,6],true,0) [343] ⟨32,23,30,128,4,6,9,1⟩) .empty)
          (.br (.leaf ([0,6,6,4],false,2) [536] ⟨44,44,61,459,7,10,12,1⟩) .empty))
        (.br
          (.br (.leaf ([6,2,5],false,1) [499] ⟨32,24,48,284,4,4,9,1⟩) .empty)
          (.br (.leaf ([0,2,6,1],false,1) [405] ⟨29,18,50,313,4,6,9,1⟩) .empty))))

def mtree_H4_n42 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],true,3) [54] ⟨16,16,26,146,0,4,0,5⟩)
          (.leaf ([0,6,2,5],false,0) [420,500,309,310] ⟨23,23,20,166,1,0,3,0⟩))
        (.br (.leaf ([6,5,6],true,0) [394,516,395] ⟨19,19,50,294,4,5,6,2⟩) .empty))
      (.br
        (.br (.leaf ([2,4,6],false,3) [389] ⟨22,22,31,196,1,6,1,2⟩) .empty)
        (.br (.leaf ([0,5,6,6],true,0) [415,416] ⟨36,28,50,294,4,5,6,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,1],false,0) [233,234,235,236,237,238] ⟨23,18,25,147,2,3,3,3⟩)
          .empty)
        (.br (.leaf ([0,4,6,6],true,4) [376,377] ⟨33,31,45,313,3,2,6,0⟩) .empty))
      (.br
        (.br (.leaf ([5,4,6],true,0) [443,388] ⟨24,24,50,292,4,5,6,3⟩) .empty)
        (.br (.leaf ([5,6,6,6],true,4) [375] ⟨27,27,40,244,2,6,3,2⟩) .empty)))

def mtree_H4_n43 : MTree :=
  .br
    mtree_H4_n42
    (.br
      (.br
        (.br
          (.br
            (.leaf ([2,5],false,0) [147,148,149,150,151] ⟨23,15,20,166,1,0,3,3⟩)
            .empty)
          (.br (.leaf ([0,2,4,6],true,4) [330] ⟨36,33,45,313,3,2,6,0⟩) .empty))
        (.br
          (.br (.leaf ([4,2,6],false,3) [316] ⟨28,28,29,167,1,6,2,2⟩) .empty)
          (.br (.leaf ([0,4,2,6],false,4) [316] ⟨28,28,29,167,1,6,2,2⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([0,6,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
        (.br
          (.br (.leaf ([6,1,6],false,3) [489] ⟨32,24,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,1,6,6],false,4) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty))))

def mtree_H4_n44 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4],true,3) [104] ⟨22,22,26,196,0,4,0,2⟩)
          (.leaf ([0,0,6,2],false,1) [527] ⟨32,29,50,313,4,4,9,1⟩))
        (.br
          (.leaf ([6,6,4],false,0) [410,356,537,357,358,359] ⟨31,21,20,166,1,0,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,4],false,0) [410,356,357,358,359] ⟨31,21,20,166,1,0,3,1⟩)
          .empty)
        (.br (.leaf ([0,0,6,2],true,3) [521,522] ⟨36,36,45,313,3,2,7,0⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,4],true,3) [297] ⟨40,40,42,342,4,12,4,2⟩) .empty)
        (.br (.leaf ([0,5,6,6],false,4) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([5,6,6],true,3) [459,373,374] ⟨24,24,45,292,3,2,6,3⟩) .empty)
        (.br (.leaf ([0,1,5,6],true,0) [343] ⟨32,23,30,128,4,6,9,1⟩) .empty)))

def mtree_H4_n45 : MTree :=
  .br
    mtree_H4_n44
    (.br
      (.br
        (.br
          (.br (.leaf ([4,6],false,2) [190] ⟨22,22,26,196,0,4,0,2⟩) .empty)
          (.br (.leaf ([1,2,6,6],true,0) [414] ⟨29,22,39,195,4,5,9,1⟩) .empty))
        (.br
          (.br
            (.leaf ([4,6,5],false,0) [412,365,366,367,368] ⟨36,26,20,166,1,0,3,1⟩)
            .empty)
          (.br (.leaf ([5,4,6,6],true,4) [375] ⟨27,27,40,244,2,6,3,2⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,6,5],true,3) [360,361,362] ⟨36,36,45,313,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,6,6,6],false,2) [545] ⟨32,24,48,284,4,4,9,1⟩) .empty))
        (.br
          (.br (.leaf ([6,0,4],true,1) [321,506,322] ⟨26,26,45,313,3,2,8,1⟩) .empty)
          (.br (.leaf ([0,4,6,1],false,1) [405] ⟨29,18,50,313,4,6,9,1⟩) .empty))))

def mtree_H4_n46 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H4_n31 mtree_H4_n32)
        (.br mtree_H4_n33 mtree_H4_n34))
      (.br
        (.br mtree_H4_n35 mtree_H4_n36)
        (.br mtree_H4_n37 mtree_H4_n38)))
    (.br
      (.br mtree_H4_n39 mtree_H4_n41)
      (.br mtree_H4_n43 mtree_H4_n45))

def mtree_H4_n47 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([],true,4) [16,17,18,19] ⟨8,8,25,88,0,2,0,7⟩)
            (.leaf ([0,0,5,2],false,1) [449] ⟨28,28,50,313,4,6,10,2⟩))
          (.br (.leaf ([6,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
        (.br
          (.br (.leaf ([1,6,6],true,4) [375,376,377] ⟨27,27,40,244,2,2,3,2⟩) .empty)
          (.br (.leaf ([0,4,6,1],true,4) [402,403] ⟨33,26,25,147,3,3,6,0⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([5,4],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([0,4,0,5],true,1) [342] ⟨36,36,45,313,3,2,8,0⟩) .empty))
        (.br
          (.br
            (.leaf ([4,6,6],false,0) [418,380,381,382,383] ⟨29,21,20,166,1,0,3,1⟩)
            .empty)
          (.br (.leaf ([0,5,2,6],false,0) [424,319,320] ⟨29,24,20,166,1,0,4,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([1,6],true,0) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([6,6,6],true,0) [414,542,415,416] ⟨29,22,39,195,4,5,6,1⟩) .empty))
        (.br
          (.br (.leaf ([2,6,6],true,3) [372,373,374] ⟨27,27,45,313,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,2,5,4],true,3) [391] ⟨16,16,31,146,1,7,0,5⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,2,6],true,0) [311] ⟨32,23,30,128,4,6,9,1⟩) .empty)
          (.br (.leaf ([1,6,4,6],true,0) [387] ⟨29,22,39,195,4,5,9,1⟩) .empty))
        (.br
          (.br (.leaf ([6,1,4],false,1) [466] ⟨44,44,61,459,7,10,12,1⟩) .empty)
          (.br (.leaf ([0,1,6,4],false,1) [356] ⟨32,29,50,313,4,4,9,1⟩) .empty))))

def mtree_H4_n48 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],false,0) [70,71,72,73,74] ⟨23,15,0,0,1,0,3,3⟩)
          (.leaf ([0,6,1,4],false,1) [468] ⟨32,29,50,313,4,4,9,1⟩))
        (.br (.leaf ([0,6,2],true,3) [520,521,522] ⟨32,32,45,313,3,2,7,1⟩) .empty))
      (.br
        (.br (.leaf ([2,5,6],true,0) [394,395] ⟨19,19,50,294,4,5,6,2⟩) .empty)
        (.br (.leaf ([0,6,1,5],false,0) [477,479,480,481] ⟨26,19,0,0,1,1,3,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4],false,0) [258,259,260,261,262,263] ⟨23,18,9,67,1,0,3,3⟩)
          .empty)
        (.br (.leaf ([0,5,4,6],false,4) [331] ⟨32,24,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([0,5,2],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([0,1,4,6],true,0) [328] ⟨24,24,32,138,4,7,6,3⟩) .empty)))

def mtree_H4_n49 : MTree :=
  .br
    mtree_H4_n48
    (.br
      (.br
        (.br
          (.br (.leaf ([4,2],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([1,2,5,6],true,0) [394] ⟨19,19,50,313,4,7,10,2⟩) .empty))
        (.br
          (.br (.leaf ([4,5,6],true,0) [394,395] ⟨19,19,50,294,4,5,6,2⟩) .empty)
          (.br (.leaf ([0,2,4,5],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)))
      (.br
        (.br
          (.br
            (.leaf ([1,5,4],false,0) [337,338,339,340] ⟨20,20,20,164,1,2,3,4⟩)
            .empty)
          (.br (.leaf ([0,6,6,1],true,3) [531,399,400] ⟨36,27,27,157,3,4,6,0⟩) .empty))
        (.br
          (.br (.leaf ([6,2,5],true,3) [304,498,305] ⟨27,27,45,313,3,2,6,1⟩) .empty)
          (.br (.leaf ([0,2,5,6],true,3) [345] ⟨36,28,45,313,3,2,6,0⟩) .empty))))

def mtree_H4_n50 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],false,0) [46,47,48,49,50] ⟨14,10,0,0,1,0,5,4⟩)
          (.leaf ([0,6,2,5],true,4) [306] ⟨28,28,29,167,1,6,2,2⟩))
        (.br
          (.leaf ([6,5,4],false,0) [392,338,514,339,340] ⟨20,20,20,166,1,0,3,4⟩)
          .empty))
      (.br
        (.br (.leaf ([2,4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br
          (.leaf ([0,5,6,1],false,0) [404,406,407,408] ⟨36,26,25,147,2,3,3,0⟩)
          .empty)))
    (.br
      (.br
        (.br (.leaf ([6,1],true,3) [225,226,227,228] ⟨24,18,27,157,2,4,3,3⟩) .empty)
        (.br (.leaf ([0,4,0,6],true,1) [370] ⟨36,28,45,313,3,2,8,0⟩) .empty))
      (.br
        (.br (.leaf ([5,2,6],false,0) [424,441,319,320] ⟨23,23,20,166,1,0,4,3⟩) .empty)
        (.br (.leaf ([5,6,6,4],true,4) [352] ⟨28,28,40,244,2,6,3,2⟩) .empty)))

def mtree_H4_n51 : MTree :=
  .br
    mtree_H4_n50
    (.br
      (.br
        (.br
          (.br (.leaf ([2,5],true,3) [143,144,145] ⟨12,12,34,117,3,2,3,6⟩) .empty)
          (.br (.leaf ([0,2,4,5],false,0) [386,326,327] ⟨36,29,20,166,1,0,3,0⟩) .empty))
        (.br
          (.br (.leaf ([4,2,6],true,3) [423] ⟨18,18,34,167,3,7,4,3⟩) .empty)
          (.br (.leaf ([0,4,2,6],true,0) [422] ⟨36,33,50,294,4,5,6,0⟩) .empty)))
      (.br
        (.br
          (.br
            (.leaf ([1,4,5],false,0) [324,325,326,327] ⟨26,15,20,185,1,2,3,1⟩)
            .empty)
          (.br (.leaf ([0,6,0,5],true,1) [515,342] ⟨35,35,45,313,3,2,8,0⟩) .empty))
        (.br
          (.br (.leaf ([6,1,6],true,4) [485,486,487] ⟨27,22,40,244,2,4,3,2⟩) .empty)
          (.br (.leaf ([0,1,6,6],true,4) [376,377] ⟨33,31,45,313,3,2,6,0⟩) .empty))))

def mtree_H4_n52 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([1,2],true,4) [96,97,98] ⟨24,22,43,215,3,4,5,3⟩)
            (.leaf ([0,6,5,6],true,3) [517,345] ⟨30,28,45,313,3,2,6,0⟩))
          (.br (.leaf ([6,6,4],true,4) [352,535,353,354] ⟨28,28,40,244,2,2,3,2⟩) .empty))
        (.br
          (.br (.leaf ([2,6,4],true,3) [409] ⟨22,22,31,196,1,6,1,2⟩) .empty)
          (.br (.leaf ([2,6,0,5],true,1) [341] ⟨44,44,72,536,7,10,12,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([6,6],false,2) [290] ⟨22,22,26,196,0,4,0,2⟩) .empty)
          (.br (.leaf ([1,5,6,6],true,0) [458] ⟨24,24,50,292,4,7,6,3⟩) .empty))
        (.br
          (.br (.leaf ([5,0,6],true,1) [457,370] ⟨20,20,45,263,3,2,8,4⟩) .empty)
          (.br (.leaf ([0,1,0,5],true,1) [342] ⟨36,36,45,313,3,2,8,0⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([4,6],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br
            (.leaf ([0,2,6,5],false,0) [412,366,367,368] ⟨36,26,20,166,1,0,3,0⟩)
            .empty))
        (.br
          (.br (.leaf ([4,6,5],true,3) [433] ⟨28,28,29,167,2,6,3,2⟩) .empty)
          (.br (.leaf ([5,4,6,1],true,4) [401] ⟨28,28,40,244,2,6,3,2⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,6,4],true,4) [352,353,354] ⟨28,28,40,244,2,2,3,2⟩) .empty)
          (.br (.leaf ([1,6,6,6],true,0) [414] ⟨29,22,39,195,4,5,9,1⟩) .empty))
        (.br
          (.br (.leaf ([6,2,6],false,3) [316] ⟨28,28,29,167,1,6,2,2⟩) .empty)
          (.br (.leaf ([0,4,5,6],true,3) [431] ⟨28,28,29,167,2,6,3,2⟩) .empty))))

def mtree_H4_n53 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,4) [32,33,34] ⟨23,23,25,138,2,3,3,3⟩)
          (.leaf ([0,5,6,6],false,1) [461] ⟨23,23,50,292,4,7,6,3⟩))
        (.br
          (.leaf ([6,4,6],false,0) [390,333,512,334,335] ⟨29,24,20,166,1,0,3,1⟩)
          .empty))
      (.br
        (.br (.leaf ([2,4,5],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
        (.br (.leaf ([2,5,0,4],true,1) [442] ⟨20,20,50,263,4,7,8,4⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([5,6],true,3) [216,217,218] ⟨28,28,29,167,2,2,3,2⟩) .empty)
        (.br (.leaf ([0,4,5,6],false,0) [397,349,350] ⟨36,24,20,166,1,0,3,0⟩) .empty))
      (.br
        (.br (.leaf ([5,2,6],true,0) [438,422] ⟨24,24,50,292,4,5,6,3⟩) .empty)
        (.br (.leaf ([0,6,4,5],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)))

def mtree_H4_n54 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([1,6],false,0) [129,130,131,132,133] ⟨23,19,0,0,1,1,3,3⟩) .empty)
        (.br (.leaf ([6,6,6],false,3) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty))
      (.br
        (.br (.leaf ([4,2,5],true,3) [419] ⟨12,12,34,117,3,7,3,6⟩) .empty)
        (.br (.leaf ([0,2,6,4],true,3) [409] ⟨22,22,31,196,1,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([1,2,6],false,0) [317,318,319,320] ⟨29,18,9,67,1,0,4,1⟩) .empty)
        (.br
          (.leaf ([0,6,4,6],false,0) [390,512,334,335] ⟨36,24,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([6,1,5],false,1) [476] ⟨32,24,48,284,4,4,9,1⟩) .empty)
        (.br
          (.leaf ([0,1,6,5],false,0) [364,366,367,368] ⟨26,15,20,185,1,2,3,0⟩)
          .empty)))

def mtree_H4_n55 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,4) [84,85,86] ⟨23,22,32,138,2,2,3,3⟩)
          (.leaf ([0,6,4,5],false,1) [325] ⟨44,44,72,536,7,10,12,1⟩))
        (.br (.leaf ([6,6,1],true,4) [401,532,402,403] ⟨28,26,25,147,2,3,3,2⟩) .empty))
      (.br
        (.br (.leaf ([2,5,6],false,0) [397,348,349,350] ⟨19,19,20,166,1,0,3,2⟩) .empty)
        (.br (.leaf ([0,6,1,6],false,4) [489] ⟨32,24,26,196,0,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br (.leaf ([0,6],true,1) [275,276,277] ⟨20,20,45,263,3,2,8,4⟩) .empty)
        (.br (.leaf ([0,5,6,1],true,3) [399,400] ⟨36,27,27,157,3,4,6,0⟩) .empty))
      (.br
        (.br
          (.leaf ([5,6,1],false,0) [404,454,406,407,408] ⟨23,23,25,147,2,3,3,3⟩)
          .empty)
        (.br (.leaf ([0,1,4,6],false,0) [332,334,335] ⟨36,18,9,67,1,0,3,0⟩) .empty)))

def mtree_H4_n56 : MTree :=
  .br
    mtree_H4_n55
    (.br
      (.br
        (.br
          (.br (.leaf ([4,5],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([0,2,6,1],true,3) [399,400] ⟨36,27,27,157,3,4,6,0⟩) .empty))
        (.br
          (.br
            (.leaf ([4,5,6],false,0) [397,348,349,350] ⟨19,19,20,166,1,0,3,2⟩)
            .empty)
          (.br (.leaf ([5,2,6,4],true,4) [352] ⟨28,28,40,244,2,6,3,2⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([0,6,6,5],true,4) [363] ⟨31,31,26,196,0,4,0,1⟩) .empty))
        (.br
          (.br (.leaf ([6,2,6],true,0) [421,501,422] ⟨29,22,39,195,4,5,6,1⟩) .empty)
          (.br (.leaf ([0,2,6,5],false,1) [365] ⟨44,44,72,536,7,10,12,1⟩) .empty))))

def mtree_H4_n57 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([4],false,0) [58,59,60,61,62] ⟨20,18,2,10,1,0,3,4⟩)
            (.leaf ([0,6,2,6],true,4) [503,315] ⟨36,33,45,313,3,2,6,0⟩))
          (.br (.leaf ([6,5,6],true,4) [] ⟨48,48,58,488,5,8,9,0⟩) .empty))
        (.br
          (.br (.leaf ([2,5,4],true,3) [391] ⟨16,16,31,146,1,7,0,5⟩) .empty)
          (.br (.leaf ([0,6,1,4],false,2) [466] ⟨44,44,61,459,7,10,12,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([6,2],true,4) [243,244,245,246] ⟨23,23,43,215,3,2,5,3⟩) .empty)
          (.br
            (.leaf ([0,4,6,6],false,0) [418,381,382,383] ⟨36,21,20,166,1,0,3,0⟩)
            .empty))
        (.br
          (.br (.leaf ([5,4,6],true,4) [444] ⟨24,24,32,138,4,7,6,3⟩) .empty)
          (.br (.leaf ([0,1,4,5],true,4) [323] ⟨32,32,26,196,0,4,0,1⟩) .empty))))
    (.br
      (.br
        (.br
          (.br (.leaf ([2,6],true,3) [155,156,157] ⟨18,18,34,167,3,2,4,3⟩) .empty)
          (.br (.leaf ([0,2,4,6],false,0) [390,334,335] ⟨36,24,20,166,1,0,3,0⟩) .empty))
        (.br
          (.br (.leaf ([0,4,2],true,3) [] ⟨48,48,58,488,5,8,9,0⟩) .empty)
          (.br (.leaf ([0,5,6,4],true,3) [351] ⟨32,32,26,196,0,4,0,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,4,6],false,3) [331] ⟨32,24,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,6,5,6],false,4) [346] ⟨32,24,26,196,0,4,0,1⟩) .empty))
        (.br
          (.br (.leaf ([6,2,4],true,3) [297] ⟨40,40,42,342,4,12,4,2⟩) .empty)
          (.br (.leaf ([0,2,4,5],false,1) [325] ⟨44,44,72,536,7,10,12,1⟩) .empty))))

def mtree_H4_n58 : MTree :=
  .br
    (.br
      (.br
        (.br (.leaf ([5,2],true,3) [196,197,198] ⟨30,30,45,313,3,2,7,3⟩) .empty)
        (.br (.leaf ([0,2,6,6],false,4) [417] ⟨22,22,31,196,1,6,1,2⟩) .empty))
      (.br
        (.br (.leaf ([4,6,6],true,0) [414,415,416] ⟨29,22,39,195,4,5,6,1⟩) .empty)
        (.br (.leaf ([0,5,2,4],false,0) [436,302,303] ⟨29,29,20,166,1,0,4,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([1,6,5],false,0) [364,365,366,367,368] ⟨26,15,20,185,1,2,3,1⟩)
          .empty)
        (.br
          (.leaf ([0,6,6,6],false,0) [418,546,381,382,383] ⟨36,21,20,166,1,0,3,0⟩)
          .empty))
      (.br
        (.br (.leaf ([6,4,5],true,4) [323] ⟨32,32,26,196,0,4,0,1⟩) .empty)
        (.br (.leaf ([0,4,6,6],true,3) [434] ⟨28,28,29,167,2,6,3,2⟩) .empty)))

def mtree_H4_n59 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.br
            (.leaf ([1,4],false,0) [108,109,110,111,112] ⟨23,20,2,10,1,2,3,3⟩)
            (.leaf ([0,6,6,4],false,1) [356] ⟨32,29,50,313,4,4,9,1⟩))
          (.br (.leaf ([6,6,5],true,4) [363] ⟨31,31,26,196,0,4,0,1⟩) .empty))
        (.br
          (.br (.leaf ([2,6,5],true,4) [411] ⟨40,40,53,419,4,12,4,2⟩) .empty)
          (.br (.leaf ([0,6,6,1],false,2) [533] ⟨32,21,37,185,4,4,9,1⟩) .empty)))
      (.br
        (.br
          (.br (.leaf ([1,2,4],false,0) [300,301,302,303] ⟨29,18,9,67,1,0,4,1⟩) .empty)
          (.br (.leaf ([0,6,0,4],true,1) [506,322] ⟨36,36,45,313,3,2,8,0⟩) .empty))
        (.br
          (.br (.leaf ([5,6,6],false,3) [378] ⟨32,24,26,196,0,4,0,1⟩) .empty)
          (.br (.leaf ([0,1,5,6],false,1) [348] ⟨19,19,50,313,4,6,10,2⟩) .empty))))
    mtree_H4_n58

def mtree_H4_n60 : MTree :=
  .br
    (.br
      (.br mtree_H4_n47 mtree_H4_n49)
      (.br mtree_H4_n51 mtree_H4_n52))
    (.br
      (.br
        (.br mtree_H4_n53 mtree_H4_n54)
        mtree_H4_n56)
      (.br mtree_H4_n57 mtree_H4_n59))

def mtree_H4 : MTree :=
  .br
    (.br mtree_H4_n13 mtree_H4_n30)
    (.br mtree_H4_n46 mtree_H4_n60)

def initIds_H4 : List ℕ := [0, 1, 2, 3, 4]

/-! ### Exact `MTree` Certificate Data for `H = 5` -/

def mtree_H5_n0 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,0) [6,7,8,9,10] ⟨19,12,1,253,0,5,0,9⟩)
          (.leaf ([0,4,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([2,7,7,7],true,4) [2385,2386,2387,2388] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,1,7,7,7],false,0) [2395,2397,2398,2399,2400] ⟨91,49,2,356,4,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([7,2,4],true,5) [1567,1568,1569,1570] ⟨65,48,5,555,6,2,4,3⟩)
          (.leaf ([0,7,5,6,7],true,0) [3180,2448] ⟨91,58,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,1,6,7],true,0) [3000] ⟨83,53,3,329,10,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,4,7],false,3) [868] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,6,4,7],false,5) [2173] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,7,1,4],false,0) [2509,2510,2511,2512,2513] ⟨72,42,0,156,2,2,3,1⟩)
          (.leaf ([0,7,0,6,2],false,1) [2195] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,7],true,4) [2220,2221,2222] ⟨91,66,5,591,6,2,6,2⟩)
          (.leaf ([6,4,7,5,7],true,5) [2287] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,7,2,7],true,5) [3271,3272,3273] ⟨49,40,5,555,6,2,4,3⟩) .empty)))

def mtree_H5_n1 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,7],true,0) [469,470,471,472] ⟨51,35,3,329,9,5,6,5⟩)
          (.leaf ([0,6,4,7,7],false,5) [2086] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,7,6,5],false,2) [2686] ⟨51,36,5,523,11,7,10,5⟩)
          (.leaf ([0,6,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,7],false,4) [1949] ⟨51,36,3,259,4,7,0,5⟩)
          (.leaf ([0,0,7,2,7],true,0) [3266,3267] ⟨91,66,5,591,11,5,8,0⟩))
        (.br (.leaf ([7,4,7,1],false,1) [3150] ⟨83,52,5,587,11,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,0,4],true,1) [1220,1221,1222] ⟨40,36,5,409,8,2,8,6⟩)
          (.leaf ([0,4,7,7,1],false,3) [2689] ⟨70,53,5,529,11,7,10,2⟩))
        (.br (.leaf ([6,5,7,1],true,4) [2451] ⟨70,53,5,483,10,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,4],true,4) [2132] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,4,7,7],false,1) [2088] ⟨76,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([1,2,4,6,7],true,0) [2411] ⟨115,84,11,1031,26,14,19,3⟩) .empty)))

def mtree_H5_n2 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,5],true,4) [262] ⟨56,48,3,379,3,6,2,3⟩)
          (.leaf ([0,0,5,2,7],true,5) [2738] ⟨80,66,5,591,6,2,8,0⟩))
        (.br
          (.leaf ([4,5,7,1],false,0) [2455,2456,2457,2458,2459] ⟨82,60,3,403,5,3,3,1⟩)
          (.leaf ([0,4,5,7,1],false,1) [2456] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,5],false,1) [1747] ⟨51,36,5,523,10,4,9,5⟩)
          (.leaf ([0,2,7,1,7],true,5) [2538,2539] ⟨90,66,4,492,8,2,6,0⟩))
        (.br (.leaf ([7,2,6,5],false,1) [3098] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,7],true,3) [1052] ⟨65,48,3,379,7,7,4,3⟩)
          (.leaf ([0,7,7,5,7],false,0) [2565,3322,2294,2295,2296] ⟨86,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([6,2,4,7],true,0) [2777,2697] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,6],false,0) [2375,2376,2377,2378,2379,2380] ⟨71,48,2,383,4,1,3,1⟩)
          (.leaf ([6,7,4,7,7],true,5) [2083] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,5,7],false,0) [2565,2293,3322,2294,2295,2296] ⟨82,60,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n3 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,7],false,3) [698] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,4,5,7],false,2) [3138] ⟨62,47,5,544,11,7,10,3⟩))
        (.br
          (.leaf ([5,2,7,7],true,4) [2712] ⟨67,48,4,456,7,7,5,3⟩)
          (.leaf ([0,7,2,6,7],false,0) [2616,3105,1972,1973] ⟨69,53,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,0,4],true,1) [2092,2093] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,7,1,4,5],true,4) [2913] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,5,7,7],false,4) [2155] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,7],true,0) [1385,1386,1387] ⟨50,42,4,418,9,5,6,4⟩)
          (.leaf ([0,6,0,7,2],true,4) [2328,2329] ⟨89,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,0,7,2],true,5) [2891] ⟨58,55,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,0,4],true,1) [2547] ⟨81,60,5,591,10,4,9,1⟩)
          (.leaf ([0,1,6,7,7],false,1) [2226] ⟨50,49,5,591,11,6,10,2⟩))
        (.br (.leaf ([0,2,7,4,7],true,5) [2258,2259] ⟨80,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n4 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],true,3) [142,143,144,145] ⟨38,29,3,379,5,2,3,8⟩)
          (.leaf ([0,4,7,7,5],true,5) [2359,2360,2361] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,2,7,6],true,4) [1997,1998,1999] ⟨91,66,5,591,6,2,6,1⟩)
          (.leaf ([0,2,6,7,7],true,4) [2221,2222] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,1,7],false,0) [2542,3297,2544,2545,2546] ⟨91,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([7,2,4,6],true,5) [1919] ⟨73,54,3,441,3,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,1],true,3) [942,943,944,945] ⟨67,48,3,391,6,4,6,3⟩)
          (.leaf ([0,0,7,2,7],false,5) [3275] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([5,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,7,5],false,1) [2364] ⟨78,59,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,7],false,4) [2291] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,0,2,5,6],true,3) [2785] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,4,5],false,0) [2549,2239,3301,2240,2241,2242] ⟨81,60,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n5 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,7],false,0) [611,612,613,614,615,616,617] ⟨30,23,1,257,2,0,3,4⟩)
          (.leaf ([0,6,7,4,7],false,5) [2261] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,2,0,4],true,1) [1909] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,6,7,7,7],false,1) [2909] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,0,4,2],false,0) [2024,2025,2026,2027] ⟨72,49,2,356,4,0,5,1⟩)
          (.leaf ([0,4,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,0,5,2],false,1) [3173] ⟨75,54,5,544,11,6,10,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,4],true,5) [1294,1295,1296,1297] ⟨67,48,5,471,5,2,3,3⟩)
          (.leaf ([0,5,7,7,1],true,5) [2583,2584,2585] ⟨84,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([0,7,1,6],true,3) [2868,2869,2870] ⟨88,66,4,492,8,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,1],true,5) [2487] ⟨80,60,4,430,11,4,9,1⟩)
          (.leaf ([0,1,5,7,7],false,1) [2157] ⟨76,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,5,7,7],false,5) [2467] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n6 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,2],true,3) [370,371,372,373] ⟨35,24,5,585,6,2,7,7⟩)
          (.leaf ([0,5,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,6,7,7],false,4) [2224] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,4,7,1],false,1) [2422] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,6],false,1) [1868] ⟨83,60,5,529,10,4,9,3⟩)
          (.leaf ([0,4,2,0,7],true,1) [2631] ⟨64,54,5,529,11,6,10,2⟩))
        (.br (.leaf ([7,2,7,7],false,4) [2014] ⟨73,54,3,441,3,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,1],true,4) [1123,1124,1125,1126] ⟨67,48,3,403,5,3,3,3⟩)
          (.leaf ([0,7,7,7,7],false,0) [2604,3363,2397,2398,2399,2400] ⟨91,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([6,0,4,2],true,5) [2805] ⟨81,60,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,5],false,0) [2427,2064,2065,2066,2067] ⟨78,59,2,430,2,0,3,1⟩)
          (.leaf ([0,1,0,4,2],false,0) [2024,2026,2027] ⟨75,49,2,356,4,0,5,0⟩))
        (.br (.leaf ([7,7,7,4],false,2) [2350] ⟨131,96,7,803,18,10,13,1⟩) .empty)))

def mtree_H5_n7 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,4],true,3) [772] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,5,4,7],true,5) [3169,2103] ⟨80,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,5,2,6],false,0) [2730,2731,2732,2733] ⟨89,60,2,430,2,0,4,1⟩)
          (.leaf ([0,7,1,7,7],true,4) [3058,3059,3060] ⟨91,66,5,591,8,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,7],false,4) [2155] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,2,5,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,6,7,1],false,1) [3218] ⟨83,52,5,587,11,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,5],false,0) [1465,1466,1467,1468,1469,1470] ⟨54,33,2,430,2,0,3,3⟩)
          (.leaf ([0,0,1,6,7],true,3) [2999] ⟨91,50,5,591,6,4,6,0⟩))
        (.br (.leaf ([7,1,4,7],true,0) [2933] ⟨67,48,3,317,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,4],false,2) [2300] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,7,6,5],false,3) [2307] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([0,2,7,7,7],true,5) [2390,2391,2392] ⟨84,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n8 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],true,3) [81] ⟨19,12,3,259,1,4,0,9⟩)
          (.leaf ([0,4,7,5,7],true,5) [2288,2289] ⟨86,65,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,2,6,5],true,4) [1960] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([0,2,5,6,7],false,1) [2126] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],true,5) [1622,1623,1624,1625] ⟨49,40,5,555,6,2,4,3⟩)
          (.leaf ([0,0,7,2,4],false,3) [3239] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([7,1,7,6],false,1) [3043] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,7],false,0) [903,904,905,906,907] ⟨62,47,2,356,2,0,5,3⟩)
          (.leaf ([0,0,6,7,7],true,3) [3226,3227] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,7,4,6],false,2) [2247] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,7,4,5],false,1) [2239] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,7],false,2) [2260] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([6,5,7,4,7],true,5) [2257] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,1,6],false,1) [3289] ⟨65,44,5,591,10,6,9,1⟩) .empty)))

def mtree_H5_n9 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,4],true,5) [538,539,540,541,542] ⟨58,48,5,471,5,2,3,3⟩)
          (.leaf ([0,0,6,2,5],true,5) [2848] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([0,7,7,4],true,3) [2690] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,0,6,2,7],false,1) [2860] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,4],true,5) [1980,1981,1982] ⟨86,65,5,552,6,2,6,3⟩)
          (.leaf ([0,2,6,7,5],true,4) [2494] ⟨51,36,3,441,4,7,0,5⟩))
        (.br (.leaf ([7,4,7,7],false,4) [2086] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,4],true,4) [1255] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,5,6,7,1],false,0) [2488,2490,2491,2492] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([0,6,2,5],true,4) [2847] ⟨75,54,3,379,3,6,2,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,4,7],true,0) [2472,2473] ⟨50,46,5,591,9,5,6,2⟩)
          (.leaf ([0,1,5,6,7],true,4) [2123] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([1,2,5,4,7],true,0) [2439] ⟨83,58,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n10 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,2],false,0) [319,320,321,322,323,324] ⟨41,34,1,257,4,0,5,5⟩)
          (.leaf ([0,5,6,7,7],false,0) [2501,2227,2228,2229] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,6,5,7],false,4) [2187] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,7,5,6],false,1) [2282] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,1],true,5) [1806,1807,1808,1809,1810] ⟨58,45,3,403,5,3,3,2⟩)
          (.leaf ([0,4,2,5,7],true,5) [1948] ⟨90,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,2,7,4],false,1) [3112] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,7,1],true,4) [3340,2579,2580,2581] ⟨91,64,3,403,7,3,6,0⟩))
        (.br (.leaf ([6,2,7,1],true,5) [2790] ⟨58,52,5,587,11,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,5,7],false,4) [2406] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([6,7,7,4,5],true,5) [2234] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,6,7],false,1) [3334] ⟨75,59,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n11 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,7],false,0) [733,734,735,736,737] ⟨62,42,2,310,2,2,3,3⟩)
          (.leaf ([0,7,4,7,5],false,0) [2427,3154,2065,2066,2067] ⟨87,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,4,7,1],false,0) [2421,2422,2423,2424,2425] ⟨82,60,3,403,5,3,3,1⟩)
          (.leaf ([0,7,2,7,7],false,0) [2635,3127,2017,2018,2019] ⟨91,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,7],true,0) [2122] ⟨67,48,5,471,9,7,6,3⟩)
          (.leaf ([0,7,7,5,4],true,5) [3310,2268,2269] ⟨86,65,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,6,5,4],false,1) [3206] ⟨59,42,4,332,11,7,9,4⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,7],false,0) [1416,1417,1418,1419,1420] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,7,1,4,7],false,5) [2941] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([6,7,7,7],true,0) [2906,2600,2601,2602] ⟨64,39,5,591,9,5,6,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,5,4],true,5) [2267,2268,2269] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,7,4,7],false,5) [2261] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,7,0,6],true,1) [2569] ⟨65,52,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n12 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],false,0) [203,204,205,206,207,208] ⟨54,41,0,168,3,1,3,4⟩)
          (.leaf ([1,5,4,6,7],true,0) [2411] ⟨115,84,11,1031,26,14,19,3⟩))
        (.br
          (.leaf ([0,4,2,7],true,4) [2652,2653] ⟨83,60,5,591,6,2,8,1⟩)
          (.leaf ([0,2,7,7,4],true,5) [2347,2348,2349] ⟨84,65,5,552,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,5,6],false,0) [1704,1705,1706,1707,1708,1709] ⟨75,48,2,383,2,0,3,2⟩)
          (.leaf ([0,2,5,7,1],true,5) [2453,2454] ⟨91,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,2,5,6],true,5) [1941] ⟨51,36,3,259,4,7,0,5⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,0,7],true,1) [1005] ⟨64,54,5,529,10,4,10,2⟩)
          (.leaf ([0,7,7,4,7],true,5) [3307,2258,2259] ⟨80,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([5,7,7,6],true,4) [2772] ⟨44,39,4,456,5,6,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,7],false,0) [2322,2323,2324,2325,2326] ⟨69,40,2,430,4,2,3,2⟩)
          (.leaf ([0,7,1,4,6],true,4) [2924,2925] ⟨91,53,5,591,8,4,6,0⟩))
        (.br (.leaf ([7,7,5,4],false,1) [3311] ⟨59,42,4,332,11,7,9,4⟩) .empty)))

def mtree_H5_n13 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,7],true,5) [661,662,663] ⟨49,40,5,555,7,3,4,3⟩)
          (.leaf ([0,6,7,0,7],true,1) [2382,2383] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,2,6,7],true,4) [2704] ⟨43,30,4,456,8,7,3,6⟩)
          (.leaf ([0,7,2,5,6],false,0) [2607,3088,1944,1945] ⟨61,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,2,7,5],true,3) [2709,2710] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,5,7,1],false,1) [3184] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,4],false,0) [1344,1345,1346,1347,1348] ⟨54,33,2,430,2,0,4,4⟩)
          (.leaf ([2,6,5,0,7],true,1) [2836] ⟨59,42,5,591,11,7,8,4⟩))
        (.br (.leaf ([6,7,4,7],false,2) [2260] ⟨67,48,3,317,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,4],false,2) [2508] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,6,5,7],false,1) [2189] ⟨28,27,5,585,11,7,9,4⟩))
        (.br
          (.leaf ([0,2,6,7,5],false,0) [2495,2214,2215,2216] ⟨91,59,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n14 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,7],true,5) [418,419,420,421] ⟨39,38,5,409,5,2,3,4⟩)
          (.leaf ([0,5,7,7,7],false,0) [2604,2397,2398,2399,2400] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,1,7],false,0) [2542,2543,2544,2545,2546] ⟨82,47,0,168,3,1,3,1⟩)
          (.leaf ([0,5,7,1,7],true,4) [2757] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,6],false,0) [1920,1921,1922,1923] ⟨61,60,5,591,6,2,5,1⟩)
          (.leaf ([0,6,7,0,4],true,1) [2231,2232] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,5,7],false,4) [2038] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,7],false,3) [1177] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,4,7,1,5],false,3) [2677] ⟨70,53,5,529,11,6,10,2⟩))
        (.br (.leaf ([6,4,0,7],true,1) [2818,2078] ⟨59,42,5,591,8,2,8,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,4,7],true,5) [2102,2103] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,4,6,7],true,0) [2050] ⟨83,58,4,418,11,5,9,1⟩))
        (.br
          (.leaf ([7,7,7,7],true,5) [2389,3361,2390,2391,2392] ⟨72,54,5,555,5,2,3,2⟩)
          .empty)))

def mtree_H5_n15 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,7],true,5) [829,830,831,832] ⟨58,54,5,555,5,3,3,2⟩)
          (.leaf ([0,7,5,7,6],false,2) [3189] ⟨67,48,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([5,6,7,1],true,4) [2746] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,5,4,7],false,1) [2106] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([6,2,7,7,1],true,5) [2582] ⟨72,45,5,555,5,7,3,2⟩))
        (.br (.leaf ([7,6,7,7],false,4) [2224] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,5],false,1) [1519] ⟨70,53,5,529,11,4,9,2⟩)
          (.leaf ([0,7,1,7,7],false,2) [3065] ⟨83,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,1,5,7],true,0) [2968] ⟨83,53,3,329,10,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,1],false,2) [2586] ⟨83,60,4,430,11,4,9,1⟩)
          (.leaf ([0,0,7,7,1],true,3) [2339,2340,2341] ⟨91,59,3,391,6,4,6,0⟩))
        (.br (.leaf ([0,4,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n16 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n0 mtree_H5_n1)
        (.br mtree_H5_n2 mtree_H5_n3))
      (.br
        (.br mtree_H5_n4 mtree_H5_n5)
        (.br mtree_H5_n6 mtree_H5_n7)))
    (.br
      (.br
        (.br mtree_H5_n8 mtree_H5_n9)
        (.br mtree_H5_n10 mtree_H5_n11))
      (.br
        (.br mtree_H5_n12 mtree_H5_n13)
        (.br mtree_H5_n14 mtree_H5_n15)))

def mtree_H5_n17 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,4) [45,46,47,48] ⟨31,30,3,317,5,3,3,6⟩)
          (.leaf ([0,4,6,7,7],false,5) [2224] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,2,5,6],true,5) [1941] ⟨51,36,3,259,4,7,0,5⟩)
          (.leaf ([0,2,4,7,5],false,1) [2064] ⟨78,59,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,6],true,3) [1594,1595,1596,1597] ⟨47,36,5,446,6,2,6,5⟩)
          (.leaf ([0,7,6,5,7],true,0) [3211,2479] ⟨83,65,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,1,7,4],false,1) [3019] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,6,5,7],false,0) [2481,3213,2190,2191] ⟨83,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,7,1,7],true,5) [2537,2538,2539] ⟨72,54,4,492,5,2,3,2⟩)
          (.leaf ([0,0,7,2,5],false,1) [3251] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,5],false,0) [2238,2239,2240,2241,2242] ⟨81,49,2,356,4,0,3,1⟩)
          (.leaf ([6,5,4,7,1],true,5) [2418] ⟨72,45,5,555,5,7,3,2⟩))
        (.br
          (.leaf ([7,7,1,4],false,0) [2509,2510,3284,2511,2512,2513] ⟨72,42,0,156,2,2,3,1⟩)
          .empty)))

def mtree_H5_n18 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,1],true,5) [498,499,500,501,502] ⟨39,30,3,384,5,3,3,6⟩)
          (.leaf ([0,6,0,5,2],false,0) [2661,2113,2114] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([4,7,6,7],false,0) [2574,2323,2324,2325,2326] ⟨72,54,2,430,2,0,3,2⟩)
          (.leaf ([0,6,0,5,2],false,1) [2828] ⟨41,34,5,591,11,7,7,4⟩)))
      (.br
        (.br
          (.leaf ([1,2,0,6],true,1) [1965] ⟨83,60,5,529,10,4,10,1⟩)
          (.leaf ([0,2,4,7,1],true,5) [2419,2420] ⟨91,64,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,4,7,6],false,1) [3156] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,7],true,5) [1234,1235,1236] ⟨36,33,5,471,5,2,3,3⟩)
          (.leaf ([0,5,4,7,1],false,0) [2421,2423,2424,2425] ⟨87,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,5,7,7],true,0) [2837,2465,2466] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩)
          (.leaf ([0,1,5,4,7],true,5) [2103] ⟨80,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,2,4,7,6],false,0) [2429,2074,2075,2076] ⟨61,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n19 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,7],true,3) [292,293,294,295] ⟨38,29,3,379,6,2,4,4⟩)
          (.leaf ([0,5,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,5,7,7],true,5) [2152,2153,2154] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,4,6,7,1],false,1) [2489] ⟨75,41,5,591,11,7,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],false,3) [1771] ⟨42,43,3,441,1,4,0,3⟩)
          (.leaf ([0,2,7,7,1],true,5) [2583,2584,2585] ⟨84,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,2,6,7],false,4) [1969] ⟨73,54,3,441,3,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,4,2],false,0) [1071,1072,1073,1074,1075] ⟨41,34,2,356,4,0,5,4⟩)
          (.leaf ([0,7,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([6,2,0,5],true,1) [1940] ⟨83,60,5,529,10,4,10,1⟩) .empty))
      (.br
        (.br
          (.leaf ([0,0,4,2],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,5,7,6],true,4) [2141] ⟨70,53,5,505,10,4,9,1⟩))
        (.br (.leaf ([7,7,6,5],false,1) [3326] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n20 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,7,4,6,7],true,0) [2411] ⟨115,84,11,1031,26,14,19,3⟩))
        (.br
          (.leaf ([5,4,0,6],true,1) [2048,2049] ⟨91,66,5,591,8,2,8,1⟩)
          (.leaf ([0,7,2,7,6],false,2) [3118] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,7],false,0) [2105,2106,2107,2108] ⟨82,49,2,356,4,0,3,1⟩)
          (.leaf ([0,7,6,4,5],true,4) [2163] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,4,7],true,0) [2472,3202,2473] ⟨50,46,5,591,9,5,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,4],true,5) [1399] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,1,4,5],false,0) [2918,2920,2921,2922] ⟨86,42,2,383,4,2,3,0⟩))
        (.br (.leaf ([6,7,7,4],false,2) [2350] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,6],false,0) [2551,2249,2250,2251,2252] ⟨88,52,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,4,6],false,1) [2249] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([1,2,7,5,7],true,0) [2561] ⟨83,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n21 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2],false,0) [173,174,175,176,177,178] ⟨30,23,0,168,3,1,5,5⟩)
          (.leaf ([0,4,7,7,7],true,5) [2390,2391,2392] ⟨84,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,2,7,7],false,0) [2635,2016,2017,2018,2019] ⟨76,60,2,430,2,0,5,1⟩)
          (.leaf ([0,2,7,4,7],true,4) [2255,2256] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,5,4],true,5) [1683,1684,1685,1686] ⟨59,42,4,332,5,2,3,4⟩)
          (.leaf ([0,7,7,7,1],false,2) [3342] ⟨83,52,5,587,11,6,9,1⟩))
        (.br (.leaf ([7,2,4,7],false,4) [1929] ⟨73,54,3,441,3,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,5],true,3) [975,976,977,978] ⟨67,48,5,591,6,2,6,3⟩)
          (.leaf ([0,7,7,4,5],false,3) [2237] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([5,7,7,1],true,5) [2582,2583,2584,2585] ⟨72,45,3,403,5,3,3,2⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,6,5],false,2) [2307] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,6,2,7,5],false,0) [2629,1994,1995,1996] ⟨91,59,2,430,2,0,5,0⟩))
        (.br
          (.leaf ([7,7,4,7],true,4) [2254,3306,2255,2256] ⟨83,60,5,591,6,2,6,1⟩)
          .empty)))

def mtree_H5_n22 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,5],false,0) [637,638,639,640,641] ⟨70,41,2,337,4,2,3,4⟩)
          (.leaf ([0,6,7,5,7],false,0) [2565,2294,2295,2296] ⟨86,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,2,4,7],false,4) [1929] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,2,4,7],true,0) [3079,2697] ⟨91,66,5,591,9,5,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,7],false,4) [2038] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,0,2,6,5],true,3) [2703] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,5,6,7],true,0) [2447,3180,2448] ⟨72,54,5,544,9,5,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,7],true,3) [1323,1324,1325,1326] ⟨67,48,5,471,6,2,6,3⟩)
          (.leaf ([0,6,4,7,1],true,5) [2813] ⟨58,52,5,587,11,6,9,1⟩))
        (.br (.leaf ([6,7,4,5],true,4) [2233] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,0,7],true,1) [2496] ⟨81,60,5,591,10,4,9,1⟩)
          (.leaf ([0,1,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩))
        (.br (.leaf ([0,2,6,0,5],true,1) [2477] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n23 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([0,5],true,1) [395,396,397,398] ⟨49,36,5,529,8,2,8,5⟩)
          (.leaf ([0,5,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,7,1,6],true,5) [2678] ⟨80,51,3,441,1,6,0,1⟩)
          (.leaf ([0,5,6,4,7],false,1) [2175] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],false,3) [1901] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([4,0,7,1,5],true,3) [2753] ⟨83,60,5,591,11,6,9,1⟩))
        (.br (.leaf ([7,4,5,6],true,5) [2030] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,6],true,4) [1150,1151,1152,1153] ⟨44,39,4,456,5,2,3,2⟩)
          (.leaf ([2,4,6,0,5],true,1) [2183] ⟨67,48,5,591,11,7,10,3⟩))
        (.br
          (.leaf ([6,4,5,7],false,0) [2407,2811,2041,2042] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,7,7],false,4) [2434] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,4,5,7],false,1) [2040] ⟨82,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n24 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,6],true,3) [802,803,804,805] ⟨47,36,5,446,8,4,6,5⟩)
          (.leaf ([0,0,5,6,7],true,3) [3179] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,6,4,7],true,0) [2472,2473] ⟨50,46,5,591,9,5,6,2⟩)
          (.leaf ([0,7,4,6,7],false,1) [2055] ⟨115,84,11,1031,26,14,19,3⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩)
          (.leaf ([6,2,7,4,5],true,5) [2234] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,6,7,5],false,1) [3223] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,4],true,3) [1494] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,1,7,5],false,0) [3032,3034,3035,3036,3037] ⟨81,41,2,337,4,2,3,0⟩))
        (.br (.leaf ([7,1,5,4],false,1) [2950] ⟨59,42,4,332,11,7,9,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,7],true,4) [2317,2318,2319] ⟨70,53,5,591,6,2,6,2⟩)
          (.leaf ([0,1,7,6,7],false,5) [2321] ⟨52,45,3,441,1,4,0,1⟩))
        (.br (.leaf ([1,0,4,2,7],true,0) [2650] ⟨83,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n25 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],false,0) [109,110,111,112,113,114] ⟨31,32,0,168,2,0,3,5⟩)
          (.leaf ([1,4,7,6,7],true,0) [2570] ⟨72,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([4,2,6,7],false,0) [2616,1971,1972,1973] ⟨70,53,2,430,2,0,3,2⟩)
          (.leaf ([0,2,6,4,7],true,4) [2171] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,4,5],false,1) [1643] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,7,1,6],false,3) [2528] ⟨83,44,5,529,10,6,9,1⟩))
        (.br (.leaf ([7,1,7,7],false,4) [3066] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,5],false,0) [921,922,923,924,925] ⟨47,36,2,424,2,0,3,2⟩)
          (.leaf ([0,0,7,2,5],false,3) [3249] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,6,4],true,4) [2760] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,7,6,7],true,4) [3333,2318,2319] ⟨73,58,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,2,4,5],true,5) [2774] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([7,7,1,7],false,2) [2540] ⟨83,60,5,529,11,4,9,1⟩) .empty)))

def mtree_H5_n26 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,6],true,5) [578] ⟨57,42,3,441,1,4,0,4⟩)
          (.leaf ([0,6,7,1,4],false,0) [2509,2511,2512,2513] ⟨86,42,0,156,2,2,3,0⟩))
        (.br
          (.leaf ([4,7,7,6],false,0) [2597,2376,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,1⟩)
          (.leaf ([0,6,7,5,7],false,1) [2889] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩)
          (.leaf ([0,2,7,7,5],true,4) [2594] ⟨75,54,3,441,3,6,2,2⟩))
        (.br (.leaf ([7,5,4,7],true,0) [2439,3168,2440] ⟨83,58,5,517,9,5,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,7],false,3) [1271] ⟨42,43,3,441,1,4,0,3⟩)
          (.leaf ([0,5,7,1,7],true,5) [2538,2539] ⟨90,66,4,492,8,2,6,0⟩))
        (.br (.leaf ([6,7,1,4],true,4) [2863,2503,2504] ⟨67,48,5,591,8,4,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,0,5],true,1) [2477] ⟨131,96,8,880,18,10,13,1⟩)
          (.leaf ([0,0,5,7,1],true,3) [2130,2131] ⟨91,59,3,391,6,4,6,0⟩))
        (.br (.leaf ([0,2,5,6,7],false,5) [2449] ⟨42,43,3,441,4,7,2,3⟩) .empty)))

def mtree_H5_n27 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,6],true,5) [344] ⟨59,42,3,441,1,4,0,4⟩)
          (.leaf ([1,5,7,4,7],true,0) [2552] ⟨83,58,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([0,6,7,4],true,3) [2672] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,7,7,1],false,1) [2588] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,5],true,3) [1838,1839,1840,1841,1842] ⟨67,48,5,567,6,2,6,3⟩)
          (.leaf ([0,4,2,6,7],false,5) [1969] ⟨73,54,3,441,3,6,1,2⟩))
        (.br (.leaf ([7,2,7,6],false,1) [3118] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,0,6],true,1) [1106,1107,1108] ⟨67,48,5,591,8,2,8,3⟩)
          (.leaf ([0,7,7,7,6],false,0) [2597,3353,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,0⟩))
        (.br (.leaf ([0,2,7,6],true,3) [2797,2798,2799] ⟨91,66,5,591,6,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,6,4],false,0) [2566,3325,2303,2304,2305] ⟨69,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([7,7,7,1],true,4) [2578,3340,2579,2580,2581] ⟨83,53,3,403,7,3,6,1⟩)
          .empty)))

def mtree_H5_n28 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,5],false,0) [751,752,753,754,755] ⟨47,41,2,337,4,2,3,2⟩)
          (.leaf ([0,7,4,7,7],false,2) [3163] ⟨83,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,4,7,7],true,5) [2083,2084,2085] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,7,1,6,5],false,1) [2991] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,4],false,0) [2136,2137,2138,2139,2140] ⟨72,52,2,356,4,0,3,1⟩)
          (.leaf ([6,2,4,5,7],true,5) [2036] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,6,5,7],false,4) [2187] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,1],false,0) [1441,1442,1443,1444,1445,1446] ⟨59,41,3,403,5,3,3,4⟩)
          (.leaf ([0,7,1,5,7],true,5) [2970,2971] ⟨90,65,5,591,8,3,6,0⟩))
        (.br (.leaf ([7,1,4,5],true,5) [2914,2915,2916] ⟨75,54,5,555,5,3,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,7],true,0) [2561,2562,2563] ⟨83,55,5,517,9,5,6,1⟩)
          (.leaf ([0,1,7,5,7],true,0) [2286] ⟨62,47,5,498,11,7,10,2⟩))
        (.br (.leaf ([0,2,7,7,5],true,5) [2359,2360,2361] ⟨91,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n29 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7],true,5) [232,233,234,235] ⟨36,30,4,384,5,2,3,6⟩)
          (.leaf ([0,5,4,0,7],true,1) [2078] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,5,0,6],true,1) [2120,2121] ⟨91,66,5,591,8,2,8,1⟩)
          (.leaf ([0,0,4,2,5],false,1) [2640] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,4],true,3) [1730] ⟨52,45,3,441,1,4,0,3⟩)
          (.leaf ([0,2,6,7,7],true,0) [2498,2499] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,5,7],false,4) [1949] ⟨51,36,3,259,4,7,0,5⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,5],true,4) [1030] ⟨56,48,3,379,4,7,2,3⟩)
          (.leaf ([0,7,7,5,6],false,3) [2280] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([5,7,7,7],false,2) [2393] ⟨83,60,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,4],false,0) [2351,2352,2353,2354,2355,2356] ⟨72,52,2,356,4,0,3,1⟩)
          (.leaf ([0,7,1,7,6],true,4) [3039,3040,3041] ⟨91,53,5,591,8,4,6,0⟩))
        (.br
          (.leaf ([7,7,5,6],false,0) [2560,2282,3315,2283,2284,2285] ⟨86,52,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n30 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,0,4,2],false,0) [2714,3131,2026,2027] ⟨75,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([5,2,7,4],true,5) [1980,1981,1982] ⟨86,65,5,552,6,2,6,3⟩)
          (.leaf ([0,7,2,6,5],false,2) [3098] ⟨131,96,8,880,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,6],true,5) [2071] ⟨80,60,3,441,1,4,0,1⟩)
          (.leaf ([0,6,4,7,5],true,4) [2059] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,5,7,6],false,1) [3189] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,7],true,5) [1368] ⟨83,60,5,529,10,4,9,2⟩)
          (.leaf ([0,6,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,7,5,6],true,3) [2884,2885,2886] ⟨86,65,5,591,6,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,6],false,2) [2528] ⟨83,44,5,529,10,6,9,1⟩)
          (.leaf ([0,0,6,7,1],true,3) [2199,2200] ⟨91,59,3,391,6,4,6,0⟩))
        (.br
          (.leaf ([0,2,7,1,4],false,0) [2509,2511,2512,2513] ⟨86,42,0,156,2,2,3,0⟩)
          .empty)))

def mtree_H5_n31 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,4],true,4) [444,445,446,447] ⟨43,30,4,431,5,2,3,6⟩)
          (.leaf ([0,6,4,5,7],false,0) [2407,2041,2042] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,7,4],false,3) [2350] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,4],false,0) [1936,1937,1938,1939] ⟨72,52,2,356,4,0,5,1⟩)
          (.leaf ([4,0,1,7,7],true,3) [3050] ⟨76,59,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,4,6,7],true,0) [2411,3144,2412] ⟨91,58,5,591,9,5,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,6],true,5) [1198] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,4,7,1,7],false,5) [2681] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,5,4,7],true,0) [2824,2440] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,6,7],true,0) [2447,2448] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,1,4,7,5],false,0) [2063,2065,2066,2067] ⟨87,49,2,356,4,0,3,0⟩))
        (.br
          (.leaf ([0,2,4,5,6],false,0) [2403,2033,2034] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n32 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,5,7,7],false,0) [2468,3198,2158,2159,2160] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,6,7,7],true,0) [2497,2498,2499] ⟨50,46,5,591,9,5,6,2⟩)
          (.leaf ([0,7,5,7,6],false,1) [2144] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,4],true,4) [2201,2202,2203] ⟨86,65,5,552,6,2,6,2⟩)
          (.leaf ([0,0,5,6,4],true,3) [2662] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,7,2,5],false,2) [3249] ⟨83,60,5,529,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],true,3) [1542,1543,1544,1545] ⟨38,29,4,492,8,2,6,3⟩)
          (.leaf ([0,7,4,7,1],true,5) [3149,2419,2420] ⟨91,64,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,1,6,4],false,1) [2982] ⟨83,60,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,5],false,2) [2362] ⟨78,59,5,529,10,4,9,1⟩)
          (.leaf ([0,1,7,7,6],false,0) [2375,2377,2378,2379,2380] ⟨71,48,2,383,4,1,3,0⟩))
        (.br (.leaf ([0,4,5,7,7],true,5) [2153,2154] ⟨90,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n33 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n17 mtree_H5_n18)
        (.br mtree_H5_n19 mtree_H5_n20))
      (.br
        (.br mtree_H5_n21 mtree_H5_n22)
        (.br mtree_H5_n23 mtree_H5_n24)))
    (.br
      (.br
        (.br mtree_H5_n25 mtree_H5_n26)
        (.br mtree_H5_n27 mtree_H5_n28))
      (.br
        (.br mtree_H5_n29 mtree_H5_n30)
        (.br mtree_H5_n31 mtree_H5_n32)))

def mtree_H5_n34 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,5) [25,26,27,28,29] ⟨3,0,2,228,1,2,0,11⟩)
          (.leaf ([0,4,6,7,5],false,0) [2495,2214,2215,2216] ⟨91,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([2,7,7,7],false,0) [2604,2396,2397,2398,2399,2400] ⟨76,60,2,430,2,0,3,1⟩)
          (.leaf ([0,2,4,6,5],false,1) [2045] ⟨115,84,11,1031,26,14,19,3⟩)))
      (.br
        (.br
          (.leaf ([7,2,5],true,4) [1582] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([2,7,5,0,7],true,1) [2148] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,1,6,7],false,4) [3005] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,4],true,5) [875,876,877] ⟨59,42,4,332,6,2,6,4⟩)
          (.leaf ([1,7,6,5,7],true,0) [2478] ⟨59,42,5,585,11,7,9,4⟩))
        (.br
          (.leaf ([5,7,1,6],false,2) [2528] ⟨83,44,5,529,10,6,9,1⟩)
          (.leaf ([0,7,6,7,1],false,1) [2489] ⟨75,41,5,591,11,7,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,7,0,4],true,1) [2230,2231,2232] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([6,4,7,7,5],true,5) [2358] ⟨75,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,1,4],true,4) [2502,3281,2503,2504] ⟨83,59,5,591,8,4,6,1⟩)
          .empty)))

def mtree_H5_n35 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,7],false,2) [481] ⟨19,12,3,352,1,4,0,9⟩)
          (.leaf ([0,6,5,4,7],true,5) [2825] ⟨36,33,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,6,7],true,4) [2317,2318,2319] ⟨70,53,5,591,6,2,6,2⟩)
          (.leaf ([0,6,4,7,7],true,4) [2081,2082] ⟨89,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,4],false,0) [1956,1957,1958,1959] ⟨28,27,2,430,4,2,3,4⟩)
          (.leaf ([4,0,7,6,7],true,3) [3329] ⟨123,90,9,917,22,12,16,2⟩))
        (.br (.leaf ([7,4,7,5],false,1) [3153] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,6],false,0) [1225,1226,1227,1228,1229] ⟨67,48,2,430,2,0,3,3⟩)
          (.leaf ([0,5,0,4,2],true,4) [2713] ⟨48,42,4,394,8,7,5,4⟩))
        (.br (.leaf ([6,5,7,4],true,5) [2831] ⟨67,48,5,471,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,6],true,5) [2461] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,5,4,6],false,1) [2097] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,2,4,7,1],true,4) [2416,2417] ⟨89,64,3,403,7,3,6,0⟩) .empty)))

def mtree_H5_n36 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,6],true,4) [277,278,279,280] ⟨39,38,5,529,6,2,6,3⟩)
          (.leaf ([1,5,6,4,7],true,0) [2472] ⟨50,46,5,591,11,7,10,2⟩))
        (.br
          (.leaf ([4,5,7,6],false,0) [2462,2144,2145,2146,2147] ⟨71,60,2,430,2,0,3,1⟩)
          (.leaf ([0,4,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],true,3) [1762,1763,1764,1765] ⟨73,58,5,567,6,2,6,3⟩)
          (.leaf ([0,2,7,0,4],true,1) [2547] ⟨81,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,2,6,7],true,0) [2614,3102,2615] ⟨72,54,5,544,9,5,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,7],false,0) [1060,1061,1062,1063,1064] ⟨75,49,2,356,2,0,4,4⟩)
          (.leaf ([0,7,7,6,5],false,0) [2568,3327,2310,2311,2312] ⟨47,44,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([6,2,4,7],false,0) [2699,2780,1932,1933] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,7,7],true,5) [2389,2390,2391,2392] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,7,5,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,7,6,4],false,2) [2300] ⟨131,96,7,803,18,10,13,1⟩) .empty)))

def mtree_H5_n37 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,4],true,5) [705,706,707] ⟨59,42,4,332,5,4,3,4⟩)
          (.leaf ([0,7,4,6,5],false,2) [3140] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([5,0,4,2],true,4) [2713] ⟨48,42,4,394,8,7,5,4⟩)
          (.leaf ([0,7,2,7,5],true,5) [3114,1990,1991] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,7],true,0) [2100] ⟨67,48,5,471,9,7,6,3⟩)
          (.leaf ([0,7,1,6,5],true,4) [2988] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,4,5],true,5) [2164] ⟨67,48,3,317,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,7],false,3) [1392] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([2,6,7,0,7],true,1) [2905] ⟨59,42,5,591,11,7,8,4⟩))
        (.br (.leaf ([6,7,7,1],false,2) [2586] ⟨83,60,4,430,11,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,5],false,0) [2549,2239,2240,2241,2242] ⟨81,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,4,5],false,1) [2239] ⟨82,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,7,0,5],true,1) [2558] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n38 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],false,0) [155,156,157,158,159,160] ⟨28,23,0,168,2,0,3,7⟩)
          (.leaf ([0,4,7,7,6],false,3) [2692] ⟨115,84,9,855,26,14,19,3⟩))
        (.br
          (.leaf ([4,2,7,7],true,0) [2632,2633,2634] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,2,7,1,7],true,4) [2535,2536] ⟨91,58,5,572,8,4,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],false,3) [1675] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([2,7,7,0,6],true,1) [2313] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([7,2,4,7],true,0) [2696,3079,2697] ⟨83,58,5,517,9,5,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,4],true,3) [960] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,7,1,4],false,3) [2508] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([5,0,7,2],true,4) [2765] ⟨67,48,4,394,7,7,5,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,4],false,2) [2300] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,6,2,5,7],false,0) [2610,1952,1953] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,7,4,6],false,2) [2247] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n39 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,4],false,0) [625,626,627,628,629] ⟨72,52,1,257,4,0,4,4⟩)
          (.leaf ([1,6,7,5,7],true,0) [2887] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([5,2,4,6],false,0) [2695,1921,1922,1923] ⟨61,60,2,430,2,0,5,1⟩)
          (.leaf ([0,7,2,4,6],true,5) [1919] ⟨73,54,3,441,3,6,1,2⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,6],false,0) [2031,2032,2033,2034] ⟨91,48,2,383,4,1,3,1⟩)
          (.leaf ([0,5,2,4,7],true,0) [2697] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,5,6,4],false,1) [3175] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,6],true,5) [1309] ⟨80,60,3,441,1,4,0,2⟩)
          (.leaf ([0,5,7,7,7],true,0) [2600,2601,2602] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,7,1,7],false,2) [2540] ⟨83,60,5,529,11,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,4],false,0) [2493,2206,2207,2208,2209] ⟨54,41,2,430,2,0,3,2⟩)
          (.leaf ([0,1,6,4,5],false,1) [2166] ⟨99,72,12,984,34,18,25,5⟩))
        (.br (.leaf ([1,2,6,4,7],true,0) [2472] ⟨50,46,5,591,11,7,10,2⟩) .empty)))

def mtree_H5_n40 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,4],true,3) [384] ⟨32,30,3,259,1,4,0,7⟩)
          (.leaf ([0,5,0,7,2],true,5) [2331,2332] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([4,7,1,5],true,5) [2515,2516,2517] ⟨75,54,5,545,5,4,3,2⟩)
          (.leaf ([0,0,5,2,6],false,1) [2731] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],true,3) [1885,1886,1887,1888,1889] ⟨38,29,5,567,6,2,6,3⟩)
          (.leaf ([0,4,2,7,7],false,0) [2635,2017,2018,2019] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,0,4,2],false,1) [3130] ⟨83,60,5,591,10,4,10,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,5],true,4) [1138] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,4,5,7,1],true,5) [2453,2454] ⟨91,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([6,4,5,7],true,0) [2809,2405] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,0,7],true,1) [2430] ⟨81,60,5,591,10,4,9,1⟩)
          (.leaf ([0,1,4,5,6],false,0) [2031,2033,2034] ⟨91,48,2,383,4,1,3,0⟩))
        (.br (.leaf ([7,7,7,5],false,1) [3349] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n41 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,5],true,3) [787,788,789,790] ⟨67,48,5,591,8,2,6,3⟩)
          (.leaf ([0,7,0,5,2],true,5) [3172,2110] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([0,5,2,7],false,4) [2739] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,7,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,5],true,5) [2164] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([6,2,5,7,7],true,5) [2152] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,6,7,4],false,1) [3221] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,7],true,4) [1482,1483,1484,1485] ⟨75,54,4,456,5,2,3,2⟩)
          (.leaf ([0,7,1,6,7],false,5) [3005] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,1,4,7],false,4) [2941] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,5],false,2) [2307] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,7,6,7],true,0) [2316] ⟨75,58,4,418,11,5,9,1⟩))
        (.br (.leaf ([0,0,4,2,5],true,5) [2638] ⟨80,66,5,591,6,2,8,0⟩) .empty)))

def mtree_H5_n42 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,1) [96,97,98,99] ⟨19,12,5,523,8,2,8,9⟩)
          (.leaf ([0,4,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,2,6,7],true,0) [2614,2615] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,2,5,7,6],false,1) [2144] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,0,4],true,1) [1634,1635,1636,1637] ⟨64,54,5,591,8,2,8,6⟩)
          (.leaf ([0,7,7,1,5],false,3) [2518] ⟨83,60,5,529,11,4,9,1⟩))
        (.br (.leaf ([7,1,7,7],true,0) [3056] ⟨83,53,3,329,10,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,4],false,0) [912,913,914,915,916] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,7,6,7,7],false,2) [3231] ⟨83,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,4,7],true,5) [2257,2258,2259] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,7,7,5,6],false,1) [2282] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,4],true,5) [2267,2268,2269] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([6,5,0,7,2],true,5) [2330] ⟨67,48,5,493,7,7,5,3⟩))
        (.br (.leaf ([7,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n43 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,5],true,5) [556,557,558,559,560] ⟨39,38,5,529,5,2,3,3⟩)
          (.leaf ([0,0,6,2,7],false,5) [2858] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([4,7,7,5],false,0) [2595,2364,2365,2366,2367,2368] ⟨78,59,2,430,2,0,3,1⟩)
          (.leaf ([0,6,7,4,5],false,1) [2876] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,5],false,0) [1992,1993,1994,1995,1996] ⟨78,49,2,356,4,0,5,1⟩)
          (.leaf ([0,2,7,5,4],true,5) [2268,2269] ⟨86,65,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,5,4,6],true,5) [2095] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,7],true,0) [1264,1265,1266] ⟨67,48,5,471,9,5,6,3⟩)
          (.leaf ([0,5,7,1,6],true,5) [2678] ⟨80,51,3,441,1,6,0,1⟩))
        (.br (.leaf ([0,6,2,7],true,4) [2855,2856] ⟨91,66,5,591,6,2,8,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,4,7],false,0) [2475,2175,2176,2177] ⟨50,49,2,430,2,0,3,2⟩)
          (.leaf ([0,1,5,6,7],false,5) [2124] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,0,0,5,2],true,3) [2444] ⟨91,66,5,591,6,2,7,0⟩) .empty)))

def mtree_H5_n44 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,5],true,5) [330,331,332,333] ⟨54,41,3,317,5,2,3,3⟩)
          (.leaf ([0,0,7,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,0,6,2],false,0) [2670,2195,2196,2197] ⟨75,54,2,430,4,0,5,2⟩)
          (.leaf ([0,4,7,6,7],true,4) [2318,2319] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,7,4],true,4) [1820,1821,1822,1823,1824] ⟨46,35,4,456,5,2,3,3⟩)
          (.leaf ([0,4,2,6,5],false,0) [2612,1963,1964] ⟨70,53,2,430,2,0,3,0⟩))
        (.br (.leaf ([7,2,7,5],false,1) [3115] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,5],true,3) [1099] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,7,7,5],false,0) [2595,3350,2365,2366,2367,2368] ⟨81,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([6,2,7,4],false,0) [2707,2794,1985,1986,1987] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,6,5],false,0) [2409,2045,2046,2047] ⟨91,60,2,430,2,0,3,3⟩)
          (.leaf ([6,7,7,5,7],true,5) [2287] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,0,7,2],true,4) [2327,3336,2328,2329] ⟨72,60,5,591,6,2,6,1⟩)
          .empty)))

def mtree_H5_n45 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,4],false,0) [742,743,744,745,746] ⟨28,27,1,257,4,0,3,4⟩)
          (.leaf ([0,0,4,7,7],true,3) [3158] ⟨75,54,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([5,4,7,6],false,0) [2429,2073,2074,2075,2076] ⟨61,60,2,430,2,0,3,1⟩)
          (.leaf ([0,7,1,4,7],false,1) [2943] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,7],false,0) [2125,2126,2127,2128] ⟨69,40,2,430,4,2,3,2⟩)
          (.leaf ([0,7,7,6,5],true,4) [2306] ⟨52,45,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,5,7],true,0) [2478,3211,2479] ⟨59,42,5,585,9,5,6,4⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,6,2],false,0) [1427,1428,1429,1430,1431] ⟨69,40,2,430,4,0,5,3⟩)
          (.leaf ([0,7,1,5,6],false,2) [2960] ⟨75,54,5,544,11,6,10,2⟩))
        (.br (.leaf ([6,7,7,7],false,4) [2394] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,7,5,6],false,1) [2282] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,2,7,6,7],false,5) [2573] ⟨42,43,3,441,4,7,2,3⟩) .empty)))

def mtree_H5_n46 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6],false,0) [218,219,220,221,222,223] ⟨61,29,0,168,3,1,3,4⟩)
          (.leaf ([0,5,4,7,1],true,4) [2717] ⟨75,54,4,456,5,6,3,2⟩))
        (.br
          (.leaf ([4,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,7,7,5],false,1) [2364] ⟨78,59,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],true,5) [1718,1719,1720,1721] ⟨62,47,5,520,5,2,3,2⟩)
          (.leaf ([0,2,6,5,7],true,0) [2479] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,5,7],true,0) [2608,3091,2609] ⟨83,55,5,517,9,5,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,7],true,5) [1018,1019,1020,1021] ⟨58,55,5,591,6,2,6,3⟩)
          (.leaf ([0,7,7,4,7],false,0) [2556,3309,2264,2265,2266] ⟨91,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([5,7,0,7],true,1) [2381,2382,2383] ⟨83,60,5,591,8,2,8,1⟩) .empty))
      (.br
        (.br
          (.leaf ([0,7,7,1],true,3) [2338,2339,2340,2341] ⟨83,59,3,391,6,4,6,1⟩)
          (.leaf ([0,7,1,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n47 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,7,7,7],false,5) [2394] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,2,7,1],true,4) [2705] ⟨67,48,4,456,7,7,5,3⟩)
          (.leaf ([0,7,2,5,7],false,2) [3093] ⟨62,47,5,520,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,5],true,4) [2059] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,2,7,7],true,0) [2633,2634] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,5,7,4],false,1) [3187] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,5],false,0) [1354,1355,1356,1357,1358] ⟨54,33,2,430,2,0,3,3⟩)
          (.leaf ([0,6,7,1,5],true,5) [2866] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([6,7,5,4],true,5) [2881] ⟨59,42,4,332,11,7,9,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,5],false,2) [2518] ⟨83,60,5,529,11,4,9,1⟩)
          (.leaf ([0,1,0,6,2],false,1) [2195] ⟨75,54,5,591,11,6,10,2⟩))
        (.br (.leaf ([0,2,6,7,7],false,5) [2500] ⟨51,36,3,441,4,7,0,5⟩) .empty)))

def mtree_H5_n48 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,2],true,4) [433,434,435,436] ⟨43,30,4,384,6,2,5,6⟩)
          (.leaf ([0,0,4,5,6],true,3) [2808] ⟨75,54,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([4,7,5,6],true,5) [2279] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,4,7],false,1) [2263] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,7],false,4) [1929] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,1,0,5],true,1) [2957,2958] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,6,5],false,1) [3140] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,4],true,5) [1186,1187,1188] ⟨43,30,5,471,6,2,4,6⟩)
          (.leaf ([0,4,7,1,6],false,0) [2529,2531,2532,2533] ⟨88,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([6,4,7,7],false,4) [2086] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,6,4],true,4) [2115] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,4,6,7],false,0) [2054,2056,2057] ⟨69,40,2,430,4,2,3,0⟩))
        (.br
          (.leaf ([7,7,7,7],false,0) [2604,2396,3363,2397,2398,2399,2400] ⟨76,60,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n49 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,7,5,7,7],true,0) [2464] ⟨76,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([5,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,5,7,4],true,5) [3186,2134,2135] ⟨86,65,5,552,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,0,6,2],true,4) [2192,2193] ⟨75,54,5,591,6,2,6,2⟩)
          (.leaf ([6,0,4,2,5],true,5) [2637] ⟨43,30,5,373,8,7,3,6⟩))
        (.br (.leaf ([0,7,2,4],false,2) [3239] ⟨131,96,7,803,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,6],true,5) [1534] ⟨80,51,3,441,1,6,0,2⟩)
          (.leaf ([2,7,4,0,5],true,1) [2028] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,1,5,7],false,4) [2973] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,4],false,2) [2350] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,7,7,5],false,0) [2363,2365,2366,2367,2368] ⟨81,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,4,5,7,6],true,5) [2142] ⟨80,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n50 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n34 mtree_H5_n35)
        (.br mtree_H5_n36 mtree_H5_n37))
      (.br
        (.br mtree_H5_n38 mtree_H5_n39)
        (.br mtree_H5_n40 mtree_H5_n41)))
    (.br
      (.br
        (.br mtree_H5_n42 mtree_H5_n43)
        (.br mtree_H5_n44 mtree_H5_n45))
      (.br
        (.br mtree_H5_n46 mtree_H5_n47)
        (.br mtree_H5_n48 mtree_H5_n49)))

def mtree_H5_n51 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],true,4) [63,64,65,66] ⟨16,18,3,135,6,2,5,8⟩)
          (.leaf ([0,4,7,5,6],true,5) [2279] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,2,5,7],true,5) [1947,1948] ⟨90,66,5,591,6,2,6,3⟩)
          (.leaf ([0,2,5,4,6],false,1) [2097] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,6],false,0) [1604,1605,1606,1607,1608,1609] ⟨62,47,2,383,2,0,4,3⟩)
          (.leaf ([0,7,6,7,1],false,0) [2488,3219,2490,2491,2492] ⟨83,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([7,1,7,5],false,1) [3031] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,7],true,3) [896,897,898] ⟨67,48,5,591,6,2,6,3⟩)
          (.leaf ([0,7,6,7,1],true,4) [3217,2485,2486] ⟨83,64,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([5,7,0,4],true,1) [2230,2231,2232] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,7,7,1,5],false,1) [2520] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,6],false,0) [2248,2249,2250,2251,2252] ⟨88,66,5,591,5,2,3,1⟩)
          (.leaf ([6,0,5,2,7],true,5) [2737] ⟨49,40,5,555,7,7,4,3⟩))
        (.br (.leaf ([7,7,1,5],false,2) [2518] ⟨83,60,5,529,11,4,9,1⟩) .empty)))

def mtree_H5_n52 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,2],true,5) [520,521,522,523,524] ⟨39,30,5,384,6,2,5,6⟩)
          (.leaf ([1,6,5,7,7],true,0) [2837] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,7,1],true,4) [2578,2579,2580,2581] ⟨83,53,3,403,7,3,6,1⟩)
          (.leaf ([0,6,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,7],false,4) [1969] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,2,6,4,5],true,4) [2470] ⟨51,36,3,441,4,7,0,5⟩))
        (.br
          (.leaf ([7,4,7,7],true,0) [2431,3160,2432,2433] ⟨76,55,5,517,9,5,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,5,2,4],false,0) [2724,2726,2727] ⟨91,60,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([6,5,7,7],false,0) [2468,2839,2158,2159,2160] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,0,4],true,1) [2469] ⟨81,60,5,591,10,4,9,1⟩)
          (.leaf ([0,1,0,5,2],true,5) [2110] ⟨91,66,5,591,6,2,7,0⟩))
        (.br (.leaf ([0,2,4,7,7],false,5) [2434] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n53 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,7],false,0) [305,306,307,308,309,310] ⟨30,23,1,257,2,0,4,4⟩)
          (.leaf ([0,5,6,0,7],true,1) [2218] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,6,0,5],true,1) [2183,2184] ⟨67,48,5,591,8,2,8,3⟩)
          (.leaf ([0,4,7,1,5],false,1) [2520] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([0,7,2],true,5) [1786,1787,1788,1789] ⟨58,48,5,493,6,2,5,3⟩)
          (.leaf ([0,4,2,0,5],true,1) [2606] ⟨64,54,5,529,11,6,10,2⟩))
        (.br (.leaf ([7,2,7,1],false,1) [3108] ⟨83,52,5,587,11,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,6],true,5) [1080] ⟨83,60,3,441,1,4,0,2⟩)
          (.leaf ([0,7,7,6,7],false,0) [2574,3335,2324,2325,2326] ⟨69,59,2,430,2,0,3,0⟩))
        (.br (.leaf ([6,2,5,7],true,5) [2787] ⟨62,47,5,520,11,6,10,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,5,6],false,0) [2403,2032,2033,2034] ⟨91,60,2,430,2,0,3,1⟩)
          (.leaf ([6,0,7,2,7],true,5) [3271] ⟨49,40,5,555,7,7,4,3⟩))
        (.br (.leaf ([0,7,6,7],true,3) [3329,3330,3331] ⟨91,66,5,591,6,2,6,2⟩) .empty)))

def mtree_H5_n54 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,7],true,3) [726,727,728] ⟨67,48,5,591,8,2,6,3⟩)
          (.leaf ([0,7,4,6,7],false,0) [2414,3147,2056,2057] ⟨69,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,4,6,7],false,4) [2053] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,2,7,7],true,0) [3123,2633,2634] ⟨91,66,5,591,9,5,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,4],true,4) [2115] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,6,7,5],true,4) [2210] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,4,7],false,4) [2173] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,7],true,3) [1411,1412,1413] ⟨59,42,5,585,6,2,6,4⟩)
          (.leaf ([0,0,1,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([6,7,7,5],false,2) [2362] ⟨78,59,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,7],false,2) [2260] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,1,7,4,7],true,0) [2253] ⟨81,58,4,418,11,5,9,1⟩))
        (.br
          (.leaf ([0,2,7,5,7],false,0) [2565,2294,2295,2296] ⟨86,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n55 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4],false,0) [188,189,190,191,192,193] ⟨54,41,0,156,2,2,3,4⟩)
          (.leaf ([0,5,0,4,2],true,5) [2023] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([0,4,2,6],true,4) [2643,2644] ⟨89,66,5,591,6,2,6,1⟩)
          (.leaf ([0,2,7,5,7],false,1) [2293] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,6],true,3) [1698,1699,1700,1701] ⟨47,44,5,591,6,2,6,2⟩)
          (.leaf ([0,7,7,7,7],true,0) [3359,2600,2601,2602] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,5,4],false,1) [3085] ⟨59,42,4,332,11,7,9,4⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,6],true,3) [990,991,992,993] ⟨47,36,5,446,6,2,6,5⟩)
          (.leaf ([0,7,7,4,6],false,3) [2247] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([5,7,7,4],true,5) [2346,2347,2348,2349] ⟨75,54,5,552,5,2,3,2⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,6,7],true,4) [2317,2318,2319] ⟨70,53,5,591,6,2,6,2⟩)
          (.leaf ([0,6,2,7,7],true,5) [2802] ⟨58,55,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,7,4,7],false,4) [2261] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n56 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,6],false,0) [649,650,651,652,653] ⟨62,47,1,257,4,0,4,3⟩)
          (.leaf ([0,6,7,7,5],true,5) [2899] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([5,2,6,4],false,0) [2701,1957,1958,1959] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,7,2,4,7],false,0) [2699,3083,1932,1933] ⟨91,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,5],false,0) [2044,2045,2046,2047] ⟨78,36,2,424,4,2,3,3⟩)
          (.leaf ([0,5,2,6,7],false,5) [1969] ⟨73,54,3,441,3,6,1,2⟩))
        (.br (.leaf ([7,5,6,7],false,4) [2124] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,7],false,0) [1333,1334,1335,1336,1337,1338] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,6,5,4,7],true,0) [2440] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([0,7,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,7],false,4) [2500] ⟨51,36,3,441,4,7,0,5⟩)
          (.leaf ([0,1,6,0,5],true,1) [2184] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,2,6,5,7],false,0) [2481,2190,2191] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n57 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,6],false,0) [404,405,406,407,408,409] ⟨35,24,2,310,2,0,3,7⟩)
          (.leaf ([1,5,7,7,7],true,0) [2599] ⟨76,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([4,7,1,7],true,4) [2534,2535,2536] ⟨83,58,5,572,8,4,6,1⟩)
          (.leaf ([0,5,6,7,1],false,1) [2489] ⟨75,41,5,591,11,7,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,5],true,5) [1911,1912] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,6,5,0,4],true,1) [2093] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,5,7],true,0) [2404,3136,2405] ⟨83,55,5,517,9,5,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,7],true,0) [1164,1165,1166,1167] ⟨64,39,4,418,9,5,6,3⟩)
          (.leaf ([0,4,6,7,1],false,0) [2488,2490,2491,2492] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,4,7,5],true,4) [2059] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,4,6],true,5) [2437] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,4,6,5],false,1) [2045] ⟨115,84,11,1031,26,14,19,3⟩))
        (.br
          (.leaf ([0,7,7,7],true,3) [3354,3355,3356,3357] ⟨76,59,5,591,6,2,6,1⟩)
          .empty)))

def mtree_H5_n58 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,0,7],true,1) [817,818,819] ⟨59,42,5,591,8,2,8,4⟩)
          (.leaf ([0,7,5,6,7],false,5) [2124] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,6,4,7],false,0) [2475,2175,2176,2177] ⟨50,49,2,430,2,0,3,2⟩)
          (.leaf ([0,7,4,7,7],true,4) [3161,2081,2082] ⟨89,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,4],true,5) [2178] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([6,2,7,5,7],true,5) [2287] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,6,7,7],true,0) [2497,3229,2498,2499] ⟨50,46,5,591,9,5,6,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,4],false,0) [1504,1505,1506,1507,1508,1509] ⟨64,42,0,156,2,2,3,3⟩)
          (.leaf ([0,0,1,7,7],true,3) [3051,3052] ⟨91,66,5,591,8,2,6,0⟩))
        (.br (.leaf ([7,1,5,6],true,5) [2959] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,7],false,0) [2574,2323,2324,2325,2326] ⟨72,54,2,430,2,0,3,2⟩)
          (.leaf ([0,1,7,7,4],false,0) [2351,2353,2354,2355,2356] ⟨86,52,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,4,0,5,2],true,5) [2110] ⟨91,66,5,591,6,2,7,0⟩) .empty)))

def mtree_H5_n59 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,5) [127] ⟨51,36,3,259,1,4,0,5⟩)
          (.leaf ([0,4,7,6,7],false,0) [2574,2324,2325,2326] ⟨91,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,2,7,4],true,3) [2628] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,2,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,4,6],true,5) [1654] ⟨83,60,3,441,1,4,0,2⟩)
          (.leaf ([0,7,7,1,7],true,5) [3295,2538,2539] ⟨90,66,4,492,8,2,6,0⟩))
        (.br (.leaf ([7,2,4,5],true,5) [1911,3073,1912] ⟨91,66,5,591,6,2,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,7],true,4) [933,934,935] ⟨43,30,4,456,6,2,3,6⟩)
          (.leaf ([0,0,7,2,6],false,0) [3260,3262,3263,3264] ⟨88,52,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([0,7,6,5],true,3) [2761,2762,2763] ⟨78,59,5,567,6,2,6,2⟩)
          (.leaf ([0,7,7,7,4],false,3) [2350] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,7],true,0) [2286] ⟨62,47,5,498,11,7,10,2⟩)
          (.leaf ([0,6,2,4,7],true,5) [2779] ⟨62,47,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,7,4,5],true,4) [2233] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n60 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,7],true,3) [595,596,597,598,599] ⟨38,29,3,379,5,2,3,4⟩)
          (.leaf ([0,0,7,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,7,7,7],true,5) [2389,2390,2391,2392] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,6,0,7,2],false,1) [2892] ⟨41,34,5,591,11,7,7,4⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,7],false,4) [2014] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,4,6,7,5],true,4) [2210] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,5,4,7],false,4) [2104] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,1],true,5) [1282,1283,1284,1285] ⟨67,45,3,403,5,3,3,3⟩)
          (.leaf ([0,5,7,4,7],true,0) [2553,2554] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,7,1,5],true,4) [2676] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5,7],false,4) [2480] ⟨51,36,3,441,4,7,0,5⟩)
          (.leaf ([0,1,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩))
        (.br
          (.leaf ([0,2,5,7,6],false,0) [2462,2145,2146,2147] ⟨71,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n61 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,7],true,4) [355,356,357,358] ⟨67,48,3,317,5,2,3,3⟩)
          (.leaf ([0,5,7,4,7],false,0) [2556,2264,2265,2266] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,6,0,7],true,1) [2217,2218] ⟨50,49,5,591,8,2,8,2⟩)
          (.leaf ([0,4,7,7,7],false,1) [2396] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,5],false,0) [1850,1851,1852,1853,1854,1855,1856] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,4,2,7,5],true,5) [1990,1991] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,2,7,7],true,0) [2632,3123,2633,2634] ⟨76,55,5,517,9,5,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,7,7],true,5) [3361,2390,2391,2392] ⟨84,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,2,7,7],true,5) [2802] ⟨58,55,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,1],true,5) [2418,2419,2420] ⟨72,45,3,403,5,3,3,2⟩)
          (.leaf ([0,7,7,7,6],true,4) [3351,2370,2371,2372] ⟨66,61,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,7,1],false,0) [2587,2588,3343,2589,2590,2591,2592] ⟨82,60,3,403,5,3,3,1⟩)
          .empty)))

def mtree_H5_n62 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,7],true,4) [763,764,765] ⟨70,50,4,456,5,4,3,2⟩)
          (.leaf ([0,7,5,4,6],false,2) [3166] ⟨67,48,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([0,5,2,4],true,5) [2722,2723] ⟨65,48,5,555,6,2,4,3⟩)
          (.leaf ([0,7,1,7,4],false,2) [3019] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,0,7],true,1) [2148,2149] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([6,2,4,7,7],true,5) [2083] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,0,6,2],false,1) [3215] ⟨83,60,5,591,10,4,10,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,4],false,0) [1453,1454,1455,1456,1457,1458] ⟨54,33,2,430,2,0,3,4⟩)
          (.leaf ([0,7,1,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,1,4,6],true,5) [2926] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,7],false,4) [2564] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,7,5,7],false,5) [2291] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,7,7,6],false,3) [2374] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n63 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4],true,4) [244,245,246,247] ⟨83,60,5,591,6,2,8,4⟩)
          (.leaf ([0,5,4,7,7],false,0) [2435,2089,2090,2091] ⟨87,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,5,6,7],false,4) [2124] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,0,5,2],false,1) [2112] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,4],false,0) [1736,1737,1738,1739,1740,1741] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,2,7,1,6],true,5) [2527] ⟨123,90,7,829,11,12,5,2⟩))
        (.br (.leaf ([7,2,6,4],false,1) [3096] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,6],true,4) [1040,1041,1042] ⟨89,66,5,591,6,2,6,3⟩)
          (.leaf ([0,7,7,5,7],true,5) [3320,2288,2289] ⟨86,65,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,2,4,5],true,4) [1910] ⟨123,90,6,730,11,12,5,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,5],false,0) [2363,2364,2365,2366,2367,2368] ⟨78,49,2,356,4,0,3,1⟩)
          (.leaf ([6,7,4,5,7],true,5) [2036] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,5,7],true,5) [2287,3320,2288,2289] ⟨72,54,5,555,5,2,3,2⟩)
          .empty)))

def mtree_H5_n64 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,7],true,0) [691] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,4,5,6],false,0) [2403,3134,2033,2034] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩)
          (.leaf ([0,7,2,6,7],true,0) [3102,2615] ⟨91,58,5,591,9,5,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,7],true,4) [2080,2081,2082] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,6,7,5,4],true,5) [2881] ⟨59,42,4,332,11,7,9,4⟩))
        (.br
          (.leaf ([7,5,7,7],true,0) [2464,3195,2465,2466] ⟨76,55,5,517,9,5,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,7,1,7],false,0) [2542,2544,2545,2546] ⟨91,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([6,7,5,7],false,2) [2290] ⟨83,60,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,7],true,5) [2537,2538,2539] ⟨72,54,4,492,5,2,3,2⟩)
          (.leaf ([0,1,6,7,7],true,4) [2221,2222] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,7,4,6],true,5) [2550] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n65 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,5],true,4) [458] ⟨52,42,3,441,1,4,0,4⟩)
          (.leaf ([0,0,4,7,6],true,3) [2817] ⟨44,39,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([4,7,5,7],false,0) [2565,2293,2294,2295,2296] ⟨82,60,2,430,2,0,3,1⟩)
          (.leaf ([0,5,7,7,6],false,1) [2376] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,6],false,0) [1942,1943,1944,1945] ⟨61,48,2,383,4,1,5,1⟩)
          (.leaf ([4,0,5,7,7],true,3) [3191] ⟨76,59,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,4,6,7],false,4) [2053] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,7],true,4) [1210] ⟨70,53,5,529,10,4,9,2⟩)
          (.leaf ([2,4,7,0,6],true,1) [2313] ⟨131,96,9,979,18,10,13,1⟩))
        (.br
          (.leaf ([6,5,4,7],false,0) [2442,2826,2107,2108] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,6,7],false,0) [2450,2126,2127,2128] ⟨72,54,2,430,2,0,3,2⟩)
          (.leaf ([0,1,4,7,7],true,4) [2081,2082] ⟨89,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,2,4,5,7],false,0) [2407,2041,2042] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n66 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,7],true,0) [859,860,861] ⟨64,39,4,418,9,5,6,3⟩)
          (.leaf ([0,0,6,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([5,6,7,7],false,0) [2501,2226,2227,2228,2229] ⟨50,49,2,430,2,0,3,2⟩)
          (.leaf ([0,7,6,4,7],true,4) [3203,2171] ⟨83,65,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,5],true,5) [2211] ⟨78,59,5,529,10,4,9,1⟩)
          (.leaf ([6,4,7,1,5],true,5) [2515] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,7,2,6],false,2) [3259] ⟨83,60,5,529,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],false,3) [1555] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,4,7,7],true,0) [3160,2432,2433] ⟨89,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,1,6,5],false,1) [2989] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,6],false,2) [2374] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,7,7,7],true,5) [2390,2391,2392] ⟨84,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([1,4,6,5,7],true,0) [2478] ⟨59,42,5,585,11,7,9,4⟩) .empty)))

def mtree_H5_n67 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n51 mtree_H5_n52)
        (.br mtree_H5_n53 mtree_H5_n54))
      (.br
        (.br mtree_H5_n55 mtree_H5_n56)
        (.br mtree_H5_n57 mtree_H5_n58)))
    (.br
      (.br
        (.br mtree_H5_n59 mtree_H5_n60)
        (.br mtree_H5_n61 mtree_H5_n62))
      (.br
        (.br mtree_H5_n63 mtree_H5_n64)
        (.br mtree_H5_n65 mtree_H5_n66)))

def mtree_H5_n68 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,3) [15,16,17,18,19] ⟨0,6,2,0,1,2,0,10⟩)
          (.leaf ([0,4,6,7,1],true,4) [2485,2486] ⟨91,64,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([2,7,7,7],false,2) [2393] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,2,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([7,2,4],false,0) [1572,1573,1574,1575,1576,1577] ⟨72,52,2,356,2,0,4,4⟩)
          (.leaf ([0,7,5,7,1],false,2) [3184] ⟨67,48,5,471,9,7,6,3⟩))
        (.br (.leaf ([7,1,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,4],true,3) [874] ⟨32,30,3,259,4,7,0,6⟩)
          (.leaf ([0,7,6,0,5],true,1) [3208,2184] ⟨60,51,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,7,1,6],true,4) [2756] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,6,7,4],false,2) [3221] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,7],false,4) [2224] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([6,4,0,7,2],true,5) [2330] ⟨67,48,5,493,7,7,5,3⟩))
        (.br (.leaf ([0,7,2,7],false,4) [3275] ⟨75,54,3,379,3,6,2,2⟩) .empty)))

def mtree_H5_n69 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,7],true,4) [477,478,479,480] ⟨43,30,4,384,5,2,3,6⟩)
          (.leaf ([0,0,5,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,7,0,6],true,1) [2313,2314,2315] ⟨88,66,5,591,8,2,8,1⟩)
          (.leaf ([0,6,4,7,1],false,1) [2814] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,4],true,4) [1954,1955] ⟨59,42,5,431,6,2,6,4⟩)
          (.leaf ([0,7,7,0,4],true,1) [3298,2231,2232] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,7,5],true,4) [2059] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,6],true,4) [1223] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([2,4,7,0,7],true,1) [2381] ⟨83,60,5,591,10,4,10,1⟩))
        (.br
          (.leaf ([6,5,7,1],false,0) [2455,2830,2457,2458,2459] ⟨64,48,3,403,5,3,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,7,4],false,0) [2460,2137,2138,2139,2140] ⟨72,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,4,7,7],false,0) [2087,2089,2090,2091] ⟨87,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,2,4,6,7],false,5) [2413] ⟨42,43,3,441,4,7,2,3⟩) .empty)))

def mtree_H5_n70 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,5],false,0) [267,268,269,270,271,272] ⟨54,33,2,337,2,0,3,4⟩)
          (.leaf ([0,0,5,2,7],false,0) [2740,2742,2743] ⟨91,60,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([4,5,7,6],true,4) [2666] ⟨115,84,9,855,26,14,19,3⟩)
          (.leaf ([0,4,5,7,7],true,4) [2667] ⟨70,53,5,529,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,0,6],true,1) [1754,1755,1756,1757] ⟨65,48,5,591,8,2,8,3⟩)
          (.leaf ([0,2,7,1,7],false,5) [2541] ⟨75,54,3,441,3,6,2,2⟩))
        (.br (.leaf ([7,2,0,6],true,1) [1965] ⟨83,60,5,529,10,4,10,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,7],true,5) [1056,1057,1058] ⟨49,40,5,555,6,2,4,3⟩)
          (.leaf ([0,7,7,6,5],false,2) [3326] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([6,2,4,7],true,5) [2779] ⟨62,47,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,7],true,0) [2384] ⟨83,58,4,418,11,5,9,1⟩)
          (.leaf ([6,7,5,4,7],true,5) [2102] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n71 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,4],true,3) [704] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,4,5,7],false,0) [2407,3139,2041,2042] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,2,7,7],false,4) [2014] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,2,7,1],false,2) [3108] ⟨83,52,5,587,11,6,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,6],true,5) [2095] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,1,5,4],false,2) [2950] ⟨59,42,4,332,11,7,9,4⟩))
        (.br (.leaf ([7,6,0,4],true,1) [2161,3199,2162] ⟨60,51,5,591,8,2,8,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,7],true,4) [1388,1389,1390] ⟨75,54,4,456,5,2,3,2⟩)
          (.leaf ([0,6,7,7,1],false,3) [2586] ⟨83,60,4,430,11,4,9,1⟩))
        (.br
          (.leaf ([6,7,7,1],true,4) [2893,2579,2580,2581] ⟨67,48,3,403,7,3,6,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,5],true,5) [2234,2235,2236] ⟨54,41,5,555,5,2,3,2⟩)
          (.leaf ([0,1,6,7,7],false,0) [2225,2227,2228,2229] ⟨83,33,2,430,2,2,3,0⟩))
        (.br (.leaf ([0,2,7,4,7],false,5) [2555] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n72 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],true,5) [150,151,152,153] ⟨31,30,3,317,5,2,3,6⟩)
          (.leaf ([0,4,7,7,5],false,0) [2595,2365,2366,2367,2368] ⟨81,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,2,7,6],false,0) [2630,2002,2003,2004,2005] ⟨61,60,2,430,2,0,5,1⟩)
          (.leaf ([0,2,7,1,5],false,1) [2520] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],true,5) [1670,1671,1672,1673] ⟨62,47,5,555,5,2,3,2⟩)
          (.leaf ([2,7,7,0,5],true,1) [2276] ⟨83,60,5,591,10,4,10,1⟩))
        (.br
          (.leaf ([7,2,4,6],false,0) [2695,1921,3078,1922,1923] ⟨61,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,1],true,5) [950,951,952,953] ⟨58,52,3,403,7,3,6,3⟩)
          (.leaf ([0,7,7,1,4],true,5) [3282,2506,2507] ⟨91,66,4,492,8,2,6,0⟩))
        (.br
          (.leaf ([5,7,6,7],false,4) [2321] ⟨52,45,3,441,1,4,0,1⟩)
          (.leaf ([0,7,7,7,7],true,4) [3360,2386,2387,2388] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,6,4],true,4) [2297,2298,2299] ⟨59,42,5,431,6,2,6,4⟩)
          (.leaf ([0,6,2,5,7],true,5) [2787] ⟨62,47,5,520,11,6,10,2⟩))
        (.br (.leaf ([7,7,4,6],true,5) [2246] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n73 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,4],true,4) [619,620,621] ⟨83,60,5,591,8,2,8,4⟩)
          (.leaf ([0,6,7,0,5],true,1) [2277,2278] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,2,4,6],true,4) [2694] ⟨51,36,4,456,8,7,5,5⟩)
          (.leaf ([0,7,2,4,5],false,2) [3074] ⟨131,96,8,880,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,2,4,6],true,5) [1919] ⟨73,54,3,441,3,6,1,2⟩))
        (.br (.leaf ([7,5,6,4],true,4) [2115] ⟨131,96,7,803,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,6],true,3) [1304,1305,1306,1307] ⟨47,44,5,471,6,2,6,3⟩)
          (.leaf ([0,5,7,7,1],false,0) [2587,2589,2590,2591,2592] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,7,1,7],true,4) [2871,2535,2536] ⟨67,48,5,572,8,4,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,4],true,4) [2201,2202,2203] ⟨86,65,5,552,6,2,6,2⟩)
          (.leaf ([0,1,5,7,7],false,0) [2156,2158,2159,2160] ⟨91,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,2,6,4,5],true,5) [2164] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n74 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,2],true,5) [374,375,376,377] ⟨27,18,5,409,6,2,5,8⟩)
          (.leaf ([0,5,7,6,7],false,5) [2321] ⟨52,45,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,7,1,4],true,3) [2675] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,4,7,7],true,4) [2720] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([7,0,7],true,1) [1876,1877,1878,1879] ⟨59,42,5,591,8,2,8,4⟩)
          (.leaf ([0,4,2,7,7],true,5) [2012,2013] ⟨90,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,0,4,2],true,4) [2020,3128,2021] ⟨72,60,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,1],false,0) [1131,1132,1133,1134,1135,1136] ⟨64,48,3,403,5,3,3,3⟩)
          (.leaf ([2,4,5,0,6],true,1) [2120] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([6,4,0,5],true,1) [2807,2029] ⟨59,42,5,591,8,2,8,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,6],true,5) [2428] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,4,5,6],true,5) [2030] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n75 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,4],true,5) [777,778,779,780] ⟨58,54,5,552,5,4,3,2⟩)
          (.leaf ([0,7,5,4,7],false,5) [2104] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,5,2,7],true,4) [2736] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,0,4,2],false,1) [2025] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,0,4],true,1) [2161,2162] ⟨73,54,5,591,8,2,8,2⟩)
          (.leaf ([6,2,5,7,1],true,5) [2452] ⟨72,45,5,555,5,7,3,2⟩))
        (.br
          (.leaf ([7,6,7,4],true,4) [2201,3220,2202,2203] ⟨83,65,5,552,6,2,6,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,7],true,0) [1474,1475,1476,1477] ⟨50,42,4,418,9,5,6,4⟩)
          (.leaf ([0,7,1,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,1,4,7],true,5) [2937,2938,2939] ⟨72,54,5,555,5,3,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,5],true,4) [2567] ⟨59,42,3,441,4,7,2,4⟩)
          (.leaf ([0,1,7,0,6],true,1) [2314,2315] ⟨88,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([0,2,7,7,7],false,5) [2603] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n76 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],true,5) [86,87,88,89] ⟨43,30,4,332,5,2,3,6⟩)
          (.leaf ([0,4,7,5,7],false,5) [2291] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,2,6,5],false,0) [2612,1962,1963,1964] ⟨70,53,2,430,2,0,3,2⟩)
          (.leaf ([0,2,5,7,4],false,0) [2460,2138,2139,2140] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],false,3) [1627] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,7,7,1,5],true,5) [3285,2516,2517] ⟨91,59,5,545,6,4,6,0⟩))
        (.br (.leaf ([0,1,7,7],true,3) [3050,3051,3052] ⟨76,59,5,591,8,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,4],true,4) [909,910,911] ⟨43,30,4,431,6,2,3,6⟩)
          (.leaf ([1,7,6,7,7],true,0) [2497] ⟨50,46,5,591,11,7,10,2⟩))
        (.br
          (.leaf ([5,7,4,7],true,0) [2552,2553,2554] ⟨83,58,5,517,9,5,6,1⟩)
          (.leaf ([0,7,7,4,7],true,4) [3306,2255,2256] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,7],false,0) [2262,2263,2264,2265,2266] ⟨82,49,2,356,4,0,3,1⟩)
          (.leaf ([0,5,7,6,4],false,3) [2300] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([7,7,1,6],false,0) [2529,2530,3290,2531,2532,2533] ⟨88,47,0,168,3,1,3,1⟩)
          .empty)))

def mtree_H5_n77 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,5],true,3) [550,551,552,553,554] ⟨51,36,3,379,5,2,3,5⟩)
          (.leaf ([1,0,6,2,7],true,0) [2853] ⟨50,46,5,591,11,7,10,2⟩))
        (.br
          (.leaf ([4,7,7,5],true,5) [2358,2359,2360,2361] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,6,7,1,7],true,4) [2535,2536] ⟨91,58,5,572,8,4,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,5],true,4) [1988] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([0,2,7,4,5],true,4) [2548] ⟨75,54,3,441,3,6,2,2⟩))
        (.br (.leaf ([7,5,0,4],true,1) [2092,3165,2093] ⟨83,60,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,4],false,0) [1256,1257,1258,1259,1260] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,5,6,7,7],true,0) [2498,2499] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([0,6,2,5],false,0) [2849,2850,2851,2852] ⟨54,41,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩)
          (.leaf ([0,1,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,2,5,4,7],false,5) [2441] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n78 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,1,4],false,3) [2508] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([4,0,6,2],true,4) [2192,2193] ⟨75,54,5,591,6,2,6,2⟩)
          (.leaf ([0,4,7,5,7],false,1) [2293] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,1],false,0) [1812,1813,1814,1815,1816,1817,1818] ⟨64,48,3,403,5,3,3,3⟩)
          (.leaf ([0,4,2,5,7],false,0) [2610,1952,1953] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,2,7,5],true,4) [1988] ⟨123,90,6,730,11,12,5,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,7],false,3) [1093] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,7,7,5],false,2) [3349] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([6,2,7,4],true,4) [2792,1978,1979] ⟨67,48,5,552,6,2,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,6,5],true,4) [2408] ⟨59,42,3,441,4,7,2,4⟩)
          (.leaf ([6,7,7,4,7],true,5) [2257] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,6,7],false,4) [2321] ⟨52,45,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n79 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,4],true,4) [739,740,741] ⟨59,42,4,431,5,4,3,4⟩)
          (.leaf ([0,7,4,7,6],false,2) [3156] ⟨83,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,4,7,6],true,4) [2719] ⟨44,39,4,456,5,6,3,2⟩)
          (.leaf ([0,7,1,4,6],false,1) [2929] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,5,4],false,3) [2270] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([7,6,0,5],true,1) [2183,3208,2184] ⟨60,48,5,591,8,2,8,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,6,2],true,4) [1424,1425,1426] ⟨67,48,4,394,6,2,5,3⟩)
          (.leaf ([2,7,1,0,5],true,1) [2956] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([6,7,7,7],true,5) [2908] ⟨58,55,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,4],false,0) [2557,2272,2273,2274,2275] ⟨72,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,0,5],true,1) [2277,2278] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([0,2,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n80 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6],true,4) [213,214,215,216] ⟨39,36,4,456,5,4,3,5⟩)
          (.leaf ([0,5,4,6,7],false,5) [2053] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,4,2,7],false,4) [2656] ⟨56,48,3,379,4,7,2,3⟩)
          (.leaf ([0,2,7,7,4],false,0) [2593,2353,2354,2355,2356] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],true,3) [1714,1715,1716,1717] ⟨67,48,5,591,6,2,6,3⟩)
          (.leaf ([0,2,5,7,7],true,0) [2465,2466] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,2,5,6],false,0) [2607,1943,3088,1944,1945] ⟨61,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,7],true,3) [1010,1011,1012,1013] ⟨38,29,5,567,6,2,6,3⟩)
          (.leaf ([0,7,7,4,7],false,3) [2260] ⟨67,48,3,317,9,7,6,3⟩))
        (.br (.leaf ([5,7,7,6],false,2) [2374] ⟨83,60,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,0,7,2],true,5) [2330,2331,2332] ⟨67,48,5,493,6,2,5,3⟩)
          (.leaf ([0,7,1,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,7,5,4],false,0) [2557,2272,3312,2273,2274,2275] ⟨72,60,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n81 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,7],false,0) [665,666,667,668,669] ⟨75,52,1,257,4,0,4,4⟩)
          (.leaf ([0,6,7,7,7],true,5) [2908] ⟨58,55,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,2,6,7],false,4) [1969] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,2,5,7],true,0) [3091,2609] ⟨91,66,5,591,9,5,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,7],false,0) [2054,2055,2056,2057] ⟨69,40,2,430,4,2,3,3⟩)
          (.leaf ([0,5,2,7,6],false,0) [2630,2003,2004,2005] ⟨61,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,5,7,4],true,4) [2132] ⟨131,96,7,803,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,5],true,4) [1352] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,0,6,2,4],true,5) [2842] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([6,7,4,7],false,0) [2556,2880,2264,2265,2266] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,1,5],true,4) [2514] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,6,5,7],false,0) [2188,2190,2191] ⟨83,33,2,430,2,2,3,0⟩))
        (.br (.leaf ([1,2,6,7,7],true,0) [2497] ⟨50,46,5,591,11,7,10,2⟩) .empty)))

def mtree_H5_n82 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,7],false,0) [423,424,425,426,427,428] ⟨28,27,2,310,2,0,3,4⟩)
          (.leaf ([0,6,0,4,2],false,0) [2714,2026,2027] ⟨75,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([4,7,0,5],true,1) [2276,2277,2278] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,5,7,4,6],false,1) [2249] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,7],true,4) [1925,1926] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([4,0,7,7,6],true,3) [2901] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([7,4,6,5],true,4) [2043] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,4],true,3) [1184] ⟨123,90,5,653,11,12,5,2⟩)
          (.leaf ([0,4,7,1,6],true,5) [2678] ⟨80,51,3,441,1,6,0,1⟩))
        (.br (.leaf ([6,4,7,7],true,4) [2820,2081,2082] ⟨67,48,5,591,6,2,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,4,7],false,0) [2442,2106,2107,2108] ⟨82,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,4,6,7],false,1) [2055] ⟨115,84,11,1031,26,14,19,3⟩))
        (.br (.leaf ([7,7,7,7],false,2) [2393] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n83 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,7],false,0) [834,835,836,837,838,839] ⟨64,48,1,257,4,0,3,3⟩)
          (.leaf ([0,0,5,7,7],true,3) [3192,3193] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,6,7,1],false,0) [2488,2489,2490,2491,2492] ⟨75,41,3,403,5,3,3,2⟩)
          (.leaf ([0,7,5,6,7],true,4) [2123] ⟨83,60,5,529,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,7],false,4) [2187] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,2,7,7,6],true,4) [2370,2371,2372] ⟨66,61,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,7,2,4],true,4) [3233,3234,3235] ⟨83,60,5,591,6,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,6],true,3) [1526,1527,1528,1529] ⟨47,36,4,446,8,2,6,5⟩)
          (.leaf ([0,7,1,7,7],false,0) [3067,3069,3070,3071,3072] ⟨91,52,1,257,4,0,3,0⟩))
        (.br (.leaf ([7,1,5,7],true,5) [2969,2970,2971] ⟨72,54,5,555,5,3,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,4],true,4) [2342,2343,2344,2345] ⟨46,35,5,552,6,2,6,1⟩)
          (.leaf ([0,1,7,7,5],false,1) [2364] ⟨78,59,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([0,4,5,6,7],false,0) [2450,2127,2128] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n84 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n68 mtree_H5_n69)
        (.br mtree_H5_n70 mtree_H5_n71))
      (.br
        (.br mtree_H5_n72 mtree_H5_n73)
        (.br mtree_H5_n74 mtree_H5_n75)))
    (.br
      (.br
        (.br mtree_H5_n76 mtree_H5_n77)
        (.br mtree_H5_n78 mtree_H5_n79))
      (.br
        (.br mtree_H5_n80 mtree_H5_n81)
        (.br mtree_H5_n82 mtree_H5_n83)))

def mtree_H5_n85 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],false,0) [53,54,55,56,57,58] ⟨28,23,3,317,5,3,3,7⟩)
          (.leaf ([0,0,7,1,4],true,3) [2675] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,2,5,7],true,0) [2608,2609] ⟨83,55,5,517,9,5,6,1⟩)
          (.leaf ([0,2,4,7,7],true,4) [2081,2082] ⟨89,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,2,6],true,5) [1602] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,7,6,7,1],true,5) [2487] ⟨80,60,4,430,11,4,9,1⟩))
        (.br (.leaf ([7,1,7,5],true,4) [3026] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,6],false,0) [888,889,890,891,892] ⟨61,48,2,383,2,0,5,2⟩)
          (.leaf ([0,7,0,6,2],false,2) [3215] ⟨83,60,5,591,10,4,10,1⟩))
        (.br
          (.leaf ([5,7,1,7],false,4) [2681] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,0,7,2,7],true,4) [3269,3270] ⟨91,66,5,591,6,2,8,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,6],true,5) [2246] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([6,5,4,7,7],true,5) [2083] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,1,5],true,5) [2515,3285,2516,2517] ⟨75,54,5,545,5,4,3,2⟩)
          .empty)))

def mtree_H5_n86 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,2],true,3) [510,511,512,513,514] ⟨57,42,5,591,6,2,7,5⟩)
          (.leaf ([0,0,5,7,6],true,3) [2834,2835] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,0,7,2],true,5) [2330,2331,2332] ⟨67,48,5,493,6,2,5,3⟩)
          (.leaf ([0,6,5,7,4],false,0) [2460,2138,2139,2140] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,7],true,4) [1967,1968] ⟨70,53,5,591,6,2,6,2⟩)
          (.leaf ([0,2,4,7,5],true,4) [2426] ⟨75,54,3,441,3,6,2,2⟩))
        (.br (.leaf ([0,4,7,7],true,3) [3158] ⟨75,54,3,379,5,6,3,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,7],false,0) [1238,1239,1240,1241,1242] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,5,4,7,7],true,0) [2432,2433] ⟨89,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,5,7,7],true,5) [2838] ⟨36,33,5,471,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,7],false,4) [2467] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,5,4,7],false,5) [2104] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([1,2,4,7,7],true,0) [2431] ⟨76,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n87 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,7],true,5) [300,301,302,303] ⟨39,30,5,384,6,2,4,6⟩)
          (.leaf ([0,5,6,7,1],true,4) [2746] ⟨75,54,4,456,5,6,3,2⟩))
        (.br
          (.leaf ([4,5,7,7],false,0) [2468,2157,2158,2159,2160] ⟨76,60,2,430,2,0,3,1⟩)
          (.leaf ([0,4,6,7,7],true,4) [2221,2222] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([0,7,2],true,3) [1778,1779,1780,1781] ⟨57,42,5,591,6,2,7,4⟩)
          (.leaf ([0,2,7,7,1],false,0) [2587,2589,2590,2591,2592] ⟨91,64,3,403,5,3,3,0⟩))
        (.br
          (.leaf ([7,2,7,1],true,4) [2617,3106,2618,2619] ⟨83,53,3,403,7,3,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,6],true,3) [1079] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,7,6,7],false,3) [2320] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([6,2,5,7],true,0) [2786,2609] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([6,0,7,2,5],true,5) [3246] ⟨43,30,5,373,8,7,3,6⟩))
        (.br
          (.leaf ([7,7,6,5],false,0) [2568,2309,3327,2310,2311,2312] ⟨47,44,2,430,2,0,3,2⟩)
          .empty)))

def mtree_H5_n88 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,6],false,0) [720,721,722,723,724] ⟨75,42,2,310,2,2,3,2⟩)
          (.leaf ([0,7,4,6,7],false,2) [3146] ⟨83,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,4,6,7],true,4) [2716] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,0,2,7,7],true,3) [3121,3122] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,0,5,2],true,5) [2109,2110] ⟨67,48,5,493,6,2,5,3⟩)
          (.leaf ([0,7,6,5,4],false,2) [3206] ⟨59,42,4,332,11,7,9,4⟩))
        (.br (.leaf ([7,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,0,5],true,1) [1405,1406,1407] ⟨60,48,5,591,8,2,8,3⟩)
          (.leaf ([0,7,1,4,6],false,2) [2927] ⟨83,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([6,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,7],true,4) [2254,2255,2256] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,1,7,4,6],false,0) [2248,2250,2251,2252] ⟨88,66,5,591,5,2,3,0⟩))
        (.br (.leaf ([0,2,7,5,7],false,3) [2290] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n89 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4],true,4) [180,181,182,183] ⟨67,48,4,456,5,4,3,3⟩)
          (.leaf ([0,4,7,7,7],false,5) [2394] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,4,2,5],true,5) [2637,2638] ⟨43,30,5,373,6,2,3,6⟩)
          (.leaf ([0,2,7,5,6],false,1) [2282] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,4],false,0) [1688,1689,1690,1691,1692,1693] ⟨59,42,2,332,2,0,3,4⟩)
          (.leaf ([0,7,7,7,1],false,0) [2587,3343,2589,2590,2591,2592] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([7,2,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,5],true,5) [980,981,982,983] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,7,7,4,6],true,5) [2246] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,7,7,1],false,0) [2587,2588,2589,2590,2591,2592] ⟨82,60,3,403,5,3,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,0,6],true,1) [2313,2314,2315] ⟨88,66,5,591,8,2,8,1⟩)
          (.leaf ([0,6,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩))
        (.br (.leaf ([7,7,4,7],false,1) [3308] ⟨81,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n90 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,6],true,4) [645,646,647] ⟨89,53,5,591,8,4,6,3⟩)
          (.leaf ([0,6,0,7,2],false,0) [2688,2335,2336,2337] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([5,2,6,4],true,4) [2700] ⟨43,30,4,456,8,7,3,6⟩)
          (.leaf ([0,7,2,4,7],false,2) [3082] ⟨81,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,5],true,4) [2043] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,2,6,7],true,0) [2615] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,7],true,5) [1328,1329,1330,1331] ⟨36,33,5,471,5,2,3,3⟩)
          (.leaf ([2,6,4,0,7],true,1) [2818] ⟨59,42,5,591,11,7,8,4⟩))
        (.br (.leaf ([6,7,4,5],false,2) [2237] ⟨67,48,3,317,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,7],true,4) [2220,2221,2222] ⟨91,66,5,591,6,2,6,2⟩)
          (.leaf ([0,1,6,4,7],false,5) [2173] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,6,5,7],true,5) [2186] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n91 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,7,6],false,0) [2597,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,1,6],false,0) [2529,2530,2531,2532,2533] ⟨88,47,0,168,3,1,3,1⟩)
          (.leaf ([0,5,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,0,4],true,1) [1909] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([4,0,7,6,5],true,3) [2761] ⟨123,90,9,917,22,12,16,2⟩))
        (.br
          (.leaf ([7,4,5,6],false,0) [2403,2032,3134,2033,2034] ⟨91,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,6],false,0) [1155,1156,1157,1158,1159,1160] ⟨61,47,2,383,2,0,3,3⟩)
          (.leaf ([0,4,0,6,2],true,4) [2193] ⟨89,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,4,7,1],true,5) [2813] ⟨58,52,5,587,11,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,0,4],true,1) [2436] ⟨40,36,5,409,11,7,8,5⟩)
          (.leaf ([0,1,4,5,7],false,0) [2039,2041,2042] ⟨91,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([7,7,7,6],false,2) [2374] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n92 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,6],true,5) [810] ⟨80,60,3,441,1,4,0,2⟩)
          (.leaf ([0,7,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([5,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩)
          (.leaf ([0,7,4,7,5],false,1) [2064] ⟨78,59,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,7],false,0) [2174,2175,2176,2177] ⟨50,33,2,430,2,2,3,2⟩)
          (.leaf ([6,2,7,4,7],true,5) [2257] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,6,7,7],true,3) [3225,3226,3227] ⟨50,49,5,591,6,2,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,4],true,5) [1499,1500,1501,1502] ⟨75,47,4,492,5,2,3,2⟩)
          (.leaf ([0,7,1,7,6],false,2) [3043] ⟨83,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,1,0,5],true,1) [2956,2957,2958] ⟨83,60,5,591,8,2,8,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,7],false,2) [2320] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,7,7,4],true,5) [2347,2348,2349] ⟨84,65,5,552,6,2,6,0⟩))
        (.br (.leaf ([0,0,4,2,7],false,5) [2656] ⟨56,48,3,379,4,7,2,3⟩) .empty)))

def mtree_H5_n93 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,3) [119,120,121,122] ⟨11,6,3,290,5,2,3,10⟩)
          (.leaf ([0,4,7,6,7],false,3) [2687] ⟨42,43,5,529,11,7,10,3⟩))
        (.br
          (.leaf ([4,2,7,1],true,5) [2620,2621,2622] ⟨91,61,3,403,7,3,6,3⟩)
          (.leaf ([0,2,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([7,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,7,1,7],true,3) [3292,3293] ⟨91,66,4,492,8,2,6,0⟩))
        (.br (.leaf ([7,2,0,4],true,1) [1909] ⟨131,96,7,803,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,7],true,0) [927,928,929] ⟨72,54,4,418,9,5,6,3⟩)
          (.leaf ([0,0,7,2,6],true,5) [3258] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([5,7,6,4],false,2) [2300] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,7,7,4],true,5) [3345,2347,2348,2349] ⟨84,65,5,552,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,6],false,2) [2280] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,0,2,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,7,1,7],false,0) [2542,2543,3297,2544,2545,2546] ⟨82,47,0,168,3,1,3,1⟩)
          .empty)))

def mtree_H5_n94 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([0,7],true,1) [586,587,588,589] ⟨27,18,5,409,8,2,8,8⟩)
          (.leaf ([0,6,7,4,5],false,3) [2237] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,7,7],true,0) [2599,2600,2601,2602] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,6,7,7,4],false,3) [2350] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,7],true,4) [2008,2009,2010] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,0,4,2,7],true,0) [2651] ⟨91,66,5,591,11,5,8,0⟩))
        (.br (.leaf ([7,5,4,7],true,5) [2102,3169,2103] ⟨72,54,5,555,5,2,3,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,1],true,3) [1277,1278,1279,1280] ⟨67,48,3,391,6,4,6,3⟩)
          (.leaf ([0,5,7,1,7],false,5) [2681] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,7,1,4],false,2) [2508] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,5,7,6],false,1) [2144] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,2,5,7,1],true,4) [2451] ⟨70,53,5,483,10,6,9,1⟩) .empty)))

def mtree_H5_n95 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,7],true,0) [351,352,353,354] ⟨50,39,3,317,9,5,6,4⟩)
          (.leaf ([0,5,7,4,7],false,3) [2260] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([4,6,7,5],true,5) [2673] ⟨123,90,9,917,22,12,16,2⟩)
          (.leaf ([0,4,7,7,6],false,1) [2376] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,5],true,5) [1844,1845,1846,1847,1848] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,4,2,7,1],true,5) [2621,2622] ⟨91,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([0,2,7,7],true,3) [3120,3121,3122] ⟨76,59,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,7],true,3) [1112] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,7,0,7],true,1) [3358,2382,2383] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([6,2,7,7],true,0) [2800,2633,2634] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,6,7],false,0) [2414,2055,2056,2057] ⟨91,60,2,430,2,0,3,3⟩)
          (.leaf ([6,7,7,7,1],true,5) [2582] ⟨72,45,5,555,5,7,3,2⟩))
        (.br (.leaf ([7,7,7,1],false,1) [3342] ⟨83,52,5,587,11,6,9,1⟩) .empty)))

def mtree_H5_n96 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,7],true,0) [759] ⟨67,35,3,329,10,6,9,3⟩)
          (.leaf ([0,7,4,7,7],false,0) [2435,3164,2089,2090,2091] ⟨87,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,4,7,7],false,0) [2435,2088,2089,2090,2091] ⟨76,60,2,430,2,0,3,1⟩)
          (.leaf ([0,7,1,6,7],false,1) [3007] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,6],true,5) [2142] ⟨80,60,3,441,1,4,0,1⟩)
          (.leaf ([6,2,4,7,5],true,5) [2060] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,0,6,2],true,4) [2192,3214,2193] ⟨73,54,5,591,6,2,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,4],true,4) [1448,1449,1450,1451] ⟨75,54,4,456,5,2,3,2⟩)
          (.leaf ([0,7,1,5,7],false,5) [2973] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([7,1,4,5],false,0) [2918,2919,2920,2921,2922] ⟨82,42,2,383,4,2,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,5,7],true,5) [2287,2288,2289] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,7,5,7],false,1) [2293] ⟨82,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([0,2,7,7,5],false,0) [2595,2365,2366,2367,2368] ⟨81,59,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n97 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7],false,0) [237,238,239,240,241,242] ⟨30,23,0,168,3,1,3,4⟩)
          (.leaf ([0,5,4,7,7],true,5) [2084,2085] ⟨90,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,5,6,7],true,4) [2663] ⟨43,30,5,384,11,7,10,6⟩)
          (.leaf ([0,0,4,2,7],true,4) [2653] ⟨91,66,5,591,6,2,8,0⟩)))
      (.br
        (.br
          (.leaf ([7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,7,1,5],false,3) [2518] ⟨83,60,5,529,11,4,9,1⟩))
        (.br (.leaf ([7,2,6,4],true,4) [1954,3095,1955] ⟨59,42,5,431,6,2,6,4⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,5],false,0) [1034,1035,1036,1037,1038] ⟨70,49,2,356,2,0,3,4⟩)
          (.leaf ([0,0,7,5,7],true,3) [3317,3318] ⟨86,65,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,7,7,7],false,0) [2604,2396,2397,2398,2399,2400] ⟨76,60,2,430,2,0,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,7,5],true,5) [2358,2359,2360,2361] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([6,7,0,4,2],true,5) [2022] ⟨99,72,9,819,23,18,14,5⟩))
        (.br
          (.leaf ([7,7,5,7],true,0) [2561,3319,2562,2563] ⟨83,55,5,517,9,5,6,1⟩)
          .empty)))

def mtree_H5_n98 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,6],true,5) [685] ⟨83,60,3,441,1,4,0,2⟩)
          (.leaf ([0,7,4,5,6],true,5) [2030] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,2,7,5],true,3) [2708,2709,2710] ⟨78,59,5,591,6,2,6,1⟩)
          (.leaf ([0,7,2,0,6],true,1) [1965] ⟨83,60,5,529,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,0,7],true,1) [2077,2078] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,6,7,1,5],true,4) [2676] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,5,7,7],true,3) [3191,3192,3193] ⟨76,59,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,7],false,0) [1370,1371,1372,1373,1374] ⟨50,33,2,430,2,0,4,4⟩)
          (.leaf ([0,6,7,1,7],false,3) [2540] ⟨83,60,5,529,11,4,9,1⟩))
        (.br (.leaf ([6,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,6,7,5],false,1) [2213] ⟨54,41,5,591,11,7,10,3⟩))
        (.br (.leaf ([0,2,7,4,5],false,3) [2237] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n99 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,4],false,0) [448,449,450,451,452,453] ⟨28,27,1,257,2,0,3,4⟩)
          (.leaf ([0,6,4,7,5],true,5) [2815] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([4,7,5,7],false,2) [2684] ⟨68,53,5,529,11,6,10,2⟩)
          (.leaf ([0,5,0,7,2],false,1) [2334] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,5,0,4],true,1) [3165,2093] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,7],true,0) [1204,1205,1206] ⟨59,42,5,471,11,5,8,4⟩)
          (.leaf ([2,4,7,0,5],true,1) [2276] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([6,5,4,7],true,5) [2825] ⟨36,33,5,471,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,4,7,6],false,1) [2073] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,2,4,5,7],true,5) [2037] ⟨90,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n100 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,6],true,5) [853] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,6,4,5],false,2) [3200] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([5,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,5,7,7],false,1) [2157] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,4],false,0) [2205,2206,2207,2208,2209] ⟨54,33,2,430,2,2,3,2⟩)
          (.leaf ([0,4,5,7,6],true,4) [2666] ⟨115,84,9,855,26,14,19,3⟩))
        (.br (.leaf ([0,7,2,6],true,4) [3255,3256,3257] ⟨66,61,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],true,5) [1550,1551,1552,1553] ⟨72,47,4,492,5,2,3,2⟩)
          (.leaf ([0,7,4,7,1],false,0) [2421,3151,2423,2424,2425] ⟨87,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([7,1,6,5],true,4) [2988] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,6],true,4) [2369,2370,2371,2372] ⟨66,61,5,591,6,2,6,1⟩)
          (.leaf ([0,1,7,0,7],true,1) [2382,2383] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,4,5,7,7],false,0) [2468,2158,2159,2160] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n101 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n85 mtree_H5_n86)
        (.br mtree_H5_n87 mtree_H5_n88))
      (.br
        (.br mtree_H5_n89 mtree_H5_n90)
        (.br mtree_H5_n91 mtree_H5_n92)))
    (.br
      (.br
        (.br mtree_H5_n93 mtree_H5_n94)
        (.br mtree_H5_n95 mtree_H5_n96))
      (.br
        (.br mtree_H5_n97 mtree_H5_n98)
        (.br mtree_H5_n99 mtree_H5_n100)))

def mtree_H5_n102 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,1) [37,38,39,40] ⟨27,18,3,403,7,3,8,8⟩)
          (.leaf ([1,4,6,7,7],true,0) [2497] ⟨50,46,5,591,11,7,10,2⟩))
        (.br
          (.leaf ([4,2,0,5],true,1) [2606] ⟨64,54,5,529,11,6,10,2⟩)
          (.leaf ([0,2,4,6,7],false,1) [2055] ⟨115,84,11,1031,26,14,19,3⟩)))
      (.br
        (.br
          (.leaf ([7,2,5],false,1) [1587] ⟨70,53,5,529,10,4,9,2⟩)
          (.leaf ([0,7,6,4,7],true,0) [3202,2473] ⟨83,65,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,1,7,4],true,4) [3011,3012,3013,3014] ⟨46,35,5,552,8,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,0,5],true,1) [883] ⟨64,54,5,529,10,4,10,2⟩)
          (.leaf ([0,7,6,5,7],false,2) [3212] ⟨62,47,5,520,11,6,10,2⟩))
        (.br
          (.leaf ([5,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,6,7,7],true,4) [3230,2221,2222] ⟨83,65,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,5],true,5) [2234,2235,2236] ⟨54,41,5,555,5,2,3,2⟩)
          (.leaf ([6,4,7,7,7],true,5) [2389] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,1,4],false,1) [3283] ⟨83,60,5,591,11,4,9,1⟩) .empty)))

def mtree_H5_n103 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,1],true,3) [488,489,490,491,492] ⟨59,41,3,379,5,4,3,4⟩)
          (.leaf ([0,6,5,4,7],false,0) [2442,2107,2108] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,6,7],false,2) [2687] ⟨42,43,5,529,11,7,10,3⟩)
          (.leaf ([0,6,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,4,6,5],true,4) [2408] ⟨59,42,3,441,4,7,2,4⟩))
        (.br
          (.leaf ([7,4,7,6],true,4) [2068,3155,2069,2070] ⟨70,53,5,591,6,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,4,6,7],true,0) [2412] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([0,5,7,6],true,3) [2833,2834,2835] ⟨91,66,5,591,6,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,0,7],true,1) [2463] ⟨59,42,5,409,11,7,8,4⟩)
          (.leaf ([0,1,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([0,2,4,7,5],false,0) [2427,2065,2066,2067] ⟨87,59,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n104 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,6],false,0) [282,283,284,285,286,287] ⟨35,24,1,257,2,0,4,7⟩)
          (.leaf ([0,5,6,4,7],false,5) [2173] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,5,7,7],true,0) [2464,2465,2466] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,4,0,6,2],false,1) [2195] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,7,6,7],true,0) [2571,2572] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,4,2],true,4) [1065,1066,1067] ⟨35,24,4,394,6,2,5,7⟩)
          (.leaf ([0,0,7,6,7],true,3) [3330,3331] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,2,5,4],true,5) [2781] ⟨59,42,4,332,11,7,9,4⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,7],false,4) [2394] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,5,6,4],false,0) [2445,3176,2118,2119] ⟨69,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([7,7,6,5],true,4) [2306] ⟨52,45,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n105 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,0,5],true,1) [713,714,715] ⟨59,42,5,591,8,2,8,4⟩)
          (.leaf ([0,7,4,0,6],true,1) [3142,2049] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,0,4,2],false,0) [2714,2025,2026,2027] ⟨72,60,2,430,4,0,5,1⟩)
          (.leaf ([0,7,2,7,5],false,0) [2629,3116,1994,1995,1996] ⟨91,59,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,7],true,5) [2102,2103] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,7,4,6,5],true,4) [2043] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([7,6,4,5],false,0) [2471,2166,3201,2167,2168] ⟨83,60,2,430,2,0,3,5⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,4],true,3) [1398] ⟨83,60,3,441,1,4,0,7⟩)
          (.leaf ([0,7,1,4,5],true,5) [2915,2916] ⟨91,65,5,591,8,3,6,0⟩))
        (.br
          (.leaf ([6,7,7,4],true,4) [2896,2343,2344,2345] ⟨67,48,5,552,6,2,6,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,6],true,5) [2550] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,7,4,5],false,0) [2238,2240,2241,2242] ⟨81,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,2,7,5,6],false,3) [2280] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n106 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2],true,4) [165,166,167,168] ⟨35,24,4,394,7,4,5,7⟩)
          (.leaf ([0,4,7,0,7],true,1) [2382,2383] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,2,7,7],true,5) [2011,2012,2013] ⟨90,66,5,591,6,2,6,3⟩)
          (.leaf ([0,2,7,4,5],false,1) [2239] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,4],true,3) [1682] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,0,7,2],true,4) [3336,2328,2329] ⟨89,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,2,4,7],true,5) [1927,3081,1928] ⟨80,66,5,591,6,2,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,4],true,5) [965,966,967,968] ⟨58,55,5,552,6,2,6,3⟩)
          (.leaf ([0,7,7,4,5],true,5) [3299,2235,2236] ⟨54,41,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,0,7,2],false,0) [2688,2334,2335,2336,2337] ⟨72,60,2,430,4,0,5,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,6,5],true,4) [2306] ⟨52,45,3,441,1,4,0,1⟩)
          (.leaf ([0,6,2,7,1],false,0) [2623,2625,2626,2627] ⟨91,64,3,403,7,3,5,0⟩))
        (.br (.leaf ([0,7,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n107 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,5],true,4) [633] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,6,7,5,7],false,3) [2290] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,2,4,7],true,4) [2698] ⟨67,48,4,456,7,7,5,3⟩)
          (.leaf ([0,7,2,4,6],false,0) [2695,3078,1922,1923] ⟨61,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,2,4,7],false,5) [1929] ⟨73,54,3,441,3,6,1,2⟩))
        (.br (.leaf ([7,5,0,6],true,1) [2120,3177,2121] ⟨91,66,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,0,7],true,1) [1316,1317,1318] ⟨59,42,5,409,8,2,8,4⟩)
          (.leaf ([2,6,4,0,5],true,1) [2807] ⟨59,42,5,591,11,7,8,4⟩))
        (.br
          (.leaf ([6,7,1,7],false,0) [2542,2873,2544,2545,2546] ⟨64,47,0,168,3,1,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,7,5],true,5) [2211] ⟨78,59,5,529,10,4,9,1⟩)
          (.leaf ([0,1,6,4,7],true,4) [2171] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,6,4,7],false,5) [2474] ⟨51,36,3,441,4,7,0,5⟩) .empty)))

def mtree_H5_n108 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,4],true,5) [385,386,387,388] ⟨59,42,4,332,5,2,3,4⟩)
          (.leaf ([0,5,7,7,1],true,4) [2766] ⟨75,54,4,456,5,6,3,2⟩))
        (.br
          (.leaf ([4,7,1,5],false,0) [2519,2520,2521,2522,2523] ⟨81,47,0,168,3,1,3,1⟩)
          (.leaf ([0,0,5,2,7],false,1) [2741] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],true,5) [1895,1896,1897,1898,1899] ⟨58,54,5,555,5,2,3,2⟩)
          (.leaf ([0,5,6,0,4],true,1) [2162] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,0,5],true,1) [2028,3132,2029] ⟨83,60,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,5],false,0) [1143,1144,1145,1146,1147,1148] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([2,4,5,0,7],true,1) [2148] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([6,4,5,7],true,5) [2810] ⟨107,78,10,870,30,16,22,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,7],true,4) [2080,2081,2082] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,1,4,5,7],true,0) [2035] ⟨67,48,5,544,11,7,10,3⟩))
        (.br
          (.leaf ([7,7,7,5],false,0) [2595,2364,3350,2365,2366,2367,2368] ⟨78,59,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n109 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,5],true,5) [792,793,794,795] ⟨75,54,5,555,5,3,3,2⟩)
          (.leaf ([0,7,0,5,2],false,0) [2661,3174,2113,2114] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([5,6,0,4],true,1) [2161,2162] ⟨73,54,5,591,8,2,8,2⟩)
          (.leaf ([0,7,4,6,5],false,1) [2045] ⟨115,84,11,1031,26,14,19,3⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,7],true,0) [2169] ⟨81,58,4,418,11,5,9,1⟩)
          (.leaf ([0,2,7,1,6],true,4) [2525,2526] ⟨66,58,5,572,8,4,6,0⟩))
        (.br (.leaf ([7,6,7,5],true,4) [2210] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,7],false,3) [1487] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,7,1,7,5],true,5) [3028,3029,3030] ⟨91,65,5,591,8,3,6,0⟩))
        (.br (.leaf ([7,1,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,0,6],true,1) [2569] ⟨65,52,5,591,10,4,9,1⟩)
          (.leaf ([0,1,7,6,7],false,1) [2323] ⟨72,54,5,591,11,6,10,2⟩))
        (.br (.leaf ([0,0,4,2,6],true,5) [2645] ⟨107,78,7,705,19,16,11,4⟩) .empty)))

def mtree_H5_n110 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,4) [104] ⟨41,30,3,379,1,4,0,6⟩)
          (.leaf ([0,4,7,6,5],false,0) [2568,2310,2311,2312] ⟨81,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,5,7,7],false,1) [2157] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,4,5],true,4) [1638] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,7,1,6],true,5) [2678] ⟨80,51,3,441,1,6,0,1⟩))
        (.br
          (.leaf ([7,1,7,7],true,5) [3061,3062,3063,3064] ⟨72,54,5,555,5,3,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,5],true,4) [920] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([0,7,6,7,7],false,0) [2501,3232,2227,2228,2229] ⟨83,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,7,4,7],false,4) [2261] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,7,5,7],false,1) [2293] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,4],false,0) [2271,2272,2273,2274,2275] ⟨72,52,2,356,4,0,3,1⟩)
          (.leaf ([0,5,7,7,6],true,4) [2772] ⟨44,39,4,456,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,1,7],true,5) [2537,3295,2538,2539] ⟨72,54,4,492,5,2,3,2⟩)
          .empty)))

def mtree_H5_n111 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,6],true,3) [568,569,570,571,572] ⟨44,36,3,379,5,2,3,5⟩)
          (.leaf ([0,6,7,1,4],true,5) [2864] ⟨83,47,5,591,11,6,9,1⟩))
        (.br
          (.leaf ([4,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩)
          (.leaf ([0,6,7,4,7],false,1) [2880] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩)
          (.leaf ([0,2,7,5,4],false,0) [2557,2273,2274,2275] ⟨86,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([7,5,4,6],false,0) [2438,2097,3167,2098,2099] ⟨91,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,7],true,4) [1270] ⟨43,30,5,384,10,4,9,6⟩)
          (.leaf ([0,5,7,1,6],false,0) [2529,2531,2532,2533] ⟨88,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([0,6,2,7],false,4) [2858] ⟨75,54,3,379,3,6,2,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5,4],true,5) [2178] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,5,7,4],true,5) [2134,2135] ⟨86,65,5,552,6,2,6,0⟩))
        (.br (.leaf ([1,2,5,6,7],true,0) [2447] ⟨72,54,5,544,11,6,10,2⟩) .empty)))

def mtree_H5_n112 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,4,6],false,3) [2247] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([4,6,7,1],true,5) [2671] ⟨123,90,9,917,22,12,16,2⟩)
          (.leaf ([0,0,7,7,4],true,3) [2690] ⟨83,60,3,441,1,4,0,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,4],false,1) [1830] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,4,2,6,7],true,0) [2615] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,2,7,6],true,4) [1997,3117,1998,1999] ⟨91,66,5,591,6,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,7,6],false,2) [3352] ⟨65,52,5,591,10,4,9,1⟩))
        (.br (.leaf ([6,2,7,5],true,5) [2795] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,6,7],true,0) [2411,2412] ⟨91,66,5,591,9,5,6,3⟩)
          (.leaf ([0,7,7,6,4],false,2) [3324] ⟨75,59,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,0,7,2],false,1) [3338] ⟨83,60,5,591,10,4,10,1⟩) .empty)))

def mtree_H5_n113 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,5],true,4) [750] ⟨59,42,3,441,1,4,0,4⟩)
          (.leaf ([1,7,4,7,7],true,0) [2431] ⟨76,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([5,4,7,7],true,0) [2431,2432,2433] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,7,1,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,4],true,4) [2132] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,2,4,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,6,5,7],true,5) [2186] ⟨83,60,5,529,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,1],true,4) [1436,1437,1438,1439] ⟨75,54,3,403,5,3,3,2⟩)
          (.leaf ([0,0,1,5,7],true,3) [2967] ⟨91,66,5,591,8,2,6,0⟩))
        (.br (.leaf ([7,1,0,4],true,1) [2910,2911,2912] ⟨83,60,5,591,8,2,8,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,6],false,2) [2280] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,7,5,6],false,0) [2281,2283,2284,2285] ⟨86,48,2,383,4,1,3,0⟩))
        (.br (.leaf ([0,0,0,7,2],true,3) [2576,2577] ⟨91,66,5,591,6,2,7,0⟩) .empty)))

def mtree_H5_n114 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7],true,3) [224,225,226,227] ⟨38,29,3,379,5,2,3,4⟩)
          (.leaf ([0,5,4,7,6],true,5) [2071] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,0,5,2],false,0) [2661,2112,2113,2114] ⟨72,60,2,430,4,0,5,1⟩)
          (.leaf ([0,2,7,7,7],true,4) [2386,2387,2388] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],false,3) [1723] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,2,6,7,1],true,5) [2487] ⟨80,60,4,430,11,4,9,1⟩))
        (.br (.leaf ([7,2,5,7],true,5) [1947,3092,1948] ⟨90,66,5,591,6,2,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,7],false,0) [1023,1024,1025,1026,1027,1028] ⟨64,48,2,356,2,0,5,3⟩)
          (.leaf ([0,7,7,5,6],true,5) [2279] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([5,7,7,7],true,4) [2773] ⟨75,54,4,456,5,6,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,4],true,5) [2346,2347,2348,2349] ⟨75,54,5,552,5,2,3,2⟩)
          (.leaf ([0,7,1,6,4],false,0) [2983,2985,2986,2987] ⟨69,50,1,257,4,0,3,0⟩))
        (.br (.leaf ([7,7,5,6],false,1) [3314] ⟨75,54,5,544,11,6,10,2⟩) .empty)))

def mtree_H5_n115 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,5],true,5) [674,675,676] ⟨75,54,5,555,5,3,3,2⟩)
          (.leaf ([0,7,0,4,2],true,5) [3129,2023] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([5,2,7,1],false,0) [2623,2624,2625,2626,2627] ⟨82,60,3,403,7,3,5,1⟩)
          (.leaf ([0,7,2,5,7],false,0) [2610,3094,1952,1953] ⟨91,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,5],false,0) [2063,2064,2065,2066,2067] ⟨78,49,2,356,4,0,3,1⟩)
          (.leaf ([0,5,2,7,7],false,5) [2014] ⟨73,54,3,441,3,6,1,2⟩))
        (.br (.leaf ([7,5,7,6],true,4) [2141] ⟨70,53,5,505,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,7],true,3) [1362,1363,1364] ⟨50,42,5,567,6,2,8,4⟩)
          (.leaf ([0,6,7,1,5],false,0) [2519,2521,2522,2523] ⟨81,47,0,168,3,1,3,0⟩))
        (.br
          (.leaf ([6,7,5,4],false,0) [2557,2882,2273,2274,2275] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,1,6],true,4) [2524,2525,2526] ⟨66,58,5,572,8,4,6,1⟩)
          (.leaf ([0,1,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([0,2,7,1,4],true,5) [2506,2507] ⟨91,66,4,492,8,2,6,0⟩) .empty)))

def mtree_H5_n116 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,2],false,0) [437,438,439,440,441,442] ⟨42,36,1,257,4,0,5,5⟩)
          (.leaf ([0,6,4,5,7],true,5) [2810] ⟨107,78,10,870,30,16,22,4⟩))
        (.br
          (.leaf ([4,7,5,6],false,0) [2560,2282,2283,2284,2285] ⟨86,52,2,430,2,0,3,1⟩)
          (.leaf ([0,5,7,6,7],false,1) [2323] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,1,0,6],true,1) [2996,2997] ⟨88,57,5,591,8,4,8,0⟩))
        (.br (.leaf ([7,4,0,6],true,1) [2048,3142,2049] ⟨91,66,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,6],true,3) [1194,1195,1196] ⟨35,24,5,471,6,2,6,7⟩)
          (.leaf ([0,4,7,1,7],true,5) [2538,2539] ⟨90,66,4,492,8,2,6,0⟩))
        (.br (.leaf ([6,5,0,4],true,1) [2823,2093] ⟨91,66,5,591,8,2,8,6⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,6,4],false,0) [2445,2117,2118,2119] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,1,4,7,5],true,5) [2061,2062] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,4,0,5],true,1) [2401] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n117 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,5],true,5) [842,843,844] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,7,5,7,7],false,2) [3197] ⟨67,48,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([0,6,7,5],true,3) [2748,2749,2750] ⟨51,36,5,446,6,2,6,5⟩)
          (.leaf ([0,7,5,7,4],false,0) [2460,3188,2138,2139,2140] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,0,6,2],false,0) [2194,2195,2196,2197] ⟨69,40,2,430,4,2,5,2⟩)
          (.leaf ([6,0,4,2,7],true,5) [2654] ⟨49,40,5,555,7,7,4,3⟩))
        (.br (.leaf ([0,7,2,5],true,4) [3245] ⟨75,54,3,379,3,6,2,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,6],false,0) [1536,1537,1538,1539,1540,1541] ⟨62,44,0,168,3,1,3,3⟩)
          (.leaf ([2,7,4,0,6],true,1) [2048] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([7,1,6,4],true,4) [2979,2980,2981] ⟨59,42,5,431,6,4,6,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,5],true,4) [2594] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,7,7,6],false,1) [2376] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,4,5,0,7],true,1) [2149] ⟨91,66,5,591,8,2,8,0⟩) .empty)))

def mtree_H5_n118 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n102 mtree_H5_n103)
        (.br mtree_H5_n104 mtree_H5_n105))
      (.br
        (.br mtree_H5_n106 mtree_H5_n107)
        (.br mtree_H5_n108 mtree_H5_n109)))
    (.br
      (.br
        (.br mtree_H5_n110 mtree_H5_n111)
        (.br mtree_H5_n112 mtree_H5_n113))
      (.br
        (.br mtree_H5_n114 mtree_H5_n115)
        (.br mtree_H5_n116 mtree_H5_n117)))

def mtree_H5_n119 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],false,0) [71,72,73,74,75,76] ⟨30,23,0,168,3,0,5,7⟩)
          (.leaf ([0,4,7,5,6],false,0) [2560,2283,2284,2285] ⟨86,52,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,2,5,7],false,0) [2610,1951,1952,1953] ⟨82,60,2,430,2,0,5,1⟩)
          (.leaf ([0,2,5,4,7],false,1) [2106] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],true,3) [1614,1615,1616,1617] ⟨38,29,5,567,6,2,8,4⟩)
          (.leaf ([0,7,6,7,7],true,0) [3229,2498,2499] ⟨83,65,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,1,7,6],true,4) [3038,3039,3040,3041] ⟨91,53,5,591,8,4,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,7],true,5) [899,900,901] ⟨62,47,5,520,6,2,6,3⟩)
          (.leaf ([0,7,6,7,5],false,2) [3223] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([5,7,4,6],true,4) [2758] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,7,1,7],true,4) [3294,2535,2536] ⟨91,58,5,572,8,4,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,7],true,4) [2254,2255,2256] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([6,5,7,1,7],true,5) [2537] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,1,6],true,4) [2524,3288,2525,2526] ⟨66,58,5,572,8,4,6,1⟩)
          .empty)))

def mtree_H5_n120 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,4],true,3) [532] ⟨56,48,3,441,1,4,0,7⟩)
          (.leaf ([0,6,5,7,7],false,5) [2155] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,7,7,1],false,2) [2689] ⟨70,53,5,529,11,7,10,2⟩)
          (.leaf ([0,0,6,2,5],false,1) [2850] ⟨54,41,5,591,11,7,10,3⟩)))
      (.br
        (.br
          (.leaf ([0,2,7,1],true,3) [1974,1975,1976] ⟨83,59,3,391,6,4,6,1⟩)
          (.leaf ([0,2,6,5,4],true,5) [2178] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([7,4,7,7],true,5) [2083,3162,2084,2085] ⟨72,54,5,555,5,2,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,5,2],false,0) [1249,1250,1251,1252,1253] ⟨41,34,2,356,4,0,5,4⟩)
          (.leaf ([0,5,0,6,2],true,4) [2745] ⟨67,48,4,394,7,7,5,3⟩))
        (.br (.leaf ([0,6,2,4],true,5) [2842] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,4,5],true,5) [2164] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,1,0,5,2],false,0) [2111,2113,2114] ⟨91,49,2,356,4,0,5,0⟩))
        (.br (.leaf ([0,2,5,4,6],true,5) [2437] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n121 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,2],true,4) [311,312,313,314] ⟨16,18,3,135,6,2,5,8⟩)
          (.leaf ([0,5,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([4,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,4,7,1,7],true,4) [2535,2536] ⟨91,58,5,572,8,4,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,7,1],true,3) [1796,1797,1798,1799,1800] ⟨67,48,3,391,6,4,6,3⟩)
          (.leaf ([0,4,2,5,6],false,0) [2607,1944,1945] ⟨61,60,2,430,2,0,5,0⟩))
        (.br
          (.leaf ([7,2,7,4],true,4) [1977,3110,1978,1979] ⟨46,35,5,552,6,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,7],true,0) [1086,1087,1088] ⟨64,39,5,517,9,5,6,3⟩)
          (.leaf ([0,7,0,7,2],false,2) [3338] ⟨83,60,5,591,10,4,10,1⟩))
        (.br
          (.leaf ([6,2,5,7],false,0) [2610,2788,1952,1953] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,1,6],true,4) [3288,2525,2526] ⟨66,58,5,572,8,4,6,0⟩))
        (.br
          (.leaf ([7,7,6,7],true,4) [2317,3333,2318,2319] ⟨70,53,5,591,6,2,6,2⟩)
          .empty)))

def mtree_H5_n122 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,7],true,5) [729,730,731] ⟨62,47,5,520,5,3,3,2⟩)
          (.leaf ([0,7,4,7,5],true,5) [3152,2061,2062] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,4,7,1],true,4) [2717] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,2,7,7],false,2) [3126] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,4],false,0) [2116,2117,2118,2119] ⟨28,27,2,430,4,2,3,4⟩)
          (.leaf ([0,7,7,1,5],true,4) [2676] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,7],true,5) [1414] ⟨83,60,5,529,10,4,9,2⟩)
          (.leaf ([0,7,1,4,7],true,5) [2938,2939] ⟨80,65,5,591,8,3,6,0⟩))
        (.br
          (.leaf ([0,7,7,6],true,3) [2901,2902,2903,2904] ⟨88,66,5,591,6,2,6,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,7],false,0) [2556,2263,2264,2265,2266] ⟨82,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,4,7],false,1) [2263] ⟨82,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,7,6,5],false,3) [2307] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n123 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],true,4) [198] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,0,4,6,5],true,3) [2715] ⟨75,54,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([0,4,2,6],false,0) [2646,2647,2648,2649] ⟨89,60,2,430,2,0,4,1⟩)
          (.leaf ([0,2,7,6,7],true,4) [2318,2319] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,5,6],true,5) [1702] ⟨83,60,3,441,1,4,0,2⟩)
          (.leaf ([4,0,0,5,2],true,3) [2443] ⟨72,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,2,0,5],true,1) [1940] ⟨83,60,5,529,10,4,10,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,6],true,5) [998] ⟨57,46,3,441,3,6,1,2⟩)
          (.leaf ([0,0,7,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([5,7,7,4],false,0) [2593,2352,2353,2354,2355,2356] ⟨72,60,2,430,2,0,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,6,7],false,2) [2320] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,6,2,7,7],false,0) [2635,2017,2018,2019] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,7,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n124 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,7],true,3) [655,656,657] ⟨38,29,5,567,8,2,8,4⟩)
          (.leaf ([0,6,7,7,5],false,0) [2595,2365,2366,2367,2368] ⟨81,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,2,0,6],true,1) [1965] ⟨83,60,5,529,10,4,10,1⟩)
          (.leaf ([0,7,2,5,6],true,5) [1941] ⟨51,36,3,259,4,7,0,5⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,7],true,0) [2050] ⟨83,58,4,418,11,5,9,1⟩)
          (.leaf ([0,5,2,7,1],true,5) [2621,2622] ⟨91,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,5,7,1],true,4) [2451] ⟨70,53,5,483,10,6,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,4],true,4) [1340,1341,1342] ⟨83,65,5,591,6,2,8,3⟩)
          (.leaf ([0,6,5,7,1],true,5) [2829] ⟨67,48,5,471,9,7,6,3⟩))
        (.br (.leaf ([6,7,4,7],true,4) [2878,2255,2256] ⟨67,48,5,591,6,2,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,4],true,4) [2502,2503,2504] ⟨83,59,5,591,8,4,6,1⟩)
          (.leaf ([0,1,6,5,7],true,0) [2185] ⟨62,47,5,498,11,7,10,2⟩))
        (.br (.leaf ([0,2,6,7,1],true,4) [2485,2486] ⟨91,64,3,403,7,3,6,0⟩) .empty)))

def mtree_H5_n125 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,7],true,3) [414,415,416,417] ⟨59,42,3,379,5,2,3,4⟩)
          (.leaf ([0,5,7,7,7],false,3) [2393] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([4,7,1,7],false,2) [2680] ⟨68,53,5,529,11,6,10,2⟩)
          (.leaf ([0,5,6,7,7],false,1) [2226] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,6],true,4) [1917,1918] ⟨91,66,5,591,6,2,6,1⟩)
          (.leaf ([0,0,6,2,7],true,0) [2854] ⟨91,66,5,591,11,5,8,0⟩))
        (.br (.leaf ([7,4,5,7],true,5) [2036,3137,2037] ⟨72,54,5,555,5,2,3,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,7],true,4) [1169,1170,1171,1172] ⟨67,48,4,456,5,2,3,3⟩)
          (.leaf ([0,4,6,7,7],true,0) [2498,2499] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([6,4,7,5],false,0) [2427,2816,2065,2066,2067] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,4,7],true,0) [2439,2440] ⟨83,58,5,517,9,5,6,1⟩)
          (.leaf ([0,1,4,0,6],true,1) [2049] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([7,7,7,7],true,0) [2599,3359,2600,2601,2602] ⟨76,55,5,517,9,5,6,1⟩)
          .empty)))

def mtree_H5_n126 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,7],true,3) [821,822,823,824] ⟨38,29,5,567,8,2,6,3⟩)
          (.leaf ([0,7,5,7,1],true,4) [2451] ⟨70,53,5,483,10,6,9,1⟩))
        (.br
          (.leaf ([5,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,5,4,6],false,1) [2097] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,0,5],true,1) [2183,2184] ⟨67,48,5,591,8,2,8,3⟩)
          (.leaf ([0,2,7,6,4],false,3) [2300] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([7,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,5],true,4) [1514] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,1,7,7],true,0) [3056] ⟨83,53,3,329,10,6,9,1⟩))
        (.br
          (.leaf ([7,1,5,6],false,0) [2961,2962,2963,2964,2965] ⟨86,42,2,310,2,2,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,7,1],true,4) [2578,2579,2580,2581] ⟨83,53,3,403,7,3,6,1⟩)
          (.leaf ([0,1,0,7,2],false,1) [2334] ⟨72,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([0,4,5,0,6],true,1) [2121] ⟨91,66,5,591,8,2,8,0⟩) .empty)))

def mtree_H5_n127 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],true,0) [134,135,136,137] ⟨31,24,3,317,9,5,6,7⟩)
          (.leaf ([0,4,0,7,2],false,0) [2688,2335,2336,2337] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([4,2,7,5],true,5) [1989,1990,1991] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,2,6,7,1],false,1) [2489] ⟨75,41,5,591,11,7,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,4,6],false,0) [1656,1657,1658,1659,1660,1661] ⟨65,52,2,430,2,0,3,4⟩)
          (.leaf ([0,7,7,1,7],false,3) [2540] ⟨83,60,5,529,11,4,9,1⟩))
        (.br
          (.leaf ([7,2,4,5],false,0) [2775,1914,3075,1915,1916] ⟨82,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,7],false,3) [936] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,0,7,2,7],true,5) [3272,3273] ⟨80,66,5,591,6,2,8,0⟩))
        (.br
          (.leaf ([5,7,6,7],true,0) [2570,2571,2572] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,7,0,7,2],false,1) [2334] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,7],true,5) [2287,2288,2289] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,6,2,4,7],false,0) [2699,1932,1933] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,7,4,5],false,1) [3300] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n128 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,7],true,5) [605,606,607,608,609] ⟨36,30,5,384,5,2,3,6⟩)
          (.leaf ([0,6,7,4,7],true,5) [2879] ⟨62,47,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([4,7,7,7],false,4) [2394] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,6,7,7,5],false,1) [2900] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,0,4,2],true,4) [2020,2021] ⟨72,60,5,591,6,2,6,1⟩)
          (.leaf ([0,0,7,5,4],true,3) [2682] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,4],true,3) [1292] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,5,7,6,7],true,0) [2571,2572] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,7,1,5],false,2) [2518] ⟨83,60,5,529,11,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([0,0,6,2],true,3) [2482,2483] ⟨91,66,5,591,6,2,7,2⟩)
          (.leaf ([0,1,5,7,7],true,0) [2150] ⟨67,48,5,471,9,7,6,3⟩))
        (.br (.leaf ([1,2,5,7,7],true,0) [2464] ⟨76,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n129 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,7],false,2) [363] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,5,7,0,6],true,1) [2314,2315] ⟨88,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,6,7,7],true,4) [2220,2221,2222] ⟨91,66,5,591,6,2,6,2⟩)
          (.leaf ([0,5,4,6,7],true,4) [2716] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([7,7,6],true,4) [1862,1863,1864,1865,1866] ⟨44,39,4,456,5,2,3,2⟩)
          (.leaf ([0,4,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩))
        (.br
          (.leaf ([7,2,7,7],true,5) [2011,3125,2012,2013] ⟨90,66,5,591,6,2,6,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,7],false,0) [1117,1118,1119,1120,1121] ⟨69,40,2,430,2,0,3,3⟩)
          (.leaf ([0,7,7,7,7],false,3) [2393] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([6,2,7,7],false,0) [2635,2803,2017,2018,2019] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,7,5],true,4) [2426] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,0,4,2],true,5) [2023] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([7,7,7,4],true,5) [2346,3345,2347,2348,2349] ⟨75,54,5,552,5,2,3,2⟩)
          .empty)))

def mtree_H5_n130 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,7],false,3) [766] ⟨42,43,3,441,1,4,0,3⟩)
          (.leaf ([0,0,5,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([0,5,2,6],true,4) [2728] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,1,7,5],false,1) [3033] ⟨78,59,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩)
          (.leaf ([0,2,5,4,7],true,0) [2440] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,6,7,1],true,4) [2484,3217,2485,2486] ⟨83,64,3,403,7,3,6,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,5],true,4) [1463] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,7,1,6,5],false,0) [2990,2992,2993,2994] ⟨47,41,2,337,4,2,3,0⟩))
        (.br
          (.leaf ([7,1,4,6],false,0) [2928,2929,2930,2931,2932] ⟨88,52,1,257,4,0,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,6,4],true,4) [2297,2298,2299] ⟨59,42,5,431,6,2,6,4⟩)
          (.leaf ([0,1,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,2,7,0,7],true,1) [2598] ⟨81,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n131 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4],false,0) [252,253,254,255,256,257] ⟨54,33,1,257,2,0,4,4⟩)
          (.leaf ([0,0,5,2,6],false,0) [2730,2732,2733] ⟨89,60,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([4,5,7,1],true,4) [2664] ⟨75,54,5,529,11,7,10,2⟩)
          (.leaf ([0,4,5,6,7],false,1) [2126] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,6,5],true,4) [1746] ⟨52,42,3,441,1,4,0,4⟩)
          (.leaf ([0,2,7,1,6],false,0) [2529,2531,2532,2533] ⟨88,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([7,2,6,5],true,4) [1960] ⟨123,90,6,730,11,12,5,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,6],false,0) [1044,1045,1046,1047,1048] ⟨62,47,2,383,2,0,4,3⟩)
          (.leaf ([0,7,7,5,7],false,3) [2290] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([6,2,4,5],false,0) [2775,2776,1915,1916] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩)
          (.leaf ([6,7,4,7,5],true,5) [2060] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,5,7],false,2) [2290] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n132 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,7],true,4) [692,693,694] ⟨67,48,4,456,5,2,3,3⟩)
          (.leaf ([1,7,4,5,7],true,0) [2404] ⟨83,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([5,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩)
          (.leaf ([0,7,2,6,7],false,2) [3104] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,7],false,4) [2086] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,6,7,5,4],false,0) [2557,2273,2274,2275] ⟨86,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([7,5,7,7],true,5) [2152,3196,2153,2154] ⟨72,54,5,555,5,2,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,5],true,5) [1379] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([2,6,7,0,5],true,1) [2883] ⟨59,42,5,591,11,7,8,4⟩))
        (.br
          (.leaf ([6,7,5,7],false,0) [2565,2889,2294,2295,2296] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,1,7],false,4) [2541] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,6,7,7],true,0) [2219] ⟨83,58,4,418,11,5,9,1⟩))
        (.br
          (.leaf ([0,2,7,4,6],false,0) [2551,2250,2251,2252] ⟨88,52,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n133 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,5],false,0) [459,460,461,462,463,464] ⟨47,36,2,337,2,0,3,5⟩)
          (.leaf ([1,6,4,7,7],true,0) [2819] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,6,5],true,4) [2306] ⟨52,45,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,7,7],false,1) [2396] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([4,0,6,5,7],true,3) [3209] ⟨59,42,5,585,11,7,9,4⟩))
        (.br
          (.leaf ([7,4,7,1],true,4) [2415,3148,2416,2417] ⟨83,53,3,403,7,3,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,7],false,3) [1214] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,4,0,7,2],true,4) [2328,2329] ⟨89,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,0,5,2],true,5) [2827] ⟨75,54,5,544,11,6,10,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,1],true,5) [2452,2453,2454] ⟨72,45,3,403,5,3,3,2⟩)
          (.leaf ([0,1,4,7,7],true,0) [2079] ⟨83,58,4,418,11,5,9,1⟩))
        (.br
          (.leaf ([0,2,4,6,5],false,0) [2409,2046,2047] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n134 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,7],true,4) [862,863,864] ⟨67,48,4,456,6,2,5,3⟩)
          (.leaf ([0,7,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([5,7,1,4],true,5) [2505,2506,2507] ⟨75,54,4,492,5,2,3,2⟩)
          (.leaf ([0,7,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,6,0,7],true,1) [2217,2218] ⟨50,49,5,591,8,2,8,2⟩)
          (.leaf ([6,4,7,1,7],true,5) [2537] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,7,2,7],true,0) [3265,3266,3267] ⟨83,55,5,517,11,5,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,2,4],true,3) [1562] ⟨123,90,5,653,11,12,5,2⟩)
          (.leaf ([0,7,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,1,0,6],true,1) [2995,2996,2997] ⟨88,57,5,591,8,4,8,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,0,7],true,1) [2598] ⟨81,60,5,591,10,4,9,1⟩)
          (.leaf ([0,1,7,7,7],false,3) [2393] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([0,4,6,5,7],false,5) [2187] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n135 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n119 mtree_H5_n120)
        (.br mtree_H5_n121 mtree_H5_n122))
      (.br
        (.br mtree_H5_n123 mtree_H5_n124)
        (.br mtree_H5_n125 mtree_H5_n126)))
    (.br
      (.br
        (.br mtree_H5_n127 mtree_H5_n128)
        (.br mtree_H5_n129 mtree_H5_n130))
      (.br
        (.br mtree_H5_n131 mtree_H5_n132)
        (.br mtree_H5_n133 mtree_H5_n134)))

def mtree_H5_n136 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,1) [11,12,13,14] ⟨8,12,3,150,7,2,8,9⟩)
          (.leaf ([0,4,0,6,2],false,0) [2670,2196,2197] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([2,7,7,7],true,5) [2389,2390,2391,2392] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,2,4,5,6],false,1) [2032] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,4],false,1) [1571] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,5,7,1],true,5) [3183,2453,2454] ⟨91,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,1,6,7],true,4) [3001,3002,3003] ⟨70,50,5,591,6,4,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,4,7],false,0) [869,870,871,872,873] ⟨64,48,2,356,2,0,5,3⟩)
          (.leaf ([0,7,6,4,7],false,0) [2475,3205,2176,2177] ⟨83,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,7,1,5],true,3) [2753,2754,2755] ⟨78,59,5,545,6,4,6,1⟩)
          (.leaf ([0,7,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩)
          (.leaf ([0,0,7,6,4],true,3) [2685] ⟨52,45,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,7,2,7],false,2) [3274] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n137 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,7],true,3) [473,474,475,476] ⟨67,48,3,379,5,2,3,8⟩)
          (.leaf ([0,6,4,7,7],false,0) [2435,2089,2090,2091] ⟨87,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,6,5],false,0) [2568,2309,2310,2311,2312] ⟨75,54,2,430,2,0,3,2⟩)
          (.leaf ([0,6,4,5,7],false,1) [2811] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,7],false,0) [1950,1951,1952,1953] ⟨82,49,2,356,4,0,5,1⟩)
          (.leaf ([4,0,7,1,7],true,3) [3291] ⟨78,59,5,591,11,6,9,1⟩))
        (.br
          (.leaf ([7,4,7,1],false,0) [2421,2422,3151,2423,2424,2425] ⟨82,60,3,403,5,3,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,4,7,7,1],false,0) [2587,2589,2590,2591,2592] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,5,7,1],true,5) [2829] ⟨67,48,5,471,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,4],true,5) [2133,2134,2135] ⟨75,54,5,552,5,2,3,2⟩)
          (.leaf ([0,1,4,7,7],false,5) [2086] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n138 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,5],true,5) [263,264,265,266] ⟨39,30,5,373,6,2,3,6⟩)
          (.leaf ([0,0,5,2,7],false,5) [2739] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([0,5,7,4],true,3) [2665] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,5,7,6],false,1) [2144] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,5],false,0) [1748,1749,1750,1751,1752,1753] ⟨47,36,2,424,2,0,3,2⟩)
          (.leaf ([0,2,7,1,7],false,3) [2540] ⟨83,60,5,529,11,4,9,1⟩))
        (.br
          (.leaf ([7,2,6,5],false,0) [2612,1962,3099,1963,1964] ⟨47,44,2,430,2,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,7],true,4) [1053,1054,1055] ⟨83,60,5,591,6,2,8,4⟩)
          (.leaf ([0,7,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([6,2,4,7],true,4) [2778,1926] ⟨67,48,5,591,6,2,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,0,7],true,1) [2381,2382,2383] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,7,5,4,6],true,4) [2094] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([7,7,6,4],true,4) [2297,3323,2298,2299] ⟨59,42,5,431,6,2,6,4⟩)
          .empty)))

def mtree_H5_n139 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,7],false,0) [699,700,701,702,703] ⟨64,48,1,257,4,0,3,3⟩)
          (.leaf ([0,7,4,5,7],false,5) [2038] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,2,7,7],true,5) [2011,2012,2013] ⟨90,66,5,591,6,2,6,3⟩)
          (.leaf ([0,7,2,7,1],true,5) [3107,2621,2622] ⟨91,61,3,403,7,3,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,6],true,4) [2094] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,1,5,4],true,5) [2948,2949] ⟨91,66,5,591,9,4,6,0⟩))
        (.br
          (.leaf ([7,5,7,7],false,0) [2468,2157,3198,2158,2159,2160] ⟨76,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,7,7,1],true,5) [2894] ⟨58,52,5,587,11,6,9,1⟩))
        (.br
          (.leaf ([6,0,7,2],false,0) [2688,2892,2335,2336,2337] ⟨41,34,2,430,4,0,5,4⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,5],true,4) [2548] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,6,7,7],false,5) [2224] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,7,4,7],false,3) [2260] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n140 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],true,4) [146,147,148,149] ⟨31,30,3,317,5,2,3,6⟩)
          (.leaf ([0,4,7,7,5],false,3) [2691] ⟨70,53,5,529,11,6,10,2⟩))
        (.br
          (.leaf ([4,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩)
          (.leaf ([0,2,6,7,7],false,1) [2226] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],true,4) [1666,1667,1668,1669] ⟨67,48,4,456,5,2,3,3⟩)
          (.leaf ([0,7,7,4,7],true,0) [3305,2553,2554] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,4,6],false,1) [3077] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,1],true,4) [946,947,948,949] ⟨67,48,3,403,7,3,5,3⟩)
          (.leaf ([0,0,7,2,7],false,0) [3276,3278,3279,3280] ⟨91,60,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([5,7,6,7],false,2) [2320] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,7,7,6],false,1) [2376] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,7],false,0) [2292,2293,2294,2295,2296] ⟨82,49,2,356,4,0,3,1⟩)
          (.leaf ([0,6,2,5,7],true,0) [2609] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,7,4,6],true,4) [2243,3302,2244,2245] ⟨66,61,5,591,6,2,6,1⟩)
          .empty)))

def mtree_H5_n141 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,4],true,3) [618] ⟨123,90,5,653,11,12,5,2⟩)
          (.leaf ([0,6,7,4,7],false,0) [2556,2264,2265,2266] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,2,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,2,4,5],true,5) [3073,1912] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,0,5],true,1) [2028,2029] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,0,2,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,0,5,2],false,0) [2661,2112,3174,2113,2114] ⟨72,60,2,430,4,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,4],false,0) [1298,1299,1300,1301,1302,1303] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,5,7,7,1],false,3) [2586] ⟨83,60,4,430,11,4,9,1⟩))
        (.br (.leaf ([6,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,1],false,0) [2488,2489,2490,2491,2492] ⟨75,41,3,403,5,3,3,2⟩)
          (.leaf ([0,1,5,7,7],false,5) [2155] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,2,5,7,7],false,0) [2468,2158,2159,2160] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n142 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,6,7],false,3) [2320] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([4,6,7,7],false,0) [2501,2226,2227,2228,2229] ⟨50,49,2,430,2,0,3,2⟩)
          (.leaf ([0,5,4,7,6],false,1) [2073] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,6],false,0) [1869,1870,1871,1872,1873,1874,1875] ⟨62,47,2,383,2,0,3,3⟩)
          (.leaf ([0,4,2,7,7],true,0) [2633,2634] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,2,7,7],false,0) [2635,2016,3127,2017,2018,2019] ⟨76,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,1],true,5) [1127,1128,1129,1130] ⟨58,45,3,403,5,3,3,2⟩)
          (.leaf ([0,4,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([6,0,4,2],false,0) [2714,2806,2026,2027] ⟨41,34,2,430,4,0,5,4⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,7,6],true,4) [2068,2069,2070] ⟨70,53,5,591,6,2,6,1⟩)
          (.leaf ([0,1,4,0,5],true,1) [2029] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([7,7,7,4],false,0) [2593,2352,3347,2353,2354,2355,2356] ⟨72,60,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n143 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,4],true,4) [773,774,775,776] ⟨46,35,4,456,5,2,3,3⟩)
          (.leaf ([0,7,5,4,7],false,2) [3170] ⟨67,48,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([0,5,2,7],true,0) [2734,2735] ⟨83,55,5,517,11,5,8,1⟩)
          (.leaf ([0,7,1,7,7],false,1) [3068] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,7],false,0) [2156,2157,2158,2159,2160] ⟨76,49,2,356,4,0,3,1⟩)
          (.leaf ([0,2,5,6,4],false,0) [2445,2118,2119] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([7,6,7,1],false,0) [2488,2489,3219,2490,2491,2492] ⟨75,41,3,403,5,3,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,0,7],true,1) [1471,1472,1473] ⟨27,18,5,502,8,2,8,8⟩)
          (.leaf ([0,7,1,6,7],true,0) [3000] ⟨83,53,3,329,10,6,9,1⟩))
        (.br (.leaf ([7,1,4,7],true,4) [2934,2935,2936] ⟨83,60,5,591,8,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,4],false,0) [2566,2302,2303,2304,2305] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,1,7,6,5],false,0) [2308,2310,2311,2312] ⟨78,36,2,424,4,2,3,0⟩))
        (.br (.leaf ([0,2,7,7,7],false,3) [2393] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n144 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],true,4) [82,83,84,85] ⟨43,30,4,431,5,2,3,6⟩)
          (.leaf ([0,4,7,5,7],false,3) [2684] ⟨68,53,5,529,11,6,10,2⟩))
        (.br
          (.leaf ([4,2,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,5,7,4],true,5) [2134,2135] ⟨86,65,5,552,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],false,1) [1626] ⟨68,53,5,529,10,4,9,2⟩)
          (.leaf ([0,0,7,2,4],false,0) [3240,3242,3243,3244] ⟨91,60,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([7,1,7,6],false,0) [3044,3045,3046,3047,3048,3049] ⟨71,52,1,257,4,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,4],true,3) [908] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,6,0,7],true,1) [3228,2218] ⟨60,51,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,7,4,6],false,0) [2551,2249,2250,2251,2252] ⟨88,52,2,430,2,0,3,1⟩)
          (.leaf ([0,7,7,4,6],false,1) [2249] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,7],false,4) [2261] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,7,1,6],false,2) [2528] ⟨83,44,5,529,10,6,9,1⟩) .empty)))

def mtree_H5_n145 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,4],false,0) [543,544,545,546,547,548,549] ⟨54,33,1,257,2,0,3,4⟩)
          (.leaf ([0,0,6,2,5],false,0) [2849,2851,2852] ⟨70,53,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,6,7,1,5],false,1) [2867] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,4],false,0) [1983,1984,1985,1986,1987] ⟨72,52,2,356,4,0,5,1⟩)
          (.leaf ([0,2,7,1,5],true,4) [2514] ⟨75,54,3,441,3,6,2,2⟩))
        (.br
          (.leaf ([7,4,7,7],false,0) [2435,2088,3164,2089,2090,2091] ⟨76,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([2,5,6,0,7],true,1) [2217] ⟨50,49,5,591,11,6,10,2⟩))
        (.br (.leaf ([0,6,2,5],true,5) [2848] ⟨83,60,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,4,7],true,4) [2170,2171] ⟨91,66,5,591,6,2,6,2⟩)
          (.leaf ([0,1,5,6,7],true,0) [2122] ⟨67,48,5,471,9,7,6,3⟩))
        (.br (.leaf ([0,2,5,4,7],true,5) [2103] ⟨80,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n146 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([0,4],true,1) [325,326,327,328] ⟨27,18,5,409,8,2,8,8⟩)
          (.leaf ([0,5,7,1,4],true,5) [2506,2507] ⟨91,66,4,492,8,2,6,0⟩))
        (.br
          (.leaf ([4,6,5,7],false,0) [2481,2189,2190,2191] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,4,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([7,7,1],false,1) [1811] ⟨70,53,4,430,11,4,9,2⟩)
          (.leaf ([0,4,2,5,7],false,5) [1949] ⟨51,36,3,259,4,7,0,5⟩))
        (.br
          (.leaf ([7,2,7,4],false,0) [2707,1984,3113,1985,1986,1987] ⟨72,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,7],true,5) [1090,1091,1092] ⟨72,54,5,555,5,2,3,4⟩)
          (.leaf ([0,7,7,7,5],true,5) [3348,2359,2360,2361] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([6,2,7,1],false,0) [2623,2791,2625,2626,2627] ⟨64,48,3,403,7,3,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,5,7],false,0) [2407,2040,2041,2042] ⟨82,60,2,430,2,0,3,1⟩)
          (.leaf ([0,7,7,4,6],true,4) [3302,2244,2245] ⟨66,61,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,7,6,7],false,2) [2320] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n147 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,4],true,3) [738] ⟨65,48,3,441,1,4,0,3⟩)
          (.leaf ([0,7,4,7,6],true,5) [2071] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,4,7,5],true,3) [2718] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,1,4,5],false,1) [2919] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,7],true,4) [2123] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,7,5,4],false,2) [3311] ⟨59,42,4,332,11,7,9,4⟩))
        (.br
          (.leaf ([7,6,5,4],false,0) [2476,2180,3207,2181,2182] ⟨28,27,2,430,2,0,3,4⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,6,2],true,3) [1421,1422,1423] ⟨73,58,5,591,6,2,7,3⟩)
          (.leaf ([0,7,1,4,7],false,0) [2942,2944,2945,2946] ⟨91,52,1,257,4,0,3,0⟩))
        (.br
          (.leaf ([6,7,7,7],true,4) [2907,2386,2387,2388] ⟨67,48,5,591,6,2,6,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,5,4],false,2) [2270] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,7,4,7],false,0) [2262,2264,2265,2266] ⟨91,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([1,2,7,6,7],true,0) [2570] ⟨72,54,5,544,11,6,10,2⟩) .empty)))

def mtree_H5_n148 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6],true,3) [209,210,211,212] ⟨47,36,3,379,5,2,3,5⟩)
          (.leaf ([0,5,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([0,4,2,7],true,5) [2654,2655] ⟨49,40,5,555,6,2,4,3⟩)
          (.leaf ([0,2,7,7,4],false,3) [2350] ⟨131,96,7,803,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],true,0) [1710,1711,1712,1713] ⟨62,39,5,498,9,5,6,3⟩)
          (.leaf ([0,2,5,7,1],false,0) [2455,2457,2458,2459] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([7,2,5,6],false,1) [3087] ⟨75,54,5,544,11,6,10,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,7],true,0) [1006,1007,1008,1009] ⟨64,39,4,418,9,5,6,3⟩)
          (.leaf ([0,7,7,4,7],false,2) [3308] ⟨81,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([5,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,0,7,2],true,4) [2327,2328,2329] ⟨72,60,5,591,6,2,6,1⟩)
          (.leaf ([6,7,1,4,7],true,5) [2937] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,5,4],false,2) [2270] ⟨131,96,7,803,18,10,13,1⟩) .empty)))

def mtree_H5_n149 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,7],false,3) [664] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([1,6,7,7,7],true,0) [2906] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([5,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,2,5,7],true,3) [3090] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,7],false,4) [2053] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩))
        (.br
          (.leaf ([7,5,7,1],false,0) [2455,2456,3185,2457,2458,2459] ⟨82,60,3,403,5,3,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,5],true,3) [1349,1350,1351] ⟨51,36,5,446,6,2,8,5⟩)
          (.leaf ([0,6,5,7,7],true,0) [2465,2466] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,7,4,7],false,4) [2261] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,4],false,0) [2509,2510,2511,2512,2513] ⟨72,42,0,156,2,2,3,1⟩)
          (.leaf ([0,1,6,5,7],false,5) [2187] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,6,0,7],true,1) [2496] ⟨81,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n150 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,7],false,2) [422] ⟨51,36,3,259,1,4,0,5⟩)
          (.leaf ([0,6,0,4,2],true,5) [2805] ⟨81,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([0,7,5,4],true,3) [2682] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,1,7],false,1) [2543] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,7],true,0) [1924] ⟨81,58,4,418,11,5,9,1⟩)
          (.leaf ([4,0,7,5,6],true,3) [2884] ⟨131,96,9,979,18,10,13,1⟩))
        (.br
          (.leaf ([7,4,5,7],false,0) [2407,2040,3139,2041,2042] ⟨82,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,7],false,0) [1178,1179,1180,1181,1182,1183] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,4,7,1,5],false,0) [2519,2521,2522,2523] ⟨81,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([6,4,7,7],true,0) [2819,2432,2433] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,4,7],false,4) [2441] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,7,7,7],false,1) [3362] ⟨83,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n151 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,7],false,3) [833] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,5,7,6],false,0) [2462,3190,2145,2146,2147] ⟨71,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,6,7,1],true,5) [2487] ⟨80,60,4,430,11,4,9,1⟩)
          (.leaf ([0,7,0,5,2],false,1) [2112] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,7],true,5) [2186] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([6,2,7,7,5],true,5) [2358] ⟨75,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,6,7,7],false,0) [2501,2226,3232,2227,2228,2229] ⟨50,49,2,430,2,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,5],false,0) [1520,1521,1522,1523,1524,1525] ⟨64,47,0,168,3,1,3,3⟩)
          (.leaf ([0,7,1,7,7],false,5) [3066] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,1,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,1],false,0) [2587,2588,2589,2590,2591,2592] ⟨82,60,3,403,5,3,3,1⟩)
          (.leaf ([0,1,7,7,5],true,5) [2359,2360,2361] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,4,5,6,7],false,5) [2124] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n152 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n136 mtree_H5_n137)
        (.br mtree_H5_n138 mtree_H5_n139))
      (.br
        (.br mtree_H5_n140 mtree_H5_n141)
        (.br mtree_H5_n142 mtree_H5_n143)))
    (.br
      (.br
        (.br mtree_H5_n144 mtree_H5_n145)
        (.br mtree_H5_n146 mtree_H5_n147))
      (.br
        (.br mtree_H5_n148 mtree_H5_n149)
        (.br mtree_H5_n150 mtree_H5_n151)))

def mtree_H5_n153 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,5) [49,50,51,52] ⟨31,30,3,317,5,3,3,6⟩)
          (.leaf ([0,4,6,7,7],false,0) [2501,2227,2228,2229] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,2,5,6],false,0) [2607,1943,1944,1945] ⟨61,60,2,430,2,0,5,1⟩)
          (.leaf ([0,2,4,7,6],false,1) [2073] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,6],true,4) [1598,1599,1600,1601] ⟨66,61,5,591,6,2,6,3⟩)
          (.leaf ([0,7,0,6,2],true,4) [3214,2193] ⟨73,58,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,1,7,4],false,0) [3020,3021,3022,3023,3024,3025] ⟨72,52,1,257,4,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,6],true,5) [887] ⟨51,36,3,259,4,7,0,5⟩)
          (.leaf ([0,7,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([5,7,1,7],false,2) [2540] ⟨83,60,5,529,11,4,9,1⟩)
          (.leaf ([0,0,7,2,6],false,1) [3261] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,6],true,4) [2243,2244,2245] ⟨66,61,5,591,6,2,6,1⟩)
          (.leaf ([0,5,4,7,6],true,4) [2719] ⟨44,39,4,456,5,6,3,2⟩))
        (.br (.leaf ([7,7,1,5],true,4) [2676] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n154 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,1],false,0) [503,504,505,506,507,508,509] ⟨30,23,3,403,5,3,3,4⟩)
          (.leaf ([0,6,5,7,1],true,4) [2451] ⟨70,53,5,483,10,6,9,1⟩))
        (.br
          (.leaf ([4,0,7,2],true,4) [2327,2328,2329] ⟨72,60,5,591,6,2,6,1⟩)
          (.leaf ([0,6,5,7,4],true,5) [2831] ⟨67,48,5,471,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,7],true,0) [1966] ⟨83,58,4,418,11,5,9,1⟩)
          (.leaf ([0,2,4,7,1],false,0) [2421,2423,2424,2425] ⟨87,64,3,403,5,3,3,0⟩))
        (.br
          (.leaf ([7,4,7,6],false,0) [2429,2073,3157,2074,2075,2076] ⟨61,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,7],false,3) [1237] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([2,5,4,0,7],true,1) [2077] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([6,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,7],true,5) [2152,2153,2154] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,5,4,7],false,1) [2106] ⟨82,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,4,0,7],true,1) [2430] ⟨81,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n155 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,7],true,4) [296,297,298,299] ⟨59,42,5,529,6,2,8,4⟩)
          (.leaf ([0,5,0,6,2],false,0) [2670,2196,2197] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([4,5,7,7],false,4) [2155] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,6,7,5],false,1) [2213] ⟨54,41,5,591,11,7,10,3⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],false,0) [1772,1773,1774,1775,1776,1777] ⟨69,40,2,430,2,0,3,3⟩)
          (.leaf ([0,2,7,7,1],false,3) [2586] ⟨83,60,4,430,11,4,9,1⟩))
        (.br
          (.leaf ([7,2,6,7],false,0) [2616,1971,3105,1972,1973] ⟨69,53,2,430,2,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,0,5],true,1) [1076,1077,1078] ⟨59,42,5,591,8,2,8,4⟩)
          (.leaf ([0,7,7,6,7],false,2) [3334] ⟨75,59,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,5,6],true,3) [2784,2785] ⟨91,66,5,591,6,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,0,5],true,1) [2401] ⟨131,96,8,880,18,10,13,1⟩)
          (.leaf ([6,7,5,7,7],true,5) [2152] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,6,5],false,2) [2307] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n156 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,6],true,5) [719] ⟨83,60,3,441,1,4,0,2⟩)
          (.leaf ([0,7,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([5,4,6,7],true,0) [2411,2412] ⟨91,66,5,591,9,5,6,3⟩)
          (.leaf ([0,7,2,7,6],false,0) [2630,3119,2003,2004,2005] ⟨61,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,6,5,4],true,5) [2178] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([7,6,4,7],true,4) [2170,3203,2171] ⟨83,65,5,591,6,2,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,4],false,0) [1400,1401,1402,1403,1404] ⟨28,27,2,332,2,0,3,4⟩)
          (.leaf ([0,7,1,4,6],true,5) [2926] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([6,7,7,4],false,0) [2593,2898,2353,2354,2355,2356] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,7],true,0) [2552,2553,2554] ⟨83,58,5,517,9,5,6,1⟩)
          (.leaf ([0,1,7,4,6],false,3) [2247] ⟨67,48,3,317,9,7,6,3⟩))
        (.br (.leaf ([0,2,7,5,7],true,5) [2288,2289] ⟨86,65,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n157 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4],true,3) [179] ⟨56,48,3,441,1,4,0,7⟩)
          (.leaf ([0,4,7,7,7],false,3) [2693] ⟨68,53,5,529,11,6,10,2⟩))
        (.br
          (.leaf ([0,4,2,5],true,4) [2636] ⟨56,48,3,379,4,7,2,3⟩)
          (.leaf ([0,2,7,4,7],false,1) [2263] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,4],false,1) [1687] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,7,7,1],false,3) [2586] ⟨83,60,4,430,11,4,9,1⟩))
        (.br
          (.leaf ([7,2,4,7],false,0) [2699,1931,3083,1932,1933] ⟨82,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,5],true,4) [979] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([0,7,7,4,5],false,0) [2549,3301,2240,2241,2242] ⟨81,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([5,7,7,1],false,2) [2586] ⟨83,60,4,430,11,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,5],false,0) [2308,2309,2310,2311,2312] ⟨75,36,2,424,4,2,3,2⟩)
          (.leaf ([0,0,2,7,6],true,3) [2798,2799] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,4,7],true,5) [2257,3307,2258,2259] ⟨72,54,5,555,5,2,3,2⟩)
          .empty)))

def mtree_H5_n158 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,6],true,3) [642,643,644] ⟨47,36,5,446,8,4,6,5⟩)
          (.leaf ([0,6,0,7,2],true,5) [2891] ⟨58,55,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,2,4,7],false,0) [2699,1931,1932,1933] ⟨82,60,2,430,2,0,5,1⟩)
          (.leaf ([0,7,2,4,7],true,5) [3081,1928] ⟨80,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,7],false,0) [2039,2040,2041,2042] ⟨82,49,2,356,4,0,3,1⟩)
          (.leaf ([0,5,2,0,6],true,1) [1965] ⟨83,60,5,529,10,4,10,1⟩))
        (.br (.leaf ([7,5,6,7],true,4) [2123] ⟨83,60,5,529,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,7],true,4) [1327] ⟨70,53,5,505,10,4,9,2⟩)
          (.leaf ([0,6,4,7,1],false,0) [2421,2423,2424,2425] ⟨87,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,7,4,5],true,5) [2875] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,7],true,0) [2497,2498,2499] ⟨50,46,5,591,9,5,6,2⟩)
          (.leaf ([0,1,6,4,7],false,1) [2175] ⟨50,49,5,591,11,6,10,2⟩))
        (.br (.leaf ([1,2,6,5,7],true,0) [2478] ⟨59,42,5,585,11,7,9,4⟩) .empty)))

def mtree_H5_n159 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,6],true,3) [399,400,401,402] ⟨47,42,3,379,5,2,3,4⟩)
          (.leaf ([0,5,7,7,6],false,3) [2374] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([4,7,1,6],false,2) [2679] ⟨115,84,9,855,26,14,19,3⟩)
          (.leaf ([0,5,0,6,2],false,1) [2195] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],false,0) [1902,1903,1904,1905,1906,1907,1908] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,5,7,0,4],true,1) [2231,2232] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,5,6],false,1) [3133] ⟨35,24,5,399,11,7,10,7⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,6],true,5) [1154] ⟨80,60,3,441,1,4,0,2⟩)
          (.leaf ([0,4,6,5,7],true,0) [2479] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,4,7,1],true,4) [2812,2416,2417] ⟨67,48,3,403,7,3,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,7],false,0) [2435,2088,2089,2090,2091] ⟨76,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,4,5,7],false,5) [2038] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,7,7,6],false,1) [3352] ⟨65,52,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n160 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,6],true,4) [806,807,808,809] ⟨44,39,4,456,5,4,3,2⟩)
          (.leaf ([1,7,5,6,7],true,0) [2447] ⟨72,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([5,6,4,7],true,4) [2744] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,4,7,1],false,1) [2422] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,7],false,4) [2173] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,2,7,4,6],true,4) [2244,2245] ⟨66,61,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,6,7,5],false,0) [2495,2213,3224,2214,2215,2216] ⟨54,41,2,430,2,0,3,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,4],true,4) [1495,1496,1497,1498] ⟨67,48,4,456,5,4,3,3⟩)
          (.leaf ([0,7,1,7,6],true,5) [3042] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([7,1,5,4],false,0) [2951,2952,2953,2954,2955] ⟨72,42,2,310,2,2,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,7,6,7],false,0) [2322,2324,2325,2326] ⟨69,40,2,430,4,2,3,0⟩))
        (.br (.leaf ([0,0,4,2,7],true,5) [2655] ⟨80,66,5,591,6,2,8,0⟩) .empty)))

def mtree_H5_n161 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,1) [115,116,117,118] ⟨35,24,4,399,8,2,8,7⟩)
          (.leaf ([0,4,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,2,7,1],true,4) [2617,2618,2619] ⟨83,53,3,403,7,3,6,1⟩)
          (.leaf ([0,2,6,4,7],false,1) [2175] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,4,5],false,0) [1644,1645,1646,1647,1648,1649] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,7,7,1,6],false,0) [2529,3290,2531,2532,2533] ⟨88,47,0,168,3,1,3,0⟩))
        (.br
          (.leaf ([7,1,7,7],false,0) [3067,3068,3069,3070,3071,3072] ⟨76,52,1,257,4,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,0,6],true,1) [926] ⟨83,60,5,529,10,4,10,3⟩)
          (.leaf ([0,0,7,2,5],false,0) [3250,3252,3253,3254] ⟨70,53,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,6,7],false,1) [2323] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,6],true,5) [2279] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,6,2,4,5],false,0) [2775,1915,1916] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,7,1,7],false,4) [2681] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n162 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,6],false,0) [579,580,581,582,583,584,585] ⟨61,47,1,257,2,0,3,4⟩)
          (.leaf ([0,6,7,4,5],true,5) [2875] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([4,7,0,7],true,1) [2381,2382,2383] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,6,7,7,4],true,5) [2897] ⟨58,55,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,7],true,0) [2007] ⟨83,58,4,418,11,5,9,1⟩)
          (.leaf ([0,0,4,2,5],true,4) [2636] ⟨56,48,3,379,4,7,2,3⟩))
        (.br (.leaf ([7,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,7],false,0) [1272,1273,1274,1275,1276] ⟨67,40,2,430,2,0,3,3⟩)
          (.leaf ([0,5,7,1,7],false,3) [2540] ⟨83,60,5,529,11,4,9,1⟩))
        (.br (.leaf ([6,7,1,4],true,5) [2864] ⟨83,47,5,591,11,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5,7],true,0) [2478,2479] ⟨59,42,5,585,9,5,6,4⟩)
          (.leaf ([0,1,5,7,6],true,5) [2142] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,2,5,6,7],false,0) [2450,2127,2128] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n163 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,6],false,0) [345,346,347,348,349,350] ⟨61,48,1,257,2,0,3,4⟩)
          (.leaf ([0,5,7,4,7],true,5) [2258,2259] ⟨80,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,6,7,5],true,4) [2210] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,7,7,5],false,1) [2364] ⟨78,59,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,5],true,4) [1843] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,4,2,6,7],false,0) [2616,1972,1973] ⟨70,53,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([7,2,7,6],false,0) [2630,2002,3119,2003,2004,2005] ⟨61,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,7],true,0) [1109,1110,1111] ⟨83,58,4,418,9,5,6,3⟩)
          (.leaf ([0,0,7,7,7],true,3) [3355,3356,3357] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,6,7],false,4) [2413] ⟨42,43,3,441,4,7,2,3⟩)
          (.leaf ([6,7,0,7,2],true,5) [2330] ⟨67,48,5,493,7,7,5,3⟩))
        (.br
          (.leaf ([7,7,7,1],true,5) [2582,3341,2583,2584,2585] ⟨72,45,3,403,5,3,3,2⟩)
          .empty)))

def mtree_H5_n164 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,0,6],true,1) [756,757,758] ⟨67,48,5,591,8,4,8,3⟩)
          (.leaf ([0,7,4,7,7],false,5) [2086] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,4,7,7],false,4) [2086] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,1,6,7],true,4) [3002,3003] ⟨73,50,5,591,6,4,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,6],true,4) [2141] ⟨70,53,5,505,10,4,9,1⟩)
          (.leaf ([6,2,4,7,1],true,5) [2418] ⟨72,45,5,555,5,7,3,2⟩))
        (.br
          (.leaf ([7,6,5,7],false,0) [2481,2189,3213,2190,2191] ⟨28,27,2,430,2,0,3,4⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,4],true,3) [1447] ⟨83,60,3,441,1,4,0,7⟩)
          (.leaf ([0,7,1,5,7],false,2) [2972] ⟨62,47,5,520,11,6,10,2⟩))
        (.br (.leaf ([7,1,4,5],false,1) [2917] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,7,5,7],true,5) [2288,2289] ⟨86,65,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,7,7,5],false,3) [2362] ⟨78,59,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n165 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7],false,2) [236] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([1,5,4,7,7],true,0) [2431] ⟨76,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([4,5,6,7],true,0) [2447,2448] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,0,4,2,6],false,1) [2647] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,4],true,4) [1731,1732,1733,1734] ⟨59,42,4,431,5,2,3,4⟩)
          (.leaf ([0,2,7,1,5],true,5) [2516,2517] ⟨91,59,5,545,6,4,6,0⟩))
        (.br
          (.leaf ([7,2,5,7],false,0) [2610,1951,3094,1952,1953] ⟨82,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,5],true,5) [1031,1032,1033] ⟨43,30,5,373,6,2,3,6⟩)
          (.leaf ([0,7,7,5,6],false,0) [2560,3315,2283,2284,2285] ⟨86,52,2,430,2,0,3,0⟩))
        (.br (.leaf ([5,7,7,7],false,4) [2394] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([6,7,1,7,7],true,5) [3061] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,7,5,7],true,3) [3316,3317,3318] ⟨78,59,5,591,6,2,6,1⟩) .empty)))

def mtree_H5_n166 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,6],true,4) [682,683,684] ⟨75,53,4,456,5,4,3,2⟩)
          (.leaf ([0,7,4,0,5],true,1) [3132,2029] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,2,7,4],false,0) [2707,1984,1985,1986,1987] ⟨72,60,2,430,2,0,5,1⟩)
          (.leaf ([0,7,2,6,5],false,0) [2612,3099,1963,1964] ⟨47,44,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,6],false,0) [2072,2073,2074,2075,2076] ⟨61,48,2,383,4,1,3,1⟩)
          (.leaf ([0,0,6,2,5],true,4) [2847] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([7,5,7,6],false,0) [2462,2144,3190,2145,2146,2147] ⟨71,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,7],false,3) [1369] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,6,7,1,7],true,5) [2872] ⟨83,47,5,591,11,6,9,1⟩))
        (.br (.leaf ([6,7,5,7],true,0) [2887,2562,2563] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,6],false,0) [2529,2530,2531,2532,2533] ⟨88,47,0,168,3,1,3,1⟩)
          (.leaf ([0,1,6,7,5],true,5) [2211] ⟨78,59,5,529,10,4,9,1⟩))
        (.br (.leaf ([0,2,7,4,5],true,5) [2235,2236] ⟨54,41,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n167 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,4,7,1],true,4) [2416,2417] ⟨89,64,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([4,7,5,7],true,5) [2287,2288,2289] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,5,7,7,4],false,0) [2593,2353,2354,2355,2356] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,0,5],true,1) [1940] ⟨83,60,5,529,10,4,10,1⟩)
          (.leaf ([0,7,1,0,7],true,1) [3054,3055] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,6,7],true,4) [2051,3145,2052] ⟨73,58,5,591,6,2,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,6],false,0) [1199,1200,1201,1202,1203] ⟨35,24,2,383,2,0,4,7⟩)
          (.leaf ([0,4,7,1,7],false,0) [2542,2544,2545,2546] ⟨91,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([6,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,6,7],true,4) [2123] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,4,7,6],true,5) [2071] ⟨80,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([1,2,4,5,7],true,0) [2404] ⟨83,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n168 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,6],true,4) [850,851,852] ⟨51,36,4,456,6,2,5,5⟩)
          (.leaf ([0,7,6,4,5],true,5) [2164] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([5,6,7,7],true,4) [2751] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([6,4,5,7,1],true,5) [2452] ⟨72,45,5,555,5,7,3,2⟩))
        (.br
          (.leaf ([0,7,2,5],false,0) [3250,3251,3252,3253,3254] ⟨70,53,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],true,4) [1546,1547,1548,1549] ⟨67,48,4,456,5,4,3,3⟩)
          (.leaf ([0,7,4,7,1],false,2) [3150] ⟨83,52,5,587,11,6,9,1⟩))
        (.br
          (.leaf ([7,1,6,4],false,0) [2983,2984,2985,2986,2987] ⟨28,27,1,257,4,0,3,4⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,7,5],false,0) [2595,2364,2365,2366,2367,2368] ⟨78,59,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,7,7],true,4) [2386,2387,2388] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,4,5,7,7],false,5) [2155] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n169 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n153 mtree_H5_n154)
        (.br mtree_H5_n155 mtree_H5_n156))
      (.br
        (.br mtree_H5_n157 mtree_H5_n158)
        (.br mtree_H5_n159 mtree_H5_n160)))
    (.br
      (.br
        (.br mtree_H5_n161 mtree_H5_n162)
        (.br mtree_H5_n163 mtree_H5_n164))
      (.br
        (.br mtree_H5_n165 mtree_H5_n166)
        (.br mtree_H5_n167 mtree_H5_n168)))

def mtree_H5_n170 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],false,0) [30,31,32,33,34,35,36] ⟨19,12,0,156,1,0,0,9⟩)
          (.leaf ([0,4,6,0,7],true,1) [2218] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,2,5,4],true,3) [2605] ⟨32,30,3,259,4,7,0,6⟩)
          (.leaf ([0,2,4,6,7],true,4) [2052] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,2,5],true,5) [1583,1584,1585,1586] ⟨43,30,5,373,6,2,3,6⟩)
          (.leaf ([0,7,5,7,7],true,0) [3195,2465,2466] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,1,6,7],false,0) [3006,3007,3008,3009,3010] ⟨69,50,1,257,4,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,4],false,0) [878,879,880,881,882] ⟨59,42,2,332,2,0,5,4⟩)
          (.leaf ([0,7,6,5,7],true,5) [2186] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,1,6],false,0) [2529,2530,2531,2532,2533] ⟨88,47,0,168,3,1,3,1⟩)
          (.leaf ([0,7,6,7,5],false,1) [2213] ⟨54,41,5,591,11,7,10,3⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,5],true,4) [2233] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,7,7,6],true,4) [2370,2371,2372] ⟨66,61,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,1,4],true,5) [2505,3282,2506,2507] ⟨75,54,4,492,5,2,3,2⟩)
          .empty)))

def mtree_H5_n171 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,7],false,0) [482,483,484,485,486,487] ⟨42,36,1,257,2,0,3,5⟩)
          (.leaf ([0,6,5,4,7],false,5) [2104] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,4,7,7],false,1) [2822] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,5],true,4) [1960] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([4,0,7,7,7],true,3) [3354] ⟨76,59,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([7,4,7,5],false,0) [2427,2064,3154,2065,2066,2067] ⟨78,59,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,7],true,0) [1230,1231,1232] ⟨64,39,5,471,9,5,6,3⟩)
          (.leaf ([2,5,4,0,6],true,1) [2048] ⟨131,96,9,979,18,10,13,1⟩))
        (.br
          (.leaf ([6,5,7,4],false,0) [2460,2832,2138,2139,2140] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,7,6],false,0) [2462,2144,2145,2146,2147] ⟨71,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,5,4,6],false,0) [2096,2098,2099] ⟨91,66,5,591,5,2,3,0⟩))
        (.br (.leaf ([0,2,4,7,5],true,5) [2061,2062] ⟨91,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n172 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,6],true,5) [281] ⟨75,54,3,379,3,6,2,4⟩)
          (.leaf ([0,5,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([4,5,0,7],true,1) [2148,2149] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,4,6,5,7],false,1) [2189] ⟨28,27,5,585,11,7,9,4⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],true,4) [1766,1767,1768,1769] ⟨70,53,4,456,5,2,3,2⟩)
          (.leaf ([0,2,7,5,7],true,0) [2562,2563] ⟨86,65,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,6,7],true,4) [1967,3103,1968] ⟨70,53,5,591,6,2,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,4,2],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,0,6],true,1) [3328,2314,2315] ⟨88,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([6,2,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,7],false,2) [2393] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,5,6,4],false,2) [3175] ⟨67,48,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([7,7,6,4],false,0) [2566,2302,3325,2303,2304,2305] ⟨28,27,2,430,2,0,3,4⟩)
          .empty)))

def mtree_H5_n173 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,4],false,0) [708,709,710,711,712] ⟨59,42,2,310,2,2,3,4⟩)
          (.leaf ([0,7,4,6,5],false,0) [2409,3141,2046,2047] ⟨47,44,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,0,4,2],true,5) [2022,2023] ⟨91,66,5,591,6,2,7,5⟩)
          (.leaf ([0,7,2,7,5],false,2) [3115] ⟨131,96,8,880,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,1,7,5],true,4) [3026] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,4,5],false,1) [3200] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,7],false,0) [1393,1394,1395,1396,1397] ⟨50,33,2,430,2,0,3,4⟩)
          (.leaf ([0,6,7,7,7],true,0) [2600,2601,2602] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([6,7,7,1],false,0) [2587,2895,2589,2590,2591,2592] ⟨64,48,3,403,5,3,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,6],true,4) [2243,2244,2245] ⟨66,61,5,591,6,2,6,1⟩)
          (.leaf ([0,1,7,4,5],false,3) [2237] ⟨67,48,3,317,9,7,6,3⟩))
        (.br (.leaf ([0,2,7,5,6],true,5) [2559] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n174 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2],true,3) [161,162,163,164] ⟨57,42,4,492,8,2,7,5⟩)
          (.leaf ([0,4,7,7,6],false,0) [2597,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,2,7,7],true,4) [2008,2009,2010] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,2,7,1,7],false,1) [2543] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],false,0) [1676,1677,1678,1679,1680,1681] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,7,7,6,7],true,0) [3332,2571,2572] ⟨91,58,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,4,7],true,4) [1925,3080,1926] ⟨83,60,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,4],true,4) [961,962,963,964] ⟨46,35,4,456,6,2,5,3⟩)
          (.leaf ([0,7,7,1,4],false,0) [2509,3284,2511,2512,2513] ⟨86,42,0,156,2,2,3,0⟩))
        (.br (.leaf ([5,0,7,2],true,5) [2330,2331,2332] ⟨67,48,5,493,6,2,5,3⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,4],false,0) [2301,2302,2303,2304,2305] ⟨28,27,2,430,4,2,3,4⟩)
          (.leaf ([0,6,2,7,1],true,5) [2790] ⟨58,52,5,587,11,6,9,1⟩))
        (.br
          (.leaf ([7,7,4,6],false,0) [2551,2249,3304,2250,2251,2252] ⟨88,52,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n175 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,5],true,3) [630,631,632] ⟨83,60,5,591,8,2,8,4⟩)
          (.leaf ([0,6,7,5,7],true,5) [2888] ⟨62,47,5,520,11,6,10,2⟩))
        (.br
          (.leaf ([5,2,4,7],true,0) [2696,2697] ⟨83,58,5,517,9,5,6,1⟩)
          (.leaf ([0,7,2,4,6],false,2) [3077] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,7],true,0) [2035] ⟨67,48,5,544,11,7,10,3⟩)
          (.leaf ([0,5,2,4,7],true,5) [1928] ⟨80,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,5,6,4],false,0) [2445,2117,3176,2118,2119] ⟨28,27,2,430,2,0,3,4⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,6],false,0) [1310,1311,1312,1313,1314,1315] ⟨67,48,2,383,2,0,3,3⟩)
          (.leaf ([0,6,0,4,2],true,4) [2021] ⟨89,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([6,7,1,7],false,4) [2681] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,5],true,4) [2494] ⟨51,36,3,441,4,7,0,5⟩)
          (.leaf ([0,1,6,4,5],false,0) [2165,2167,2168] ⟨83,33,2,430,2,2,3,0⟩))
        (.br (.leaf ([0,2,6,4,7],true,5) [2172] ⟨36,33,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n176 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,0,7,2],false,0) [2688,2335,2336,2337] ⟨91,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([4,7,1,5],false,2) [2677] ⟨70,53,5,529,11,6,10,2⟩)
          (.leaf ([0,0,5,2,7],true,4) [2736] ⟨83,60,5,529,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],true,4) [1890,1891,1892,1893,1894] ⟨67,48,4,456,5,2,3,3⟩)
          (.leaf ([0,0,5,2,7],true,0) [2735] ⟨91,66,5,591,11,5,8,0⟩))
        (.br
          (.leaf ([7,0,4,2],false,0) [2714,2025,3131,2026,2027] ⟨72,60,2,430,4,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,5],true,5) [1139,1140,1141,1142] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,4,5,7,1],false,0) [2455,2457,2458,2459] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,7],true,0) [2431,2432,2433] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,1,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,7,7,5],false,2) [2362] ⟨78,59,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n177 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,5],true,4) [791] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,0,5,2],false,2) [3173] ⟨75,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([0,5,2,7],false,0) [2740,2741,2742,2743] ⟨82,60,2,430,2,0,4,1⟩)
          (.leaf ([0,7,4,5,7],false,1) [2040] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,5],false,0) [2165,2166,2167,2168] ⟨83,33,2,430,2,2,3,5⟩)
          (.leaf ([6,2,7,1,5],true,5) [2515] ⟨75,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,6,7,4],false,0) [2493,2206,3222,2207,2208,2209] ⟨54,41,2,430,2,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,7],true,5) [1486] ⟨80,60,5,529,10,4,9,2⟩)
          (.leaf ([0,7,1,6,7],false,0) [3006,3008,3009,3010] ⟨69,50,1,257,4,0,3,0⟩))
        (.br
          (.leaf ([7,1,4,7],false,0) [2942,2943,2944,2945,2946] ⟨82,52,1,257,4,0,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,6,5],false,0) [2568,2309,2310,2311,2312] ⟨75,54,2,430,2,0,3,2⟩)
          (.leaf ([0,1,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([0,0,4,2,5],false,0) [2639,2641,2642] ⟨70,53,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n178 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,3) [100,101,102,103] ⟨24,24,3,197,5,2,3,8⟩)
          (.leaf ([0,4,7,6,5],false,3) [2686] ⟨51,36,5,523,11,7,10,5⟩))
        (.br
          (.leaf ([4,2,6,7],true,4) [1967,1968] ⟨70,53,5,591,6,2,6,2⟩)
          (.leaf ([0,2,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,1,5],false,0) [2519,3287,2521,2522,2523] ⟨81,47,0,168,3,1,3,0⟩))
        (.br
          (.leaf ([7,1,7,7],true,4) [3057,3058,3059,3060] ⟨83,60,5,591,8,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,5],true,3) [917,918,919] ⟨47,44,5,591,6,2,6,2⟩)
          (.leaf ([0,7,6,7,7],false,5) [2224] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,7,4,7],false,2) [2260] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,4],false,2) [2270] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([6,5,7,7,1],true,5) [2582] ⟨72,45,5,555,5,7,3,2⟩))
        (.br
          (.leaf ([7,7,1,7],true,4) [2534,3294,2535,2536] ⟨83,58,5,572,8,4,6,1⟩)
          .empty)))

def mtree_H5_n179 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,5],false,0) [561,562,563,564,565,566,567] ⟨54,33,2,337,2,0,3,4⟩)
          (.leaf ([0,0,6,2,7],false,0) [2859,2861,2862] ⟨91,60,2,430,2,0,4,0⟩))
        (.br
          (.leaf ([4,7,7,6],true,4) [2369,2370,2371,2372] ⟨66,61,5,591,6,2,6,1⟩)
          (.leaf ([0,6,7,4,7],true,4) [2255,2256] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,6],true,4) [1997,1998,1999] ⟨91,66,5,591,6,2,6,1⟩)
          (.leaf ([0,2,7,5,4],false,3) [2270] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([7,5,4,6],false,1) [3166] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,7],true,3) [1267,1268,1269] ⟨67,48,5,471,6,2,6,3⟩)
          (.leaf ([0,5,7,1,6],false,3) [2528] ⟨83,44,5,529,10,6,9,1⟩))
        (.br (.leaf ([0,6,2,7],true,5) [2857] ⟨83,60,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,5,6,7],false,0) [2125,2127,2128] ⟨69,40,2,430,4,2,3,0⟩))
        (.br (.leaf ([0,2,5,0,6],true,1) [2446] ⟨59,42,5,409,11,7,8,4⟩) .empty)))

def mtree_H5_n180 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,5],false,0) [334,335,336,337,338,339] ⟨64,33,2,317,2,0,3,5⟩)
          (.leaf ([0,5,7,4,6],true,5) [2246] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,6,7,1],true,4) [2484,2485,2486] ⟨91,64,3,403,7,3,6,2⟩)
          (.leaf ([0,4,7,6,7],false,1) [2323] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,7,4],true,5) [1825,1826,1827,1828,1829] ⟨58,54,5,552,5,2,3,2⟩)
          (.leaf ([0,4,2,0,6],true,1) [2613] ⟨115,84,9,855,26,14,19,3⟩))
        (.br
          (.leaf ([7,2,7,5],false,0) [2629,1993,3116,1994,1995,1996] ⟨78,59,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,5],true,4) [1100] ⟨59,42,3,441,1,4,0,4⟩)
          (.leaf ([0,7,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,2,7,5],true,4) [1988] ⟨123,90,6,730,11,12,5,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,0,6],true,1) [2410] ⟨81,60,5,591,10,4,9,1⟩)
          (.leaf ([0,7,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,0,7,2],true,5) [2330,3337,2331,2332] ⟨67,48,5,493,6,2,5,3⟩)
          .empty)))

def mtree_H5_n181 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,5],true,3) [747,748,749] ⟨47,44,5,591,6,4,6,2⟩)
          (.leaf ([0,7,4,0,7],true,1) [3159,2078] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,4,0,7],true,1) [2077,2078] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([0,7,1,5,6],false,1) [2962] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([0,5,7,1],true,3) [2129,2130,2131] ⟨83,59,3,391,6,4,6,1⟩)
          (.leaf ([0,7,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,1],true,3) [1432,1433,1434,1435] ⟨59,41,3,391,6,4,6,4⟩)
          (.leaf ([0,7,1,5,6],false,0) [2961,2963,2964,2965] ⟨86,42,2,310,2,2,3,0⟩))
        (.br
          (.leaf ([6,7,7,7],false,0) [2604,2909,2397,2398,2399,2400] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,5,6],true,5) [2559] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,7,5,6],false,3) [2280] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([0,2,7,6,7],false,0) [2574,2324,2325,2326] ⟨91,59,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n182 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,4,7,5],true,3) [2718] ⟨75,54,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([4,0,5,2],true,5) [2109,2110] ⟨67,48,5,493,6,2,5,3⟩)
          (.leaf ([0,2,7,7,6],false,1) [2376] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],false,1) [1722] ⟨68,53,5,529,10,4,9,2⟩)
          (.leaf ([4,0,0,6,2],true,3) [2482] ⟨123,90,9,917,22,12,16,2⟩))
        (.br (.leaf ([7,2,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,7],false,3) [1022] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,7,0,5],true,1) [3313,2277,2278] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,7,7,7],true,0) [2599,2600,2601,2602] ⟨76,55,5,517,9,5,6,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,7,4],true,4) [2342,2343,2344,2345] ⟨46,35,5,552,6,2,6,1⟩)
          (.leaf ([0,7,1,6,4],false,2) [2982] ⟨83,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,7,5,6],true,5) [2279] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n183 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,5],true,4) [673] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,6,7,7,7],false,0) [2604,2397,2398,2399,2400] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,2,7,1],true,5) [2620,2621,2622] ⟨91,61,3,403,7,3,6,3⟩)
          (.leaf ([0,7,2,5,7],false,5) [1949] ⟨51,36,3,259,4,7,0,5⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,5],true,5) [2060,2061,2062] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,5,2,7,7],true,5) [2012,2013] ⟨90,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,5,7,4],false,0) [2460,2137,3188,2138,2139,2140] ⟨72,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,7],true,0) [1359,1360,1361] ⟨50,42,4,418,11,5,8,4⟩)
          (.leaf ([0,6,7,1,5],false,3) [2518] ⟨83,60,5,529,11,4,9,1⟩))
        (.br (.leaf ([6,7,5,4],false,2) [2270] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,5],false,0) [2519,2520,2521,2522,2523] ⟨81,47,0,168,3,1,3,1⟩)
          (.leaf ([0,1,0,6,2],false,0) [2194,2196,2197] ⟨69,40,2,430,4,2,5,0⟩))
        (.br
          (.leaf ([0,2,6,7,7],false,0) [2501,2227,2228,2229] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n184 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,6,4,5,7],true,0) [2809] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,5,6],false,2) [2683] ⟨115,84,9,855,26,14,19,3⟩)
          (.leaf ([0,5,7,6,7],true,4) [2764] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,7],false,0) [1930,1931,1932,1933] ⟨82,49,2,356,4,0,5,1⟩)
          (.leaf ([4,0,1,5,7],true,3) [2966] ⟨78,59,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([7,4,6,5],false,0) [2409,2045,3141,2046,2047] ⟨47,44,2,430,2,0,3,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,4],false,0) [1189,1190,1191,1192,1193] ⟨59,42,2,356,2,0,4,4⟩)
          (.leaf ([0,4,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([6,4,7,7],false,0) [2435,2822,2089,2090,2091] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,4,7,1],true,3) [2058] ⟨75,54,3,379,5,6,3,2⟩))
        (.br (.leaf ([0,0,0,4,2],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n185 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,5],true,4) [841] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([0,7,5,7,7],true,5) [3196,2153,2154] ⟨90,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,6,7,4],false,0) [2493,2206,2207,2208,2209] ⟨54,41,2,430,2,0,3,2⟩)
          (.leaf ([0,7,5,7,4],false,2) [3187] ⟨67,48,5,471,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,4,2,6],true,4) [2644] ⟨89,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,7,2,4],false,0) [3240,3241,3242,3243,3244] ⟨72,60,2,430,2,0,4,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,6],false,1) [1535] ⟨83,44,5,529,10,6,9,3⟩)
          (.leaf ([0,7,4,5,7],true,0) [3136,2405] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,1,5,7],false,0) [2974,2975,2976,2977,2978] ⟨82,42,2,310,2,2,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,7,4],false,0) [2593,2352,2353,2354,2355,2356] ⟨72,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,4,5,7,6],false,0) [2462,2145,2146,2147] ⟨71,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n186 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n170 mtree_H5_n171)
        (.br mtree_H5_n172 mtree_H5_n173))
      (.br
        (.br mtree_H5_n174 mtree_H5_n175)
        (.br mtree_H5_n176 mtree_H5_n177)))
    (.br
      (.br
        (.br mtree_H5_n178 mtree_H5_n179)
        (.br mtree_H5_n180 mtree_H5_n181))
      (.br
        (.br mtree_H5_n182 mtree_H5_n183)
        (.br mtree_H5_n184 mtree_H5_n185)))

def mtree_H5_n187 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],true,5) [67,68,69,70] ⟨27,18,3,317,6,2,5,8⟩)
          (.leaf ([0,4,7,5,6],false,3) [2683] ⟨115,84,9,855,26,14,19,3⟩))
        (.br
          (.leaf ([4,2,5,7],false,4) [1949] ⟨51,36,3,259,4,7,0,5⟩)
          (.leaf ([0,2,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],true,0) [1610,1611,1612,1613] ⟨75,47,4,418,11,5,8,4⟩)
          (.leaf ([2,7,6,0,7],true,1) [2217] ⟨50,49,5,591,11,6,10,2⟩))
        (.br
          (.leaf ([7,1,7,5],false,0) [3032,3033,3034,3035,3036,3037] ⟨78,41,2,337,4,2,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,6,7,5],true,5) [2211] ⟨78,59,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([0,7,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,1,6],false,1) [2530] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,7],true,0) [2253] ⟨81,58,4,418,11,5,9,1⟩)
          (.leaf ([0,5,7,1,6],true,4) [2756] ⟨75,54,4,456,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,1,5],false,0) [2519,2520,3287,2521,2522,2523] ⟨81,47,0,168,3,1,3,1⟩)
          .empty)))

def mtree_H5_n188 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,2],false,0) [525,526,527,528,529,530,531] ⟨30,23,1,257,4,0,5,5⟩)
          (.leaf ([0,6,5,7,7],true,5) [2838] ⟨36,33,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,7,1],true,5) [2582,2583,2584,2585] ⟨72,45,3,403,5,3,3,2⟩)
          (.leaf ([0,6,5,7,7],false,1) [2839] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,7],false,0) [1970,1971,1972,1973] ⟨69,40,2,430,4,2,3,2⟩)
          (.leaf ([0,2,6,4,7],true,0) [2473] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,4,7,7],true,4) [2080,3161,2081,2082] ⟨83,60,5,591,6,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,5,2],true,5) [1246,1247,1248] ⟨67,48,5,493,6,2,5,3⟩)
          (.leaf ([0,5,6,4,7],true,0) [2473] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([0,6,2,4],true,4) [2840,2841] ⟨91,66,5,591,6,2,8,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,4,5],true,4) [2470] ⟨51,36,3,441,4,7,0,5⟩)
          (.leaf ([0,1,0,5,2],false,1) [2112] ⟨72,60,5,591,10,4,10,1⟩))
        (.br
          (.leaf ([0,2,4,7,7],false,0) [2435,2089,2090,2091] ⟨87,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n189 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,2],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,5,6,7,7],true,0) [2497] ⟨50,46,5,591,11,7,10,2⟩))
        (.br
          (.leaf ([4,6,5,7],true,0) [2478,2479] ⟨59,42,5,585,9,5,6,4⟩)
          (.leaf ([0,4,7,1,6],false,1) [2530] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([0,7,2],false,0) [1790,1791,1792,1793,1794,1795] ⟨41,34,2,356,4,0,5,4⟩)
          (.leaf ([0,4,2,5,6],true,5) [1941] ⟨51,36,3,259,4,7,0,5⟩))
        (.br
          (.leaf ([7,2,7,1],false,0) [2623,2624,3109,2625,2626,2627] ⟨82,60,3,403,7,3,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,6],false,0) [1081,1082,1083,1084,1085] ⟨35,24,2,383,2,0,3,7⟩)
          (.leaf ([0,7,0,7,2],true,5) [3337,2331,2332] ⟨91,66,5,591,6,2,7,0⟩))
        (.br (.leaf ([6,2,5,7],false,4) [1949] ⟨51,36,3,259,4,7,0,5⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,5,7],true,0) [2404,2405] ⟨83,55,5,517,9,5,6,1⟩)
          (.leaf ([6,7,7,1,5],true,5) [2515] ⟨75,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,6,7],true,0) [2570,3332,2571,2572] ⟨72,54,5,544,9,5,6,2⟩)
          .empty)))

def mtree_H5_n190 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,4,7,1],true,4) [3148,2416,2417] ⟨89,64,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([5,4,6,7],false,0) [2414,2055,2056,2057] ⟨91,60,2,430,2,0,3,3⟩)
          (.leaf ([0,7,2,7,7],true,5) [3125,2012,2013] ⟨90,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,7,2,5],true,4) [3245] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([7,6,4,7],false,0) [2475,2175,3205,2176,2177] ⟨50,49,2,430,2,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,1,4,7],true,0) [2933] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([6,7,7,5],false,0) [2595,2900,2365,2366,2367,2368] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,4,7],false,4) [2555] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,1,7,4,7],true,5) [2258,2259] ⟨80,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n191 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],true,3) [194,195,196,197] ⟨51,36,3,379,5,4,3,5⟩)
          (.leaf ([0,5,0,4,2],false,0) [2714,2026,2027] ⟨75,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([0,4,2,6],true,5) [2645] ⟨107,78,7,705,19,16,11,4⟩)
          (.leaf ([0,2,7,6,5],false,1) [2309] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,5,0,4],true,1) [2436] ⟨40,36,5,409,11,7,8,5⟩))
        (.br
          (.leaf ([7,2,5,4],false,0) [2782,1937,3086,1938,1939] ⟨72,60,2,430,2,0,5,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,6],true,4) [994,995,996,997] ⟨51,36,4,456,6,2,5,5⟩)
          (.leaf ([0,7,7,4,6],false,0) [2551,3304,2250,2251,2252] ⟨88,52,2,430,2,0,3,0⟩))
        (.br (.leaf ([5,7,7,4],false,2) [2350] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,2,7,7],false,5) [2014] ⟨73,54,3,441,3,6,1,2⟩))
        (.br
          (.leaf ([7,7,4,7],false,0) [2556,2263,3309,2264,2265,2266] ⟨82,60,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n192 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,7],true,0) [654] ⟨75,53,3,329,10,6,9,2⟩)
          (.leaf ([0,6,7,7,5],false,3) [2362] ⟨78,59,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([0,2,6,5],true,3) [2702,2703] ⟨91,66,5,591,6,2,6,2⟩)
          (.leaf ([0,7,2,0,5],true,1) [1940] ⟨83,60,5,529,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,4,0,6],true,1) [2048,2049] ⟨91,66,5,591,8,2,8,1⟩)
          (.leaf ([0,5,2,6,7],false,0) [2616,1972,1973] ⟨70,53,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([7,5,6,7],false,0) [2450,2126,3182,2127,2128] ⟨69,54,2,430,2,0,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,4],true,3) [1339] ⟨123,90,5,653,11,12,5,2⟩)
          (.leaf ([0,6,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([6,7,4,7],true,0) [2877,2553,2554] ⟨64,39,5,591,9,5,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,7],false,0) [2501,2226,2227,2228,2229] ⟨50,49,2,430,2,0,3,2⟩)
          (.leaf ([0,1,6,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,0,0,6,2],true,3) [2483] ⟨91,66,5,591,6,2,7,0⟩) .empty)))

def mtree_H5_n193 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,7],true,0) [410,411,412,413] ⟨59,39,3,329,9,5,6,4⟩)
          (.leaf ([0,5,7,7,7],true,5) [2390,2391,2392] ⟨84,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([4,7,1,7],true,5) [2537,2538,2539] ⟨72,54,4,492,5,2,3,2⟩)
          (.leaf ([0,5,6,7,7],true,4) [2751] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,5],false,0) [1913,1914,1915,1916] ⟨82,49,2,356,4,0,5,1⟩)
          (.leaf ([4,0,5,7,6],true,3) [2833] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([7,4,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,7],true,3) [1168] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([2,4,6,0,7],true,1) [2217] ⟨50,49,5,591,11,6,10,2⟩))
        (.br (.leaf ([6,4,7,5],true,5) [2815] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,4,6],false,0) [2438,2097,2098,2099] ⟨91,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,4,6,5],false,0) [2044,2046,2047] ⟨78,36,2,424,4,2,3,0⟩))
        (.br
          (.leaf ([7,7,0,7],true,1) [2381,3358,2382,2383] ⟨83,60,5,591,8,2,8,1⟩)
          .empty)))

def mtree_H5_n194 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,7],true,0) [820] ⟨75,53,3,329,10,6,9,2⟩)
          (.leaf ([0,7,5,6,7],false,0) [2450,3182,2127,2128] ⟨69,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,0,6,2],true,4) [2745] ⟨67,48,4,394,7,7,5,3⟩)
          (.leaf ([0,7,4,7,7],false,1) [2088] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,4],false,0) [2179,2180,2181,2182] ⟨28,27,2,430,2,2,3,4⟩)
          (.leaf ([0,2,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,6,7,7],true,4) [2220,3230,2221,2222] ⟨83,65,5,591,6,2,6,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,5],true,3) [1510,1511,1512,1513] ⟨67,48,5,545,6,4,6,3⟩)
          (.leaf ([2,7,1,0,7],true,1) [3053] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,1,5,6],false,1) [2960] ⟨75,54,5,544,11,6,10,2⟩) .empty))
      (.br
        (.br
          (.leaf ([0,0,7,2],true,3) [2575,2576,2577] ⟨72,60,5,591,6,2,7,1⟩)
          (.leaf ([0,1,0,7,2],true,5) [2331,2332] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([0,4,0,5,2],false,0) [2661,2113,2114] ⟨91,60,2,430,4,0,5,0⟩)
          .empty)))

def mtree_H5_n195 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],false,0) [128,129,130,131,132,133] ⟨35,24,0,168,2,0,3,9⟩)
          (.leaf ([0,4,0,7,2],true,5) [2331,2332] ⟨91,66,5,591,6,2,7,0⟩))
        (.br
          (.leaf ([4,2,7,5],true,4) [1988] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([0,2,6,7,4],false,0) [2493,2207,2208,2209] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([7,4,6],false,1) [1655] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,7,1,7],false,2) [3296] ⟨83,60,5,591,11,4,9,1⟩))
        (.br (.leaf ([7,2,4,5],false,1) [3074] ⟨131,96,8,880,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,0,7,2,7],true,0) [3265] ⟨83,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([5,7,0,6],true,1) [2313,2314,2315] ⟨88,66,5,591,8,2,8,1⟩)
          (.leaf ([0,7,7,7,4],false,0) [2593,3347,2353,2354,2355,2356] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,2,4,7],false,5) [1929] ⟨73,54,3,441,3,6,1,2⟩))
        (.br
          (.leaf ([7,7,4,5],true,5) [2234,3299,2235,2236] ⟨54,41,5,555,5,2,3,2⟩)
          .empty)))

def mtree_H5_n196 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,7],true,4) [600,601,602,603,604] ⟨59,42,4,456,5,2,3,4⟩)
          (.leaf ([1,6,7,4,7],true,0) [2877] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,7,7],false,2) [2693] ⟨68,53,5,529,11,6,10,2⟩)
          (.leaf ([0,6,7,7,1],false,1) [2895] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,7],false,0) [2015,2016,2017,2018,2019] ⟨76,49,2,356,4,0,5,1⟩)
          (.leaf ([0,4,7,1,5],true,4) [2676] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([7,5,4,7],false,0) [2442,2106,3171,2107,2108] ⟨82,60,2,430,2,0,3,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,1],false,0) [1286,1287,1288,1289,1290,1291] ⟨64,48,3,403,5,3,3,3⟩)
          (.leaf ([2,5,7,0,6],true,1) [2313] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([6,7,1,5],true,5) [2866] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,5,7],false,0) [2481,2189,2190,2191] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,1,5,0,7],true,1) [2149] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([0,2,5,0,7],true,1) [2463] ⟨59,42,5,409,11,7,8,4⟩) .empty)))

def mtree_H5_n197 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,7],true,5) [359,360,361,362] ⟨36,33,3,317,5,2,3,3⟩)
          (.leaf ([0,0,7,6,5],true,3) [2762,2763] ⟨78,59,5,567,6,2,6,0⟩))
        (.br
          (.leaf ([4,6,7,7],true,0) [2497,2498,2499] ⟨50,46,5,591,9,5,6,2⟩)
          (.leaf ([0,5,0,4,2],false,1) [2025] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,6],true,3) [1857,1858,1859,1860,1861] ⟨47,36,5,446,6,2,6,5⟩)
          (.leaf ([0,4,2,7,5],false,0) [2629,1994,1995,1996] ⟨91,59,2,430,2,0,5,0⟩))
        (.br
          (.leaf ([7,2,7,7],true,4) [2008,3124,2009,2010] ⟨83,60,5,591,6,2,6,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,7],false,3) [1116] ⟨42,43,3,441,1,4,0,3⟩)
          (.leaf ([0,7,7,7,7],false,2) [3362] ⟨83,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([6,2,7,7],false,4) [2014] ⟨73,54,3,441,3,6,1,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,1],false,0) [2421,2422,2423,2424,2425] ⟨82,60,3,403,5,3,3,1⟩)
          (.leaf ([6,7,7,7,7],true,5) [2389] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,7,4],true,4) [2342,3344,2343,2344,2345] ⟨46,35,5,552,6,2,6,1⟩)
          .empty)))

def mtree_H5_n198 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,5,4,6],false,0) [2438,3167,2098,2099] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,5,2,4],false,0) [2724,2725,2726,2727] ⟨72,60,2,430,2,0,4,1⟩)
          (.leaf ([0,7,1,7,4],false,0) [3020,3022,3023,3024,3025] ⟨86,52,1,257,4,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,7],true,0) [2150] ⟨67,48,5,471,9,7,6,3⟩)
          (.leaf ([0,2,5,4,6],true,4) [2094] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([7,0,6,2],false,0) [2670,2195,3216,2196,2197] ⟨69,54,2,430,4,0,5,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,5],true,3) [1459,1460,1461,1462] ⟨51,36,5,446,6,2,6,5⟩)
          (.leaf ([0,7,1,6,5],false,2) [2989] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([7,1,4,6],false,1) [2927] ⟨83,60,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,7],false,0) [2565,2293,2294,2295,2296] ⟨82,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,5,7],false,0) [2292,2294,2295,2296] ⟨86,49,2,356,4,0,3,0⟩))
        (.br
          (.leaf ([0,2,7,7,6],false,0) [2597,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n199 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4],true,5) [248,249,250,251] ⟨43,30,5,471,6,2,4,6⟩)
          (.leaf ([0,0,5,2,6],true,5) [2729] ⟨75,54,3,379,3,6,2,2⟩))
        (.br
          (.leaf ([4,5,6,7],false,0) [2450,2126,2127,2128] ⟨72,54,2,430,2,0,3,2⟩)
          (.leaf ([0,4,5,6,7],true,4) [2663] ⟨43,30,5,384,11,7,10,6⟩)))
      (.br
        (.br
          (.leaf ([7,6,5],true,3) [1742,1743,1744,1745] ⟨47,44,5,567,6,2,6,2⟩)
          (.leaf ([0,2,7,1,6],false,3) [2528] ⟨83,44,5,529,10,6,9,1⟩))
        (.br
          (.leaf ([7,2,6,4],false,0) [2701,1957,3097,1958,1959] ⟨28,27,2,430,2,0,3,4⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,6],true,5) [1043] ⟨107,78,7,705,19,16,11,4⟩)
          (.leaf ([0,7,7,5,7],false,2) [3321] ⟨62,47,5,520,11,6,10,2⟩))
        (.br (.leaf ([6,2,4,5],true,5) [2774] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,6],true,4) [2369,2370,2371,2372] ⟨66,61,5,591,6,2,6,1⟩)
          (.leaf ([6,7,4,7,1],true,5) [2418] ⟨72,45,5,555,5,7,3,2⟩))
        (.br (.leaf ([7,7,5,7],false,1) [3321] ⟨62,47,5,520,11,6,10,2⟩) .empty)))

def mtree_H5_n200 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,4,5,7],true,3) [3135] ⟨75,54,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([5,2,7,6],false,0) [2630,2002,2003,2004,2005] ⟨61,60,2,430,2,0,5,1⟩)
          (.leaf ([0,7,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,7],true,5) [2083,2084,2085] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,6,7,5,4],false,3) [2270] ⟨131,96,7,803,18,10,13,1⟩))
        (.br (.leaf ([7,5,7,7],true,4) [2151] ⟨70,53,5,505,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,5],true,4) [1378] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,6,7,4,7],true,0) [2553,2554] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,7,5,7],false,4) [2291] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,7],false,2) [2540] ⟨83,60,5,529,11,4,9,1⟩)
          (.leaf ([0,1,6,0,7],true,1) [2218] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([0,2,7,4,6],false,3) [2247] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n201 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,4,0,7],true,1) [2078] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,7,6,4],true,3) [2685] ⟨52,45,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,7,7],true,4) [2773] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,7],true,0) [1946] ⟨62,47,5,498,11,7,10,2⟩)
          (.leaf ([0,7,6,0,4],true,1) [3199,2162] ⟨60,51,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([7,4,6,7],false,0) [2414,2055,3147,2056,2057] ⟨69,60,2,430,2,0,3,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,7],true,5) [1211,1212,1213] ⟨43,30,5,471,6,2,4,6⟩)
          (.leaf ([0,4,7,6,7],true,0) [2571,2572] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,0,5,2],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,1],true,4) [2451] ⟨70,53,5,483,10,6,9,1⟩)
          (.leaf ([0,1,4,0,7],true,1) [2078] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([0,2,4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n202 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,7,6,4,7],true,0) [2472] ⟨50,46,5,591,11,7,10,2⟩))
        (.br
          (.leaf ([5,7,1,4],true,4) [2752] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,6,4,7],false,1) [2175] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,5],false,0) [2212,2213,2214,2215,2216] ⟨54,33,2,430,2,2,3,3⟩)
          (.leaf ([0,4,7,1,6],true,4) [2525,2526] ⟨66,58,5,572,8,4,6,0⟩))
        (.br
          (.leaf ([0,7,2,6],false,0) [3260,3261,3262,3263,3264] ⟨88,52,2,430,2,0,4,1⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],false,0) [1556,1557,1558,1559,1560,1561] ⟨64,47,0,168,3,1,3,3⟩)
          (.leaf ([0,7,5,4,7],true,0) [3168,2440] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,1,6,5],false,0) [2990,2991,2992,2993,2994] ⟨47,41,2,337,4,2,3,2⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,7,7,6],false,0) [2597,2376,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,7,7],false,1) [2396] ⟨76,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,4,6,5,7],true,5) [2669] ⟨123,90,9,917,22,12,16,2⟩) .empty)))

def mtree_H5_n203 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n187 mtree_H5_n188)
        (.br mtree_H5_n189 mtree_H5_n190))
      (.br
        (.br mtree_H5_n191 mtree_H5_n192)
        (.br mtree_H5_n193 mtree_H5_n194)))
    (.br
      (.br
        (.br mtree_H5_n195 mtree_H5_n196)
        (.br mtree_H5_n197 mtree_H5_n198))
      (.br
        (.br mtree_H5_n199 mtree_H5_n200)
        (.br mtree_H5_n201 mtree_H5_n202)))

def mtree_H5_n204 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([],true,4) [20,21,22,23,24] ⟨11,6,3,135,1,2,0,10⟩)
          (.leaf ([0,4,6,7,5],true,5) [2673] ⟨123,90,9,917,22,12,16,2⟩))
        (.br
          (.leaf ([2,7,7,7],false,4) [2603] ⟨75,54,3,441,3,6,2,2⟩)
          (.leaf ([0,2,4,5,7],false,1) [2040] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,5],true,3) [1578,1579,1580,1581] ⟨78,59,5,567,6,2,8,4⟩)
          (.leaf ([0,7,5,7,1],false,0) [2455,3185,2457,2458,2459] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([7,1,6,7],false,1) [3004] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,6,5,7],true,3) [3210] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,7,1,6],true,5) [2678] ⟨80,51,3,441,1,6,0,1⟩)
          (.leaf ([0,7,6,7,4],false,0) [2493,3222,2207,2208,2209] ⟨83,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,7],false,0) [2225,2226,2227,2228,2229] ⟨50,33,2,430,2,2,3,2⟩)
          (.leaf ([6,4,7,7,1],true,5) [2582] ⟨72,45,5,555,5,7,3,2⟩))
        (.br
          (.leaf ([0,7,2,7],false,0) [3276,3277,3278,3279,3280] ⟨82,60,2,430,2,0,4,1⟩)
          .empty)))

def mtree_H5_n205 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([1,6,5,4,7],true,0) [2824] ⟨64,39,5,591,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,6,7],true,0) [2570,2571,2572] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,6,4,7,5],false,1) [2816] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([4,0,7,5,7],true,3) [3316] ⟨78,59,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([7,4,7,5],true,5) [2060,3152,2061,2062] ⟨75,54,5,555,5,2,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,6],true,5) [1224] ⟨83,60,3,441,1,4,0,2⟩)
          (.leaf ([0,4,7,7,7],true,0) [2600,2601,2602] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,5,7,4],true,4) [2132] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,6],true,4) [2141] ⟨70,53,5,505,10,4,9,1⟩)
          (.leaf ([0,1,5,4,6],true,5) [2095] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,2,4,6,7],false,0) [2414,2056,2057] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n206 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,6],true,3) [273,274,275,276] ⟨35,24,3,379,6,2,4,7⟩)
          (.leaf ([0,0,6,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([4,5,7,6],true,5) [2142] ⟨80,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,5,7,7],false,1) [2157] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],true,0) [1758,1759,1760,1761] ⟨72,54,4,418,9,5,6,3⟩)
          (.leaf ([0,2,7,1,7],false,0) [2542,2544,2545,2546] ⟨91,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([0,2,6,7],true,3) [3100,3101] ⟨91,66,5,591,6,2,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,7],false,3) [1059] ⟨56,48,3,379,4,7,2,3⟩)
          (.leaf ([0,7,7,6,5],false,3) [2307] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([6,2,4,7],false,4) [1929] ⟨73,54,3,441,3,6,1,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,7],true,4) [2385,2386,2387,2388] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([6,7,0,5,2],true,5) [2109] ⟨67,48,5,493,7,7,5,3⟩))
        (.br (.leaf ([7,7,6,4],false,1) [3324] ⟨75,59,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n207 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([5,2,7,7],false,0) [2635,2016,2017,2018,2019] ⟨76,60,2,430,2,0,5,1⟩)
          (.leaf ([0,7,2,7,1],false,0) [2623,3109,2625,2626,2627] ⟨91,64,3,403,7,3,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,6],false,0) [2096,2097,2098,2099] ⟨91,66,5,591,5,2,3,1⟩)
          (.leaf ([0,7,1,5,4],false,0) [2951,2953,2954,2955] ⟨86,42,2,310,2,2,3,0⟩))
        (.br (.leaf ([7,6,4,5],true,4) [2163] ⟨83,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,7],true,5) [1391] ⟨36,33,3,317,9,7,6,3⟩)
          (.leaf ([0,6,7,7,1],false,0) [2587,2589,2590,2591,2592] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,7,7,1],true,5) [2894] ⟨58,52,5,587,11,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,5],false,2) [2237] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,1,7,4,5],true,5) [2235,2236] ⟨54,41,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,2,7,4,7],false,0) [2556,2264,2265,2266] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n208 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],false,1) [154] ⟨19,12,3,259,1,4,0,9⟩)
          (.leaf ([0,4,7,7,6],true,5) [2373] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,2,0,7],true,1) [2631] ⟨64,54,5,529,11,6,10,2⟩)
          (.leaf ([0,2,7,1,6],false,1) [2530] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],false,1) [1674] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,7,7,5,7],true,0) [3319,2562,2563] ⟨86,65,5,591,9,5,6,0⟩))
        (.br (.leaf ([0,2,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,1],false,0) [954,955,956,957,958,959] ⟨64,48,3,403,7,3,5,3⟩)
          (.leaf ([0,7,7,1,4],false,2) [3283] ⟨83,60,5,591,11,4,9,1⟩))
        (.br
          (.leaf ([5,7,6,7],false,0) [2574,2323,2324,2325,2326] ⟨72,54,2,430,2,0,3,2⟩)
          (.leaf ([0,7,7,7,7],false,1) [2396] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,2,5,7],false,5) [1949] ⟨51,36,3,259,4,7,0,5⟩))
        (.br (.leaf ([7,7,4,6],false,1) [3303] ⟨65,52,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n209 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,4],true,5) [622,623,624] ⟨65,48,5,555,7,4,4,3⟩)
          (.leaf ([0,0,7,5,6],true,3) [2885,2886] ⟨86,65,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,2,4,6],true,5) [1919] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,7,2,4,5],false,0) [2775,3075,1915,1916] ⟨91,60,2,430,2,0,5,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,6],true,5) [2030] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,2,4,6],false,0) [2695,1922,1923] ⟨61,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,5,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,6],true,4) [1308] ⟨70,53,5,505,10,4,9,3⟩)
          (.leaf ([2,5,7,0,7],true,1) [2381] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([6,7,1,7],true,5) [2872] ⟨83,47,5,591,11,6,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,1,6,4,5],true,5) [2164] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([0,2,6,4,5],false,0) [2471,2167,2168] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n210 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,2],false,0) [378,379,380,381,382,383] ⟨35,24,2,310,4,0,5,7⟩)
          (.leaf ([0,5,7,6,7],false,0) [2574,2324,2325,2326] ⟨91,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,1,5],true,4) [2676] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,4,7,7],false,1) [2088] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],true,0) [1880,1881,1882,1883,1884] ⟨64,39,4,418,9,5,6,3⟩)
          (.leaf ([0,4,2,7,7],false,5) [2014] ⟨73,54,3,441,3,6,1,2⟩))
        (.br (.leaf ([7,0,4,2],true,5) [2022,3129,2023] ⟨91,66,5,591,6,2,7,5⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,5],true,3) [1137] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,4,5,6,7],true,0) [2448] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([0,4,5,6],true,3) [2808] ⟨75,54,3,379,5,6,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,6],false,0) [2429,2073,2074,2075,2076] ⟨61,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,4,5,6],false,1) [2032] ⟨131,96,9,979,18,10,13,1⟩))
        (.br
          (.leaf ([7,7,7,5],true,5) [2358,3348,2359,2360,2361] ⟨75,54,5,555,5,2,3,2⟩)
          .empty)))

def mtree_H5_n211 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,4],false,0) [781,782,783,784,785,786] ⟨64,48,1,257,4,0,3,3⟩)
          (.leaf ([0,7,5,4,7],false,0) [2442,3171,2107,2108] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,5,2,7],true,5) [2737,2738] ⟨49,40,5,555,6,2,4,3⟩)
          (.leaf ([0,7,4,5,6],false,1) [2032] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,5],true,4) [2163] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,2,5,7,6],true,4) [2141] ⟨70,53,5,505,10,4,9,1⟩))
        (.br (.leaf ([7,6,7,4],true,5) [2204] ⟨131,96,7,803,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,7],true,3) [1478,1479,1480,1481] ⟨50,42,5,567,6,2,6,4⟩)
          (.leaf ([0,7,1,6,7],false,2) [3004] ⟨83,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([7,1,4,7],false,1) [2940] ⟨81,60,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,7,6,7],true,4) [2318,2319] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,2,7,7,7],false,0) [2604,2397,2398,2399,2400] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n212 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],false,0) [90,91,92,93,94,95] ⟨28,27,0,156,2,0,3,4⟩)
          (.leaf ([0,4,7,5,7],false,0) [2565,2294,2295,2296] ⟨86,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,2,0,6],true,1) [2613] ⟨115,84,9,855,26,14,19,3⟩)
          (.leaf ([0,2,5,7,1],false,1) [2456] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],false,0) [1628,1629,1630,1631,1632,1633] ⟨75,49,2,356,2,0,4,4⟩)
          (.leaf ([0,7,7,1,5],false,2) [3286] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([7,1,0,7],true,1) [3053,3054,3055] ⟨83,60,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,4,7],true,4) [2759] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,7,4,7],false,1) [2263] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,6,4],false,0) [2566,2303,2304,2305] ⟨91,59,2,430,2,0,3,0⟩))
        (.br (.leaf ([0,7,1,7],true,3) [3291,3292,3293] ⟨78,59,4,492,8,2,6,1⟩) .empty)))

def mtree_H5_n213 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,5],true,4) [555] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,0,6,2,7],true,5) [2857] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([4,7,7,5],false,2) [2691] ⟨70,53,5,529,11,6,10,2⟩)
          (.leaf ([0,6,7,1,7],false,1) [2873] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,5],true,5) [1989,1990,1991] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,2,7,4,7],true,0) [2553,2554] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,5,4,6],true,4) [2094] ⟨67,48,3,317,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,0,6],true,1) [1261,1262,1263] ⟨59,42,5,409,8,2,8,4⟩)
          (.leaf ([0,0,7,1,5],true,3) [2754,2755] ⟨78,59,5,545,6,4,6,0⟩))
        (.br (.leaf ([0,6,2,7],true,0) [2853,2854] ⟨50,46,5,591,11,5,8,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,4,7],false,4) [2474] ⟨51,36,3,441,4,7,0,5⟩)
          (.leaf ([0,1,5,6,7],false,1) [2126] ⟨72,54,5,591,11,6,10,2⟩))
        (.br
          (.leaf ([0,2,5,4,7],false,0) [2442,2107,2108] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n214 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,5],true,4) [329] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,5,7,1,4],false,0) [2509,2511,2512,2513] ⟨86,42,0,156,2,2,3,0⟩))
        (.br
          (.leaf ([4,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,4,7,6,5],false,1) [2309] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,7,4],true,3) [1819] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,4,2,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,2,7,5],true,5) [1989,3114,1990,1991] ⟨91,66,5,591,6,2,6,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,7],false,0) [1094,1095,1096,1097,1098] ⟨62,47,2,356,2,0,3,3⟩)
          (.leaf ([0,7,7,7,5],false,3) [2362] ⟨78,59,5,529,10,4,9,1⟩))
        (.br (.leaf ([6,2,7,4],true,5) [2793] ⟨58,55,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,7,6,7],false,0) [2574,2323,3335,2324,2325,2326] ⟨69,54,2,430,2,0,3,2⟩)
          .empty)))

def mtree_H5_n215 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,4,7,6],false,0) [2429,3157,2074,2075,2076] ⟨61,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,4,7,6],true,5) [2071] ⟨80,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,1,4,7],true,4) [2935,2936] ⟨91,66,5,591,8,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,6,7],false,4) [2124] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,7,5,4],false,0) [2557,3312,2273,2274,2275] ⟨86,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([0,6,5,7],true,3) [3209,3210] ⟨59,42,5,585,6,2,6,4⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,1,5,6],true,5) [2959] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,7,7,7],false,2) [2393] ⟨83,60,5,529,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,0,5],true,1) [2558] ⟨131,96,8,880,18,10,13,1⟩)
          (.leaf ([0,1,7,5,6],true,5) [2279] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,7,6,7],false,3) [2320] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n216 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6],true,5) [217] ⟨59,42,3,441,1,6,0,4⟩)
          (.leaf ([0,5,4,6,7],false,0) [2414,2056,2057] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,4,2,7],false,0) [2657,2658,2659,2660] ⟨82,60,2,430,2,0,4,1⟩)
          (.leaf ([0,2,7,7,1],false,1) [2588] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,6,0,4],true,1) [2469] ⟨81,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,5,7],true,3) [3089,3090] ⟨78,59,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,7],true,4) [1014,1015,1016,1017] ⟨67,48,4,456,6,2,5,3⟩)
          (.leaf ([0,7,7,4,7],false,5) [2261] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,7,7,6],false,0) [2597,2376,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,0,7,2],false,0) [2333,2334,2335,2336,2337] ⟨72,49,2,356,4,0,5,1⟩)
          (.leaf ([6,7,1,5,7],true,5) [2969] ⟨72,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,0,5],true,1) [2276,3313,2277,2278] ⟨83,60,5,591,8,2,8,1⟩)
          .empty)))

def mtree_H5_n217 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,0,4],true,1) [670,671,672] ⟨64,54,5,591,8,2,8,6⟩)
          (.leaf ([0,6,7,7,7],false,3) [2393] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,2,6,7],false,0) [2616,1971,1972,1973] ⟨70,53,2,430,2,0,3,2⟩)
          (.leaf ([0,7,2,5,7],true,5) [3092,1948] ⟨90,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([0,4,7,1],true,3) [2058] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,5,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩))
        (.br
          (.leaf ([7,5,7,4],true,5) [2133,3186,2134,2135] ⟨75,54,5,552,5,2,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,5],true,5) [1353] ⟨83,60,5,529,10,4,9,2⟩)
          (.leaf ([0,0,6,2,4],false,0) [2843,2845,2846] ⟨91,60,2,430,2,0,4,0⟩))
        (.br (.leaf ([6,7,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,5],true,5) [2515,2516,2517] ⟨75,54,5,545,5,4,3,2⟩)
          (.leaf ([0,1,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,2,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n218 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,2],true,3) [429,430,431,432] ⟨73,50,5,591,6,2,7,4⟩)
          (.leaf ([0,6,4,0,5],true,1) [2029] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,4,7],true,4) [2759] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,7],true,5) [1927,1928] ⟨80,66,5,591,6,2,6,3⟩)
          (.leaf ([0,7,1,0,4],true,1) [2911,2912] ⟨91,66,5,591,8,2,8,0⟩))
        (.br (.leaf ([7,4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,4],true,4) [1185] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,4,7,1,6],false,3) [2679] ⟨115,84,9,855,26,14,19,3⟩))
        (.br (.leaf ([6,4,7,7],true,5) [2821] ⟨58,55,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([0,0,5,2],true,3) [2443,2444] ⟨72,60,5,591,6,2,7,1⟩)
          (.leaf ([0,1,4,6,7],false,5) [2053] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,7,7,7],false,4) [2394] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n219 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,0,4],true,1) [840] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,5,0,7],true,1) [3194,2149] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([5,6,7,4],true,4) [2747] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,5,6,7],false,1) [2126] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,7],false,0) [2188,2189,2190,2191] ⟨28,27,2,430,2,2,3,4⟩)
          (.leaf ([6,2,7,7,7],true,5) [2389] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,7,2,4],true,5) [3236,3237,3238] ⟨65,48,5,555,6,2,4,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,6],true,4) [1530,1531,1532,1533] ⟨66,54,4,456,5,4,3,2⟩)
          (.leaf ([0,7,0,4,2],true,4) [3128,2021] ⟨89,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,1,5,7],false,1) [2972] ⟨62,47,5,520,11,6,10,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,4],true,5) [2346,2347,2348,2349] ⟨75,54,5,552,5,2,3,2⟩)
          (.leaf ([0,1,7,7,5],false,3) [2362] ⟨78,59,5,529,10,4,9,1⟩))
        (.br (.leaf ([0,4,5,7,1],true,4) [2664] ⟨75,54,5,529,11,7,10,2⟩) .empty)))

def mtree_H5_n220 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n204 mtree_H5_n205)
        (.br mtree_H5_n206 mtree_H5_n207))
      (.br
        (.br mtree_H5_n208 mtree_H5_n209)
        (.br mtree_H5_n210 mtree_H5_n211)))
    (.br
      (.br
        (.br mtree_H5_n212 mtree_H5_n213)
        (.br mtree_H5_n214 mtree_H5_n215))
      (.br
        (.br mtree_H5_n216 mtree_H5_n217)
        (.br mtree_H5_n218 mtree_H5_n219)))

def mtree_H5_n221 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2],true,3) [59,60,61,62] ⟨35,24,4,492,6,2,7,7⟩)
          (.leaf ([0,4,7,0,5],true,1) [2277,2278] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,2,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,4,7,7],false,1) [2088] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,6],false,1) [1603] ⟨83,60,5,529,10,4,9,3⟩)
          (.leaf ([0,7,6,7,1],false,2) [3218] ⟨83,52,5,587,11,6,9,1⟩))
        (.br
          (.leaf ([7,1,7,5],true,5) [3027,3028,3029,3030] ⟨75,54,5,555,5,3,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,7],true,0) [893,894,895] ⟨62,39,5,498,9,5,6,3⟩)
          (.leaf ([0,7,0,6,2],false,0) [2670,3216,2196,2197] ⟨69,60,2,430,4,0,5,0⟩))
        (.br
          (.leaf ([5,7,1,7],false,0) [2542,2543,2544,2545,2546] ⟨82,47,0,168,3,1,3,1⟩)
          (.leaf ([0,0,7,2,7],false,1) [3277] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,6],false,2) [2247] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,0,5,2,6],true,4) [2728] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([7,7,1,5],false,1) [3286] ⟨131,96,8,880,18,10,13,1⟩) .empty)))

def mtree_H5_n222 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,2],true,4) [515,516,517,518,519] ⟨35,24,4,394,6,2,5,7⟩)
          (.leaf ([0,6,5,0,7],true,1) [2149] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,0,7,2],false,0) [2688,2334,2335,2336,2337] ⟨72,60,2,430,4,0,5,1⟩)
          (.leaf ([0,6,5,7,1],false,1) [2830] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,4,7,7],true,0) [2432,2433] ⟨89,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,4,0,7],true,1) [2077,3159,2078] ⟨83,60,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,5,2],true,3) [1243,1244,1245] ⟨57,42,5,591,6,2,7,4⟩)
          (.leaf ([0,0,5,2,4],true,5) [2723] ⟨80,66,5,591,6,2,8,0⟩))
        (.br (.leaf ([6,5,7,7],false,4) [2155] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,7],false,0) [2468,2157,2158,2159,2160] ⟨76,60,2,430,2,0,3,1⟩)
          (.leaf ([0,1,5,4,7],false,0) [2105,2107,2108] ⟨91,49,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,2,4,7,7],true,5) [2084,2085] ⟨90,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n223 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,7],false,2) [304] ⟨56,48,3,379,3,6,2,3⟩)
          (.leaf ([0,0,6,7,5],true,3) [2749,2750] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([0,6,5,4],true,3) [2668] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,4,6,7,7],false,1) [2226] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([0,7,2],true,4) [1782,1783,1784,1785] ⟨35,24,4,394,6,2,5,7⟩)
          (.leaf ([0,2,7,7,7],true,0) [2600,2601,2602] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,2,7,1],true,5) [2620,3107,2621,2622] ⟨91,61,3,403,7,3,6,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,6,7],false,5) [2321] ⟨52,45,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,2,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,5,6],true,5) [2402] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,0,7,2,6],true,4) [3256,3257] ⟨66,61,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,0,6],true,1) [2313,3328,2314,2315] ⟨88,66,5,591,8,2,8,1⟩)
          .empty)))

def mtree_H5_n224 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,7],true,0) [725] ⟨75,53,3,329,10,6,9,2⟩)
          (.leaf ([0,7,4,6,7],false,5) [2053] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,4,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([1,0,5,2],false,0) [2111,2112,2113,2114] ⟨72,49,2,356,4,0,5,1⟩)
          (.leaf ([0,7,6,5,4],false,0) [2476,3207,2181,2182] ⟨83,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([7,6,4,7],false,1) [3204] ⟨81,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,7],true,0) [1408,1409,1410] ⟨59,42,5,498,9,5,6,4⟩)
          (.leaf ([0,7,1,4,6],false,0) [2928,2930,2931,2932] ⟨88,52,1,257,4,0,3,0⟩))
        (.br (.leaf ([6,7,7,5],true,5) [2899] ⟨131,96,8,880,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,7],true,5) [2257,2258,2259] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,7,4,7],true,4) [2255,2256] ⟨91,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,7,5,7],false,5) [2564] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n225 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4],true,5) [184,185,186,187] ⟨67,47,4,471,5,2,3,3⟩)
          (.leaf ([0,4,7,7,7],false,0) [2604,2397,2398,2399,2400] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,4,2,5],false,0) [2639,2640,2641,2642] ⟨70,53,2,430,2,0,3,1⟩)
          (.leaf ([0,2,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([7,0,5],true,1) [1694,1695,1696,1697] ⟨59,42,5,591,8,2,8,4⟩)
          (.leaf ([2,7,7,0,7],true,1) [2381] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,2,5,4],true,5) [1934,3084,1935] ⟨91,66,5,591,6,2,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,5],false,0) [984,985,986,987,988,989] ⟨64,48,2,356,2,0,5,3⟩)
          (.leaf ([0,7,7,4,6],false,2) [3303] ⟨65,52,5,591,10,4,9,1⟩))
        (.br (.leaf ([5,7,7,4],true,4) [2767] ⟨75,54,4,456,5,6,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,7],true,0) [2316] ⟨75,58,4,418,11,5,9,1⟩)
          (.leaf ([0,6,2,7,7],true,0) [2633,2634] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,7,4,7],false,2) [2260] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n226 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,6],true,5) [648] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,6,7,7,1],true,4) [2579,2580,2581] ⟨91,64,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([5,2,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,2,4,7],false,5) [1929] ⟨73,54,3,441,3,6,1,2⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,5,6,7],false,1) [3181] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,7],false,3) [1332] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,6,4,7,7],true,0) [2432,2433] ⟨89,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([6,7,4,5],false,0) [2549,2876,2240,2241,2242] ⟨64,48,2,430,2,0,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,6,4,7],false,0) [2174,2176,2177] ⟨83,33,2,430,2,2,3,0⟩))
        (.br (.leaf ([0,2,6,5,7],false,5) [2480] ⟨51,36,3,441,4,7,0,5⟩) .empty)))

def mtree_H5_n227 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,6],true,5) [403] ⟨51,36,3,259,1,4,0,5⟩)
          (.leaf ([0,5,7,0,7],true,1) [2382,2383] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,6,7,4],false,0) [2493,2207,2208,2209] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,5],true,4) [1910] ⟨123,90,6,730,11,12,5,2⟩)
          (.leaf ([4,0,7,7,5],true,3) [2768] ⟨78,59,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,4,5,7],true,3) [3135] ⟨75,54,3,379,5,6,3,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,0,7],true,1) [1161,1162,1163] ⟨59,42,5,591,8,2,8,4⟩)
          (.leaf ([0,4,6,7,1],true,5) [2671] ⟨123,90,9,917,22,12,16,2⟩))
        (.br
          (.leaf ([6,4,7,1],false,0) [2421,2814,2423,2424,2425] ⟨64,48,3,403,5,3,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,4,6],true,4) [2094] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,1,4,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([7,7,7,6],false,0) [2597,2376,3353,2377,2378,2379,2380] ⟨71,52,2,430,2,0,3,1⟩)
          .empty)))

def mtree_H5_n228 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,6],false,0) [811,812,813,814,815,816] ⟨62,47,1,257,4,0,3,3⟩)
          (.leaf ([0,7,5,6,7],false,2) [3181] ⟨67,48,5,471,9,7,6,3⟩))
        (.br
          (.leaf ([5,6,4,7],false,4) [2173] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,4,7,6],false,1) [2073] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,6,0,7],true,1) [2217,3228,2218] ⟨50,49,5,591,8,2,8,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,4],false,1) [1503] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,1,7,6],false,0) [3044,3046,3047,3048,3049] ⟨71,52,1,257,4,0,3,0⟩))
        (.br (.leaf ([7,1,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,7],false,4) [2573] ⟨42,43,3,441,4,7,2,3⟩)
          (.leaf ([0,1,7,7,4],false,3) [2350] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([0,0,4,2,7],false,0) [2657,2659,2660] ⟨91,60,2,430,2,0,4,0⟩)
          .empty)))

def mtree_H5_n229 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6],true,4) [123,124,125,126] ⟨39,36,3,317,5,2,3,9⟩)
          (.leaf ([0,4,7,6,7],false,5) [2321] ⟨52,45,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,2,7,1],false,0) [2623,2624,2625,2626,2627] ⟨82,60,3,403,7,3,5,1⟩)
          (.leaf ([0,2,6,5,7],false,1) [2189] ⟨28,27,5,585,11,7,9,4⟩)))
      (.br
        (.br
          (.leaf ([7,4,6],true,4) [1650,1651,1652,1653] ⟨66,54,4,456,5,2,3,2⟩)
          (.leaf ([0,7,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,2,4,5],true,4) [1910] ⟨123,90,6,730,11,12,5,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,7],true,3) [930,931,932] ⟨73,58,5,567,6,2,6,3⟩)
          (.leaf ([0,0,7,2,6],false,3) [3259] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,6,4],false,0) [2566,2302,2303,2304,2305] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,7,7,7,4],false,2) [3346] ⟨83,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,6],false,0) [2281,2282,2283,2284,2285] ⟨86,48,2,383,4,1,3,1⟩)
          (.leaf ([0,6,2,4,7],true,0) [2697] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,7,0,4],true,1) [2230,3298,2231,2232] ⟨83,60,5,591,8,2,8,1⟩)
          .empty)))

def mtree_H5_n230 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,7],true,0) [590,591,592,593,594] ⟨50,39,3,329,9,5,6,4⟩)
          (.leaf ([0,6,7,4,5],false,0) [2549,2240,2241,2242] ⟨81,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,7,7],true,4) [2385,2386,2387,2388] ⟨83,60,5,591,6,2,6,1⟩)
          (.leaf ([0,6,7,7,4],false,0) [2593,2353,2354,2355,2356] ⟨86,60,2,430,2,0,3,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,7],true,5) [2011,2012,2013] ⟨90,66,5,591,6,2,6,3⟩)
          (.leaf ([0,0,6,5,4],true,3) [2668] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,5,4,7],false,1) [3170] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,1],true,4) [1281] ⟨70,53,5,483,10,6,9,2⟩)
          (.leaf ([0,5,7,1,7],false,0) [2542,2544,2545,2546] ⟨91,47,0,168,3,1,3,0⟩))
        (.br
          (.leaf ([6,7,1,4],false,0) [2509,2865,2511,2512,2513] ⟨64,42,0,156,2,2,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,5,7],true,5) [2186] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,5,7,6],false,0) [2143,2145,2146,2147] ⟨71,48,2,383,4,1,3,0⟩))
        (.br (.leaf ([0,2,5,7,6],true,5) [2461] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n231 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,4,7],false,5) [2261] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,6,7,5],false,0) [2495,2213,2214,2215,2216] ⟨54,41,2,430,2,0,3,3⟩)
          (.leaf ([0,4,7,7,7],true,4) [2386,2387,2388] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([7,7,5],false,1) [1849] ⟨70,53,5,529,10,4,9,2⟩)
          (.leaf ([0,4,2,7,1],false,0) [2623,2625,2626,2627] ⟨91,64,3,403,7,3,5,0⟩))
        (.br (.leaf ([7,2,0,7],true,1) [2006] ⟨83,60,5,529,10,4,10,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,7],true,4) [1113,1114,1115] ⟨73,54,4,456,5,2,3,3⟩)
          (.leaf ([1,7,7,7,7],true,0) [2599] ⟨76,55,5,517,11,5,9,1⟩))
        (.br (.leaf ([6,2,7,7],true,4) [2801,2009,2010] ⟨67,48,5,591,6,2,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,1],true,4) [2415,2416,2417] ⟨83,53,3,403,7,3,6,1⟩)
          (.leaf ([6,7,7,7,5],true,5) [2358] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,7,1],false,2) [2586] ⟨83,60,4,430,11,4,9,1⟩) .empty)))

def mtree_H5_n232 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,7],true,3) [760,761,762] ⟨73,50,5,567,6,4,6,3⟩)
          (.leaf ([0,7,5,4,6],true,5) [2095] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,5,2,4],true,4) [2721] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,1,7,4],true,5) [3016,3017,3018] ⟨86,65,5,552,9,4,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,6],false,0) [2143,2144,2145,2146,2147] ⟨71,48,2,383,4,1,3,1⟩)
          (.leaf ([0,2,4,7,6],true,4) [2069,2070] ⟨70,53,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,0,6,2],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,4],true,5) [1452] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,1,5,7],false,0) [2974,2976,2977,2978] ⟨86,42,2,310,2,2,3,0⟩))
        (.br (.leaf ([7,1,4,6],true,4) [2923,2924,2925] ⟨91,53,5,591,8,4,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,7],false,2) [2290] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,1,7,5,7],false,3) [2290] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([0,2,7,7,6],true,5) [2596] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n233 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4],true,3) [243] ⟨123,90,5,653,11,12,5,2⟩)
          (.leaf ([0,5,4,7,7],false,5) [2086] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,4,2,7],false,1) [2658] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,4],false,1) [1735] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,2,7,1,5],false,0) [2519,2521,2522,2523] ⟨81,47,0,168,3,1,3,0⟩))
        (.br (.leaf ([7,2,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,6],true,3) [1039] ⟨65,48,3,379,7,7,4,3⟩)
          (.leaf ([1,7,7,5,7],true,0) [2561] ⟨83,55,5,517,11,5,9,1⟩))
        (.br (.leaf ([6,2,0,4],true,1) [1909] ⟨131,96,7,803,18,10,13,1⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,5],false,2) [2362] ⟨78,59,5,529,10,4,9,1⟩)
          (.leaf ([0,7,4,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n234 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,6],false,0) [686,687,688,689,690] ⟨83,52,1,257,4,0,3,4⟩)
          (.leaf ([0,7,4,5,6],false,2) [3133] ⟨35,24,5,399,11,7,10,7⟩))
        (.br
          (.leaf ([5,2,7,6],true,4) [2711] ⟨51,36,4,456,8,7,5,5⟩)
          (.leaf ([0,0,2,6,7],true,3) [3101] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,7],true,0) [2079] ⟨83,58,4,418,11,5,9,1⟩)
          (.leaf ([0,6,7,4,5],true,4) [2233] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,5,0,7],true,1) [2148,3194,2149] ⟨83,60,5,591,8,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,0,4],true,1) [1375,1376,1377] ⟨27,18,5,502,8,2,8,8⟩)
          (.leaf ([0,6,7,1,7],false,5) [2681] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,7,5,7],true,5) [2888] ⟨62,47,5,520,11,6,10,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,7],true,4) [2534,2535,2536] ⟨83,58,5,572,8,4,6,1⟩)
          (.leaf ([0,1,6,7,5],false,0) [2212,2214,2215,2216] ⟨83,33,2,430,2,2,3,0⟩))
        (.br
          (.leaf ([0,2,7,4,5],false,0) [2549,2240,2241,2242] ⟨81,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n235 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,5],true,3) [454,455,456,457] ⟨47,44,3,379,5,2,3,8⟩)
          (.leaf ([0,6,4,7,5],false,0) [2427,2065,2066,2067] ⟨87,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,5,7],false,4) [2291] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,7,1],false,1) [2588] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,6],true,5) [1941] ⟨51,36,3,259,4,7,0,5⟩)
          (.leaf ([4,0,5,6,7],true,3) [3178] ⟨123,90,9,917,22,12,16,2⟩))
        (.br (.leaf ([7,4,6,7],false,1) [3146] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,7],true,3) [1207,1208,1209] ⟨59,42,5,471,6,2,8,4⟩)
          (.leaf ([0,4,7,5,7],true,0) [2562,2563] ⟨86,65,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,5,4,7],false,4) [2104] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,6,7],false,4) [2449] ⟨42,43,3,441,4,7,2,3⟩)
          (.leaf ([0,1,4,7,6],false,0) [2072,2074,2075,2076] ⟨61,48,2,383,4,1,3,0⟩))
        (.br (.leaf ([0,2,4,5,7],false,5) [2406] ⟨75,54,3,441,3,6,2,2⟩) .empty)))

def mtree_H5_n236 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,6],false,0) [854,855,856,857,858] ⟨61,60,2,430,2,0,5,4⟩)
          (.leaf ([0,7,6,4,5],false,0) [2471,3201,2167,2168] ⟨83,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,6,7,7],false,4) [2224] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,6,4,5],false,1) [2166] ⟨99,72,12,984,34,18,25,5⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,5],true,4) [2210] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([6,4,5,7,7],true,5) [2152] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([0,7,2,6],true,5) [3258] ⟨75,54,3,379,3,6,2,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],false,1) [1554] ⟨68,53,5,529,11,4,9,2⟩)
          (.leaf ([2,7,4,0,7],true,1) [2077] ⟨83,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,1,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,6],true,5) [2596] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,7,7,7],true,0) [2384] ⟨83,58,4,418,11,5,9,1⟩))
        (.br (.leaf ([0,4,6,0,5],true,1) [2184] ⟨91,66,5,591,8,2,8,0⟩) .empty)))

def mtree_H5_n237 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n221 mtree_H5_n222)
        (.br mtree_H5_n223 mtree_H5_n224))
      (.br
        (.br mtree_H5_n225 mtree_H5_n226)
        (.br mtree_H5_n227 mtree_H5_n228)))
    (.br
      (.br
        (.br mtree_H5_n229 mtree_H5_n230)
        (.br mtree_H5_n231 mtree_H5_n232))
      (.br
        (.br mtree_H5_n233 mtree_H5_n234)
        (.br mtree_H5_n235 mtree_H5_n236)))

def mtree_H5_n238 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1],true,3) [41,42,43,44] ⟨48,41,3,379,5,4,3,8⟩)
          (.leaf ([0,4,6,7,7],true,5) [2674] ⟨123,90,9,917,22,12,16,2⟩))
        (.br
          (.leaf ([4,2,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,4,7,1],false,1) [2422] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,5],false,0) [1588,1589,1590,1591,1592,1593] ⟨70,49,2,356,2,0,3,4⟩)
          (.leaf ([2,7,6,0,5],true,1) [2183] ⟨67,48,5,591,11,7,10,3⟩))
        (.br
          (.leaf ([7,1,7,4],true,5) [3015,3016,3017,3018] ⟨75,54,5,552,5,4,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,6],true,3) [884,885,886] ⟨47,44,5,591,6,2,6,2⟩)
          (.leaf ([0,7,6,5,7],false,5) [2187] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,7,1,7],true,4) [2757] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,6,7,7],false,1) [2226] ⟨50,49,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,5],false,2) [2237] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([6,5,0,4,2],true,5) [2022] ⟨99,72,9,819,23,18,14,5⟩))
        (.br (.leaf ([7,7,1,4],false,2) [2508] ⟨131,96,7,803,18,10,13,1⟩) .empty)))

def mtree_H5_n239 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,1],true,4) [493,494,495,496,497] ⟨59,42,3,403,5,3,3,4⟩)
          (.leaf ([0,6,0,5,2],true,5) [2827] ⟨75,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([4,7,6,7],false,4) [2321] ⟨52,45,3,441,1,4,0,1⟩)
          (.leaf ([0,6,5,4,7],false,1) [2826] ⟨64,48,5,591,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,2,6,5],false,0) [1961,1962,1963,1964] ⟨70,36,2,424,4,2,3,2⟩)
          (.leaf ([0,2,4,6,7],true,0) [2412] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,4,7,6],true,5) [2071] ⟨80,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,4,7],true,4) [1233] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,5,4,7,1],true,5) [2419,2420] ⟨91,64,3,403,7,3,6,0⟩))
        (.br (.leaf ([6,5,0,7],true,1) [2836,2149] ⟨59,42,5,591,8,2,8,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,7,7],true,0) [2464,2465,2466] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,1,5,4,7],true,0) [2100] ⟨67,48,5,471,9,7,6,3⟩))
        (.br (.leaf ([0,2,4,7,6],true,5) [2428] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n240 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,7],true,0) [288,289,290,291] ⟨50,42,3,329,10,5,8,4⟩)
          (.leaf ([0,5,6,4,7],false,0) [2475,2176,2177] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,5,7,7],true,4) [2667] ⟨70,53,5,529,11,6,10,2⟩)
          (.leaf ([0,0,6,7,4],true,3) [2672] ⟨83,60,3,441,1,4,0,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,7],false,1) [1770] ⟨42,43,5,529,10,4,9,3⟩)
          (.leaf ([4,0,0,7,2],true,3) [2575] ⟨72,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,2,6,7],false,1) [3104] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([0,4,2],true,5) [1068,1069,1070] ⟨81,60,5,591,6,2,7,5⟩)
          (.leaf ([1,7,7,6,7],true,0) [2570] ⟨72,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([6,2,5,4],false,0) [2782,2783,1938,1939] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,7,7],false,0) [2395,2396,2397,2398,2399,2400] ⟨76,49,2,356,4,0,3,1⟩)
          (.leaf ([6,7,5,7,1],true,5) [2452] ⟨72,45,5,555,5,7,3,2⟩))
        (.br (.leaf ([7,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n241 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,6],true,3) [716,717,718] ⟨47,44,5,591,8,4,6,2⟩)
          (.leaf ([0,0,4,6,7],true,3) [3143] ⟨75,54,3,379,5,6,3,2⟩))
        (.br
          (.leaf ([0,4,6,5],true,3) [2715] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩)))
      (.br
        (.br
          (.leaf ([1,5,4,7],false,4) [2104] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,4,7,5],true,4) [2059] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,6,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,1,4,5],false,2) [2917] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([6,7,7,4],true,5) [2897] ⟨58,55,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,4,6],false,2) [2247] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,1,7,4,6],true,5) [2246] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,2,7,5,6],false,0) [2560,2283,2284,2285] ⟨86,52,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n242 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2],true,5) [169,170,171,172] ⟨39,30,4,384,7,2,5,6⟩)
          (.leaf ([1,4,7,7,7],true,0) [2599] ⟨76,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([4,2,7,7],false,4) [2014] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,2,7,4,6],false,1) [2249] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,7,7,1],true,5) [3341,2583,2584,2585] ⟨84,61,3,403,7,3,6,0⟩))
        (.br (.leaf ([7,2,4,7],false,1) [3082] ⟨81,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,4],false,0) [969,970,971,972,973,974] ⟨64,48,2,356,2,0,5,3⟩)
          (.leaf ([0,7,7,4,5],false,2) [3300] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([5,7,7,1],true,4) [2766] ⟨75,54,4,456,5,6,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,2,7,5],true,5) [2795] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([7,7,4,7],true,0) [2552,3305,2553,2554] ⟨83,58,5,517,9,5,6,1⟩)
          .empty)))

def mtree_H5_n243 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,5],true,5) [634,635,636] ⟨43,30,5,373,8,3,3,6⟩)
          (.leaf ([0,6,7,5,7],false,5) [2291] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,2,4,7],true,5) [1927,1928] ⟨80,66,5,591,6,2,6,3⟩)
          (.leaf ([0,0,2,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,5,7],true,5) [2036,2037] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,5,2,4,7],false,0) [2699,1932,1933] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([0,5,6,7],true,3) [3178,3179] ⟨91,66,5,591,6,2,6,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,7],true,0) [1319,1320,1321,1322] ⟨64,39,5,471,9,5,6,3⟩)
          (.leaf ([0,6,4,5,7],true,0) [2405] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,7,0,4],true,1) [2874,2231,2232] ⟨91,66,5,591,8,2,8,6⟩) .empty))
      (.br
        (.br
          (.leaf ([2,6,7,5],false,0) [2495,2213,2214,2215,2216] ⟨54,41,2,430,2,0,3,3⟩)
          (.leaf ([0,1,6,4,7],true,0) [2169] ⟨81,58,4,418,11,5,9,1⟩))
        (.br
          (.leaf ([0,2,6,4,7],false,0) [2475,2176,2177] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n244 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,4],false,0) [389,390,391,392,393,394] ⟨28,27,2,310,2,0,3,4⟩)
          (.leaf ([0,0,7,7,5],true,3) [2769,2770,2771] ⟨78,59,5,567,6,2,6,0⟩))
        (.br
          (.leaf ([4,7,1,6],true,4) [2524,2525,2526] ⟨66,58,5,572,8,4,6,1⟩)
          (.leaf ([0,5,6,4,7],true,4) [2744] ⟨75,54,4,456,5,6,3,2⟩)))
      (.br
        (.br
          (.leaf ([7,7,7],false,1) [1900] ⟨68,53,5,529,10,4,9,2⟩)
          (.leaf ([4,0,6,7,5],true,3) [2748] ⟨51,36,5,446,11,7,10,5⟩))
        (.br (.leaf ([7,4,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,6],true,3) [1149] ⟨44,39,3,379,5,6,3,2⟩)
          (.leaf ([0,4,5,7,7],true,0) [2465,2466] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,4,5,7],false,4) [2038] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,7],true,5) [2083,2084,2085] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,4,5,7],true,5) [2037] ⟨90,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,7,6],true,4) [2369,3351,2370,2371,2372] ⟨66,61,5,591,6,2,6,1⟩)
          .empty)))

def mtree_H5_n245 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,5],false,0) [796,797,798,799,800,801] ⟨64,41,2,337,4,2,3,3⟩)
          (.leaf ([0,7,5,0,6],true,1) [3177,2121] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,6,4,5],true,3) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,4,6,7],true,4) [3145,2052] ⟨73,58,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,6,4,7],true,4) [2170,2171] ⟨91,66,5,591,6,2,6,2⟩)
          (.leaf ([6,2,7,1,7],true,5) [2537] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,6,7,5],true,5) [2211] ⟨78,59,5,529,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,7],false,0) [1488,1489,1490,1491,1492,1493] ⟨50,33,2,430,2,0,3,4⟩)
          (.leaf ([0,7,1,7,5],false,2) [3031] ⟨131,96,8,880,18,10,13,1⟩))
        (.br (.leaf ([7,1,5,4],true,5) [2947,2948,2949] ⟨75,54,5,555,5,4,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,7],true,0) [2570,2571,2572] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,1,7,6,7],false,3) [2320] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([0,0,4,2,6],false,0) [2646,2648,2649] ⟨89,60,2,430,2,0,4,0⟩)
          .empty)))

def mtree_H5_n246 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5],true,5) [105,106,107,108] ⟨39,30,3,317,5,2,3,6⟩)
          (.leaf ([0,4,7,0,6],true,1) [2314,2315] ⟨88,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([4,2,6,7],false,4) [1969] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,2,6,4,5],false,1) [2166] ⟨99,72,12,984,34,18,25,5⟩)))
      (.br
        (.br
          (.leaf ([7,4,5],true,5) [1639,1640,1641,1642] ⟨54,41,5,555,5,2,3,2⟩)
          (.leaf ([0,7,7,1,6],false,2) [3289] ⟨65,44,5,591,10,6,9,1⟩))
        (.br (.leaf ([7,1,7,7],false,1) [3065] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,0,7,2,5],true,5) [3247,3248] ⟨80,66,5,591,6,2,8,0⟩))
        (.br
          (.leaf ([5,7,4,7],false,0) [2556,2263,2264,2265,2266] ⟨82,60,2,430,2,0,3,1⟩)
          (.leaf ([0,7,7,6,5],false,1) [2309] ⟨75,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,7,0,5],true,1) [2276,2277,2278] ⟨83,60,5,591,8,2,8,1⟩)
          (.leaf ([6,5,7,7,7],true,5) [2389] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,1,7],false,1) [3296] ⟨83,60,5,591,11,4,9,1⟩) .empty)))

def mtree_H5_n247 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,6],true,4) [573,574,575,576,577] ⟨39,36,4,456,5,2,3,5⟩)
          (.leaf ([0,6,7,1,4],false,3) [2508] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([4,7,7,6],false,2) [2692] ⟨115,84,9,855,26,14,19,3⟩)
          (.leaf ([0,6,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,6],false,0) [2001,2002,2003,2004,2005] ⟨61,48,2,383,4,1,5,1⟩)
          (.leaf ([0,2,7,6,5],true,4) [2567] ⟨59,42,3,441,4,7,2,4⟩))
        (.br (.leaf ([0,5,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br
          (.leaf ([0,6,2,7],false,0) [2859,2860,2861,2862] ⟨50,49,2,430,2,0,4,2⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,5,4],false,0) [2476,2180,2181,2182] ⟨28,27,2,430,2,0,3,4⟩)
          (.leaf ([0,1,5,7,4],false,0) [2136,2138,2139,2140] ⟨86,52,2,356,4,0,3,0⟩))
        (.br (.leaf ([0,2,5,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n248 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,6],true,4) [340,341,342,343] ⟨51,36,3,317,5,2,3,5⟩)
          (.leaf ([0,5,7,4,6],false,0) [2551,2250,2251,2252] ⟨88,52,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,6,7,1],false,0) [2488,2489,2490,2491,2492] ⟨75,41,3,403,5,3,3,2⟩)
          (.leaf ([0,4,0,7,2],false,1) [2334] ⟨72,60,5,591,10,4,10,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,4],false,0) [1831,1832,1833,1834,1835,1836,1837] ⟨64,48,2,356,2,0,3,3⟩)
          (.leaf ([0,4,2,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,2,7,6],true,5) [2000] ⟨57,46,3,441,3,6,1,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,6,5],false,0) [1101,1102,1103,1104,1105] ⟨47,36,2,424,2,0,3,3⟩)
          (.leaf ([0,7,7,7,6],false,3) [2374] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([6,2,7,5],false,0) [2629,2796,1994,1995,1996] ⟨64,48,2,430,2,0,5,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,4,6,7],true,4) [2051,2052] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,7,7,6,4],false,3) [2300] ⟨131,96,7,803,18,10,13,1⟩))
        (.br
          (.leaf ([7,0,7,2],false,0) [2688,2334,3339,2335,2336,2337] ⟨72,60,2,430,4,0,5,1⟩)
          .empty)))

def mtree_H5_n249 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,4,7,7],true,5) [3162,2084,2085] ⟨90,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,4,7,7],true,4) [2720] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,1,5,7],false,1) [2975] ⟨82,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,4],true,5) [2133,2134,2135] ⟨75,54,5,552,5,2,3,2⟩)
          (.leaf ([0,2,4,5,7],true,0) [2405] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,6,5,7],false,1) [3212] ⟨62,47,5,520,11,6,10,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,1],true,5) [1440] ⟨80,60,4,430,11,4,9,2⟩)
          (.leaf ([0,7,1,5,7],true,0) [2968] ⟨83,53,3,329,10,6,9,1⟩))
        (.br (.leaf ([7,1,4,5],true,4) [2913] ⟨83,60,3,441,1,4,0,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,6],false,0) [2560,2282,2283,2284,2285] ⟨86,52,2,430,2,0,3,1⟩)
          (.leaf ([0,1,7,5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,2,7,7,1],true,4) [2579,2580,2581] ⟨91,64,3,403,7,3,6,0⟩) .empty)))

def mtree_H5_n250 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7],true,4) [228,229,230,231] ⟨59,42,4,456,5,4,3,4⟩)
          (.leaf ([0,5,4,7,6],false,0) [2429,2074,2075,2076] ⟨61,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([0,5,6,4],true,3) [2662] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,2,7,7,7],false,1) [2396] ⟨76,60,5,591,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,5,7],false,0) [1724,1725,1726,1727,1728,1729] ⟨62,47,2,356,2,0,3,3⟩)
          (.leaf ([0,2,6,7,1],false,0) [2488,2490,2491,2492] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([7,2,5,7],false,1) [3093] ⟨62,47,5,520,11,6,10,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,5],true,3) [1029] ⟨24,24,3,197,8,7,3,7⟩)
          (.leaf ([0,7,7,5,6],false,2) [3314] ⟨75,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([5,7,7,7],true,5) [2389,2390,2391,2392] ⟨72,54,5,555,5,2,3,2⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,7,4],false,2) [2350] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([6,7,1,7,5],true,5) [3027] ⟨75,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,5,6],false,2) [2280] ⟨83,60,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n251 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,5],false,0) [677,678,679,680,681] ⟨64,42,2,383,4,2,3,3⟩)
          (.leaf ([0,7,0,4,2],false,2) [3130] ⟨83,60,5,591,10,4,10,1⟩))
        (.br
          (.leaf ([5,2,7,4],true,4) [2706] ⟨67,48,4,456,7,7,5,3⟩)
          (.leaf ([0,7,2,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,6],true,4) [2068,2069,2070] ⟨70,53,5,591,6,2,6,1⟩)
          (.leaf ([0,5,2,7,7],false,0) [2635,2017,2018,2019] ⟨91,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,5,7,6],true,5) [2142] ⟨80,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,7],true,4) [1365,1366,1367] ⟨83,65,5,591,6,2,8,3⟩)
          (.leaf ([0,0,7,1,6],true,3) [2869,2870] ⟨88,66,4,492,8,2,6,0⟩))
        (.br (.leaf ([6,7,0,5],true,1) [2883,2277,2278] ⟨59,42,5,591,8,2,8,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,6],true,5) [2527] ⟨123,90,7,829,11,12,5,2⟩)
          (.leaf ([0,1,6,7,4],false,0) [2205,2207,2208,2209] ⟨83,33,2,430,2,2,3,0⟩))
        (.br (.leaf ([0,2,7,1,4],false,3) [2508] ⟨131,96,7,803,18,10,13,1⟩) .empty)))

def mtree_H5_n252 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([6,4],true,3) [443] ⟨19,12,3,352,1,4,0,9⟩)
          (.leaf ([0,6,4,5,7],false,5) [2038] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,7,5,7],true,0) [2561,2562,2563] ⟨83,55,5,517,9,5,6,1⟩)
          (.leaf ([0,5,7,7,4],true,5) [2347,2348,2349] ⟨84,65,5,552,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,4],true,5) [1934,1935] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([4,0,1,6,7],true,3) [2998] ⟨123,90,9,917,22,12,16,2⟩))
        (.br (.leaf ([0,4,6,7],true,3) [3143] ⟨75,54,3,379,5,6,3,2⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,6],true,4) [1197] ⟨83,60,5,529,10,4,9,3⟩)
          (.leaf ([0,4,7,1,7],false,3) [2680] ⟨68,53,5,529,11,6,10,2⟩))
        (.br (.leaf ([0,5,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,0,6],true,1) [2446] ⟨59,42,5,409,11,7,8,4⟩)
          (.leaf ([0,1,4,7,5],false,1) [2064] ⟨78,59,5,591,10,4,9,1⟩))
        (.br (.leaf ([0,2,4,5,6],true,5) [2402] ⟨123,90,7,829,11,12,5,2⟩) .empty)))

def mtree_H5_n253 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,5],false,0) [845,846,847,848,849] ⟨64,48,2,356,2,0,5,3⟩)
          (.leaf ([0,7,5,7,7],false,5) [2155] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,6,0,7],true,1) [2217,2218] ⟨50,49,5,591,8,2,8,2⟩)
          (.leaf ([0,7,5,7,1],false,1) [2456] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([0,6,7,1],true,3) [2198,2199,2200] ⟨75,41,3,391,6,4,6,2⟩)
          (.leaf ([6,4,0,5,2],true,5) [2109] ⟨67,48,5,493,7,7,5,3⟩))
        (.br (.leaf ([0,7,2,5],true,5) [3246,3247,3248] ⟨43,30,5,373,6,2,3,6⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,7,4,6,7],true,0) [3144,2412] ⟨91,58,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,1,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,5],true,5) [2358,2359,2360,2361] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,7,7,6],false,3) [2374] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([1,4,5,7,7],true,0) [2464] ⟨76,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n254 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n238 mtree_H5_n239)
        (.br mtree_H5_n240 mtree_H5_n241))
      (.br
        (.br mtree_H5_n242 mtree_H5_n243)
        (.br mtree_H5_n244 mtree_H5_n245)))
    (.br
      (.br
        (.br mtree_H5_n246 mtree_H5_n247)
        (.br mtree_H5_n248 mtree_H5_n249))
      (.br
        (.br mtree_H5_n250 mtree_H5_n251)
        (.br mtree_H5_n252 mtree_H5_n253)))

def mtree_H5_n255 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4],true,1) [77,78,79,80] ⟨8,12,4,150,8,2,8,9⟩)
          (.leaf ([1,4,7,5,7],true,0) [2561] ⟨83,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([0,2,6,4],true,3) [2611] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([0,2,5,6,7],true,4) [2123] ⟨83,60,5,529,10,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,2,7],true,4) [1618,1619,1620,1621] ⟨83,60,5,591,6,2,8,4⟩)
          (.leaf ([0,0,7,2,4],true,5) [3237,3238] ⟨80,66,5,591,6,2,8,0⟩))
        (.br (.leaf ([7,1,7,6],true,5) [3042] ⟨80,60,3,441,1,4,0,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,5,7],false,3) [902] ⟨51,36,3,259,4,7,0,5⟩)
          (.leaf ([0,7,6,7,5],false,0) [2495,3224,2214,2215,2216] ⟨83,59,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([5,7,4,6],true,5) [2246] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,7,7,1,7],false,1) [2543] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,4,7],true,5) [2257,2258,2259] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([0,5,7,4,6],true,4) [2758] ⟨75,54,4,456,5,6,3,2⟩))
        (.br (.leaf ([7,7,1,6],true,5) [2678] ⟨80,51,3,441,1,6,0,1⟩) .empty)))

def mtree_H5_n256 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,4],true,4) [533,534,535,536,537] ⟨46,35,4,456,5,2,3,3⟩)
          (.leaf ([0,6,5,7,7],false,0) [2468,2158,2159,2160] ⟨91,60,2,430,2,0,3,0⟩))
        (.br
          (.leaf ([4,7,7,1],false,0) [2587,2588,2589,2590,2591,2592] ⟨82,60,3,403,5,3,3,1⟩)
          (.leaf ([0,0,6,2,7],true,4) [2856] ⟨91,66,5,591,6,2,8,0⟩)))
      (.br
        (.br
          (.leaf ([1,2,7,4],true,4) [1977,1978,1979] ⟨46,35,5,552,6,2,6,1⟩)
          (.leaf ([0,2,6,5,4],false,0) [2476,2181,2182] ⟨91,60,2,430,2,0,3,0⟩))
        (.br (.leaf ([7,4,7,7],false,1) [3163] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,6,4],true,3) [1254] ⟨65,48,3,441,1,4,0,3⟩)
          (.leaf ([0,5,6,7,1],true,5) [2487] ⟨80,60,4,430,11,4,9,1⟩))
        (.br
          (.leaf ([0,6,2,4],false,0) [2843,2844,2845,2846] ⟨54,41,2,430,2,0,4,2⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,4,5],false,0) [2471,2166,2167,2168] ⟨91,60,2,430,2,0,3,5⟩)
          (.leaf ([0,1,5,0,6],true,1) [2121] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,2,5,4,6],false,0) [2438,2098,2099] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n257 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,2],true,5) [315,316,317,318] ⟨57,42,3,317,6,2,7,5⟩)
          (.leaf ([0,5,6,7,7],false,5) [2224] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,6,5,7],true,5) [2669] ⟨123,90,9,917,22,12,16,2⟩)
          (.leaf ([0,4,7,1,7],false,1) [2543] ⟨82,59,5,591,11,5,9,1⟩)))
      (.br
        (.br
          (.leaf ([7,7,1],true,4) [1801,1802,1803,1804,1805] ⟨67,48,3,403,5,3,3,3⟩)
          (.leaf ([0,4,2,5,7],true,0) [2609] ⟨91,66,5,591,9,5,6,0⟩))
        (.br
          (.leaf ([7,2,7,4],true,5) [1980,3111,1981,1982] ⟨86,65,5,552,6,2,6,3⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,5,7],true,3) [1089] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,0,7,2],false,0) [2688,3339,2335,2336,2337] ⟨91,60,2,430,4,0,5,0⟩))
        (.br (.leaf ([6,2,7,1],true,4) [2789,2618,2619] ⟨67,48,3,403,7,3,6,3⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,5,7],true,5) [2036,2037] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([6,7,7,1,7],true,5) [2537] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,7,6,7],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))

def mtree_H5_n258 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5,7],false,3) [732] ⟨75,54,3,441,1,4,0,2⟩)
          (.leaf ([0,7,4,7,5],false,2) [3153] ⟨131,96,8,880,18,10,13,1⟩))
        (.br
          (.leaf ([5,4,7,1],true,5) [2418,2419,2420] ⟨72,45,3,403,5,3,3,2⟩)
          (.leaf ([0,7,2,7,7],false,5) [2014] ⟨73,54,3,441,3,6,1,2⟩)))
      (.br
        (.br
          (.leaf ([1,5,0,6],true,1) [2120,2121] ⟨91,66,5,591,8,2,8,1⟩)
          (.leaf ([0,7,7,4,5],true,4) [2233] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,6,5,4],true,5) [2178] ⟨131,96,7,803,18,10,13,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,5,7],false,3) [1415] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,7,1,4,7],false,2) [2940] ⟨81,60,5,591,10,4,9,1⟩))
        (.br (.leaf ([6,7,0,7],true,1) [2905,2382,2383] ⟨59,42,5,591,8,2,8,4⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,5,4],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,7,4,7],false,3) [2260] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([0,2,7,6,5],false,0) [2568,2310,2311,2312] ⟨81,59,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n259 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,5],true,5) [199,200,201,202] ⟨39,38,5,529,5,4,3,3⟩)
          (.leaf ([0,5,4,0,6],true,1) [2049] ⟨91,66,5,591,8,2,8,0⟩))
        (.br
          (.leaf ([0,4,2,7],true,0) [2650,2651] ⟨83,55,5,517,11,5,8,1⟩)
          (.leaf ([0,2,7,6,7],false,1) [2323] ⟨72,54,5,591,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([7,5,6],false,1) [1703] ⟨83,60,5,529,10,4,9,3⟩)
          (.leaf ([0,2,5,6,7],true,0) [2448] ⟨91,66,5,591,9,5,6,0⟩))
        (.br (.leaf ([7,2,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,7,6],false,0) [999,1000,1001,1002,1003,1004] ⟨61,47,2,383,2,0,5,3⟩)
          (.leaf ([1,7,7,4,7],true,0) [2552] ⟨83,58,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([0,7,7,5],true,3) [2768,2769,2770,2771] ⟨78,59,5,567,6,2,6,1⟩)
          .empty))
      (.br
        (.br
          (.leaf ([1,7,6,7],false,4) [2321] ⟨52,45,3,441,1,4,0,1⟩)
          (.leaf ([6,7,1,4,5],true,5) [2914] ⟨75,54,5,555,5,6,3,2⟩))
        (.br
          (.leaf ([7,7,5,4],true,5) [2267,3310,2268,2269] ⟨75,54,5,555,5,2,3,2⟩)
          .empty)))

def mtree_H5_n260 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,2,7],true,4) [658,659,660] ⟨83,60,5,591,8,2,8,4⟩)
          (.leaf ([0,0,7,7,6],true,3) [2902,2903,2904] ⟨88,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,2,6,7],true,0) [2614,2615] ⟨72,54,5,544,9,5,6,2⟩)
          (.leaf ([0,7,2,5,6],false,2) [3087] ⟨75,54,5,544,11,6,10,2⟩)))
      (.br
        (.br
          (.leaf ([1,4,6,7],true,4) [2051,2052] ⟨91,66,5,591,6,2,6,3⟩)
          (.leaf ([0,5,2,7,1],false,0) [2623,2625,2626,2627] ⟨91,64,3,403,7,3,5,0⟩))
        (.br
          (.leaf ([7,5,7,1],true,5) [2452,3183,2453,2454] ⟨72,45,3,403,5,3,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,2,4],true,5) [1343] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,6,5,7,1],false,0) [2455,2457,2458,2459] ⟨91,64,3,403,5,3,3,0⟩))
        (.br (.leaf ([6,7,4,7],true,5) [2879] ⟨62,47,5,591,10,4,9,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,4],true,5) [2505,2506,2507] ⟨75,54,4,492,5,2,3,2⟩)
          (.leaf ([0,1,6,5,7],true,5) [2186] ⟨83,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([0,2,6,7,5],true,5) [2211] ⟨78,59,5,529,10,4,9,1⟩) .empty)))

def mtree_H5_n261 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([5,7],true,4) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,5,7,7,7],false,5) [2394] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([4,7,1,7],false,4) [2681] ⟨83,60,3,441,1,4,0,1⟩)
          (.leaf ([0,5,7,1,6],false,1) [2530] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,2,4,6],true,5) [1919] ⟨73,54,3,441,3,6,1,2⟩)
          (.leaf ([4,0,7,1,6],true,3) [2868] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([7,4,5,7],false,1) [3138] ⟨62,47,5,544,11,7,10,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,7],true,5) [1173,1174,1175,1176] ⟨58,54,5,555,5,2,3,2⟩)
          (.leaf ([0,4,7,1,5],true,5) [2516,2517] ⟨91,59,5,545,6,4,6,0⟩))
        (.br (.leaf ([0,4,7,6],true,3) [2817] ⟨44,39,3,379,5,6,3,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩)
          (.leaf ([0,1,4,6,7],true,4) [2052] ⟨91,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([7,7,7,7],true,4) [2385,3360,2386,2387,2388] ⟨83,60,5,591,6,2,6,1⟩)
          .empty)))

def mtree_H5_n262 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,7,7],true,4) [825,826,827,828] ⟨67,48,4,456,5,2,3,3⟩)
          (.leaf ([0,7,5,7,6],true,5) [2142] ⟨80,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([5,0,6,2],false,0) [2670,2195,2196,2197] ⟨75,54,2,430,4,0,5,2⟩)
          (.leaf ([0,7,5,4,7],true,4) [2101] ⟨67,48,3,317,9,7,6,3⟩)))
      (.br
        (.br
          (.leaf ([1,6,5,7],true,0) [2185] ⟨62,47,5,498,11,7,10,2⟩)
          (.leaf ([0,2,7,6,4],false,0) [2566,2303,2304,2305] ⟨91,59,2,430,2,0,3,0⟩))
        (.br (.leaf ([7,6,7,7],false,1) [3231] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,1,5],true,5) [1515,1516,1517,1518] ⟨75,54,5,545,5,4,3,2⟩)
          (.leaf ([0,7,1,7,7],true,5) [3062,3063,3064] ⟨90,65,5,591,8,3,6,0⟩))
        (.br (.leaf ([0,1,5,7],true,3) [2966,2967] ⟨78,59,5,591,8,2,6,1⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,1],true,5) [2582,2583,2584,2585] ⟨72,45,3,403,5,3,3,2⟩)
          (.leaf ([0,1,0,7,2],false,0) [2333,2335,2336,2337] ⟨91,49,2,356,4,0,5,0⟩))
        (.br (.leaf ([1,4,5,6,7],true,0) [2447] ⟨72,54,5,544,11,6,10,2⟩) .empty)))

def mtree_H5_n263 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7],true,1) [138,139,140,141] ⟨27,18,4,409,8,2,8,8⟩)
          (.leaf ([0,4,7,7,1],true,4) [2579,2580,2581] ⟨91,64,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([4,2,7,5],false,0) [2629,1993,1994,1995,1996] ⟨78,59,2,430,2,0,5,1⟩)
          (.leaf ([0,2,6,7,5],false,1) [2213] ⟨54,41,5,591,11,7,10,3⟩)))
      (.br
        (.br
          (.leaf ([7,4,7],true,0) [1662,1663,1664,1665] ⟨64,39,4,418,9,5,6,3⟩)
          (.leaf ([0,7,7,1,7],false,5) [2681] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,2,4,6],true,4) [1917,3076,1918] ⟨91,66,5,591,6,2,6,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([2,6,7],false,0) [937,938,939,940,941] ⟨69,40,2,430,2,0,3,3⟩)
          (.leaf ([0,0,7,2,7],false,3) [3274] ⟨83,60,5,529,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,6,7],true,4) [2764] ⟨75,54,4,456,5,6,3,2⟩)
          (.leaf ([0,7,7,7,1],false,1) [2588] ⟨82,60,5,591,11,4,9,1⟩)))
      (.br
        (.br
          (.leaf ([1,7,5,7],false,2) [2290] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,6,2,0,5],true,1) [1940] ⟨83,60,5,529,10,4,10,1⟩))
        (.br (.leaf ([7,7,4,5],false,2) [2237] ⟨67,48,3,317,9,7,6,3⟩) .empty)))

def mtree_H5_n264 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([7,7],false,2) [610] ⟨51,36,3,441,1,4,0,5⟩)
          (.leaf ([0,6,7,4,7],false,3) [2260] ⟨67,48,3,317,9,7,6,3⟩))
        (.br
          (.leaf ([4,7,7,7],false,0) [2604,2396,2397,2398,2399,2400] ⟨76,60,2,430,2,0,3,1⟩)
          (.leaf ([0,6,7,7,7],true,4) [2386,2387,2388] ⟨91,66,5,591,6,2,6,0⟩)))
      (.br
        (.br
          (.leaf ([1,0,4,2],true,5) [2022,2023] ⟨91,66,5,591,6,2,7,5⟩)
          (.leaf ([0,4,7,6,5],true,4) [2306] ⟨52,45,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,0,5,2],true,5) [2109,3172,2110] ⟨67,48,5,493,6,2,5,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,7,4],true,4) [1293] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,5,0,7,2],true,4) [2765] ⟨67,48,4,394,7,7,5,3⟩))
        (.br
          (.leaf ([6,7,1,5],false,0) [2519,2867,2521,2522,2523] ⟨64,47,0,168,3,1,3,3⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,6,7,1],true,4) [2484,2485,2486] ⟨91,64,3,403,7,3,6,2⟩)
          (.leaf ([0,1,5,7,7],true,5) [2153,2154] ⟨90,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,5,7,7],true,5) [2153,2154] ⟨90,66,5,591,6,2,6,0⟩) .empty)))

def mtree_H5_n265 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([4,7],false,0) [364,365,366,367,368,369] ⟨50,33,1,257,2,0,3,4⟩)
          (.leaf ([1,5,7,6,7],true,0) [2570] ⟨72,54,5,544,11,6,10,2⟩))
        (.br
          (.leaf ([4,6,7,7],true,5) [2674] ⟨123,90,9,917,22,12,16,2⟩)
          (.leaf ([0,5,4,6,7],false,1) [2055] ⟨115,84,11,1031,26,14,19,3⟩)))
      (.br
        (.br
          (.leaf ([7,7,6],true,5) [1867] ⟨80,60,3,441,1,4,0,2⟩)
          (.leaf ([0,4,2,7,6],false,0) [2630,2003,2004,2005] ⟨61,60,2,430,2,0,5,0⟩))
        (.br (.leaf ([7,2,7,7],false,1) [3126] ⟨83,60,5,591,10,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,7,1],true,3) [1122] ⟨75,54,3,379,5,6,3,2⟩)
          (.leaf ([0,7,7,7,7],false,5) [2394] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([6,0,4,2],true,4) [2804,2021] ⟨35,24,5,487,6,2,6,7⟩) .empty))
      (.br
        (.br
          (.leaf ([2,4,7,5],true,5) [2060,2061,2062] ⟨75,54,5,555,5,2,3,2⟩)
          (.leaf ([0,1,0,4,2],false,1) [2025] ⟨72,60,5,591,10,4,10,1⟩))
        (.br (.leaf ([7,7,7,4],false,1) [3346] ⟨83,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n266 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,6,7],false,0) [767,768,769,770,771] ⟨69,50,1,257,4,0,3,3⟩)
          (.leaf ([1,7,5,4,7],true,0) [2439] ⟨83,58,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([0,5,2,6],true,5) [2729] ⟨75,54,3,379,3,6,2,2⟩)
          (.leaf ([0,7,1,7,6],false,1) [3045] ⟨131,96,9,979,18,10,13,1⟩)))
      (.br
        (.br
          (.leaf ([1,5,7,7],true,5) [2152,2153,2154] ⟨72,54,5,555,5,2,3,2⟩)
          (.leaf ([6,2,5,4,7],true,5) [2102] ⟨72,54,5,555,5,6,3,2⟩))
        (.br (.leaf ([7,6,7,1],true,5) [2487] ⟨80,60,4,430,11,4,9,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,7,5],true,5) [1464] ⟨78,59,5,529,10,4,9,2⟩)
          (.leaf ([2,7,1,0,6],true,1) [2995] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,1,4,7],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,6,4],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,1,7,6,5],false,1) [2309] ⟨75,54,5,591,11,6,10,2⟩))
        (.br (.leaf ([1,2,7,7,7],true,0) [2599] ⟨76,55,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n267 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,5],true,3) [258,259,260,261] ⟨24,24,3,197,6,2,3,7⟩)
          (.leaf ([1,0,5,2,7],true,0) [2734] ⟨83,55,5,517,11,5,9,1⟩))
        (.br
          (.leaf ([4,5,7,1],true,5) [2452,2453,2454] ⟨72,45,3,403,5,3,3,2⟩)
          (.leaf ([0,0,5,7,4],true,3) [2665] ⟨83,60,3,441,1,4,0,1⟩)))
      (.br
        (.br
          (.leaf ([7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,2,7,1,7],true,0) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([7,2,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([4,2,7],true,0) [1049,1050,1051] ⟨75,47,4,418,11,5,8,4⟩)
          (.leaf ([0,7,7,5,7],false,5) [2291] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([0,2,4,6],true,3) [] ⟨139,102,7,865,14,8,10,0⟩) .empty))
      (.br
        (.br
          (.leaf ([1,7,7,6],false,2) [2374] ⟨83,60,5,529,10,4,9,1⟩)
          (.leaf ([0,7,4,7,6],true,4) [3155,2069,2070] ⟨70,53,5,591,6,2,6,0⟩))
        (.br (.leaf ([7,7,5,7],false,4) [2291] ⟨83,60,3,441,1,4,0,1⟩) .empty)))

def mtree_H5_n268 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([1,4,7],true,5) [695,696,697] ⟨62,47,5,555,5,3,3,2⟩)
          (.leaf ([0,7,4,5,7],true,5) [3137,2037] ⟨90,66,5,591,6,2,6,0⟩))
        (.br
          (.leaf ([5,2,7,7],true,0) [2632,2633,2634] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,7,2,6,7],false,5) [1969] ⟨73,54,3,441,3,6,1,2⟩)))
      (.br
        (.br
          (.leaf ([1,4,7,7],false,0) [2087,2088,2089,2090,2091] ⟨76,49,2,356,4,0,3,1⟩)
          (.leaf ([0,6,7,7,5],true,4) [2357] ⟨83,60,3,441,1,4,0,1⟩))
        (.br (.leaf ([7,5,7,7],false,1) [3197] ⟨67,48,5,471,9,7,6,3⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([6,4,5],false,0) [1380,1381,1382,1383,1384] ⟨83,33,2,430,2,0,3,5⟩)
          (.leaf ([0,6,7,5,7],true,0) [2562,2563] ⟨86,65,5,591,9,5,6,0⟩))
        (.br (.leaf ([6,0,7,2],true,4) [2890,2328,2329] ⟨35,24,5,487,6,2,6,7⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,1,7],false,0) [2542,2543,2544,2545,2546] ⟨82,47,0,168,3,1,3,1⟩)
          (.leaf ([0,1,6,7,7],true,5) [2223] ⟨80,60,5,529,10,4,9,1⟩))
        (.br (.leaf ([1,2,7,4,7],true,0) [2552] ⟨83,58,5,517,11,5,9,1⟩) .empty)))

def mtree_H5_n269 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([0,6],true,1) [465,466,467,468] ⟨59,42,5,409,8,2,8,4⟩)
          (.leaf ([0,6,4,7,7],true,5) [2821] ⟨58,55,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([4,7,6,5],true,5) [] ⟨139,102,7,865,14,8,10,0⟩)
          (.leaf ([0,6,0,4,2],false,1) [2806] ⟨41,34,5,591,11,7,7,4⟩)))
      (.br
        (.br
          (.leaf ([1,2,5,7],true,5) [1947,1948] ⟨90,66,5,591,6,2,6,3⟩)
          (.leaf ([4,0,6,7,7],true,3) [3225] ⟨50,49,5,591,11,6,10,2⟩))
        (.br
          (.leaf ([7,4,7,1],true,5) [2418,3149,2419,2420] ⟨72,45,3,403,5,3,3,2⟩)
          .empty)))
    (.br
      (.br
        (.br
          (.leaf ([5,2,7],false,0) [1215,1216,1217,1218,1219] ⟨59,42,2,356,2,0,4,4⟩)
          (.leaf ([0,4,7,7,1],true,5) [2583,2584,2585] ⟨84,61,3,403,7,3,6,0⟩))
        (.br
          (.leaf ([6,0,5,2],false,0) [2661,2828,2113,2114] ⟨41,34,2,430,4,0,5,4⟩)
          .empty))
      (.br
        (.br
          (.leaf ([2,5,7,1],false,0) [2455,2456,2457,2458,2459] ⟨82,60,3,403,5,3,3,1⟩)
          (.leaf ([0,1,4,7,7],true,5) [2084,2085] ⟨90,66,5,591,6,2,6,0⟩))
        (.br (.leaf ([0,2,4,0,6],true,1) [2410] ⟨81,60,5,591,10,4,9,1⟩) .empty)))

def mtree_H5_n270 : MTree :=
  .br
    (.br
      (.br
        (.br
          (.leaf ([2,4,7],true,5) [865,866,867] ⟨62,47,5,591,6,2,6,3⟩)
          (.leaf ([0,7,6,4,7],false,2) [3204] ⟨81,60,5,591,10,4,9,1⟩))
        (.br
          (.leaf ([5,7,1,4],false,2) [2508] ⟨131,96,7,803,18,10,13,1⟩)
          (.leaf ([0,7,6,5,7],false,1) [2189] ⟨28,27,5,585,11,7,9,4⟩)))
      (.br
        (.br
          (.leaf ([1,6,7,7],true,0) [2219] ⟨83,58,4,418,11,5,9,1⟩)
          (.leaf ([0,4,7,5,6],true,4) [] ⟨139,102,7,865,14,8,10,0⟩))
        (.br (.leaf ([0,7,2,7],true,4) [3268,3269,3270] ⟨83,60,5,591,6,2,8,1⟩) .empty)))
    (.br
      (.br
        (.br
          (.leaf ([7,2,4],true,4) [1563,1564,1565,1566] ⟨83,60,5,591,6,2,8,4⟩)
          (.leaf ([2,7,5,0,6],true,1) [2120] ⟨131,96,9,979,18,10,13,1⟩))
        (.br (.leaf ([0,1,6,7],true,3) [2998,2999] ⟨91,50,5,591,6,4,6,2⟩) .empty))
      (.br
        (.br
          (.leaf ([2,7,7,7],true,0) [2599,2600,2601,2602] ⟨76,55,5,517,9,5,6,1⟩)
          (.leaf ([0,1,7,7,7],false,5) [2394] ⟨83,60,3,441,1,4,0,1⟩))
        (.br
          (.leaf ([0,4,6,5,7],false,0) [2481,2190,2191] ⟨91,60,2,430,2,0,3,0⟩)
          .empty)))

def mtree_H5_n271 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n255 mtree_H5_n256)
        (.br mtree_H5_n257 mtree_H5_n258))
      (.br
        (.br mtree_H5_n259 mtree_H5_n260)
        (.br mtree_H5_n261 mtree_H5_n262)))
    (.br
      (.br
        (.br mtree_H5_n263 mtree_H5_n264)
        (.br mtree_H5_n265 mtree_H5_n266))
      (.br
        (.br mtree_H5_n267 mtree_H5_n268)
        (.br mtree_H5_n269 mtree_H5_n270)))

def mtree_H5 : MTree :=
  .br
    (.br
      (.br
        (.br mtree_H5_n16 mtree_H5_n33)
        (.br mtree_H5_n50 mtree_H5_n67))
      (.br
        (.br mtree_H5_n84 mtree_H5_n101)
        (.br mtree_H5_n118 mtree_H5_n135)))
    (.br
      (.br
        (.br mtree_H5_n152 mtree_H5_n169)
        (.br mtree_H5_n186 mtree_H5_n203))
      (.br
        (.br mtree_H5_n220 mtree_H5_n237)
        (.br mtree_H5_n254 mtree_H5_n271)))

def initIds_H5 : List ℕ := [0, 1, 2, 3, 4, 5]

/-! ### Exact `CertSpec` Parameters & Kernel `rfl` Verification (`H = 2, 3, 4, 5`) -/

def spec_H2 : CertSpec :=
  ⟨2, 3, 2, 3, 5, 5, 2, 1, 3, 28, 5, 45, 2, 5, 5, 1, 3, 3, 1, 3, 2, 1⟩

def spec_H3 : CertSpec :=
  ⟨8, 15, 51, 4, 11, 29, 26, 11, 51, 92, 11, 234, 2, 5, 7, 2, 7, 12, 2, 7, 7, 5⟩

def spec_H4 : CertSpec :=
  ⟨4, 11, 48, 4, 11, 48, 30, 11, 72, 128, 11, 536, 2, 5, 7, 2, 7, 12, 3, 11, 12, 9⟩

def spec_H5 : CertSpec :=
  ⟨8, 27, 139, 6, 23, 102, 3, 1, 12, 161, 11, 1031, 4, 11, 34, 2, 7, 18, 3, 11, 25, 11⟩

theorem cert_H2_all8_ok : verifyMCert 2 5 spec_H2 mtree_H2 initIds_H2 = true := by {
  rfl
}

theorem cert_H3_all8_ok : verifyMCert 3 7 spec_H3 mtree_H3 initIds_H3 = true := by {
  rfl
}

theorem cert_H4_all8_ok : verifyMCert 4 10 spec_H4 mtree_H4 initIds_H4 = true := by {
  rfl
}

set_option maxHeartbeats 2000000 in
-- Kernel reduction of the 3,364-state H = 5 8-metric MTree certificate needs 2M heartbeats.
theorem cert_H5_all8_ok : verifyMCert 5 12 spec_H5 mtree_H5 initIds_H5 = true := by {
  rfl
}

/-!
## Section 5: Trajectory Sum Bridges & Unconditional Horizon Bounds (`H = 2, 3, 4, 5`)
-/

lemma potsBounded_spec (sp : CertSpec) (p : Pots8) (h : potsBounded sp p = true) :
    p.esc ≤ sp.mEsc ∧ p.gtH ≤ sp.mGtH ∧ p.eg ≤ sp.mEg ∧ p.eg2 ≤ sp.mEg2 ∧
      p.ub01 ≤ sp.m01 ∧ p.ub0 ≤ sp.m0 ∧ p.ub1 ≤ sp.m1 ∧ p.rk ≤ sp.mRk := by {
  unfold potsBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
}

lemma all8EdgeOk_spec (sp : CertSpec) (p : Pots8) (lbl : StepLbl) (p' : Pots8)
    (h : all8EdgeOk sp p lbl p' = true) :
    sp.pEsc + p.esc ≤ sp.qEsc * costEsc lbl + p'.esc ∧
      sp.pGtH + p.gtH ≤ sp.qGtH * costGtH lbl + p'.gtH ∧
      sp.pEg + p.eg ≤ sp.qEg * costGap lbl + p'.eg ∧
      sp.pEg2 + p.eg2 ≤ sp.qEg2 * costGapSq lbl + p'.eg2 ∧
      sp.q01 * cost01 lbl + p.ub01 ≤ sp.p01 + p'.ub01 ∧
      sp.q0 * cost0 lbl + p.ub0 ≤ sp.p0 + p'.ub0 ∧
      sp.q1 * cost1 lbl + p.ub1 ≤ sp.p1 + p'.ub1 ∧
      (lbl.1 = 0 → p'.rk + 1 ≤ p.rk) := by {
  unfold all8EdgeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, fun hl0 => ?_⟩
  have hrk := h.2
  rw [if_pos hl0] at hrk
  exact of_decide_eq_true hrk
}

lemma validIdStep_lb (d : ℕ) (sp : CertSpec) (root : MTree)
    (proj : Pots8 → ℕ) (maxU p q : ℕ) (cost : StepLbl → ℕ)
    (ids : ℕ → ℕ) (g : ℕ → ℕ) (H A L : ℕ)
    (h_bdd : ∀ pt, potsBounded sp pt = true → proj pt ≤ maxU)
    (h_edge : ∀ pt lbl pt', all8EdgeOk sp pt lbl pt' = true →
      p + proj pt ≤ q * cost lbl + proj pt')
    (hwalk : ∀ t < L, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1))) :
    L * p ≤ q * (∑ t ∈ Finset.range L, cost (observeLbl g H (A + t))) + maxU := by {
  refine potential_lower_bound_walk (ValidIdStep d sp root)
    (fun id => min (proj (potAt d root id)) maxU) maxU p q cost
    ids (fun t => observeLbl g H (A + t)) L (fun _ => Nat.min_le_right _ _) ?_ hwalk
  intro id lbl id' ⟨hb1, hb2, hedge⟩
  dsimp only
  rw [Nat.min_eq_left (h_bdd _ hb1), Nat.min_eq_left (h_bdd _ hb2)]
  exact h_edge _ lbl _ hedge
}

lemma validIdStep_ub (d : ℕ) (sp : CertSpec) (root : MTree)
    (proj : Pots8 → ℕ) (maxU p q : ℕ) (cost : StepLbl → ℕ)
    (ids : ℕ → ℕ) (g : ℕ → ℕ) (H A L : ℕ)
    (h_bdd : ∀ pt, potsBounded sp pt = true → proj pt ≤ maxU)
    (h_edge : ∀ pt lbl pt', all8EdgeOk sp pt lbl pt' = true →
      q * cost lbl + proj pt ≤ p + proj pt')
    (hwalk : ∀ t < L, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1))) :
    q * (∑ t ∈ Finset.range L, cost (observeLbl g H (A + t))) ≤ L * p + maxU := by {
  refine potential_upper_bound_walk (ValidIdStep d sp root)
    (fun id => min (proj (potAt d root id)) maxU) maxU p q cost
    ids (fun t => observeLbl g H (A + t)) L (fun _ => Nat.min_le_right _ _) ?_ hwalk
  intro id lbl id' ⟨hb1, hb2, hedge⟩
  dsimp only
  rw [Nat.min_eq_left (h_bdd _ hb1), Nat.min_eq_left (h_bdd _ hb2)]
  exact h_edge _ lbl _ hedge
}

lemma validIdStep_rk (d : ℕ) (sp : CertSpec) (root : MTree)
    (ids : ℕ → ℕ) (g : ℕ → ℕ) (H A L : ℕ)
    (hb0 : potsBounded sp (potAt d root (ids 0)) = true)
    (hwalk : ∀ t < L, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1)))
    (hloc : ∀ t < L, (observeLbl g H (A + t)).1 = 0) :
    L ≤ sp.mRk := by {
  refine ranking_escape_free_walk_bound (ValidIdStep d sp root)
    (fun id => (potAt d root id).rk) sp.mRk (fun lbl => decide (lbl.1 ≠ 0))
    ids (fun t => observeLbl g H (A + t)) L (potsBounded_spec sp _ hb0).2.2.2.2.2.2.2 ?_ ?_
  · intro id lbl id' ⟨_, _, hedge⟩ hne
    have hl0 : lbl.1 = 0 := by {
      by_contra hnz
      have ht : decide (lbl.1 ≠ 0) = true := decide_eq_true hnz
      dsimp only at hne
      rw [ht] at hne
      nomatch hne
    }
    exact (all8EdgeOk_spec sp _ lbl _ hedge).2.2.2.2.2.2.2 hl0
  · intro t ht
    refine ⟨hwalk t ht, decide_eq_false (not_not.mpr (hloc t ht))⟩
}

lemma ico_succ_right (a b : ℕ) (h : a ≤ b) :
    Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by {
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega
}

lemma sum_range_ind_eq_filter_ico (A L : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (hf : ∀ m, f m = if P m then 1 else 0) :
    ∑ t ∈ Finset.range L, f (A + t) = ((Finset.Ico A (A + L)).filter P).card := by {
  induction L with
  | zero =>
    rw [Nat.add_zero, Finset.Ico_self]
    simp
  | succ n ih =>
    have ha : A + (n + 1) = A + n + 1 := by { omega }
    rw [Finset.sum_range_succ, ih, ha, ico_succ_right A (A + n) (Nat.le_add_right A n),
      Finset.filter_insert, hf (A + n)]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem]
      intro hmem
      have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
      omega
    · omega
}

lemma sum_range_le_sum_ico (A L : ℕ) (f1 f2 : ℕ → ℕ) (hle : ∀ m, f1 m ≤ f2 m) :
    ∑ t ∈ Finset.range L, f1 (A + t) ≤ ∑ m ∈ Finset.Ico A (A + L), f2 m := by {
  induction L with
  | zero =>
    rw [Nat.add_zero, Finset.Ico_self]
    simp
  | succ n ih =>
    have ha : A + (n + 1) = A + n + 1 := by { omega }
    have hnot : A + n ∉ Finset.Ico A (A + n) := fun hm => lt_irrefl _ (Finset.mem_Ico.mp hm).2
    rw [Finset.sum_range_succ, ha, ico_succ_right A (A + n) (Nat.le_add_right A n),
      Finset.sum_insert hnot]
    have hstep := hle (A + n)
    omega
}

lemma sum_costEsc_eq_card (g : ℕ → ℕ) (H A L : ℕ) :
    ∑ t ∈ Finset.range L, costEsc (observeLbl g H (A + t)) =
      ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ H < g (m + 1))).card := by {
  refine sum_range_ind_eq_filter_ico A L _ (fun m => costEsc (observeLbl g H m)) (fun m => ?_)
  unfold costEsc observeLbl
  by_cases hz : g (m + 1) = 0
  · simp [hz]
  · by_cases hle : g (m + 1) ≤ H
    · simp [hz, hle]
    · simp [hz, hle]
}

lemma sum_costGtH_eq_card (g : ℕ → ℕ) (H A L : ℕ) :
    ∑ t ∈ Finset.range L, costGtH (observeLbl g H (A + t)) =
      ((Finset.Ico A (A + L)).filter (fun m => H < g (m + 1))).card := by {
  refine sum_range_ind_eq_filter_ico A L _ (fun m => costGtH (observeLbl g H m)) (fun m => ?_)
  unfold costGtH observeLbl
  by_cases hz : g (m + 1) = 0
  · have hnot : ¬ H < 0 := by { omega }
    simp [hz, hnot]
  · by_cases hle : g (m + 1) ≤ H
    · have hnot : ¬ H < g (m + 1) := by { omega }
      simp [hz, hle, hnot]
    · have hgt : H < g (m + 1) := by { omega }
      simp [hz, hle, hgt]
}

lemma sum_cost01_eq_card (g : ℕ → ℕ) (H A L : ℕ) (hH : 1 ≤ H) :
    ∑ t ∈ Finset.range L, cost01 (observeLbl g H (A + t)) =
      ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card := by {
  refine sum_range_ind_eq_filter_ico A L _ (fun m => cost01 (observeLbl g H m)) (fun m => ?_)
  unfold cost01 observeLbl
  by_cases hz : g (m + 1) = 0
  · simp [hz]
  · by_cases h1 : g (m + 1) = 1
    · simp [h1, hH]
    · have hnle1 : ¬ g (m + 1) ≤ 1 := by { omega }
      by_cases hle : g (m + 1) ≤ H
      · simp [hz, hle, h1, hnle1]
      · simp [hz, hle, hnle1]
}

lemma sum_cost0_eq_card (g : ℕ → ℕ) (H A L : ℕ) :
    ∑ t ∈ Finset.range L, cost0 (observeLbl g H (A + t)) =
      ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card := by {
  refine sum_range_ind_eq_filter_ico A L _ (fun m => cost0 (observeLbl g H m)) (fun m => ?_)
  unfold cost0 observeLbl
  by_cases hz : g (m + 1) = 0
  · simp [hz]
  · by_cases hle : g (m + 1) ≤ H
    · simp [hz, hle]
    · simp [hz, hle]
}

lemma sum_cost1_eq_card (g : ℕ → ℕ) (H A L : ℕ) (hH : 1 ≤ H) :
    ∑ t ∈ Finset.range L, cost1 (observeLbl g H (A + t)) =
      ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 1)).card := by {
  refine sum_range_ind_eq_filter_ico A L _ (fun m => cost1 (observeLbl g H m)) (fun m => ?_)
  unfold cost1 observeLbl
  by_cases hz : g (m + 1) = 0
  · simp [hz]
  · by_cases h1 : g (m + 1) = 1
    · simp [h1, hH]
    · by_cases hle : g (m + 1) ≤ H
      · simp [hz, hle, h1]
      · simp [hz, hle, h1]
}

lemma costGap_le_succ (g : ℕ → ℕ) (H m : ℕ) :
    costGap (observeLbl g H m) ≤ g (m + 1) := by {
  unfold costGap observeLbl
  dsimp only
  split_ifs with hz hle
  · omega
  · exact le_rfl
  · omega
}

lemma costGapSq_le_succ_sq (g : ℕ → ℕ) (H m : ℕ) :
    costGapSq (observeLbl g H m) ≤ g (m + 1) * g (m + 1) := by {
  have h := costGap_le_succ g H m
  exact Nat.mul_le_mul h h
}

lemma validIdWalk_lb4 (d : ℕ) (sp : CertSpec) (root : MTree)
    (ids : ℕ → ℕ) (g : ℕ → ℕ) (H A L : ℕ)
    (hwalk : ∀ t < L, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1))) :
    L * sp.pEsc ≤
        sp.qEsc * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ H < g (m + 1))).card +
          sp.mEsc ∧
      L * sp.pGtH ≤
        sp.qGtH * ((Finset.Ico A (A + L)).filter (fun m => H < g (m + 1))).card + sp.mGtH ∧
      L * sp.pEg ≤ sp.qEg * (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + sp.mEg ∧
      L * sp.pEg2 ≤ sp.qEg2 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1)) + sp.mEg2 := by {
  have hesc := validIdStep_lb d sp root Pots8.esc sp.mEsc sp.pEsc sp.qEsc costEsc ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).1) hwalk
  have hgt := validIdStep_lb d sp root Pots8.gtH sp.mGtH sp.pGtH sp.qGtH costGtH ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.1) hwalk
  have heg := validIdStep_lb d sp root Pots8.eg sp.mEg sp.pEg sp.qEg costGap ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.1) hwalk
  have heg2 := validIdStep_lb d sp root Pots8.eg2 sp.mEg2 sp.pEg2 sp.qEg2 costGapSq ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.1) hwalk
  rw [sum_costEsc_eq_card] at hesc
  rw [sum_costGtH_eq_card] at hgt
  have hgap_le := sum_range_le_sum_ico A L _ _ (costGap_le_succ g H)
  have hgap2_le := sum_range_le_sum_ico A L _ _ (costGapSq_le_succ_sq g H)
  exact ⟨hesc, hgt, le_trans heg (Nat.add_le_add_right (Nat.mul_le_mul_left _ hgap_le) _),
    le_trans heg2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hgap2_le) _)⟩
}

lemma validIdWalk_ub3_rk (d : ℕ) (sp : CertSpec) (root : MTree)
    (ids : ℕ → ℕ) (g : ℕ → ℕ) (H A L : ℕ) (hH : 1 ≤ H)
    (hb0 : potsBounded sp (potAt d root (ids 0)) = true)
    (hwalk : ∀ t < L, ValidIdStep d sp root (ids t) (observeLbl g H (A + t)) (ids (t + 1))) :
    sp.q01 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤
        L * sp.p01 + sp.m01 ∧
      sp.q0 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤
        L * sp.p0 + sp.m0 ∧
      sp.q1 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 1)).card ≤
        L * sp.p1 + sp.m1 ∧
      ((∀ t < L, 1 ≤ g (A + t + 1) ∧ g (A + t + 1) ≤ H) → L ≤ sp.mRk) := by {
  have hub01 := validIdStep_ub d sp root Pots8.ub01 sp.m01 sp.p01 sp.q01 cost01 ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.2.1) hwalk
  have hub0 := validIdStep_ub d sp root Pots8.ub0 sp.m0 sp.p0 sp.q0 cost0 ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.2.2.1) hwalk
  have hub1 := validIdStep_ub d sp root Pots8.ub1 sp.m1 sp.p1 sp.q1 cost1 ids g H A L
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.2.2.2.1) hwalk
  rw [sum_cost01_eq_card g H A L hH] at hub01
  rw [sum_cost0_eq_card] at hub0
  rw [sum_cost1_eq_card g H A L hH] at hub1
  refine ⟨hub01, hub0, hub1, fun hloc => validIdStep_rk d sp root ids g H A L hb0 hwalk ?_⟩
  intro t ht
  rcases hloc t ht with ⟨hp1, hpH⟩
  unfold observeLbl
  rw [if_neg (by { omega }), if_pos hpH]
}

/-- **Master 8-Metric Certificate Theorem for Any Verified Horizon `H`**:
packages all 8 simultaneous potential/ranking bounds on `[A, A + L)` from `verifyMCert = true`. -/
theorem verified_horizon_all8_bounds (g : ℕ → ℕ) (M_0 H d A L : ℕ)
    (sp : CertSpec) (root : MTree) (initIds : List ℕ)
    (hH : 1 ≤ H) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hcert : verifyMCert H d sp root initIds = true)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) :
    L * sp.pEsc ≤
        sp.qEsc * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ H < g (m + 1))).card +
          sp.mEsc ∧
      L * sp.pGtH ≤
        sp.qGtH * ((Finset.Ico A (A + L)).filter (fun m => H < g (m + 1))).card + sp.mGtH ∧
      L * sp.pEg ≤ sp.qEg * (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + sp.mEg ∧
      L * sp.pEg2 ≤ sp.qEg2 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1)) + sp.mEg2 ∧
      sp.q01 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤
        L * sp.p01 + sp.m01 ∧
      sp.q0 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤
        L * sp.p0 + sp.m0 ∧
      sp.q1 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 1)).card ≤
        L * sp.p1 + sp.m1 ∧
      ((∀ t < L, 1 ≤ g (A + t + 1) ∧ g (A + t + 1) ≤ H) → L ≤ sp.mRk) := by {
  rcases exists_id_walk_of_verifyMCert g M_0 H d A L sp root initIds
    hH h_rec hA hcert hno2 hno11 hpost with ⟨ids, hb0, hwalk⟩
  rcases validIdWalk_lb4 d sp root ids g H A L hwalk with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, validIdWalk_ub3_rk d sp root ids g H A L hH hb0 hwalk⟩
}

/-- **Horizon `H = 2..5` Escape-Density Hierarchy Theorem**:
along ANY finite `2`-free, `(1, 1)`-free window `[A, A + L + 1]` (`M_0 ≤ A`, post `≤ 5` births),
the escape counts `g(m+1) = 0 ∨ g(m+1) > H` simultaneously satisfy Karp cycle-mean lower bounds
`α_2 = 2/3`, `α_3 = 8/15`, `α_4 = 4/11`, and `α_5 = 8/27`. -/
theorem horizon_escape_density_hierarchy (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    2 * L ≤
        3 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 2 < g (m + 1))).card + 2 ∧
      8 * L ≤
        15 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 3 < g (m + 1))).card + 51 ∧
      4 * L ≤
        11 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card + 48 ∧
      8 * L ≤
        27 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 5 < g (m + 1))).card +
          139 := by {
  have h2 := (verified_horizon_all8_bounds g M_0 2 5 A L spec_H2 mtree_H2 initIds_H2
    (by { omega }) h_rec hA cert_H2_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))).1
  have h3 := (verified_horizon_all8_bounds g M_0 3 7 A L spec_H3 mtree_H3 initIds_H3
    (by { omega }) h_rec hA cert_H3_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))).1
  have h4 := (verified_horizon_all8_bounds g M_0 4 10 A L spec_H4 mtree_H4 initIds_H4
    (by { omega }) h_rec hA cert_H4_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))).1
  have h5 := (verified_horizon_all8_bounds g M_0 5 12 A L spec_H5 mtree_H5 initIds_H5
    (by { omega }) h_rec hA cert_H5_all8_ok hno2 hno11 hpost).1
  dsimp only [spec_H2, spec_H3, spec_H4, spec_H5] at h2 h3 h4 h5
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- **Strict `> H` Escape Hierarchy (`H = 2..5`)**:
even WITHOUT counting `0` as an escape, a strictly positive fraction of steps must exceed `H`
(`3/5` for `> 2`, `4/11` for `> 3` and `> 4`, and `6/23` for `> 5`). -/
theorem horizon_strict_gtH_escape_hierarchy (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    3 * L ≤ 5 * ((Finset.Ico A (A + L)).filter (fun m => 2 < g (m + 1))).card + 5 ∧
      4 * L ≤ 11 * ((Finset.Ico A (A + L)).filter (fun m => 3 < g (m + 1))).card + 29 ∧
      4 * L ≤ 11 * ((Finset.Ico A (A + L)).filter (fun m => 4 < g (m + 1))).card + 48 ∧
      6 * L ≤ 23 * ((Finset.Ico A (A + L)).filter (fun m => 5 < g (m + 1))).card + 102 := by {
  have h2 := (verified_horizon_all8_bounds g M_0 2 5 A L spec_H2 mtree_H2 initIds_H2
    (by { omega }) h_rec hA cert_H2_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))).2.1
  have h3 := (verified_horizon_all8_bounds g M_0 3 7 A L spec_H3 mtree_H3 initIds_H3
    (by { omega }) h_rec hA cert_H3_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))).2.1
  have h4 := (verified_horizon_all8_bounds g M_0 4 10 A L spec_H4 mtree_H4 initIds_H4
    (by { omega }) h_rec hA cert_H4_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))).2.1
  have h5 := (verified_horizon_all8_bounds g M_0 5 12 A L spec_H5 mtree_H5 initIds_H5
    (by { omega }) h_rec hA cert_H5_all8_ok hno2 hno11 hpost).2.1
  dsimp only [spec_H2, spec_H3, spec_H4, spec_H5] at h2 h3 h4 h5
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- **Sharp Horizon `H = 5` Moment Floors & Small-Value Density Caps**:
every post-birth `2`-free, `(1, 1)`-free `IsVanEckFrom` window `[A, A + L)` satisfies
`3 * L ≤ ∑ g(m+1) + 12`, `161 * L ≤ 11 * ∑ g(m+1)^2 + 1031`, `11 * #{0,1} ≤ 4 * L + 34`,
`7 * #0 ≤ 2 * L + 12` (`H = 3`), and `11 * #1 ≤ 3 * L + 12` (`H = 4`). -/
theorem horizon_H5_moment_and_density_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 12 ∧
      161 * L ≤ 11 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1)) + 1031 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤ 4 * L + 34 ∧
      7 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 2 * L + 12 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 1)).card ≤ 3 * L + 12 := by {
  have h5 := verified_horizon_all8_bounds g M_0 5 12 A L spec_H5 mtree_H5 initIds_H5
    (by { omega }) h_rec hA cert_H5_all8_ok hno2 hno11 hpost
  have h3 := verified_horizon_all8_bounds g M_0 3 7 A L spec_H3 mtree_H3 initIds_H3
    (by { omega }) h_rec hA cert_H3_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))
  have h4 := verified_horizon_all8_bounds g M_0 4 10 A L spec_H4 mtree_H4 initIds_H4
    (by { omega }) h_rec hA cert_H4_all8_ok hno2 hno11
    (fun t ht hle => hpost t ht (by { omega }))
  dsimp only [spec_H5, spec_H3, spec_H4] at h5 h3 h4
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- **Unconditional Specialization to EVERY `2`-Free Window of `vanEckNthTerm` (`A ≥ 66`)**:
holds on ANY `2`-free interval `[A, A + L + 1]` of the true Van Eck sequence without assuming
`¬ InfiniteTwos`! -/
theorem vanEck_two_free_window_automaton_bounds (A L : ℕ) (hA : 66 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) :
    8 * L ≤
        27 * ((Finset.Ico A (A + L)).filter
          (fun m => vanEckNthTerm (m + 1) = 0 ∨ 5 < vanEckNthTerm (m + 1))).card + 139 ∧
      6 * L ≤
        23 * ((Finset.Ico A (A + L)).filter (fun m => 5 < vanEckNthTerm (m + 1))).card + 102 ∧
      3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) + 12 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) ≤ 1)).card ≤
        4 * L + 34 ∧
      7 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤
        2 * L + 12 := by {
  have hno11 : ∀ j, A ≤ j → j < A + L → ¬ (vanEckNthTerm j = 1 ∧ vanEckNthTerm (j + 1) = 1) :=
    fun j _ _ => vanEck_no_consecutive_ones j
  have hpost : ∀ t < L, vanEckNthTerm (A + t) ≤ 5 → vanEckNthTerm (A + t + 1) ≠ 0 :=
    fun t _ hle => vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega }) (by { omega })
  have hesc := (horizon_escape_density_hierarchy vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 hno11 hpost).2.2.2
  have hgt := (horizon_strict_gtH_escape_hierarchy vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 hno11 hpost).2.2.2
  have hmom := horizon_H5_moment_and_density_bounds vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 hno11 hpost
  exact ⟨hesc, hgt, hmom.1, hmom.2.2.1, hmom.2.2.2.1⟩
}

/-!
## Section 6: Zero-Free Window Linear-Plus-`L_max(H)` Bounds & Return-Forest Squeeze
-/

/-- In any zero-free post-cut window `[A + 1, A + W]`, no new value can be born without triggering
a zero at the next step, so every term on `[A, A + W)` stays bounded by the pre-window cap `H`. -/
lemma zero_free_window_bounded_by_prefix (g : ℕ → ℕ) (M_0 H A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hpref : ∀ i ≤ A, g i ≤ H)
    (hzf : ∀ k, 1 ≤ k → k ≤ W → g (A + k) ≠ 0) :
    (∀ k < W, g (A + k) ≤ H) ∧ ∀ t < W - 1, 1 ≤ g (A + t + 1) ∧ g (A + t + 1) ≤ H := by {
  have h_all : ∀ k < W, g (A + k) ≤ H := by {
    intro k
    refine Nat.strong_induction_on k (fun k ih hkW => ?_)
    cases k with
    | zero =>
      rw [Nat.add_zero]
      exact hpref A le_rfl
    | succ r =>
      have hpos : 0 < g (A + (r + 1) + 1) := by {
        have hnz := hzf (r + 2) (by { omega }) (by { omega })
        have ha : A + (r + 2) = A + (r + 1) + 1 := by { omega }
        rw [ha] at hnz
        exact Nat.pos_of_ne_zero hnz
      }
      rcases (isVanEckFrom_pos_iff_seen g M_0 (A + (r + 1)) h_rec (by { omega })).mp hpos with
        ⟨i, hi_lt, hi_eq⟩
      rw [← hi_eq]
      by_cases hiA : i ≤ A
      · exact hpref i hiA
      · have hex : i = A + (i - A) := by { omega }
        rw [hex]
        exact ih (i - A) (by { omega }) (by { omega })
  }
  refine ⟨h_all, fun t ht => ⟨?_, ?_⟩⟩
  · have hnz := hzf (t + 1) (by { omega }) (by { omega })
    have ha : A + (t + 1) = A + t + 1 := by { omega }
    rw [ha] at hnz
    omega
  · have hb := h_all (t + 1) (by { omega })
    have ha : A + (t + 1) = A + t + 1 := by { omega }
    rwa [ha] at hb
}

/-- **Sharp Zero-Free Post-Cut Window Cap Theorem (`H = 2, 3, 4, 5`)**:
without needing `post_small_births`, any `2`-free, `(1, 1)`-free window `[A, A + W]` with no zeros
in `[A + 1, A + W]` and pre-cut bound `∀ i ≤ A, g i ≤ H` has strictly bounded length
`W ≤ 2` (`H = 2`), `W ≤ 6` (`H = 3`), `W ≤ 10` (`H = 4`), and `W ≤ 12` (`H = 5`). -/
theorem zero_free_window_max_length_bounds (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + W → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + (W - 1) → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hzf : ∀ k, 1 ≤ k → k ≤ W → g (A + k) ≠ 0) :
    ((∀ i ≤ A, g i ≤ 2) → W ≤ 2) ∧
      ((∀ i ≤ A, g i ≤ 3) → W ≤ 6) ∧
      ((∀ i ≤ A, g i ≤ 4) → W ≤ 10) ∧
      ((∀ i ≤ A, g i ≤ 5) → W ≤ 12) := by {
  have hpost_zf : ∀ H t, t < W - 1 → g (A + t) ≤ H → g (A + t + 1) ≠ 0 := by {
    intro _ t ht _
    have hnz := hzf (t + 1) (by { omega }) (by { omega })
    have ha : A + (t + 1) = A + t + 1 := by { omega }
    rwa [ha] at hnz
  }
  by_cases hW0 : W = 0
  · subst hW0
    exact ⟨fun _ => by { omega }, fun _ => by { omega },
      fun _ => by { omega }, fun _ => by { omega }⟩
  · have hno2_w : ∀ j, A ≤ j → j ≤ A + (W - 1) + 1 → g j ≠ 2 :=
      fun j hj1 hj2 => hno2 j hj1 (by { omega })
    refine ⟨fun hp2 => ?_, fun hp3 => ?_, fun hp4 => ?_, fun hp5 => ?_⟩
    · have hrk := (verified_horizon_all8_bounds g M_0 2 5 A (W - 1) spec_H2 mtree_H2 initIds_H2
        (by { omega }) h_rec hA cert_H2_all8_ok hno2_w hno11 (hpost_zf 2)).2.2.2.2.2.2.2
        (zero_free_window_bounded_by_prefix g M_0 2 A W h_rec hA hp2 hzf).2
      dsimp only [spec_H2] at hrk
      omega
    · have hrk := (verified_horizon_all8_bounds g M_0 3 7 A (W - 1) spec_H3 mtree_H3 initIds_H3
        (by { omega }) h_rec hA cert_H3_all8_ok hno2_w hno11 (hpost_zf 3)).2.2.2.2.2.2.2
        (zero_free_window_bounded_by_prefix g M_0 3 A W h_rec hA hp3 hzf).2
      dsimp only [spec_H3] at hrk
      omega
    · have hrk := (verified_horizon_all8_bounds g M_0 4 10 A (W - 1) spec_H4 mtree_H4 initIds_H4
        (by { omega }) h_rec hA cert_H4_all8_ok hno2_w hno11 (hpost_zf 4)).2.2.2.2.2.2.2
        (zero_free_window_bounded_by_prefix g M_0 4 A W h_rec hA hp4 hzf).2
      dsimp only [spec_H4] at hrk
      omega
    · have hrk := (verified_horizon_all8_bounds g M_0 5 12 A (W - 1) spec_H5 mtree_H5 initIds_H5
        (by { omega }) h_rec hA cert_H5_all8_ok hno2_w hno11 (hpost_zf 5)).2.2.2.2.2.2.2
        (zero_free_window_bounded_by_prefix g M_0 5 A W h_rec hA hp5 hzf).2
      dsimp only [spec_H5] at hrk
      omega
}

/-- **Windowed Return-Forest + Horizon `H = 5` Conservation Squeeze**:
combines `3 * L ≤ ∑ g(m+1) + 12` with `ReturnForestFrom.isVanEckFrom_sum_succ_eq`. -/
theorem return_forest_plus_H5_window_squeeze (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    3 * L + ∑ m ∈ fromZeroIdx g A (A + L), m + ∑ p ∈ fromPreAnchorIdx g A (A + L), p ≤
      (∑ p ∈ fromLastIdx g A (A + L), p) + 12 := by {
  have hmean := (horizon_H5_moment_and_density_bounds g M_0 A L h_rec hA hno2 hno11 hpost).1
  have hfor := isVanEckFrom_sum_succ_eq g M_0 A (A + L) h_rec hA
  omega
}

lemma sum_ico_succ_le_sum_icc (A L : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.Ico A (A + L), f (m + 1) ≤ ∑ n ∈ Finset.Icc 1 (A + L), f n := by {
  induction L with
  | zero =>
    rw [Nat.add_zero, Finset.Ico_self]
    simp
  | succ k ih =>
    have ha : A + (k + 1) = A + k + 1 := by { omega }
    have hnot1 : A + k ∉ Finset.Ico A (A + k) := fun hm => lt_irrefl _ (Finset.mem_Ico.mp hm).2
    have hnot2 : A + k + 1 ∉ Finset.Icc 1 (A + k) := fun hm => by {
      have h2 := (Finset.mem_Icc.mp hm).2
      omega
    }
    have hicc : Finset.Icc 1 (A + k + 1) = insert (A + k + 1) (Finset.Icc 1 (A + k)) := by {
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    }
    rw [ha, ico_succ_right A (A + k) (Nat.le_add_right A k), Finset.sum_insert hnot1,
      hicc, Finset.sum_insert hnot2]
    omega
}

/-- **Global `vanEckNthTerm` Return-Forest + `H = 5` Automaton Squeeze**:
under `∀ m > N_0, a(m) ≠ 2`, for every `N ≥ max N_0 66 + 1`,
`3 * (N - (max N_0 66 + 1)) ≤ Z * (N - Z) + 12` (eliminating `Z ≤ 2` without `infinite_zeros`!). -/
theorem vanEck_no_twos_forest_H5_squeeze (N_0 N : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2)
    (hN : max N_0 66 + 1 ≤ N) :
    let A := max N_0 66 + 1
    3 * (N - A) ≤ (posZeroIndices N).card * (N - (posZeroIndices N).card) + 12 := by {
  dsimp only
  let A := max N_0 66 + 1
  let L := N - A
  have hAL : A + L = N := by { omega }
  have hmean := (vanEck_two_free_window_automaton_bounds A L (by { omega })
    (fun j hj1 _ => h_no_twos j (by { omega }))).2.2.1
  have hsub := sum_ico_succ_le_sum_icc A L vanEckNthTerm
  rw [hAL] at hmean hsub
  have hup := sum_vanEck_le_zeros_mul_complement N
  omega
}

/-!
## Section 7: Symbolic Proof of the `H = 6` Discovery (`(4, 3, 4, 4)` Forbidden & `#1 ≤ L/4`)
-/

/-- Consecutive occurrences `p < q` of the value `1` in `g`. -/
def IsConsecOnes (g : ℕ → ℕ) (p q : ℕ) : Prop :=
  p < q ∧ g p = 1 ∧ g q = 1 ∧ ∀ k, p < k → k < q → g k ≠ 1

lemma consec_ones_emit_and_ge_three (g : ℕ → ℕ) (M_0 p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hqM : M_0 ≤ q)
    (hno2 : g (q + 1) ≠ 2) (hno11 : ¬ (g p = 1 ∧ g (p + 1) = 1))
    (hc : IsConsecOnes g p q) :
    g (q + 1) = q - p ∧ 3 ≤ q - p := by {
  rcases hc with ⟨hpq, hp1, hq1, hno⟩
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec hqM hpq (hp1.trans hq1.symm)
    (fun k hk1 hk2 hkq => hno k hk1 hk2 (hkq.trans hq1))
  have hne1 : q - p ≠ 1 := by {
    intro h1
    have hqp : q = p + 1 := by { omega }
    rw [hqp] at hq1
    exact hno11 ⟨hp1, hq1⟩
  }
  have hne2 : q - p ≠ 2 := fun h2 => hno2 (hgap.trans h2)
  exact ⟨hgap, by { omega }⟩
}

lemma one_forces_prev_stutter (g : ℕ → ℕ) (M_0 q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hqM : M_0 + 1 ≤ q) (hq1 : g q = 1) :
    2 ≤ q ∧ g (q - 2) = g (q - 1) := by {
  have hidx : q - 1 + 1 = q := by { omega }
  have hpos : 0 < g (q - 1 + 1) := by {
    rw [hidx, hq1]
    omega
  }
  have hlink := isVanEckFrom_pos_link g M_0 (q - 1) h_rec (by { omega }) hpos
  rw [hidx, hq1] at hlink
  exact ⟨by { omega }, hlink.2.1⟩
}

/-- No two consecutive `1`-return gaps can both equal `3`: `(3, 3)` forces `3, 1, 3 → 2`. -/
theorem no_33_consec_ones (g : ℕ → ℕ) (M_0 q1 q2 q3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ q1)
    (hno2 : ∀ j, q2 + 1 ≤ j → j ≤ q3 + 2 → g j ≠ 2)
    (hno11 : ∀ j, q1 ≤ j → j < q3 → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hc1 : IsConsecOnes g q1 q2) (hc2 : IsConsecOnes g q2 q3)
    (hd1 : q2 - q1 = 3) (hd2 : q3 - q2 = 3) :
    False := by {
  have hpq1 := hc1.1
  have hpq2 := hc2.1
  have hg_q2_1 := (consec_ones_emit_and_ge_three g M_0 q1 q2 h_rec (by { omega })
    (hno2 (q2 + 1) le_rfl (by { omega })) (hno11 q1 le_rfl (by { omega })) hc1).1
  have hg_q3_1 := (consec_ones_emit_and_ge_three g M_0 q2 q3 h_rec (by { omega })
    (hno2 (q3 + 1) (by { omega }) (by { omega })) (hno11 q2 (by { omega }) hpq2) hc2).1
  rw [hd1] at hg_q2_1
  rw [hd2] at hg_q3_1
  have hst := (one_forces_prev_stutter g M_0 q3 h_rec (by { omega }) hc2.2.2.1).2
  have hq3_sub2 : q3 - 2 = q2 + 1 := by { omega }
  have hq3_sub1 : q3 - 1 = q2 + 2 := by { omega }
  rw [hq3_sub2, hq3_sub1, hg_q2_1] at hst
  have hgap2 := isVanEckFrom_eq_gap_of_consec g M_0 (q2 + 2) (q3 + 1) h_rec (by { omega })
    (by { omega }) (hst.symm.trans hg_q3_1.symm) (fun k hk1 hk2 hk_eq => by {
      have hkq3 : k = q3 := by { omega }
      rw [hkq3, hc2.2.2.1, hg_q3_1] at hk_eq
      omega
    })
  have h2_val : q3 + 1 - (q2 + 2) = 2 := by { omega }
  exact hno2 (q3 + 2) (by { omega }) le_rfl (hgap2.trans h2_val)
}

/-- Whenever `q3 - q2 = 3`, the two preceding `1`-gaps must be equal and `≥ 4` (`(3, d, 3)` is
impossible for EVERY `d`). -/
theorem gap3_forces_prev_two_eq (g : ℕ → ℕ) (M_0 q0 q1 q2 q3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ q0)
    (hno2 : ∀ j, q0 + 1 ≤ j → j ≤ q3 + 2 → g j ≠ 2)
    (hno11 : ∀ j, q0 ≤ j → j < q3 → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hc0 : IsConsecOnes g q0 q1) (hc1 : IsConsecOnes g q1 q2) (hc2 : IsConsecOnes g q2 q3)
    (hd2 : q3 - q2 = 3) :
    q1 - q0 = q2 - q1 ∧ 4 ≤ q2 - q1 := by {
  have hp0 := hc0.1
  have hp1 := hc1.1
  have hp2 := hc2.1
  have he0 := consec_ones_emit_and_ge_three g M_0 q0 q1 h_rec (by { omega })
    (hno2 (q1 + 1) (by { omega }) (by { omega })) (hno11 q0 le_rfl (by { omega })) hc0
  have he1 := consec_ones_emit_and_ge_three g M_0 q1 q2 h_rec (by { omega })
    (hno2 (q2 + 1) (by { omega }) (by { omega })) (hno11 q1 (by { omega }) (by { omega })) hc1
  have hst := (one_forces_prev_stutter g M_0 q3 h_rec (by { omega }) hc2.2.2.1).2
  have hq3_2 : q3 - 2 = q2 + 1 := by { omega }
  have hq3_1 : q3 - 1 = q2 + 2 := by { omega }
  rw [hq3_2, hq3_1, he1.1] at hst
  have hpos : 0 < g (q2 + 1 + 1) := by {
    change 0 < g (q2 + 2)
    rw [← hst]
    omega
  }
  have hlink := isVanEckFrom_pos_link g M_0 (q2 + 1) h_rec (by { omega }) hpos
  have hsub : q2 + 1 - g (q2 + 1 + 1) = q1 + 1 := by {
    change q2 + 1 - g (q2 + 2) = q1 + 1
    rw [← hst]
    omega
  }
  rw [hsub, he0.1, he1.1] at hlink
  have hne3 : q2 - q1 ≠ 3 := fun h3 =>
    no_33_consec_ones g M_0 q1 q2 q3 h_rec (by { omega })
      (fun j hj1 hj2 => hno2 j (by { omega }) hj2)
      (fun j hj1 hj2 => hno11 j (by { omega }) hj2) hc1 hc2 h3 hd2
  exact ⟨hlink.2.1, by { omega }⟩
}

lemma one_at_add_stutter (g : ℕ → ℕ) (M_0 p k : ℕ) (hk : 2 ≤ k)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ p) (hg : g (p + k) = 1) :
    g (p + (k - 2)) = g (p + (k - 1)) := by {
  have hst := (one_forces_prev_stutter g M_0 (p + k) h_rec (by { omega }) hg).2
  have ha : p + k - 2 = p + (k - 2) := by { omega }
  have hb : p + k - 1 = p + (k - 1) := by { omega }
  rwa [ha, hb] at hst
}

lemma consec_fours_in_4344 (g : ℕ → ℕ) (M_0 p : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ p)
    (hg6 : g (p + 6) = 4) (hg7 : g (p + 7) = 1) (hg8 : g (p + 8) = 3)
    (hg9_10 : g (p + 9) = g (p + 10)) (hg11 : g (p + 11) = 1) (hg12 : g (p + 12) = 4) :
    g (p + 13) = 6 := by {
  have hne9 : g (p + 9) ≠ 4 := by {
    intro h9
    have hgap3 := isVanEckFrom_eq_gap_of_consec g M_0 (p + 6) (p + 9) h_rec (by { omega })
      (by { omega }) (hg6.trans h9.symm) (fun k hk1 hk2 hkeq => by {
        rcases eq_or_lt_of_le (show p + 7 ≤ k by { omega }) with rfl | hgt
        · omega
        · have hk8 : k = p + 8 := by { omega }
          rw [hk8] at hkeq
          omega
      })
    have ha : p + 9 + 1 = p + 10 := by { omega }
    rw [ha, ← hg9_10, h9] at hgap3
    omega
  }
  have hgap6 := isVanEckFrom_eq_gap_of_consec g M_0 (p + 6) (p + 12) h_rec (by { omega })
    (by { omega }) (hg6.trans hg12.symm) (fun k hk1 hk2 hkeq => by {
      have hcases : k = p + 7 ∨ k = p + 8 ∨ k = p + 9 ∨ k = p + 10 ∨ k = p + 11 := by { omega }
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact hne9 (hkeq.trans hg12)
      · exact hne9 (hg9_10.trans (hkeq.trans hg12))
      · omega
    })
  have ha : p + 12 + 1 = p + 13 := by { omega }
  rw [ha] at hgap6
  omega
}

/-- **Horizon `H = 6` Obstruction Theorem (`(4, 3, 4, 4)` Forbidden)**:
four consecutive `1`-return gaps `(4, 3, 4, 4)` force `g(p+6) = g(p+12) = 4 ⇒ g(p+13) = 6`,
so `g(p+15) = 1` forces `g(p+13) = g(p+14) = 6 ⇒ g(p+7) = 6 ≠ 1`. -/
theorem no_4344_consec_ones (g : ℕ → ℕ) (M_0 q0 q1 q2 q3 q4 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ q0)
    (hno2 : ∀ j, q0 + 1 ≤ j → j ≤ q4 + 1 → g j ≠ 2)
    (hno11 : ∀ j, q0 ≤ j → j < q4 → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hc0 : IsConsecOnes g q0 q1) (hc1 : IsConsecOnes g q1 q2)
    (hc2 : IsConsecOnes g q2 q3) (hc3 : IsConsecOnes g q3 q4)
    (hd0 : q1 - q0 = 4) (hd1 : q2 - q1 = 3) (hd2 : q3 - q2 = 4) (hd3 : q4 - q3 = 4) :
    False := by {
  have hp0 := hc0.1
  have hp1 := hc1.1
  have hp2 := hc2.1
  have hp3 := hc3.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ :
      q1 = q0 + 4 ∧ q2 = q0 + 7 ∧ q3 = q0 + 11 ∧ q4 = q0 + 15 :=
    ⟨by { omega }, by { omega }, by { omega }, by { omega }⟩
  have he0 : g (q0 + 5) = q0 + 4 - q0 := (consec_ones_emit_and_ge_three g M_0 q0 (q0 + 4)
    h_rec (by { omega }) (hno2 (q0 + 5) (by { omega }) (by { omega }))
    (hno11 q0 le_rfl (by { omega })) hc0).1
  have he1 : g (q0 + 8) = q0 + 7 - (q0 + 4) := (consec_ones_emit_and_ge_three g M_0 (q0 + 4)
    (q0 + 7) h_rec (by { omega }) (hno2 (q0 + 8) (by { omega }) (by { omega }))
    (hno11 (q0 + 4) (by { omega }) (by { omega })) hc1).1
  have he2 : g (q0 + 12) = q0 + 11 - (q0 + 7) := (consec_ones_emit_and_ge_three g M_0 (q0 + 7)
    (q0 + 11) h_rec (by { omega }) (hno2 (q0 + 12) (by { omega }) (by { omega }))
    (hno11 (q0 + 7) (by { omega }) (by { omega })) hc2).1
  have hst2 : g (q0 + 5) = g (q0 + 6) :=
    one_at_add_stutter g M_0 q0 7 (by { omega }) h_rec hM hc2.2.1
  have hst3 : g (q0 + 9) = g (q0 + 10) :=
    one_at_add_stutter g M_0 q0 11 (by { omega }) h_rec hM hc3.2.1
  have hst4 : g (q0 + 13) = g (q0 + 14) :=
    one_at_add_stutter g M_0 q0 15 (by { omega }) h_rec hM hc3.2.2.1
  have hg13 := consec_fours_in_4344 g M_0 q0 h_rec hM (by { omega }) hc2.2.1
    (by { omega }) hst3 hc3.2.1 (by { omega })
  have hg14 : g (q0 + 13 + 1) = 6 := by {
    change g (q0 + 14) = 6
    omega
  }
  have hlink := isVanEckFrom_pos_link g M_0 (q0 + 13) h_rec (by { omega }) (by { omega })
  rw [hg14, hg13] at hlink
  have h7 : q0 + 13 - 6 = q0 + 7 := by { omega }
  rw [h7, hc2.2.1] at hlink
  omega
}

/-- Valid finite `1`-gap sequence conditions on `d[0 .. m - 1]`. -/
def ValidOneGapSeq (d : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ r < m, 3 ≤ d r) ∧
    (∀ r, r + 1 < m → ¬ (d r = 3 ∧ d (r + 1) = 3)) ∧
    (∀ r, r + 2 < m → d (r + 2) = 3 → d r = d (r + 1) ∧ 4 ≤ d (r + 1)) ∧
    ∀ r, r + 3 < m → ¬ (d r = 4 ∧ d (r + 1) = 3 ∧ d (r + 2) = 4 ∧ d (r + 3) = 4)

lemma validOneGapSeq_shift (d : ℕ → ℕ) (m s : ℕ) (hv : ValidOneGapSeq d m) :
    ValidOneGapSeq (fun r => d (s + r)) (m - s) := by {
  rcases hv with ⟨h1, h2, h3, h4⟩
  refine ⟨fun r hr => h1 (s + r) (by { omega }),
    fun r hr => by {
      dsimp only
      have ha : s + (r + 1) = s + r + 1 := by { omega }
      rw [ha]
      exact h2 (s + r) (by { omega })
    },
    fun r hr => by {
      dsimp only
      have ha1 : s + (r + 1) = s + r + 1 := by { omega }
      have ha2 : s + (r + 2) = s + r + 2 := by { omega }
      rw [ha1, ha2]
      exact h3 (s + r) (by { omega })
    },
    fun r hr => by {
      dsimp only
      have ha1 : s + (r + 1) = s + r + 1 := by { omega }
      have ha2 : s + (r + 2) = s + r + 2 := by { omega }
      have ha3 : s + (r + 3) = s + r + 3 := by { omega }
      rw [ha1, ha2, ha3]
      exact h4 (s + r) (by { omega })
    }⟩
}

lemma sum_range_split_head (d : ℕ → ℕ) (s k : ℕ) :
    ∑ r ∈ Finset.range (s + k), d r =
      ∑ r ∈ Finset.range s, d r + ∑ r ∈ Finset.range k, d (s + r) := by {
  induction k with
  | zero => simp
  | succ n ih =>
    have ha : s + (n + 1) = s + n + 1 := by { omega }
    rw [ha, Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_assoc]
}

lemma sum_range_step_bound (d : ℕ → ℕ) (m s : ℕ) (hs : s ≤ m)
    (hhead : 4 * s ≤ ∑ r ∈ Finset.range s, d r)
    (htail : 4 * (m - s) ≤ (∑ r ∈ Finset.range (m - s), d (s + r)) + 1) :
    4 * m ≤ (∑ r ∈ Finset.range m, d r) + 1 := by {
  have hsplit := sum_range_split_head d s (m - s)
  have hm_eq : s + (m - s) = m := by { omega }
  rw [hm_eq] at hsplit
  omega
}

lemma one_gaps_no_init3_le_four (m : ℕ) (hm4 : m ≤ 4) (d : ℕ → ℕ)
    (hv : ValidOneGapSeq d m) (hd0 : 0 < m → d 0 ≠ 3) :
    4 * m ≤ (∑ r ∈ Finset.range m, d r) + 1 := by {
  rcases hv with ⟨hge3, hno33, hgap3, _⟩
  interval_cases m
  · simp
  · have h0 := hge3 0 (by { omega })
    have h0_ne := hd0 (by { omega })
    simp only [Finset.sum_range_one]
    omega
  · have h0 := hge3 0 (by { omega })
    have h0_ne := hd0 (by { omega })
    have h1 := hge3 1 (by { omega })
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    omega
  · have h0 := hge3 0 (by { omega })
    have h0_ne := hd0 (by { omega })
    have h1 := hge3 1 (by { omega })
    have h2 := hge3 2 (by { omega })
    have hn33 : ¬ (d 1 = 3 ∧ d 2 = 3) := hno33 1 (by { omega })
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    omega
  · have h0 := hge3 0 (by { omega })
    have h0_ne := hd0 (by { omega })
    have h1 := hge3 1 (by { omega })
    have h2 := hge3 2 (by { omega })
    have h3 := hge3 3 (by { omega })
    have hn12 : ¬ (d 1 = 3 ∧ d 2 = 3) := hno33 1 (by { omega })
    have hn23 : ¬ (d 2 = 3 ∧ d 3 = 3) := hno33 2 (by { omega })
    have hg13 : d 1 = 3 → d 3 ≠ 3 := fun hd1 hd3 => by {
      have hp : d 1 = d 2 ∧ 4 ≤ d 2 := hgap3 1 (by { omega }) hd3
      omega
    }
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    omega
}

lemma one_gaps_no_init3_bound (m : ℕ) :
    ∀ d : ℕ → ℕ, ValidOneGapSeq d m → (0 < m → d 0 ≠ 3) →
      4 * m ≤ (∑ r ∈ Finset.range m, d r) + 1 := by {
  refine Nat.strong_induction_on m (fun m ih d hv hd0 => ?_)
  by_cases hm4 : m ≤ 4
  · exact one_gaps_no_init3_le_four m hm4 d hv hd0
  · rcases hv with ⟨hge3, hno33, hgap3, hno4344⟩
    have hv_full : ValidOneGapSeq d m := ⟨hge3, hno33, hgap3, hno4344⟩
    have h0 : 4 ≤ d 0 := by {
      have ha := hge3 0 (by { omega })
      have hb := hd0 (by { omega })
      omega
    }
    by_cases hd1 : d 1 = 3
    · have hd2_ge4 : 4 ≤ d 2 := by {
        have ha := hge3 2 (by { omega })
        have hb : ¬ (d 1 = 3 ∧ d 2 = 3) := hno33 1 (by { omega })
        omega
      }
      have hd3_ne3 : d 3 ≠ 3 := fun h3 => by {
        have hp : d 1 = d 2 ∧ 4 ≤ d 2 := hgap3 1 (by { omega }) h3
        omega
      }
      by_cases hsurp : 5 ≤ d 0 ∨ 5 ≤ d 2
      · refine sum_range_step_bound d m 3 (by { omega }) ?_
          (ih (m - 3) (by { omega }) _ (validOneGapSeq_shift d m 3 hv_full) (fun _ => hd3_ne3))
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        omega
      · have hd3_ge5 : 5 ≤ d 3 := by {
          have ha := hge3 3 (by { omega })
          have hb : ¬ (d 0 = 4 ∧ d 1 = 3 ∧ d 2 = 4 ∧ d 3 = 4) := hno4344 0 (by { omega })
          omega
        }
        have hd4_ne3 : d 4 ≠ 3 := fun h4 => by {
          have hp : d 2 = d 3 ∧ 4 ≤ d 3 := hgap3 2 (by { omega }) h4
          omega
        }
        refine sum_range_step_bound d m 4 (by { omega }) ?_
          (ih (m - 4) (by { omega }) _ (validOneGapSeq_shift d m 4 hv_full) (fun _ => hd4_ne3))
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        omega
    · refine sum_range_step_bound d m 1 (by { omega }) ?_
        (ih (m - 1) (by { omega }) _ (validOneGapSeq_shift d m 1 hv_full) (fun _ => hd1))
      rw [Finset.sum_range_one]
      omega
}

lemma one_gaps_general_bound (K : ℕ) (d : ℕ → ℕ) (hv : ValidOneGapSeq d K) :
    4 * K ≤ (∑ r ∈ Finset.range K, d r) + 2 := by {
  cases K with
  | zero => simp
  | succ n =>
    by_cases hd0 : d 0 = 3
    · have hd1_ne3 : 0 < n → d 1 ≠ 3 := fun hn h1 => hv.2.1 0 (by { omega }) ⟨hd0, h1⟩
      have hsub := one_gaps_no_init3_bound n (fun r => d (1 + r))
        (validOneGapSeq_shift d (n + 1) 1 hv) hd1_ne3
      dsimp only at hsub
      have hsplit := sum_range_split_head d 1 n
      have hn1 : 1 + n = n + 1 := by { omega }
      rw [hn1, Finset.sum_range_one] at hsplit
      omega
    · have hsub := one_gaps_no_init3_bound (n + 1) d hv (fun _ => hd0)
      omega
}

lemma chain_diff_telescope (q : ℕ → ℕ) (K : ℕ) (hmono : ∀ r < K, q r ≤ q (r + 1)) :
    ∑ r ∈ Finset.range K, (q (r + 1) - q r) = q K - q 0 := by {
  induction K with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun r hr => hmono r (Nat.lt_succ_of_lt hr))
    have hn := hmono n (Nat.lt_succ_self n)
    have h0_le : q 0 ≤ q n := by {
      clear hprev hn ih
      induction n with
      | zero => exact le_rfl
      | succ k ihk =>
        exact le_trans (ihk (fun r hr => hmono r (by { omega }))) (hmono k (by { omega }))
    }
    rw [Finset.sum_range_succ, hprev]
    omega
}

lemma chain_strict_mono_bounds (K : ℕ) (q : ℕ → ℕ) (hstep : ∀ r < K, q r < q (r + 1)) :
    (∀ r ≤ K, q 0 ≤ q r) ∧ ∀ r ≤ K, q r ≤ q K := by {
  have hmono_lt : ∀ a b, a < b → b ≤ K → q a < q b := by {
    intro a b hab hbK
    induction b with
    | zero => omega
    | succ m ihm =>
      have hm := hstep m (by { omega })
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hm
      · exact lt_trans (ihm hlt (by { omega })) hm
  }
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hpos
    · rw [← h0]
    · exact Nat.le_of_lt (hmono_lt 0 r hpos hr)
  · rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt (hmono_lt r K hlt le_rfl)
}

lemma consec_ones_chain_validOneGapSeq (g : ℕ → ℕ) (M_0 K : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ q 0)
    (hchain : ∀ r < K, IsConsecOnes g (q r) (q (r + 1)))
    (hno2 : ∀ j, q 0 + 1 ≤ j → j ≤ q K + 2 → g j ≠ 2)
    (hno11 : ∀ j, q 0 ≤ j → j < q K → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    ValidOneGapSeq (fun r => q (r + 1) - q r) K := by {
  rcases chain_strict_mono_bounds K q (fun r hr => (hchain r hr).1) with ⟨hq0_le, hqK_ge⟩
  refine ⟨fun r hr => ?_, fun r hr ⟨h1, h2⟩ => ?_,
    fun r hr h3 => ?_, fun r hr ⟨h1, h2, h3, h4⟩ => ?_⟩
  · have h0 := hq0_le r (by { omega })
    have hK := hqK_ge (r + 1) (by { omega })
    have hs0 := (hchain r hr).1
    exact (consec_ones_emit_and_ge_three g M_0 (q r) (q (r + 1)) h_rec
      (by { omega }) (hno2 (q (r + 1) + 1) (by { omega }) (by { omega }))
      (hno11 (q r) (by { omega }) (by { omega })) (hchain r hr)).2
  · have h0 := hq0_le r (by { omega })
    have hK := hqK_ge (r + 2) (by { omega })
    have hs0 := (hchain r (by { omega })).1
    exact no_33_consec_ones g M_0 (q r) (q (r + 1)) (q (r + 2)) h_rec (by { omega })
      (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      (fun j hj1 hj2 => hno11 j (by { omega }) (by { omega }))
      (hchain r (by { omega })) (hchain (r + 1) (by { omega })) h1 h2
  · have h0 := hq0_le r (by { omega })
    have hK := hqK_ge (r + 3) (by { omega })
    exact gap3_forces_prev_two_eq g M_0 (q r) (q (r + 1)) (q (r + 2)) (q (r + 3))
      h_rec (by { omega })
      (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      (fun j hj1 hj2 => hno11 j (by { omega }) (by { omega }))
      (hchain r (by { omega })) (hchain (r + 1) (by { omega }))
      (hchain (r + 2) (by { omega })) h3
  · have h0 := hq0_le r (by { omega })
    have hK := hqK_ge (r + 4) (by { omega })
    exact no_4344_consec_ones g M_0 (q r) (q (r + 1)) (q (r + 2)) (q (r + 3)) (q (r + 4))
      h_rec (by { omega })
      (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      (fun j hj1 hj2 => hno11 j (by { omega }) (by { omega }))
      (hchain r (by { omega })) (hchain (r + 1) (by { omega }))
      (hchain (r + 2) (by { omega })) (hchain (r + 3) (by { omega })) h1 h2 h3 h4
}

/-- **Sharp `K`-Gap `1`-Return Span Theorem (`q_K - q_0 ≥ 4 * K - 2`)**:
for ANY chain `q_0 < q_1 < ... < q_K` of consecutive `1`s in a `2`-free, `(1, 1)`-free
`IsVanEckFrom g M_0` segment (`M_0 ≤ q_0`), `4 * K ≤ (q K - q 0) + 2` (sharp at `K = 4, 5, 8`). -/
theorem consec_ones_span_ge_four_mul_sub_two (g : ℕ → ℕ) (M_0 K : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ q 0)
    (hchain : ∀ r < K, IsConsecOnes g (q r) (q (r + 1)))
    (hno2 : ∀ j, q 0 + 1 ≤ j → j ≤ q K + 2 → g j ≠ 2)
    (hno11 : ∀ j, q 0 ≤ j → j < q K → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    4 * K ≤ (q K - q 0) + 2 := by {
  have hv := consec_ones_chain_validOneGapSeq g M_0 K q h_rec hM hchain hno2 hno11
  have htel := chain_diff_telescope q K (fun r hr => Nat.le_of_lt (hchain r hr).1)
  have hbnd := one_gaps_general_bound K (fun r => q (r + 1) - q r) hv
  rwa [htel] at hbnd
}

/-- Ordered list of indices in `[p, p + len)` where `g` takes value `1`. -/
def onesList (g : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | p, len + 1 => if g p = 1 then p :: onesList g (p + 1) len else onesList g (p + 1) len

/-- Totalized `r`-th index lookup into `onesList g A L`. -/
def onesOneIdx (g : ℕ → ℕ) (A L r : ℕ) : ℕ :=
  (onesList g A L).getD r 0

lemma list_getD_mem (xs : List ℕ) (r d : ℕ) (hr : r < xs.length) :
    xs.getD r d ∈ xs := by {
  induction xs generalizing r with
  | nil => simp at hr
  | cons x rest ih =>
    cases r with
    | zero =>
      change x ∈ x :: rest
      simp
    | succ k =>
      simp only [List.length_cons] at hr
      change rest.getD k d ∈ x :: rest
      exact List.mem_cons_of_mem x (ih k (by { omega }))
}

lemma ico_succ_left (a b : ℕ) (h : a < b) :
    Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by {
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega
}

lemma onesList_length_eq_card (g : ℕ → ℕ) (p len : ℕ) :
    (onesList g p len).length = ((Finset.Ico p (p + len)).filter (fun n => g n = 1)).card := by {
  induction len generalizing p with
  | zero =>
    rw [Nat.add_zero, Finset.Ico_self]
    simp [onesList]
  | succ n ih =>
    have ha : p + (n + 1) = p + 1 + n := by { omega }
    rw [onesList, ha, ico_succ_left p (p + 1 + n) (by { omega }), Finset.filter_insert]
    split_ifs with hp1
    · simp only [List.length_cons, ih (p + 1)]
      rw [Finset.card_insert_of_notMem]
      intro hmem
      have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
      omega
    · exact ih (p + 1)
}

lemma onesList_bounds_and_no_before (g : ℕ → ℕ) (p len x : ℕ) (hx : x ∈ onesList g p len) :
    p ≤ x ∧ x < p + len ∧ g x = 1 := by {
  induction len generalizing p with
  | zero => simp [onesList] at hx
  | succ n ih =>
    simp only [onesList] at hx
    split_ifs at hx with hp1
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨le_rfl, by { omega }, hp1⟩
      · rcases ih (p + 1) htail with ⟨h1, h2, h3⟩
        exact ⟨by { omega }, by { omega }, h3⟩
    · rcases ih (p + 1) hx with ⟨h1, h2, h3⟩
      exact ⟨by { omega }, by { omega }, h3⟩
}

lemma onesList_head_is_first_one (g : ℕ → ℕ) (p len q : ℕ) {rest : List ℕ}
    (heq : onesList g p len = q :: rest) :
    ∀ k, p ≤ k → k < q → g k ≠ 1 := by {
  induction len generalizing p with
  | zero => simp [onesList] at heq
  | succ n ih =>
    simp only [onesList] at heq
    split_ifs at heq with hp1
    · injection heq with hpq _
      intro k hk1 hk2
      omega
    · intro k hk1 hk2
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · exact hp1
      · exact ih (p + 1) heq k (by { omega }) hk2
}

lemma onesList_consec (g : ℕ → ℕ) (p len : ℕ) :
    ∀ i, i + 1 < (onesList g p len).length →
      IsConsecOnes g ((onesList g p len).getD i 0)
        ((onesList g p len).getD (i + 1) 0) := by {
  induction len generalizing p with
  | zero =>
    intro i hi
    simp [onesList] at hi
  | succ n ih =>
    intro i hi
    simp only [onesList] at hi ⊢
    by_cases hp1 : g p = 1
    · simp only [if_pos hp1] at hi ⊢
      cases i with
      | zero =>
        simp only [List.length_cons] at hi
        cases htail : onesList g (p + 1) n with
        | nil =>
          rw [htail] at hi
          simp at hi
        | cons q rest =>
          change IsConsecOnes g p q
          have hq_mem : q ∈ onesList g (p + 1) n := by {
            rw [htail]
            simp
          }
          have hqb := onesList_bounds_and_no_before g (p + 1) n q hq_mem
          have hfirst := onesList_head_is_first_one g (p + 1) n q htail
          exact ⟨by { omega }, hp1, hqb.2.2, fun k hk1 hk2 => hfirst k (by { omega }) hk2⟩
      | succ j =>
        simp only [List.length_cons] at hi
        change IsConsecOnes g ((onesList g (p + 1) n).getD j 0)
          ((onesList g (p + 1) n).getD (j + 1) 0)
        exact ih (p + 1) j (by { omega })
    · simp only [if_neg hp1] at hi ⊢
      exact ih (p + 1) i hi
}

lemma onesOneIdx_nonempty_chain (g : ℕ → ℕ) (A L : ℕ) (hne : 0 < (onesList g A L).length) :
    A ≤ onesOneIdx g A L 0 ∧
      onesOneIdx g A L ((onesList g A L).length - 1) < A + L ∧
      ∀ r < (onesList g A L).length - 1,
        IsConsecOnes g (onesOneIdx g A L r) (onesOneIdx g A L (r + 1)) := by {
  set K := (onesList g A L).length - 1
  have hK : K < (onesList g A L).length := by { omega }
  have hb0 := onesList_bounds_and_no_before g A L _ (list_getD_mem (onesList g A L) 0 0 hne)
  have hbK := onesList_bounds_and_no_before g A L _ (list_getD_mem (onesList g A L) K 0 hK)
  refine ⟨hb0.1, hbK.2.1, fun r hr => ?_⟩
  exact onesList_consec g A L r (by { omega })
}

/-- **Unconditional `1/4` Window Density Theorem for `1`s (`4 * #1 ≤ L + 5`, Sharp at `L = 15`)**:
along ANY `2`-free, `(1, 1)`-free `IsVanEckFrom g M_0` segment `[A, A + L + 2]` (`M_0 ≤ A`),
at most `(L + 5) / 4` indices in `[A, A + L)` carry `1` (upgrading `1/3 → 2/7 → 3/11 → 1/4`!). -/
theorem ones_quarter_window_density_bound (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A + 1 ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    4 * ((Finset.Ico A (A + L)).filter (fun n => g n = 1)).card ≤ L + 5 := by {
  rw [← onesList_length_eq_card]
  by_cases hne : 0 < (onesList g A L).length
  · rcases onesOneIdx_nonempty_chain g A L hne with ⟨hq0, hqK, hchain⟩
    have hspan := consec_ones_span_ge_four_mul_sub_two g M_0
      ((onesList g A L).length - 1) (onesOneIdx g A L) h_rec
      (by { omega }) hchain
      (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      (fun j hj1 hj2 => hno11 j (by { omega }) (by { omega }))
    omega
  · omega
}

end Road09
