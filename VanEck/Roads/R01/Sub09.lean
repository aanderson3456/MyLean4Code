import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.09 — Simultaneous `{0, 1, 2, 3}` Multi-Value Count & Max-Gap Certificate (`N = 5,000`)

Builds a parametric `ValTracker` correctness and sharpness theory coupled to a single-pass
depth-`13` `VanEckTrie` multi-tracker (`strictMultiBlocks`), simultaneously kernel-certifying
exact counts, sharp sliding-window occurrence bounds, exact maximum consecutive gaps, and
gap-value emissions for all four small values `0, 1, 2, 3` across `[0, 5,000)`.
-/

namespace R01Sub09

/-- Consecutive occurrences `p < q` of value `v` in `vanEckNthTerm` with no `v` strictly between. -/
def IsConsecOcc (v p q : ℕ) : Prop :=
  p < q ∧ vanEckNthTerm p = v ∧ vanEckNthTerm q = v ∧
    ∀ k, p < k → k < q → vanEckNthTerm k ≠ v

/-- Per-value state tracking count, trailing `v`-free run, max `v`-free run, and max gap. -/
structure ValTracker where
  cnt : ℕ
  curRun : ℕ
  maxRun : ℕ
  maxGap : ℕ
  deriving DecidableEq, Repr

/-- Initial `ValTracker` at index `m = 0`. -/
def initValTracker : ValTracker := ⟨0, 0, 0, 0⟩

/-- Advance `ValTracker` for target `v` upon observing `cur = vanEckNthTerm m`. -/
def stepValTracker (v cur : ℕ) (vt : ValTracker) : ValTracker :=
  if Nat.beq cur v then
    let mg' := if Nat.beq vt.cnt 0 then vt.maxGap else max vt.maxGap (vt.curRun + 1)
    ⟨vt.cnt + 1, 0, vt.maxRun, mg'⟩
  else
    let cr' := vt.curRun + 1
    ⟨vt.cnt, cr', max vt.maxRun cr', vt.maxGap⟩

/-- Force all four `Nat` fields of `vt` to literals at chunk boundaries. -/
def forceTracker {α : Type} (vt : ValTracker) (k : ValTracker → α) : α :=
  forceNat vt.cnt (fun c => forceNat vt.curRun (fun cr =>
    forceNat vt.maxRun (fun mr => forceNat vt.maxGap (fun mg => k ⟨c, cr, mr, mg⟩))))

lemma forceTracker_eq {α : Type} (vt : ValTracker) (k : ValTracker → α) :
    forceTracker vt k = k vt := by {
  rcases vt with ⟨c, cr, mr, mg⟩
  dsimp only [forceTracker]
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
}

/-- Correctness and attaining-gap invariant for `ValTracker` on `[0, m)`. -/
structure ValidValTracker (v m : ℕ) (vt : ValTracker) : Prop where
  hcnt : vt.cnt = ((Finset.range m).filter (fun n => vanEckNthTerm n = v)).card
  hcr_m : vt.curRun ≤ m
  hcr_mr : vt.curRun ≤ vt.maxRun
  hcr_free : ∀ k, m - vt.curRun ≤ k → k < m → vanEckNthTerm k ≠ v
  hcr_prev : vt.curRun < m → vanEckNthTerm (m - 1 - vt.curRun) = v
  hwin : ∀ a, a + (vt.maxRun + 1) ≤ m →
    ∃ k, a ≤ k ∧ k < a + (vt.maxRun + 1) ∧ vanEckNthTerm k = v
  hgap_sharp : 0 < vt.maxGap → ∃ p q, q < m ∧ IsConsecOcc v p q ∧ q - p = vt.maxGap

lemma validValTracker_mk (v m c cr mr mg : ℕ)
    (hcnt : c = ((Finset.range m).filter (fun n => vanEckNthTerm n = v)).card)
    (hcr_m : cr ≤ m) (hcr_mr : cr ≤ mr)
    (hcr_free : ∀ k, m - cr ≤ k → k < m → vanEckNthTerm k ≠ v)
    (hcr_prev : cr < m → vanEckNthTerm (m - 1 - cr) = v)
    (hwin : ∀ a, a + (mr + 1) ≤ m → ∃ k, a ≤ k ∧ k < a + (mr + 1) ∧ vanEckNthTerm k = v)
    (hgap_sharp : 0 < mg → ∃ p q, q < m ∧ IsConsecOcc v p q ∧ q - p = mg) :
    ValidValTracker v m ⟨c, cr, mr, mg⟩ :=
  ⟨hcnt, hcr_m, hcr_mr, hcr_free, hcr_prev, hwin, hgap_sharp⟩

lemma initValTracker_valid (v : ℕ) : ValidValTracker v 0 initValTracker :=
  validValTracker_mk v 0 0 0 0 0 rfl le_rfl le_rfl (fun _ _ hk => by { omega })
    (fun h => by { omega }) (fun _ ha => by { omega }) (fun h => by { omega })

lemma card_val_range_succ (v m : ℕ) :
    ((Finset.range (m + 1)).filter (fun n => vanEckNthTerm n = v)).card =
      if vanEckNthTerm m = v then
        ((Finset.range m).filter (fun n => vanEckNthTerm n = v)).card + 1
      else ((Finset.range m).filter (fun n => vanEckNthTerm n = v)).card := by {
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hm
  · refine Finset.card_insert_of_notMem (fun hmem => ?_)
    have hlt : m < m := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  · rfl
}

lemma stepValTracker_hit (v m : ℕ) (vt : ValTracker) (hmv : vanEckNthTerm m = v)
    (hv : ValidValTracker v m vt) :
    ValidValTracker v (m + 1) ⟨vt.cnt + 1, 0, vt.maxRun,
      if Nat.beq vt.cnt 0 then vt.maxGap else max vt.maxGap (vt.curRun + 1)⟩ := by {
  refine validValTracker_mk v (m + 1) _ _ _ _ ?_ (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hk1 hk2 => by { omega }) ?_ ?_ ?_
  · rw [card_val_range_succ, if_pos hmv, ← hv.hcnt]
  · intro _
    have hm_eq : m + 1 - 1 - 0 = m := by { omega }
    exact hm_eq.symm ▸ hmv
  · intro a ha
    by_cases ha_m : a + (vt.maxRun + 1) ≤ m
    · exact hv.hwin a ha_m
    · exact ⟨m, by { omega }, by { omega }, hmv⟩
  · cases hb0 : Nat.beq vt.cnt 0 with
    | true =>
      rw [if_pos rfl]
      intro hpos
      rcases hv.hgap_sharp hpos with ⟨p, q, hqm, hc, hd⟩
      exact ⟨p, q, Nat.lt_succ_of_lt hqm, hc, hd⟩
    | false =>
      rw [if_neg (by { decide })]
      intro _
      have hne0 : vt.cnt ≠ 0 := fun h0 => Bool.noConfusion (hb0.symm.trans (Nat.beq_eq.mpr h0))
      have hpos_c : 0 < ((Finset.range m).filter (fun n => vanEckNthTerm n = v)).card := by {
        rw [← hv.hcnt]
        omega
      }
      rcases Finset.card_pos.mp hpos_c with ⟨r, hr_mem⟩
      have hcr_lt : vt.curRun < m := by {
        by_contra hge
        exact hv.hcr_free r (by { omega })
          (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1) (Finset.mem_filter.mp hr_mem).2
      }
      by_cases hle : vt.curRun + 1 ≤ vt.maxGap
      · rw [max_eq_left hle]
        rcases hv.hgap_sharp (by { omega }) with ⟨p, q, hqm, hc, hd⟩
        exact ⟨p, q, Nat.lt_succ_of_lt hqm, hc, hd⟩
      · rw [max_eq_right (by { omega })]
        refine ⟨m - 1 - vt.curRun, m, Nat.lt_succ_self m, ⟨by { omega }, hv.hcr_prev hcr_lt,
          hmv, fun k hk1 hk2 => hv.hcr_free k (by { omega }) hk2⟩, by { omega }⟩
}

lemma stepValTracker_miss (v m : ℕ) (vt : ValTracker) (hmv : vanEckNthTerm m ≠ v)
    (hv : ValidValTracker v m vt) :
    ValidValTracker v (m + 1)
      ⟨vt.cnt, vt.curRun + 1, max vt.maxRun (vt.curRun + 1), vt.maxGap⟩ := by {
  have hcr_le : vt.curRun ≤ m := hv.hcr_m
  have hcr_mr : vt.curRun ≤ vt.maxRun := hv.hcr_mr
  refine validValTracker_mk v (m + 1) _ _ _ _ ?_ (by { omega }) (le_max_right _ _) ?_ ?_ ?_ ?_
  · rw [card_val_range_succ, if_neg hmv, ← hv.hcnt]
  · intro k hk1 hk2
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk2) with hkl | rfl
    · exact hv.hcr_free k (by { omega }) hkl
    · exact hmv
  · intro hlt
    have hidx : m + 1 - 1 - (vt.curRun + 1) = m - 1 - vt.curRun := by { omega }
    exact hidx.symm ▸ hv.hcr_prev (by { omega })
  · intro a ha
    by_cases ha_m : a + (vt.maxRun + 1) ≤ m
    · rcases hv.hwin a ha_m with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, hk1, lt_of_lt_of_le hk2 (by { omega }), hk⟩
    · have hmr_eq : max vt.maxRun (vt.curRun + 1) = vt.maxRun := max_eq_left (by { omega })
      rw [hmr_eq] at ha ⊢
      exact ⟨m - 1 - vt.curRun, by { omega }, by { omega }, hv.hcr_prev (by { omega })⟩
  · intro hpos
    rcases hv.hgap_sharp hpos with ⟨p, q, hqm, hc, hd⟩
    exact ⟨p, q, Nat.lt_succ_of_lt hqm, hc, hd⟩
}

lemma stepValTracker_valid (v m cur : ℕ) (vt : ValTracker) (hcur : cur = vanEckNthTerm m)
    (hv : ValidValTracker v m vt) :
    ValidValTracker v (m + 1) (stepValTracker v cur vt) := by {
  unfold stepValTracker
  cases hb : Nat.beq cur v with
  | true => exact stepValTracker_hit v m vt (hcur.symm.trans (Nat.beq_eq.mp hb)) hv
  | false =>
    have hmv : vanEckNthTerm m ≠ v := fun heq =>
      Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr (hcur.trans heq)))
    exact stepValTracker_miss v m vt hmv hv
}

/-- When `vt.maxGap = vt.maxRun + 1`, `ValidValTracker` yields consecutive-gap upper bounds,
`v`-free window sharpness of length `vt.maxRun`, and emission of `vt.maxGap` as a term. -/
theorem validValTracker_exact_bounds (v m : ℕ) (vt : ValTracker)
    (hv : ValidValTracker v m vt) (heq : vt.maxGap = vt.maxRun + 1) :
    (∀ p q, q < m → IsConsecOcc v p q → q - p ≤ vt.maxGap) ∧
      (∃ a, a + vt.maxRun ≤ m ∧ ∀ k, a ≤ k → k < a + vt.maxRun → vanEckNthTerm k ≠ v) ∧
      (∃ k, 1 ≤ k ∧ k ≤ m ∧ vanEckNthTerm k = vt.maxGap) := by {
  rcases hv.hgap_sharp (by { omega }) with ⟨p0, q0, hq0_lt, hc0, hdiff0⟩
  have hp0_lt : p0 < q0 := hc0.1
  have hstep := collision_next_eq_gap_of_consec p0 q0 hc0.1 (hc0.2.1.trans hc0.2.2.1.symm)
    (fun k hk1 hk2 hkq => hc0.2.2.2 k hk1 hk2 (hkq.trans hc0.2.2.1))
  refine ⟨?_, ⟨p0 + 1, by { omega }, fun k hk1 hk2 => hc0.2.2.2 k (by { omega }) (by { omega })⟩,
    ⟨q0 + 1, by { omega }, by { omega }, hstep.trans hdiff0⟩⟩
  intro p q hq_lt hcon
  have hpq : p < q := hcon.1
  by_contra hgt
  rcases hv.hwin (p + 1) (by { omega }) with ⟨k, hk1, hk2, hkv⟩
  exact hcon.2.2.2 k (by { omega }) (by { omega }) hkv
}

/-- Simultaneous `VanEckTrie` state tracking `0, 1, 2, 3` in a single sequence pass. -/
structure MultiGapState where
  m : ℕ
  cur : ℕ
  t : VanEckTrie
  tr0 : ValTracker
  tr1 : ValTracker
  tr2 : ValTracker
  tr3 : ValTracker

/-- Initial `MultiGapState` at `m = 0`. -/
def initMultiGapState : MultiGapState :=
  ⟨0, 0, .empty, initValTracker, initValTracker, initValTracker, initValTracker⟩

/-- Advance the trie and all four `{0, 1, 2, 3}` trackers by one Van Eck step. -/
def multiGapStep (d : ℕ) (st : MultiGapState) : MultiGapState :=
  let nxt := match trieGet d st.t st.cur with | none => 0 | some p => st.m - p
  ⟨st.m + 1, nxt, trieSet d st.t st.cur st.m, stepValTracker 0 st.cur st.tr0,
    stepValTracker 1 st.cur st.tr1, stepValTracker 2 st.cur st.tr2, stepValTracker 3 st.cur st.tr3⟩

/-- Run `steps` iterations of `multiGapStep d`. -/
def multiGapRun (d : ℕ) : ℕ → MultiGapState → MultiGapState
  | 0, st => st
  | steps + 1, st => multiGapRun d steps (multiGapStep d st)

/-- Chunk-forced block runner (`blocks * chunk` steps) preventing kernel thunk buildup. -/
def strictMultiBlocks (d : ℕ) : ℕ → ℕ → MultiGapState → MultiGapState
  | 0, _, st => st
  | blocks + 1, chunk, st =>
    let s := multiGapRun d chunk st
    forceNat s.m (fun m' => forceNat s.cur (fun cur' =>
      forceTracker s.tr0 (fun tr0' => forceTracker s.tr1 (fun tr1' =>
        forceTracker s.tr2 (fun tr2' => forceTracker s.tr3 (fun tr3' =>
          match forceTrie d s.t with
          | .empty => strictMultiBlocks d blocks chunk ⟨m', cur', .empty, tr0', tr1', tr2', tr3'⟩
          | t' => strictMultiBlocks d blocks chunk ⟨m', cur', t', tr0', tr1', tr2', tr3'⟩))))))

/-- Invariant coupling the depth-`d` `VanEckTrie` with valid trackers for `0, 1, 2, 3`. -/
structure ValidMultiGapState (d : ℕ) (st : MultiGapState) : Prop where
  hcur : st.cur = vanEckNthTerm st.m
  htrie : ∀ w < 2 ^ d, trieGet d st.t w = lastOccBefore st.m w
  htr0 : ValidValTracker 0 st.m st.tr0
  htr1 : ValidValTracker 1 st.m st.tr1
  htr2 : ValidValTracker 2 st.m st.tr2
  htr3 : ValidValTracker 3 st.m st.tr3

lemma multiGapStep_valid (d : ℕ) (st : MultiGapState) (h_lt : st.m < 2 ^ d)
    (hv : ValidMultiGapState d st) :
    (multiGapStep d st).m = st.m + 1 ∧ ValidMultiGapState d (multiGapStep d st) := by {
  have hcur_le : vanEckNthTerm st.m ≤ st.m := vanEckNthTerm_le_n st.m
  have hcur_eq : st.cur = vanEckNthTerm st.m := hv.hcur
  have hcur_lt : st.cur < 2 ^ d := by { omega }
  refine ⟨rfl, ?_, ?_, stepValTracker_valid 0 st.m st.cur st.tr0 hv.hcur hv.htr0,
    stepValTracker_valid 1 st.m st.cur st.tr1 hv.hcur hv.htr1,
    stepValTracker_valid 2 st.m st.cur st.tr2 hv.hcur hv.htr2,
    stepValTracker_valid 3 st.m st.cur st.tr3 hv.hcur hv.htr3⟩
  · dsimp only [multiGapStep]
    rw [hv.htrie st.cur hcur_lt, hv.hcur]
    exact (vanEck_next_eq_of_lastOccBefore st.m).symm
  · intro w hw_lt
    dsimp only [multiGapStep]
    rw [trieGet_trieSet d st.t st.cur st.m w hcur_lt hw_lt, hv.htrie w hw_lt, hv.hcur]
    simp only [lastOccBefore]
    by_cases hmw : vanEckNthTerm st.m = w
    · rw [if_pos hmw.symm, if_pos hmw]
    · rw [if_neg (Ne.symm hmw), if_neg hmw]
}

lemma multiGapRun_valid (d steps : ℕ) (st : MultiGapState) (h_le : st.m + steps ≤ 2 ^ d)
    (hv : ValidMultiGapState d st) :
    (multiGapRun d steps st).m = st.m + steps ∧
      ValidMultiGapState d (multiGapRun d steps st) := by {
  induction steps generalizing st with
  | zero => exact ⟨(Nat.add_zero st.m).symm, hv⟩
  | succ s ih =>
    have h1 := multiGapStep_valid d st (by { omega }) hv
    have h2 := ih (multiGapStep d st) (by { omega }) h1.2
    rw [multiGapRun, h2.1, h1.1]
    exact ⟨by { omega }, h2.2⟩
}

lemma match_empty_trie {α : Type} (t : VanEckTrie) (f : VanEckTrie → α) :
    (match t with | .empty => f .empty | t' => f t') = f t := by {
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

lemma strictMultiBlocks_valid (d blocks chunk : ℕ) (st : MultiGapState)
    (h_le : st.m + blocks * chunk ≤ 2 ^ d) (hv : ValidMultiGapState d st) :
    (strictMultiBlocks d blocks chunk st).m = st.m + blocks * chunk ∧
      ValidMultiGapState d (strictMultiBlocks d blocks chunk st) := by {
  induction blocks generalizing st with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨rfl, hv⟩
  | succ b ih =>
    have hmul : (b + 1) * chunk = chunk + b * chunk := by { ring }
    have hr := multiGapRun_valid d chunk st (by { omega }) hv
    unfold strictMultiBlocks
    dsimp only
    rw [forceNat_eq, forceNat_eq, forceTracker_eq, forceTracker_eq, forceTracker_eq]
    rw [forceTracker_eq]
    rw [match_empty_trie (forceTrie d (multiGapRun d chunk st).t) (fun t' =>
      strictMultiBlocks d b chunk ⟨(multiGapRun d chunk st).m, (multiGapRun d chunk st).cur, t',
        (multiGapRun d chunk st).tr0, (multiGapRun d chunk st).tr1,
        (multiGapRun d chunk st).tr2, (multiGapRun d chunk st).tr3⟩)]
    have h_ih := ih ⟨(multiGapRun d chunk st).m, (multiGapRun d chunk st).cur,
        forceTrie d (multiGapRun d chunk st).t, (multiGapRun d chunk st).tr0,
        (multiGapRun d chunk st).tr1, (multiGapRun d chunk st).tr2, (multiGapRun d chunk st).tr3⟩
      (by {
        dsimp only
        omega
      }) ⟨hr.2.hcur, fun w hw => (trieGet_forceTrie d _ w).trans (hr.2.htrie w hw),
        hr.2.htr0, hr.2.htr1, hr.2.htr2, hr.2.htr3⟩
    refine ⟨?_, h_ih.2⟩
    rw [h_ih.1]
    dsimp only
    omega
}

/-- Summary quadruple `(tr0, tr1, tr2, tr3)` extracted from `MultiGapState`. -/
def multiSummary (st : MultiGapState) : ValTracker × ValTracker × ValTracker × ValTracker :=
  (st.tr0, st.tr1, st.tr2, st.tr3)

lemma strictMultiBlocks_5000_eval :
    multiSummary (strictMultiBlocks 13 10 500 initMultiGapState) =
      (⟨887, 4, 12, 13⟩, ⟨178, 8, 106, 107⟩, ⟨62, 69, 518, 519⟩, ⟨62, 628, 776, 777⟩) := by {
  decide +kernel
}

lemma validTrackers_of_eval (res : MultiGapState) (hm : res.m = 0 + 10 * 500)
    (hv : ValidMultiGapState 13 res)
    (hev : multiSummary res =
      (⟨887, 4, 12, 13⟩, ⟨178, 8, 106, 107⟩, ⟨62, 69, 518, 519⟩, ⟨62, 628, 776, 777⟩)) :
    ValidValTracker 0 5000 ⟨887, 4, 12, 13⟩ ∧
      ValidValTracker 1 5000 ⟨178, 8, 106, 107⟩ ∧
      ValidValTracker 2 5000 ⟨62, 69, 518, 519⟩ ∧
      ValidValTracker 3 5000 ⟨62, 628, 776, 777⟩ := by {
  rcases res with ⟨mF, curF, tF, tr0, tr1, tr2, tr3⟩
  have hmF : mF = 5000 := by {
    dsimp only at hm
    omega
  }
  have he0 : tr0 = ⟨887, 4, 12, 13⟩ := congrArg Prod.fst hev
  have he1 : tr1 = ⟨178, 8, 106, 107⟩ := congrArg (fun p => p.2.1) hev
  have he2 : tr2 = ⟨62, 69, 518, 519⟩ := congrArg (fun p => p.2.2.1) hev
  have he3 : tr3 = ⟨62, 628, 776, 777⟩ := congrArg (fun p => p.2.2.2) hev
  subst hmF
  subst he0
  subst he1
  subst he2
  subst he3
  exact ⟨hv.htr0, hv.htr1, hv.htr2, hv.htr3⟩
}

lemma validTrackers_5000 :
    ValidValTracker 0 5000 ⟨887, 4, 12, 13⟩ ∧
      ValidValTracker 1 5000 ⟨178, 8, 106, 107⟩ ∧
      ValidValTracker 2 5000 ⟨62, 69, 518, 519⟩ ∧
      ValidValTracker 3 5000 ⟨62, 628, 776, 777⟩ := by {
  have hv0 : ValidMultiGapState 13 initMultiGapState :=
    ⟨rfl, fun w _ => trieGet_empty 13 w, initValTracker_valid 0,
      initValTracker_valid 1, initValTracker_valid 2, initValTracker_valid 3⟩
  have hrun := strictMultiBlocks_valid 13 10 500 initMultiGapState (by { decide }) hv0
  exact validTrackers_of_eval _ hrun.1 hrun.2 strictMultiBlocks_5000_eval
}

lemma card_filter_le_three (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.filter (fun n => f n ≤ 3)).card =
      (S.filter (fun n => f n = 0)).card + (S.filter (fun n => f n = 1)).card +
        (S.filter (fun n => f n = 2)).card + (S.filter (fun n => f n = 3)).card := by {
  have hpart : S.filter (fun n => f n ≤ 3) =
      ((S.filter (fun n => f n = 0) ∪ S.filter (fun n => f n = 1)) ∪
        S.filter (fun n => f n = 2)) ∪ S.filter (fun n => f n = 3) := by {
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hn : n ∈ S
    · simp only [hn, true_and]
      omega
    · simp only [hn, false_and, or_self]
  }
  have hd01 : Disjoint (S.filter (fun n => f n = 0)) (S.filter (fun n => f n = 1)) :=
    Finset.disjoint_filter.mpr (fun _ _ _ _ => by { omega })
  have hd012 : Disjoint (S.filter (fun n => f n = 0) ∪ S.filter (fun n => f n = 1))
      (S.filter (fun n => f n = 2)) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr (fun _ _ _ _ => by { omega }),
      Finset.disjoint_filter.mpr (fun _ _ _ _ => by { omega })⟩
  have hd0123 : Disjoint ((S.filter (fun n => f n = 0) ∪ S.filter (fun n => f n = 1)) ∪
      S.filter (fun n => f n = 2)) (S.filter (fun n => f n = 3)) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (fun _ _ _ _ => by { omega }),
       Finset.disjoint_filter.mpr (fun _ _ _ _ => by { omega })⟩,
      Finset.disjoint_filter.mpr (fun _ _ _ _ => by { omega })⟩
  rw [hpart, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
    Finset.card_union_of_disjoint hd01]
}

/-- Exact simultaneous occurrence counts of `0, 1, 2, 3` (`887, 178, 62, 62`) and combined
small-value count (`1,189`) across `[0, 5,000)`. -/
theorem vanEck_quad_counts_lt_5000 :
    ((Finset.range 5000).filter (fun n => vanEckNthTerm n = 0)).card = 887 ∧
      ((Finset.range 5000).filter (fun n => vanEckNthTerm n = 1)).card = 178 ∧
      ((Finset.range 5000).filter (fun n => vanEckNthTerm n = 2)).card = 62 ∧
      ((Finset.range 5000).filter (fun n => vanEckNthTerm n = 3)).card = 62 ∧
      ((Finset.range 5000).filter (fun n => vanEckNthTerm n ≤ 3)).card = 1189 := by {
  rcases validTrackers_5000 with ⟨h0, h1, h2, h3⟩
  have hsum := card_filter_le_three (Finset.range 5000) vanEckNthTerm
  rw [← h0.hcnt, ← h1.hcnt, ← h2.hcnt, ← h3.hcnt] at hsum
  exact ⟨h0.hcnt.symm, h1.hcnt.symm, h2.hcnt.symm, h3.hcnt.symm, hsum⟩
}

/-- Simultaneous sliding-window occurrence guarantees for `0, 1, 2, 3` on `[0, 5,000)`:
windows of lengths `13, 107, 519, 777` always contain `0, 1, 2, 3` respectively. -/
theorem vanEck_quad_sliding_windows_lt_5000 :
    (∀ a, a + 13 ≤ 5000 → ∃ k, a ≤ k ∧ k < a + 13 ∧ vanEckNthTerm k = 0) ∧
      (∀ a, a + 107 ≤ 5000 → ∃ k, a ≤ k ∧ k < a + 107 ∧ vanEckNthTerm k = 1) ∧
      (∀ a, a + 519 ≤ 5000 → ∃ k, a ≤ k ∧ k < a + 519 ∧ vanEckNthTerm k = 2) ∧
      (∀ a, a + 777 ≤ 5000 → ∃ k, a ≤ k ∧ k < a + 777 ∧ vanEckNthTerm k = 3) := by {
  rcases validTrackers_5000 with ⟨h0, h1, h2, h3⟩
  exact ⟨h0.hwin, h1.hwin, h2.hwin, h3.hwin⟩
}

/-- Exact maximum consecutive inter-occurrence gaps (`13, 107, 519, 777`) and final occurrences
(`4995, 4991, 4930, 4371`) of `0, 1, 2, 3` inside `[0, 5,000)`. -/
theorem vanEck_quad_max_consec_gaps_lt_5000 :
    (∀ p q, q < 5000 → IsConsecOcc 0 p q → q - p ≤ 13) ∧
      (∀ p q, q < 5000 → IsConsecOcc 1 p q → q - p ≤ 107) ∧
      (∀ p q, q < 5000 → IsConsecOcc 2 p q → q - p ≤ 519) ∧
      (∀ p q, q < 5000 → IsConsecOcc 3 p q → q - p ≤ 777) ∧
      vanEckNthTerm 4995 = 0 ∧ vanEckNthTerm 4991 = 1 ∧
      vanEckNthTerm 4930 = 2 ∧ vanEckNthTerm 4371 = 3 := by {
  rcases validTrackers_5000 with ⟨h0, h1, h2, h3⟩
  exact ⟨(validValTracker_exact_bounds 0 5000 _ h0 rfl).1,
    (validValTracker_exact_bounds 1 5000 _ h1 rfl).1,
    (validValTracker_exact_bounds 2 5000 _ h2 rfl).1,
    (validValTracker_exact_bounds 3 5000 _ h3 rfl).1,
    h0.hcr_prev (by { decide }), h1.hcr_prev (by { decide }),
    h2.hcr_prev (by { decide }), h3.hcr_prev (by { decide })⟩
}

/-- Exact occurrence count table for `v ∈ {0, 1, 2, 3}` on `[0, 5,000)`. -/
def smallCount5000 : ℕ → ℕ | 0 => 887 | 1 => 178 | _ => 62

/-- Exact maximum consecutive gap & sliding-window bound for `v ∈ {0, 1, 2, 3}` on `[0, 5,000)`. -/
def smallMaxGap5000 : ℕ → ℕ | 0 => 13 | 1 => 107 | 2 => 519 | _ => 777

/-- Unified master certificate across all `v ≤ 3` on `[0, 5,000)`: exact count, sharp sliding
window, exact maximum consecutive inter-occurrence gap, and gap-value emission. -/
theorem vanEck_small_value_master_lt_5000 (v : ℕ) (hv : v ≤ 3) :
    ((Finset.range 5000).filter (fun n => vanEckNthTerm n = v)).card = smallCount5000 v ∧
      (∀ a, a + smallMaxGap5000 v ≤ 5000 →
        ∃ k, a ≤ k ∧ k < a + smallMaxGap5000 v ∧ vanEckNthTerm k = v) ∧
      (∃ a, a + (smallMaxGap5000 v - 1) ≤ 5000 ∧
        ∀ k, a ≤ k → k < a + (smallMaxGap5000 v - 1) → vanEckNthTerm k ≠ v) ∧
      (∀ p q, q < 5000 → IsConsecOcc v p q → q - p ≤ smallMaxGap5000 v) ∧
      (∃ p q, q < 5000 ∧ IsConsecOcc v p q ∧ q - p = smallMaxGap5000 v) ∧
      (∃ k, 1 ≤ k ∧ k ≤ 5000 ∧ vanEckNthTerm k = smallMaxGap5000 v) := by {
  rcases validTrackers_5000 with ⟨h0, h1, h2, h3⟩
  interval_cases v
  · have hb := validValTracker_exact_bounds 0 5000 _ h0 rfl
    exact ⟨h0.hcnt.symm, h0.hwin, hb.2.1, hb.1, h0.hgap_sharp (by { decide }), hb.2.2⟩
  · have hb := validValTracker_exact_bounds 1 5000 _ h1 rfl
    exact ⟨h1.hcnt.symm, h1.hwin, hb.2.1, hb.1, h1.hgap_sharp (by { decide }), hb.2.2⟩
  · have hb := validValTracker_exact_bounds 2 5000 _ h2 rfl
    exact ⟨h2.hcnt.symm, h2.hwin, hb.2.1, hb.1, h2.hgap_sharp (by { decide }), hb.2.2⟩
  · have hb := validValTracker_exact_bounds 3 5000 _ h3 rfl
    exact ⟨h3.hcnt.symm, h3.hwin, hb.2.1, hb.1, h3.hgap_sharp (by { decide }), hb.2.2⟩
}

end R01Sub09
