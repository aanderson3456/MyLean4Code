import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.04 — `N = 20,000` Chunked `VanEckTrie` Certificate & `[D1]` Export

Extends Road 01's `strictGapBlocks` (`depth = 15`) from `N = 10,000` to `N = 20,000` via an
exact-equivalent zero-thunk path-strict runner (`strictPathBlocks`), exports standalone `[D1]`
(`twos_count_lt_10000_eq_105`), and certifies `212` twos `< 20,000`, `vanEckNthTerm 19939 = 2`
(`19939 ≤ N_0`), and sharp max `2`-free sliding window `646 < 647 < 648` on `[0, 20,000)`.
-/

namespace R01Sub04

/-- Standalone `[D1]` Export (`round2_twos_count_lt_10000` target):
among `n < 10,000`, `vanEckNthTerm n = 2` holds `105` times. -/
theorem twos_count_lt_10000_eq_105 :
    ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 := by {
  exact vanEck_twos_and_max_gap_lt_10000.1
}

/-- Zero-dictionary `Nat` literal forcer using `.succ` directly (avoiding `HAdd.hAdd`). -/
def forceNatPrim {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | .zero => k .zero
  | .succ p => k (.succ p)

lemma forceNatPrim_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNatPrim n k = k n := by {
  cases n with
  | zero => rfl
  | succ _ => rfl
}

/-- Strict `VanEckTrie` WHNF constructor continuation. -/
def withStrictTrie {α : Type} (t : VanEckTrie) (k : VanEckTrie → α) : α :=
  match t with
  | .empty => k .empty
  | t' => k t'

lemma withStrictTrie_eq {α : Type} (t : VanEckTrie) (k : VanEckTrie → α) :
    withStrictTrie t k = k t := by {
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

/-- Primitive-`Nat` trie lookup (`Nat.beq`/`Nat.mod`/`Nat.div`, avoiding `Decidable`/`HMod`). -/
def trieGetPrim : ℕ → VanEckTrie → ℕ → Option ℕ
  | .zero, .leaf v, _ => v
  | .zero, _, _ => none
  | .succ d, .branch l r, k =>
    match Nat.beq (Nat.mod k 2) 0 with
    | true => trieGetPrim d l (Nat.div k 2)
    | false => trieGetPrim d r (Nat.div k 2)
  | .succ _, _, _ => none

lemma trieGetPrim_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (q : ℕ), trieGetPrim d t q = trieGet d t q := by {
  induction d with
  | zero =>
    intro t _
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | branch _ _ => rfl
  | succ d ih =>
    intro t q
    rw [trieGet_succ]
    cases t with
    | empty =>
      dsimp only [trieGetPrim, trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | leaf _ =>
      dsimp only [trieGetPrim, trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | branch l r =>
      dsimp only [trieGetPrim, trieLeft, trieRight]
      cases hb : Nat.beq (Nat.mod q 2) 0 with
      | true =>
        have hm : q % 2 = 0 := Nat.beq_eq.mp hb
        rw [if_pos hm]
        exact ih l (q / 2)
      | false =>
        have hm : q % 2 ≠ 0 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
        rw [if_neg hm]
        exact ih r (q / 2)
}

/-- `O(d)` path-strict `VanEckTrie` update forcing only the modified root-to-leaf path. -/
def strictPathSet : ℕ → VanEckTrie → ℕ → ℕ → VanEckTrie
  | .zero, _, _, val => .leaf (some val)
  | .succ d, .branch l r, k, val =>
    match Nat.beq (Nat.mod k 2) 0 with
    | true => withStrictTrie (strictPathSet d l (Nat.div k 2) val) (fun l' => .branch l' r)
    | false => withStrictTrie (strictPathSet d r (Nat.div k 2) val) (fun r' => .branch l r')
  | .succ d, _, k, val =>
    match Nat.beq (Nat.mod k 2) 0 with
    | true =>
      withStrictTrie (strictPathSet d .empty (Nat.div k 2) val) (fun l' => .branch l' .empty)
    | false =>
      withStrictTrie (strictPathSet d .empty (Nat.div k 2) val) (fun r' => .branch .empty r')

lemma strictPathSet_succ (d : ℕ) (t : VanEckTrie) (k val : ℕ) :
    strictPathSet (.succ d) t k val =
      match Nat.beq (k % 2) 0 with
      | true =>
        withStrictTrie (strictPathSet d (trieLeft t) (k / 2) val)
          (fun l' => .branch l' (trieRight t))
      | false =>
        withStrictTrie (strictPathSet d (trieRight t) (k / 2) val)
          (fun r' => .branch (trieLeft t) r') := by {
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

lemma strictPathSet_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (k val : ℕ), strictPathSet d t k val = trieSet d t k val := by {
  induction d with
  | zero =>
    intro _ _ _
    rfl
  | succ d ih =>
    intro t k val
    rw [strictPathSet_succ, trieSet]
    cases hb : Nat.beq (k % 2) 0 with
    | true =>
      dsimp only
      have hm : k % 2 = 0 := Nat.beq_eq.mp hb
      rw [withStrictTrie_eq, if_pos hm, ih (trieLeft t) (k / 2) val]
    | false =>
      dsimp only
      have hm : k % 2 ≠ 0 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
      rw [withStrictTrie_eq, if_neg hm, ih (trieRight t) (k / 2) val]
}

/-- Unboxed zero-thunk Van Eck gap loop keeping every scalar and trie path in WHNF per step. -/
def fastPathChunk (d : ℕ) :
    ℕ → ℕ → ℕ → VanEckTrie → ℕ → ℕ → ℕ → ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ
  | .zero, m, cur, t, acc, cr, mr => (m, cur, t, acc, cr, mr)
  | .succ steps, m, cur, t, acc, cr, mr =>
    let nxt0 := match trieGetPrim d t cur with
      | none => .zero
      | some p => Nat.sub m p
    forceNatPrim nxt0 (fun nxt =>
      withStrictTrie (strictPathSet d t cur m) (fun t' =>
        match Nat.beq cur 2 with
        | true => fastPathChunk d steps (.succ m) nxt t' (.succ acc) .zero mr
        | false =>
          match Nat.ble mr (.succ cr) with
          | true => fastPathChunk d steps (.succ m) nxt t' acc (.succ cr) (.succ cr)
          | false => fastPathChunk d steps (.succ m) nxt t' acc (.succ cr) mr))

lemma fastPathChunk_eq (d steps : ℕ) :
    ∀ (m cur : ℕ) (t : VanEckTrie) (acc cr mr : ℕ),
      fastPathChunk d steps m cur t acc cr mr =
        fastGapRun d steps (m, cur, t, acc, cr, mr) := by {
  induction steps with
  | zero =>
    intro _ _ _ _ _ _
    rfl
  | succ s ih =>
    intro m cur t acc cr mr
    simp only [fastPathChunk, fastGapRun, fastGapStep, forceNatPrim_eq, withStrictTrie_eq,
      trieGetPrim_eq, strictPathSet_eq]
    cases hb : Nat.beq cur 2 with
    | true =>
      have h1 : (if true = true then acc + 1 else acc) = acc + 1 := rfl
      have h2 : (if true = true then 0 else cr + 1) = 0 := rfl
      rw [h1, h2, max_eq_left (Nat.zero_le mr)]
      exact ih (m + 1) _ _ (acc + 1) 0 mr
    | false =>
      have h1 : (if false = true then acc + 1 else acc) = acc := rfl
      have h2 : (if false = true then 0 else cr + 1) = cr + 1 := rfl
      rw [h1, h2]
      cases hble : Nat.ble mr (cr + 1) with
      | true =>
        rw [max_eq_right (Nat.ble_eq.mp hble)]
        exact ih (m + 1) _ _ acc (cr + 1) (cr + 1)
      | false =>
        have hgt : cr + 1 ≤ mr := by {
          by_contra hlt
          exact Bool.noConfusion (hble.symm.trans (Nat.ble_eq.mpr (by { omega })))
        }
        rw [max_eq_left hgt]
        exact ih (m + 1) _ _ acc (cr + 1) mr
}

/-- Stack-bounded block wrapper over `fastPathChunk` (`blocks * chunk` steps, zero `forceTrie`). -/
def strictPathBlocks (d : ℕ) :
    ℕ → ℕ → (ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) → ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ
  | .zero, _, st => st
  | .succ blocks, chunk, (m, cur, t, acc, cr, mr) =>
    match fastPathChunk d chunk m cur t acc cr mr with
    | (m', cur', t', acc', cr', mr') =>
      strictPathBlocks d blocks chunk (m', cur', t', acc', cr', mr')

lemma fastGapRun_add (d a b : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) :
    fastGapRun d (a + b) st = fastGapRun d b (fastGapRun d a st) := by {
  induction a generalizing st with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (fastGapStep d st)
}

/-- Exact equivalence between `strictPathBlocks` and `fastGapRun d (blocks * chunk)`. -/
theorem strictPathBlocks_eq_run (d blocks chunk : ℕ)
    (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) :
    strictPathBlocks d blocks chunk st = fastGapRun d (blocks * chunk) st := by {
  induction blocks generalizing st with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ b ih =>
    rcases st with ⟨m, cur, t, acc, cr, mr⟩
    have hmul : (b + 1) * chunk = chunk + b * chunk := by { ring }
    dsimp only [strictPathBlocks]
    rw [fastPathChunk_eq]
    rcases hrun : fastGapRun d chunk (m, cur, t, acc, cr, mr) with
      ⟨m', cur', t', acc', cr', mr'⟩
    rw [ih, hmul, fastGapRun_add, hrun]
}

lemma fastGapRun_summary_congr (d steps : ℕ)
    (st1 st2 : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hle : st1.1 + steps ≤ 2 ^ d) (hv1 : ValidGapState d st1) (hv2 : ValidGapState d st2)
    (hm : st1.1 = st2.1) (hsum : gapSummary st1 = gapSummary st2) :
    (fastGapRun d steps st1).1 = (fastGapRun d steps st2).1 ∧
      gapSummary (fastGapRun d steps st1) = gapSummary (fastGapRun d steps st2) := by {
  induction steps generalizing st1 st2 with
  | zero => exact ⟨hm, hsum⟩
  | succ s ih =>
    have hs1 := fastGapStep_valid d st1 (by { omega }) hv1
    have hs2 := fastGapStep_valid d st2 (by { omega }) hv2
    have hcur : st1.2.1 = st2.2.1 := hv1.1.1.trans (hm ▸ hv2.1.1.symm)
    rcases st1 with ⟨m1, c1, t1, a1, cr1, mr1⟩
    rcases st2 with ⟨m2, c2, t2, a2, cr2, mr2⟩
    dsimp only [gapSummary] at hcur hm hsum
    subst hm
    subst hcur
    rcases Prod.mk.inj hsum with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    exact ih _ _ (by {
      rw [hs1.1]
      omega
    }) hs1.2 hs2.2 rfl rfl
}

lemma strictGapBlocks_succ (d blocks chunk : ℕ)
    (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) :
    strictGapBlocks d (blocks + 1) chunk st =
      strictGapBlocks d blocks chunk
        ((fastGapRun d chunk st).1, (fastGapRun d chunk st).2.1,
          forceTrie d (fastGapRun d chunk st).2.2.1, (fastGapRun d chunk st).2.2.2.1,
          (fastGapRun d chunk st).2.2.2.2.1, (fastGapRun d chunk st).2.2.2.2.2) := by {
  let s := fastGapRun d chunk st
  change forceNat s.1 (fun m' =>
    forceNat s.2.1 (fun cur' =>
      forceNat s.2.2.2.1 (fun acc' =>
        forceNat s.2.2.2.2.1 (fun cr' =>
          forceNat s.2.2.2.2.2 (fun mr' =>
            match forceTrie d s.2.2.1 with
            | .empty => strictGapBlocks d blocks chunk (m', cur', .empty, acc', cr', mr')
            | t' => strictGapBlocks d blocks chunk (m', cur', t', acc', cr', mr')))))) =
    strictGapBlocks d blocks chunk (s.1, s.2.1, forceTrie d s.2.2.1,
      s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
  cases forceTrie d s.2.2.1 with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

/-- Block-checkpoint composition for `strictGapBlocks`: running `b1 + b2` forced blocks from `st`
equals chaining `b2` blocks directly onto the `b1`-block checkpoint state. -/
theorem strictGapBlocks_add (d b1 b2 chunk : ℕ)
    (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) :
    strictGapBlocks d (b1 + b2) chunk st =
      strictGapBlocks d b2 chunk (strictGapBlocks d b1 chunk st) := by {
  induction b1 generalizing st with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ b ih =>
    rw [Nat.succ_add, strictGapBlocks_succ, strictGapBlocks_succ]
    exact ih _
}

/-- Exact `gapSummary` agreement between Road 01's `strictGapBlocks` and `strictPathBlocks`. -/
theorem gapSummary_strictGapBlocks_eq_path (d blocks chunk : ℕ)
    (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hle : st.1 + blocks * chunk ≤ 2 ^ d) (hv : ValidGapState d st) :
    gapSummary (strictGapBlocks d blocks chunk st) =
      gapSummary (strictPathBlocks d blocks chunk st) := by {
  rw [strictPathBlocks_eq_run]
  induction blocks generalizing st with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ b ih =>
    have hmul : (b + 1) * chunk = chunk + b * chunk := by { ring }
    have hr := fastGapRun_valid d chunk st (by { omega }) hv
    rw [strictGapBlocks_succ]
    let s := fastGapRun d chunk st
    let s' := (s.1, s.2.1, forceTrie d s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
    have hv_ft : ValidGapState d s' :=
      ⟨⟨hr.2.1.1, fun v hv_lt => (trieGet_forceTrie d _ v).trans (hr.2.1.2.1 v hv_lt),
        hr.2.1.2.2⟩, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
    have hb_le : s'.1 + b * chunk ≤ 2 ^ d := by {
      change s.1 + b * chunk ≤ 2 ^ d
      rw [hr.1]
      omega
    }
    rw [ih s' hb_le hv_ft, hmul, fastGapRun_add]
    exact (fastGapRun_summary_congr d (b * chunk) s' s hb_le hv_ft hr.2 rfl rfl).2
}

/-- Companion sharpness invariant: trailing `cr` terms in `[m - cr, m)` are `≠ 2`, and some
window `[a, a + mr)` inside `[0, m)` is completely `2`-free. -/
def ExactGapSharpState (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) : Prop :=
  (∀ j, st.1 - st.2.2.2.2.1 ≤ j → j < st.1 → vanEckNthTerm j ≠ 2) ∧
    ∃ a, a + st.2.2.2.2.2 ≤ st.1 ∧
      ∀ k, a ≤ k → k < a + st.2.2.2.2.2 → vanEckNthTerm k ≠ 2

lemma fastGapStep_sharp (d : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hv : ValidGapState d st) (hs : ExactGapSharpState st) :
    ExactGapSharpState (fastGapStep d st) := by {
  rcases st with ⟨m, cur, t, acc, cr, mr⟩
  have hcur : cur = vanEckNthTerm m := hv.1.1
  have hcr_m : cr ≤ m := hv.2.1
  have hcr_mr : cr ≤ mr := hv.2.2.1
  rcases hs with ⟨htrail, ⟨a0, ha0_le, ha0_no2⟩⟩
  dsimp only [fastGapStep, ExactGapSharpState] at hcr_m hcr_mr htrail ha0_le ha0_no2 ⊢
  cases hb : Nat.beq cur 2 with
  | true =>
    have hif : (if true = true then 0 else cr + 1) = 0 := rfl
    rw [hif, max_eq_left (Nat.zero_le mr)]
    exact ⟨fun _ hj1 hj2 => by { omega }, a0, by { omega }, ha0_no2⟩
  | false =>
    have hif : (if false = true then 0 else cr + 1) = cr + 1 := rfl
    rw [hif]
    have hm_ne2 : vanEckNthTerm m ≠ 2 := fun h2 =>
      Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr (hcur.trans h2)))
    have htrail' : ∀ j, m + 1 - (cr + 1) ≤ j → j < m + 1 → vanEckNthTerm j ≠ 2 := by {
      intro j hj1 hj2
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hlt | rfl
      · exact htrail j (by { omega }) hlt
      · exact hm_ne2
    }
    refine ⟨htrail', ?_⟩
    rcases le_or_gt (cr + 1) mr with hle | hgt
    · rw [max_eq_left hle]
      exact ⟨a0, by { omega }, ha0_no2⟩
    · rw [max_eq_right (Nat.le_of_lt hgt)]
      exact ⟨m - cr, by { omega }, fun k hk1 hk2 => htrail' k (by { omega }) (by { omega })⟩
}

lemma fastGapRun_sharp (d steps : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (h_le : st.1 + steps ≤ 2 ^ d) (hv : ValidGapState d st) (hs : ExactGapSharpState st) :
    ExactGapSharpState (fastGapRun d steps st) := by {
  induction steps generalizing st with
  | zero => exact hs
  | succ s ih =>
    rcases fastGapStep_valid d st (by { omega }) hv with ⟨hm1, hv1⟩
    exact ih (fastGapStep d st) (by { omega }) hv1 (fastGapStep_sharp d st hv hs)
}

lemma strictPathBlocks_20000_eval :
    gapSummary (strictPathBlocks 15 100 200 initGapState) = (212, 60, 646) := by {
  decide +kernel
}

/-- Exact `N = 20,000` evaluation of `strictGapBlocks 15` (`acc = 212, cr = 60, mr = 646`). -/
theorem strictGapBlocks_20000_eval :
    gapSummary (strictGapBlocks 15 100 200 initGapState) = (212, 60, 646) := by {
  have hv0 : ValidGapState 15 initGapState :=
    ⟨⟨rfl, fun v _ => trieGet_empty 15 v, rfl⟩, le_rfl, le_rfl,
      fun h => absurd h (Nat.lt_irrefl 0),
      fun a ha => absurd ha (Nat.not_succ_le_zero a)⟩
  rw [gapSummary_strictGapBlocks_eq_path 15 100 200 initGapState (by { decide }) hv0]
  exact strictPathBlocks_20000_eval
}

/-- Kernel-Checked (`decide +kernel`) Exact `N = 20,000` Certificate:
(1) among `n < 20,000`, `vanEckNthTerm n = 2` holds `212` times,
(2) `vanEckNthTerm 19939 = 2` and no `2` occurs in `(19939, 20000)`,
(3) every window `[a, a + 647)` inside `[0, 20,000)` contains at least one `2`, and
(4) a `2`-free window of exact length `646` exists inside `[0, 20,000)`. -/
theorem vanEck_twos_and_max_gap_lt_20000 :
    ((Finset.range 20000).filter (fun n => vanEckNthTerm n = 2)).card = 212 ∧
      vanEckNthTerm 19939 = 2 ∧
      (∀ j, 19939 < j → j < 20000 → vanEckNthTerm j ≠ 2) ∧
      (∀ a, a + 647 ≤ 20000 → ∃ k, a ≤ k ∧ k < a + 647 ∧ vanEckNthTerm k = 2) ∧
      (∃ a, a + 646 ≤ 20000 ∧ ∀ k, a ≤ k → k < a + 646 → vanEckNthTerm k ≠ 2) := by {
  have hv0 : ValidGapState 15 initGapState :=
    ⟨⟨rfl, fun v _ => trieGet_empty 15 v, rfl⟩, le_rfl, le_rfl,
      fun h => absurd h (Nat.lt_irrefl 0),
      fun a ha => absurd ha (Nat.not_succ_le_zero a)⟩
  have hs0 : ExactGapSharpState initGapState :=
    ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _),
      0, le_rfl, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  have hrun := fastGapRun_valid 15 (100 * 200) initGapState (by { decide }) hv0
  have hsharp := fastGapRun_sharp 15 (100 * 200) initGapState (by { decide }) hv0 hs0
  have hev := strictPathBlocks_20000_eval
  rw [strictPathBlocks_eq_run] at hev
  rcases hres : fastGapRun 15 (100 * 200) initGapState with ⟨mF, curF, tF, accF, crF, mrF⟩
  rw [hres] at hrun hsharp hev
  have hmF : mF = 20000 := hrun.1
  subst hmF
  dsimp only [gapSummary] at hev
  rcases Prod.mk.inj hev with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  dsimp only [ValidGapState, ValidTwosState] at hrun
  dsimp only [ExactGapSharpState] at hsharp
  exact ⟨hrun.2.1.2.2.symm, hrun.2.2.2.2.1 (by { decide }),
    fun j hj1 hj2 => hsharp.1 j (by { omega }) hj2, hrun.2.2.2.2.2, hsharp.2⟩
}

/-- Exact `2`-count below `20,000`: `vanEckNthTerm n = 2` holds `212` times for `n < 20,000`. -/
theorem twos_count_lt_20000_eq_212 :
    ((Finset.range 20000).filter (fun n => vanEckNthTerm n = 2)).card = 212 := by {
  exact vanEck_twos_and_max_gap_lt_20000.1
}

lemma card_filter_Ico_of_range (a b : ℕ) (hab : a ≤ b) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range b).filter p).card =
      ((Finset.range a).filter p).card + ((Finset.Ico a b).filter p).card := by {
  have hu : (Finset.range b).filter p =
      (Finset.range a).filter p ∪ (Finset.Ico a b).filter p := by {
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro h
      by_cases hna : n < a
      · exact Or.inl ⟨hna, h.2⟩
      · exact Or.inr ⟨⟨by { omega }, h.1⟩, h.2⟩
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩
      · exact ⟨by { omega }, h2⟩
      · exact ⟨h1, h2⟩
  }
  have hdisj : Disjoint ((Finset.range a).filter p) ((Finset.Ico a b).filter p) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => by {
      have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have ha2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      omega
    })
  rw [hu, Finset.card_union_of_disjoint hdisj]
}

/-- Exact `2`-count in the second `10,000`-term block `[10,000, 20,000)` (`212 - 105 = 107`). -/
theorem twos_count_Ico_10000_20000_eq_107 :
    ((Finset.Ico 10000 20000).filter (fun n => vanEckNthTerm n = 2)).card = 107 := by {
  have hsp := card_filter_Ico_of_range 10000 20000 (by { omega }) (fun n => vanEckNthTerm n = 2)
  rw [twos_count_lt_20000_eq_212, twos_count_lt_10000_eq_105] at hsp
  omega
}

/-- Sharp `2`-Free Sliding-Window Bound on `[0, 20,000)`: every window of length `648` (and `647`)
contains a `2`, and every `2`-free window `[a, a + W)` in `[0, 20,000)` satisfies `W ≤ 646 < 648`
with `W = 646` achieved. -/
theorem max_two_free_window_lt_20000_lt_648 :
    (∀ a, a + 648 ≤ 20000 → ∃ k, a ≤ k ∧ k < a + 648 ∧ vanEckNthTerm k = 2) ∧
      (∀ a W, a + W ≤ 20000 →
        (∀ k, a ≤ k → k < a + W → vanEckNthTerm k ≠ 2) → W ≤ 646 ∧ W < 648) ∧
      (∃ a, a + 646 ≤ 20000 ∧ ∀ k, a ≤ k → k < a + 646 → vanEckNthTerm k ≠ 2) := by {
  have hc20 := vanEck_twos_and_max_gap_lt_20000
  refine ⟨fun a ha => ?_, fun a W haW hno2 => ?_, hc20.2.2.2.2⟩
  · rcases hc20.2.2.2.1 a (by { omega }) with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · have hle : W ≤ 646 := by {
      by_contra hgt
      rcases hc20.2.2.2.1 a (by { omega }) with ⟨k, hk1, hk2, hk⟩
      exact hno2 k hk1 (by { omega }) hk
    }
    exact ⟨hle, by { omega }⟩
}

/-- Attaining `646`-step `2`-free drought anatomy on `[0, 20,000)`: starts at `9482 ≤ a`, is
flanked by `vanEckNthTerm (a - 1) = 2` and `vanEckNthTerm (a + 646) = 2`, and emits `647`. -/
theorem record_two_free_drought_emits_647 :
    ∃ a, 9482 ≤ a ∧ a + 646 ≤ 19939 ∧
      (∀ k, a ≤ k → k < a + 646 → vanEckNthTerm k ≠ 2) ∧
      vanEckNthTerm (a - 1) = 2 ∧ vanEckNthTerm (a + 646) = 2 ∧
      vanEckNthTerm (a + 647) = 647 := by {
  have hc20 := vanEck_twos_and_max_gap_lt_20000
  rcases hc20.2.2.2.2 with ⟨a, ha_le, ha_no2⟩
  have ha_9482 : 9482 ≤ a := by {
    by_contra hlt
    rcases vanEck_twos_and_max_gap_lt_10000.2.2 a (by { omega }) with ⟨k, hk1, hk2, hk⟩
    exact ha_no2 k hk1 (by { omega }) hk
  }
  have ha_top : a + 646 ≤ 19939 := by {
    by_contra hgt
    exact ha_no2 19939 (by { omega }) (by { omega }) hc20.2.1
  }
  have hp2 : vanEckNthTerm (a - 1) = 2 := by {
    rcases hc20.2.2.2.1 (a - 1) (by { omega }) with ⟨k, hk1, hk2, hk⟩
    exact (by {
      by_contra hne
      exact ha_no2 k (by { omega }) (by { omega }) hk
    } : k = a - 1) ▸ hk
  }
  have hq2 : vanEckNthTerm (a + 646) = 2 := by {
    rcases hc20.2.2.2.1 a (by { omega }) with ⟨k, hk1, hk2, hk⟩
    exact (by {
      by_contra hne
      exact ha_no2 k hk1 (by { omega }) hk
    } : k = a + 646) ▸ hk
  }
  have hemit := collision_next_eq_gap_of_consec (a - 1) (a + 646) (by { omega })
    (hp2.trans hq2.symm) (fun k hk1 hk2 hkq => ha_no2 k (by { omega }) hk2 (hkq.trans hq2))
  exact ⟨a, ha_9482, ha_top, ha_no2, hp2, hq2, hemit.trans (by { omega })⟩
}

/-- Unconditional `2`-Free Tail Horizon Lower Bound (`N = 20,000` upgrade of `9857 ≤ N_0`):
any `N_0` with `∀ m > N_0, vanEckNthTerm m ≠ 2` must satisfy `19939 ≤ N_0`. -/
theorem no_twos_after_implies_ge_19939 (N_0 : ℕ)
    (h_no2 : ∀ m > N_0, vanEckNthTerm m ≠ 2) : 19939 ≤ N_0 := by {
  by_contra hlt
  exact h_no2 19939 (by { omega }) vanEck_twos_and_max_gap_lt_20000.2.1
}

end R01Sub04
