import Roads.Road01_ZeroCutCertificates
import Roads.R08.Sub08

/-!
# Crystal B06 / Facet F1 — Zero-Thunk Depth-`15` `VanEckTrie` Compositional Step & Chunk Engine

Transparent, purely structural engine for `strictGapBlocks` at bit-depth `d = 15`
(`2 ^ 15 = 32768`), supporting composed prefix-oracle verification and state projection:
1. `b06_f1_strictGapBlocks_succ` & `b06_f1_strictGapBlocks_add`: single-block unfolding and
   compositional block-split law across `c1 + c2` forced chunks.
2. `b06_f1_validGapState_init`, `b06_f1_validGapState_blocks15`, &
   `b06_f1_validGapState_step_blocks`: depth-`15` `ValidGapState` preservation up to `32768`.
3. `b06_f1_validGapState_accessors` & `b06_f1_depth15_composed_oracle`: state-accessor projections
   to `ValidTwosState`, `vanEckNthTerm`, `trieGet`, `2`-count, last `2`, and max `2`-free gap.
-/

/-- Single-block unfolding of `strictGapBlocks`: strips all five `forceNat` continuations and the
`forceTrie` match into one explicit forced chunk step. -/
lemma b06_f1_strictGapBlocks_succ (d b sz : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) :
    strictGapBlocks d (b + 1) sz st =
      let s := fastGapRun d sz st
      strictGapBlocks d b sz
        (s.1, s.2.1, forceTrie d s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) := by {
  rw [strictGapBlocks]
  dsimp only
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
  cases forceTrie d (fastGapRun d sz st).2.2.1 with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

/-- Compositional block-split law for `strictGapBlocks`: running `c1 + c2` forced blocks of size
`sz` at any trie depth `d` equals running `c1` blocks followed by `c2` blocks. -/
theorem b06_f1_strictGapBlocks_add (d c1 c2 sz : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) :
    strictGapBlocks d (c1 + c2) sz st =
      strictGapBlocks d c2 sz (strictGapBlocks d c1 sz st) := by {
  induction c1 generalizing st with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add, b06_f1_strictGapBlocks_succ, b06_f1_strictGapBlocks_succ]
    exact ih _
}

/-- Transparent base validity of `initGapState` at any trie bit-depth `d` (in particular
`d = 15`, covering indices up to `2 ^ 15 = 32768`). -/
theorem b06_f1_validGapState_init (d : ℕ) : ValidGapState d initGapState := by {
  refine ⟨⟨rfl, fun v _ => trieGet_empty d v, rfl⟩, Nat.le_refl 0, Nat.le_refl 0, ?_, ?_⟩
  · intro hlt
    exact False.elim (Nat.lt_irrefl 0 hlt)
  · intro a ha
    exact False.elim (Nat.not_succ_le_zero a ha)
}

/-- Depth-`15` single-stage chunk preservation: whenever `ValidGapState 15 st` and
`st.1 + c * sz ≤ 32768`, `strictGapBlocks 15 c sz st` advances `st.1` by `c * sz` and preserves
`ValidGapState 15`. -/
theorem b06_f1_validGapState_blocks15 (c sz : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hle : st.1 + c * sz ≤ 32768) (hv : ValidGapState 15 st) :
    (strictGapBlocks 15 c sz st).1 = st.1 + c * sz ∧
      ValidGapState 15 (strictGapBlocks 15 c sz st) := by {
  have hpow : (2 : ℕ) ^ 15 = 32768 := rfl
  exact strictGapBlocks_valid 15 c sz st (hpow.symm ▸ hle) hv
}

/-- Depth-`15` composed-block preservation: whenever `ValidGapState 15 st` and
`st.1 + (c1 + c2) * sz ≤ 32768`, both the intermediate state `strictGapBlocks 15 c1 sz st` and
the composed state `strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz st)` advance their index
accurately and preserve `ValidGapState 15`. -/
theorem b06_f1_validGapState_step_blocks (c1 c2 sz : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hle : st.1 + (c1 + c2) * sz ≤ 32768) (hv : ValidGapState 15 st) :
    (strictGapBlocks 15 c1 sz st).1 = st.1 + c1 * sz ∧
      ValidGapState 15 (strictGapBlocks 15 c1 sz st) ∧
      (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz st)).1 = st.1 + (c1 + c2) * sz ∧
      ValidGapState 15 (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz st)) := by {
  have hle1 : st.1 + c1 * sz ≤ 32768 :=
    Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right sz (Nat.le_add_right c1 c2)) st.1)
      hle
  have h1 := b06_f1_validGapState_blocks15 c1 sz st hle1 hv
  have h12 := b06_f1_validGapState_blocks15 (c1 + c2) sz st hle hv
  rw [b06_f1_strictGapBlocks_add 15 c1 c2 sz st] at h12
  exact ⟨h1.1, h1.2, h12.1, h12.2⟩
}

/-- State-accessor projection theorem for `ValidGapState`: from `ValidGapState d st`, `st.1 = N`,
and `gapSummary st = (acc, cr, mr)`, projects `ValidTwosState d`, `vanEckNthTerm N = st.2.1`, the
depth-`d` trie table `lastOccBefore N`, exact `2`-count `acc`, trailing-run `2`-witness at
`N - 1 - cr`, and sharp `(mr + 1)`-window `2`-existence across `[0, N)`. -/
theorem b06_f1_validGapState_accessors (d N acc cr mr : ℕ)
    (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hv : ValidGapState d st) (hm : st.1 = N) (hsum : gapSummary st = (acc, cr, mr)) :
    ValidTwosState d (N, st.2.1, st.2.2.1, acc) ∧
      vanEckNthTerm N = st.2.1 ∧
      (∀ v < 2 ^ d, trieGet d st.2.2.1 v = lastOccBefore N v) ∧
      ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card = acc ∧
      (cr < N → vanEckNthTerm (N - 1 - cr) = 2) ∧
      (∀ a, a + (mr + 1) ≤ N → ∃ k, a ≤ k ∧ k < a + (mr + 1) ∧ vanEckNthTerm k = 2) := by {
  rcases st with ⟨m, cur, t, a0, r0, mx0⟩
  dsimp only [gapSummary] at hm hsum
  rcases Prod.mk.inj hsum with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  subst hm
  exact ⟨hv.1, hv.1.1.symm, hv.1.2.1, hv.1.2.2.symm, hv.2.2.2.1, hv.2.2.2.2⟩
}

/-- End-to-end composed depth-`15` prefix oracle from `initGapState`: for any two-stage run
`res = strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)` reaching
`N = (c1 + c2) * sz ≤ 32768`, `gapSummary res = (acc, cr, mr)` yields `ValidTwosState 15`,
`vanEckNthTerm N = res.2.1`, the depth-`15` trie table, exact `2`-count `acc`, trailing-run
`2`-witness `N - 1 - cr`, and sharp `(mr + 1)`-window `2`-existence. -/
theorem b06_f1_depth15_composed_oracle (c1 c2 sz N acc cr mr : ℕ)
    (hN : (c1 + c2) * sz = N) (hle : N ≤ 32768)
    (hev : gapSummary (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)) =
      (acc, cr, mr)) :
    ValidTwosState 15
        (N, (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)).2.1,
          (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)).2.2.1, acc) ∧
      vanEckNthTerm N =
        (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)).2.1 ∧
      (∀ v < 2 ^ 15,
        trieGet 15 (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)).2.2.1 v =
          lastOccBefore N v) ∧
      ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card = acc ∧
      (cr < N → vanEckNthTerm (N - 1 - cr) = 2) ∧
      (∀ a, a + (mr + 1) ≤ N → ∃ k, a ≤ k ∧ k < a + (mr + 1) ∧ vanEckNthTerm k = 2) := by {
  have hle0 : initGapState.1 + (c1 + c2) * sz ≤ 32768 :=
    (Nat.zero_add ((c1 + c2) * sz)).symm ▸ hN.symm ▸ hle
  have hrun := b06_f1_validGapState_step_blocks c1 c2 sz initGapState hle0
    (b06_f1_validGapState_init 15)
  have hm : (strictGapBlocks 15 c2 sz (strictGapBlocks 15 c1 sz initGapState)).1 = N :=
    (hrun.2.2.1.trans (Nat.zero_add ((c1 + c2) * sz))).trans hN
  exact b06_f1_validGapState_accessors 15 N acc cr mr _ hrun.2.2.2 hm hev
}
