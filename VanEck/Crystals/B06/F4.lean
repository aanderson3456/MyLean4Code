import Crystals.B06.F1
import Crystals.B06.F2

/-!
# Crystal Branch 06, Facet F4 — Kernel-Certified `N = 32,768` Depth-`15` Prefix Oracle

Pushes `Road01`'s `N = 10,000` oracle to full depth-`15` **`N = 32,768`** via `decide +kernel`:
`b06_f4_fastGapLit15` & `b06_f4_fastHas` certify `a(32768) = 22`, `309` twos, `a(32704) = 2`,
`N_0 ≥ 32704`, every `667`-window hitting `2`, and `∀ v < 726, ∃ m < 32768, a(m) = v`.
-/

/-- Height-1 `Nat.add`-forced zero-thunk depth-`15` twin of `fastGapRun 15` (`R08Sub08.RecBox`). -/
def b06_f4_fastGapLit15 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → VanEckTrie → R08Sub08.RecBox
  | .zero, m, cur, acc, cr, mr, t => .mk m cur acc cr mr t
  | .succ s, m, cur, acc, cr, mr, t =>
    let step (old : Option ℕ) (t' : VanEckTrie) : R08Sub08.RecBox :=
      R08Sub08.forceNatPrim (match old with | none => .zero | some p => Nat.sub m p) (fun nxt =>
        R08Sub08.forceNatPrim (Nat.add m 1) (fun m' =>
          match Nat.beq cur 2 with
          | true => R08Sub08.forceNatPrim (Nat.add acc 1) (fun a' =>
              b06_f4_fastGapLit15 s m' nxt a' .zero mr t')
          | false => R08Sub08.forceNatPrim (Nat.add cr 1) (fun c' =>
              match Nat.ble c' mr with
              | true => b06_f4_fastGapLit15 s m' nxt acc c' mr t'
              | false => b06_f4_fastGapLit15 s m' nxt acc c' c' t')))
    R08Sub08.withChildren t (fun l r =>
      match Nat.beq (Nat.mod cur 2) 0 with
      | true => R08Sub08.quadVanEckSwapK 7 l (Nat.div cur 2) m (fun o u => step o (.branch u r))
      | false => R08Sub08.quadVanEckSwapK 7 r (Nat.div cur 2) m (fun o u => step o (.branch l u)))

/-- Exact extensional identity linking `b06_f4_fastGapLit15` to `fastGapRun 15`. -/
lemma b06_f4_fastGapLit15_eq (s : ℕ) :
    ∀ (m cur acc cr mr : ℕ) (t : VanEckTrie),
      b06_f4_fastGapLit15 s m cur acc cr mr t =
        match fastGapRun 15 s (m, cur, t, acc, cr, mr) with
        | (m', c', t', a', cr', mr') => .mk m' c' a' cr' mr' t' := by {
  have hfn : ∀ (n : ℕ) (k : ℕ → R08Sub08.RecBox), R08Sub08.forceNatPrim n k = k n :=
    fun n _ => match n with | .zero => rfl | .succ _ => rfl
  have hw : ∀ (x : VanEckTrie) (fn : VanEckTrie → VanEckTrie → R08Sub08.RecBox),
      R08Sub08.withChildren x fn = fn (trieLeft x) (trieRight x) :=
    fun x _ => match x with | .empty => rfl | .leaf _ => rfl | .branch _ _ => rfl
  induction s with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ s ih =>
    intro m cur acc cr mr t
    unfold b06_f4_fastGapLit15 fastGapRun
    extract_lets step
    rw [hw t, R08Sub08.quadVanEckSwapK_eq 7, R08Sub08.quadVanEckSwapK_eq 7]
    refine (R08Sub08.branch_bit_eq 14 t cur m step).trans ?_
    dsimp only [step, fastGapStep]
    rw [hfn, hfn]
    cases Nat.beq cur 2 with
    | true =>
      rw [hfn, if_pos rfl, if_pos rfl, max_eq_left (Nat.zero_le mr)]
      exact ih _ _ _ _ _ _
    | false =>
      dsimp only
      rw [hfn, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      cases hle : Nat.ble (Nat.add cr 1) mr with
      | true =>
        rw [max_eq_left (Nat.ble_eq.mp hle)]
        exact ih _ _ _ _ _ _
      | false =>
        rw [max_eq_right (Nat.le_of_lt (Nat.not_le.mp
          (fun h => Bool.noConfusion (hle.symm.trans (Nat.ble_eq.mpr h)))))]
        exact ih _ _ _ _ _ _
}

/-- Zero-thunk depth-`d` trie presence check avoiding typeclass-heavy `trieGet` branching. -/
def b06_f4_fastHas : ℕ → VanEckTrie → ℕ → Bool
  | .zero, .leaf (some _), _ => true
  | .succ d, .branch l r, k =>
    match Nat.beq (Nat.mod k 2) 0 with
    | true => b06_f4_fastHas d l (Nat.div k 2)
    | false => b06_f4_fastHas d r (Nat.div k 2)
  | _, _, _ => false

/-- Exact soundness of `b06_f4_fastHas` against `(trieGet d t k).isSome`. -/
lemma b06_f4_fastHas_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (k : ℕ), b06_f4_fastHas d t k = (trieGet d t k).isSome := by {
  induction d with
  | zero => exact fun t _ => match t with
      | .empty | .branch _ _ | .leaf none => rfl | .leaf (some _) => rfl
  | succ d ih =>
    intro t k
    cases t with
    | empty => rfl
    | leaf o => exact (congrArg Option.isSome
        ((trieGet_succ d (.leaf o) k).trans ((ite_self _).trans (trieGet_empty d _)))).symm
    | branch l r =>
      dsimp only [b06_f4_fastHas]
      cases hb : Nat.beq (Nat.mod k 2) 0 with
      | true => exact (ih l (k / 2)).trans (congrArg Option.isSome
          ((trieGet_succ d (.branch l r) k).trans (if_pos (Nat.beq_eq.mp hb : k % 2 = 0)))).symm
      | false =>
        have hm : k % 2 ≠ 0 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
        exact (ih r (k / 2)).trans
          (congrArg Option.isSome ((trieGet_succ d (.branch l r) k).trans (if_neg hm))).symm
}

/-- Single-pass `decide +kernel` check for `N = 32,768` (`22`, `309`, `63`, `666`, `v < 726`). -/
lemma b06_f4_state32768_cert :
    (match b06_f4_fastGapLit15 32768 0 0 0 0 0 .empty with
      | .nil => false
      | .mk _ cur acc cr mr t => Nat.beq cur 22 && Nat.beq acc 309 && Nat.beq cr 63 &&
          Nat.beq mr 666 && (List.range 726).all (fun v => b06_f4_fastHas 15 t v)) = true :=
  by { decide +kernel }

/-- Kernel-certified `N = 32,768` depth-`15` milestone (`22`, `309`, `32704`, `667`, `< 726`). -/
theorem b06_f4_depth15_milestone_32768 :
    vanEckNthTerm 32768 = 22 ∧
      ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card = 309 ∧
      vanEckNthTerm 32704 = 2 ∧
      (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 32704 ≤ N_0) ∧
      (∀ a, a + 667 ≤ 32768 → ∃ k, a ≤ k ∧ k < a + 667 ∧ vanEckNthTerm k = 2) ∧
      ∀ v < 726, ∃ m < 32768, vanEckNthTerm m = v := by {
  have hc := b06_f4_state32768_cert
  rcases hr : fastGapRun 15 32768 (0, 0, .empty, 0, 0, 0) with ⟨mF, curF, tF, accF, crF, mrF⟩
  rw [b06_f4_fastGapLit15_eq, hr] at hc
  simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hallF⟩
  have hst : strictGapBlocks 15 1 32768 (strictGapBlocks 15 0 32768 initGapState) =
      (mF, 22, forceTrie 15 tF, 309, 63, 666) := by {
    have h0 : strictGapBlocks 15 0 32768 initGapState = initGapState := rfl
    rw [h0, b06_f1_strictGapBlocks_succ, initGapState, hr]
    rfl
  }
  have ho := b06_f1_depth15_composed_oracle 0 1 32768 32768 309 63 666 rfl (Nat.le_refl _)
    (congrArg gapSummary hst)
  rw [hst] at ho
  exact b06_f2_gapState_surj_and_twos_bridge 15 32768 22 (forceTrie 15 tF) 309 63 666 726
    ⟨ho.1, (by { decide } : 63 ≤ 32768), (by { decide } : 63 ≤ 666), ho.2.2.2.2.1, ho.2.2.2.2.2⟩
    (by { decide }) (by { decide })
    (List.all_eq_true.mpr (fun v hv => (congrArg Option.isSome (trieGet_forceTrie 15 tF v)).trans
      ((b06_f4_fastHas_eq 15 tF v).symm.trans ((List.all_eq_true.mp hallF) v hv))))
}

/-- Layer-3 `N = 32,768` hub: exact hits, `N_0 < 32704`, monotone `2`-count & `[0, 726)` surj. -/
theorem b06_f4_frontier_32768_hub :
    vanEckNthTerm 32768 = 22 ∧ vanEckNthTerm 32704 = 2 ∧
      (∀ N_0 < 32704, ∃ m > N_0, vanEckNthTerm m = 2) ∧
      (∀ N ≥ 32768, 309 ≤ ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card) ∧
      (∀ N ≥ 32768, ∀ v < 726, ∃ m < N, vanEckNthTerm m = v) ∧
      ∀ a, a + 667 ≤ 32768 → ∃ k, a ≤ k ∧ k < a + 667 ∧ vanEckNthTerm k = 2 := by {
  have hm := b06_f4_depth15_milestone_32768
  exact ⟨hm.1, hm.2.2.1, fun N_0 hN => ⟨32704, hN, hm.2.2.1⟩, fun N hN =>
    hm.2.1 ▸ Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hN)),
    fun N hN v hv => (hm.2.2.2.2.2 v hv).imp (fun _ h => ⟨Nat.lt_of_lt_of_le h.1 hN, h.2⟩),
    hm.2.2.2.2.1⟩
}
