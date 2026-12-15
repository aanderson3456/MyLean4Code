import Crystals.B06.F1
import Crystals.B06.F2

/-! # Crystal B06 / Facet F3 — Kernel-Certified `N = 16,384` Depth-`15` Milestone
Certifies `N = 16,384` (`164` twos, `a(15897) = 2`, `N_0 ≥ 15897`, max gap `646`, `[0, 379)`
surjectivity) via a zero-thunk `quadVanEckSwapK` bridge to `strictGapBlocks 15 32 512`. -/

/-- Zero-thunk depth-`15` gap runner (`1`-bit split + `quadVanEckSwapK 7`, GMP-forced `m`). -/
def b06_f3_fastGapRun15 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → VanEckTrie → R08Sub08.RecBox
  | .zero, m, cur, acc, cr, mr, t => .mk m cur acc cr mr t
  | .succ s, m, cur, acc, cr, mr, t =>
    let step (o : Option ℕ) (t' : VanEckTrie) : R08Sub08.RecBox :=
      R08Sub08.forceNatPrim (match o with | none => .zero | some p => Nat.sub m p) fun nxt =>
      R08Sub08.forceNatPrim (Nat.add m 1) fun m' => match Nat.beq cur 2 with
        | true => b06_f3_fastGapRun15 s m' nxt (.succ acc) .zero mr t'
        | false => match Nat.ble (.succ cr) mr with
          | true => b06_f3_fastGapRun15 s m' nxt acc (.succ cr) mr t'
          | false => b06_f3_fastGapRun15 s m' nxt acc (.succ cr) (.succ cr) t'
    R08Sub08.withChildren t fun l r => match Nat.beq (Nat.mod cur 2) 0 with
      | true => R08Sub08.quadVanEckSwapK 7 l (Nat.div cur 2) m fun o l' => step o (.branch l' r)
      | false => R08Sub08.quadVanEckSwapK 7 r (Nat.div cur 2) m fun o r' => step o (.branch l r')

/-- Exact identity between `b06_f3_fastGapRun15 s` and `fastGapRun 15 s`. -/
lemma b06_f3_fastGapRun15_eq_run (s m cur acc cr mr : ℕ) (t : VanEckTrie) :
    b06_f3_fastGapRun15 s m cur acc cr mr t = let r := fastGapRun 15 s (m, cur, t, acc, cr, mr)
      .mk r.1 r.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 r.2.2.1 := by {
  have hfn : ∀ n (f : ℕ → R08Sub08.RecBox), R08Sub08.forceNatPrim n f = f n :=
    fun | 0, _ => rfl | _ + 1, _ => rfl
  have hw : ∀ (x : VanEckTrie) (g : VanEckTrie → VanEckTrie → R08Sub08.RecBox),
      R08Sub08.withChildren x g = g (trieLeft x) (trieRight x) :=
    fun | .empty, _ => rfl | .leaf _, _ => rfl | .branch _ _, _ => rfl
  induction s generalizing m cur acc cr mr t with
  | zero => rfl
  | succ s ih =>
    rw [b06_f3_fastGapRun15, hw t, R08Sub08.quadVanEckSwapK_eq, R08Sub08.quadVanEckSwapK_eq]
    refine (R08Sub08.branch_bit_eq 14 t cur m fun o t' =>
      R08Sub08.forceNatPrim (match o with | none => .zero | some p => Nat.sub m p) fun nxt =>
      R08Sub08.forceNatPrim (Nat.add m 1) fun m' => match Nat.beq cur 2 with
        | true => b06_f3_fastGapRun15 s m' nxt (.succ acc) .zero mr t'
        | false => match Nat.ble (.succ cr) mr with
          | true => b06_f3_fastGapRun15 s m' nxt acc (.succ cr) mr t'
          | false => b06_f3_fastGapRun15 s m' nxt acc (.succ cr) (.succ cr) t').trans ?_
    rw [hfn, hfn, fastGapRun]
    dsimp only [fastGapStep]
    cases h2 : Nat.beq cur 2 with
    | true =>
      rw [if_pos rfl, if_pos rfl, max_eq_left (Nat.zero_le mr)]
      exact ih _ _ _ _ _ _
    | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      cases hle : Nat.ble (cr + 1) mr with
      | true =>
        rw [max_eq_left (Nat.ble_eq.mp hle)]
        exact ih _ _ _ _ _ _
      | false =>
        rw [max_eq_right (Nat.le_of_lt (Nat.not_le.mp fun h =>
          Bool.noConfusion (hle.symm.trans (Nat.ble_eq.mpr h))))]
        exact ih _ _ _ _ _ _
}

/-- Depth-`15` state equivalence: identical index, term, summary triple, and `< 2 ^ 15` trie. -/
def b06_f3_Eq15 (x y : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) : Prop := x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
  x.2.2.2 = y.2.2.2 ∧ ∀ v < 2 ^ 15, trieGet 15 x.2.2.1 v = trieGet 15 y.2.2.1 v

/-- Depth-`15` equivalence between `strictGapBlocks 15 b sz x` and `fastGapRun 15 (b * sz) y`. -/
lemma b06_f3_strictGapBlocks15_equiv_run (b sz : ℕ) : ∀ x y,
    ValidGapState 15 x → x.1 + b * sz ≤ 2 ^ 15 → b06_f3_Eq15 x y →
    b06_f3_Eq15 (strictGapBlocks 15 b sz x) (fastGapRun 15 (b * sz) y) := by {
  have hrun : ∀ s x y, ValidGapState 15 x → x.1 + s ≤ 2 ^ 15 → b06_f3_Eq15 x y →
      b06_f3_Eq15 (fastGapRun 15 s x) (fastGapRun 15 s y) := fun s => by {
    induction s with
    | zero => exact fun _ _ _ _ h => h
    | succ s ih =>
      intro ⟨m, c, tx, tail⟩ ⟨m', c', ty, tail'⟩ hvx hle hxy
      rcases (hxy : m = m' ∧ c = c' ∧ tail = tail' ∧ _) with ⟨rfl, rfl, rfl, ht⟩
      rcases tail with ⟨a, cr, mr⟩
      have hlt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos s)) hle
      have hs := fastGapStep_valid 15 (m, c, tx, a, cr, mr) hlt hvx
      have hc := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq hvx.1.1) (vanEckNthTerm_le_n m)) hlt
      refine ih _ _ hs.2 (Nat.add_right_comm m s 1 ▸ (Nat.add_assoc m s 1).symm ▸ hle) ?_
      dsimp only [b06_f3_Eq15, fastGapStep]
      rw [ht c hc]
      exact ⟨rfl, rfl, rfl, fun v hv' => by {
        rw [trieGet_trieSet 15 tx c m v hc hv', trieGet_trieSet 15 ty c m v hc hv', ht v hv'] }⟩
  }
  have hadd : ∀ u v z, fastGapRun 15 (u + v) z = fastGapRun 15 v (fastGapRun 15 u z) :=
    Nat.rec (fun v _ => (Nat.zero_add v).symm ▸ rfl)
      (fun u ih v _ => (Nat.succ_add u v).symm ▸ ih v _)
  induction b with
  | zero => exact fun _ _ _ _ h => (Nat.zero_mul sz).symm ▸ h
  | succ k ih =>
    intro x y hvx hlek hxy
    have hmul : (k + 1) * sz = sz + k * sz := (Nat.succ_mul k sz).trans (Nat.add_comm _ sz)
    rw [b06_f1_strictGapBlocks_succ, hmul, hadd]
    have hle1 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right sz _) x.1) (hmul ▸ hlek)
    have hrx := fastGapRun_valid 15 sz x hle1 hvx
    have he1 := hrun sz x y hvx hle1 hxy
    exact ih _ _ ⟨⟨hrx.2.1.1, fun v h => (trieGet_forceTrie 15 _ v).trans (hrx.2.1.2.1 v h),
        hrx.2.1.2.2⟩, hrx.2.2.1, hrx.2.2.2.1, hrx.2.2.2.2.1, hrx.2.2.2.2.2⟩
      (hrx.1.symm ▸ Nat.add_assoc x.1 sz (k * sz) ▸ hmul ▸ hlek)
      ⟨he1.1, he1.2.1, he1.2.2.1, fun v h => (trieGet_forceTrie 15 _ v).trans (he1.2.2.2 v h)⟩
}

/-- Exact `ValidGapState 15` certificate for `st16384 = strictGapBlocks 15 32 512 initGapState`. -/
theorem b06_f3_state16384_valid : (strictGapBlocks 15 32 512 initGapState).1 = 16384 ∧
    ValidGapState 15 (strictGapBlocks 15 32 512 initGapState) := by {
  exact b06_f1_validGapState_blocks15 32 512 _ (by { decide }) (b06_f1_validGapState_init 15) }

/-- Kernel-certified (`decide +kernel`) summary, `cur = 7`, and `[0, 379)` trie coverage. -/
theorem b06_f3_summary16384_cert : gapSummary (strictGapBlocks 15 32 512 initGapState) =
    (164, 486, 646) ∧ (strictGapBlocks 15 32 512 initGapState).2.1 = 7 ∧
    b06_f2_allSeenBelow 15 379 (strictGapBlocks 15 32 512 initGapState).2.2.1 = true := by {
  have hkern : (match b06_f3_fastGapRun15 (32 * 512) 0 0 0 0 0 .empty with
      | .nil => false | .mk _ c a cr mr t => Nat.beq c 7 && Nat.beq a 164 && Nat.beq cr 486 &&
          Nat.beq mr 646 && b06_f2_allSeenBelow 15 379 t) = true := by { decide +kernel }
  rw [b06_f3_fastGapRun15_eq_run (32 * 512) 0 0 0 0 0 .empty] at hkern
  dsimp only at hkern
  have heq := b06_f3_strictGapBlocks15_equiv_run 32 512 initGapState (0, 0, .empty, 0, 0, 0)
    (b06_f1_validGapState_init 15) (by { decide }) ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  rcases hr : fastGapRun 15 (32 * 512) (0, 0, .empty, 0, 0, 0) with ⟨m, cur, t, acc, cr, mr⟩
  rw [hr] at hkern heq
  simp only [Bool.and_eq_true, Nat.beq_eq] at hkern
  rcases hkern with ⟨⟨⟨⟨hcur, hacc⟩, hcr⟩, hmr⟩, hall⟩
  have hgs : ∀ z : ℕ × ℕ × _ × ℕ × ℕ × ℕ, gapSummary z = z.2.2.2 := fun ⟨_, _, _, _, _, _⟩ => rfl
  refine ⟨(hgs _).trans (heq.2.2.1.trans (Prod.ext hacc (Prod.ext hcr hmr))), heq.2.1.trans hcur,
    List.all_eq_true.mpr fun v hv => ?_⟩
  rw [heq.2.2.2 v (Nat.lt_trans (List.mem_range.mp hv) (by { decide }))]
  exact List.all_eq_true.mp hall v hv
}

/-- Kernel-certified `N = 16,384` depth-`15` milestone (`164` twos, `N_0 ≥ 15897`, `v < 379`). -/
theorem b06_f3_vanEck_milestone_16384 : vanEckNthTerm 16384 = 7 ∧
    ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card = 164 ∧
    vanEckNthTerm 15897 = 2 ∧ (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 15897 ≤ N_0) ∧
    (∀ a, a + 647 ≤ 16384 → ∃ k, a ≤ k ∧ k < a + 647 ∧ vanEckNthTerm k = 2) ∧
    ∀ v < 379, ∃ m < 16384, vanEckNthTerm m = v := by {
  have ⟨hm, hv⟩ := b06_f3_state16384_valid
  have ⟨hsum, hcur, hall⟩ := b06_f3_summary16384_cert
  have h0 : strictGapBlocks 15 32 512 (strictGapBlocks 15 0 512 initGapState) =
      strictGapBlocks 15 32 512 initGapState := congrArg (strictGapBlocks 15 32 512) rfl
  have hor := b06_f1_depth15_composed_oracle 0 32 512 16384 164 486 646 rfl (by { decide })
    (h0.symm ▸ hsum)
  have h16 : vanEckNthTerm 16384 = 7 := hor.2.1.trans ((congrArg (fun s => s.2.1) h0).trans hcur)
  rcases hst : strictGapBlocks 15 32 512 initGapState with ⟨m, cur, t, tail⟩
  rw [hst] at hm hv hsum hcur hall
  have hbr := b06_f2_gapState_surj_and_twos_bridge 15 16384 7 t 164 486 646 379
    ((hm : m = 16384) ▸ (hcur : cur = 7) ▸ (hsum : tail = (164, 486, 646)) ▸ hv)
    (by { decide }) (by { decide }) hall
  exact ⟨h16, hor.2.2.2.1, hbr.2.2.1, hbr.2.2.2.1, hor.2.2.2.2.2, hbr.2.2.2.2.2⟩
}
