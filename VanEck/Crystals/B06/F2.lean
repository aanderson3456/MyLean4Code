import Roads.Road01_ZeroCutCertificates
import Roads.R08.Sub08

/-!
# Crystal Branch 06, Facet F2 — Trie-Range Surjectivity & High-Ratio Checkpoint Bridges

Structural, purely algebraic extraction bridges for Layer 2 frontier certificates
(`N = 32,768` prefix oracles and `k = 27` ratio milestones):
1. `b06_f2_allSeenBelow` / `b06_f2_allSeenBelow_sound`: range surjectivity from `ValidTwosState`.
2. `b06_f2_ratio_witness_of_validTwosState` / `b06_f2_k_ratio_cascade_of_validTwosState`:
   `p / q` and monotone `(k' - 1) / k'` (`1 ≤ k' ≤ k`) ratio crossing extraction.
3. `b06_f2_gapState_surj_and_twos_bridge` / `b06_f2_recBox_surj_and_ratio_bridge`:
   hub bridges for `ValidGapState` (`Road01`) and `R08Sub08.ValidRecBox` (`R08.Sub08`).
-/

/-- Boolean trie oracle checking whether every `v < V` has a stored occurrence at bit-depth `d`. -/
def b06_f2_allSeenBelow (d V : ℕ) (t : VanEckTrie) : Bool :=
  (List.range V).all (fun v => (trieGet d t v).isSome)

/-- Core trie-range surjectivity: if `t` matches `lastOccBefore N` on `[0, 2 ^ d)`, `V ≤ 2 ^ d`,
and `b06_f2_allSeenBelow d V t = true`, then every `v < V` occurs at some index `m < N`. -/
lemma b06_f2_allSeenBelow_of_trie_spec (d N V : ℕ) (t : VanEckTrie)
    (ht : ∀ v < 2 ^ d, trieGet d t v = lastOccBefore N v) (hV : V ≤ 2 ^ d)
    (hall : b06_f2_allSeenBelow d V t = true) :
    ∀ v < V, ∃ m < N, vanEckNthTerm m = v := by {
  intro v hv
  have hsome : (trieGet d t v).isSome = true :=
    (List.all_eq_true.mp hall) v (List.mem_range.mpr hv)
  cases hget : trieGet d t v with
  | none =>
    rw [hget] at hsome
    exact Bool.noConfusion hsome
  | some m =>
    have hocc : lastOccBefore N v = some m :=
      (ht v (Nat.lt_of_lt_of_le hv hV)).symm.trans hget
    have hsp := lastOccBefore_eq_some_spec N v m hocc
    exact ⟨m, hsp.1, hsp.2.1⟩
}

/-- Trie-range surjectivity from `ValidTwosState`: if `ValidTwosState d (N, cur, t, acc)`,
`V ≤ 2 ^ d`, and `b06_f2_allSeenBelow d V t = true`, then every `v < V` appears before `N`. -/
theorem b06_f2_allSeenBelow_sound (d N cur : ℕ) (t : VanEckTrie) (acc V : ℕ)
    (hv : ValidTwosState d (N, cur, t, acc)) (hV : V ≤ 2 ^ d)
    (hall : b06_f2_allSeenBelow d V t = true) :
    ∀ v < V, ∃ m < N, vanEckNthTerm m = v := by {
  exact b06_f2_allSeenBelow_of_trie_spec d N V t hv.2.1 hV hall
}

/-- High-ratio witness extraction from `ValidTwosState`: if `ValidTwosState d (m, cur, t, acc)`
and `p * m < q * cur`, then `vanEckNthTerm m = cur` and `p * m < q * vanEckNthTerm m`. -/
theorem b06_f2_ratio_witness_of_validTwosState (d m cur : ℕ) (t : VanEckTrie) (acc p q : ℕ)
    (hv : ValidTwosState d (m, cur, t, acc)) (hrat : p * m < q * cur) :
    vanEckNthTerm m = cur ∧ p * m < q * vanEckNthTerm m := by {
  have hcur : vanEckNthTerm m = cur := hv.1.symm
  refine ⟨hcur, ?_⟩
  rw [hcur]
  exact hrat
}

/-- Monotone `k`-ratio cascade from `ValidTwosState`: a single `(k - 1) * m < k * cur` witness
certifies `vanEckNthTerm m = cur`, both strict and non-strict `(k - 1) / k` bounds, and every
strict lower crossing `(k' - 1) * m < k' * vanEckNthTerm m` for `1 ≤ k' ≤ k`. -/
theorem b06_f2_k_ratio_cascade_of_validTwosState (d m cur : ℕ) (t : VanEckTrie) (acc k : ℕ)
    (hv : ValidTwosState d (m, cur, t, acc)) (hrat : (k - 1) * m < k * cur) :
    vanEckNthTerm m = cur ∧
      (k - 1) * m < k * vanEckNthTerm m ∧
      (k - 1) * m ≤ k * vanEckNthTerm m ∧
      ∀ k', 1 ≤ k' → k' ≤ k → (k' - 1) * m < k' * vanEckNthTerm m := by {
  have hw := b06_f2_ratio_witness_of_validTwosState d m cur t acc (k - 1) k hv hrat
  refine ⟨hw.1, hw.2, Nat.le_of_lt hw.2, fun k' hk'1 hk'k => ?_⟩
  cases k' with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk'1)
  | succ a =>
    rcases Nat.exists_eq_add_of_le hk'k with ⟨b, rfl⟩
    have hsub : a + 1 + b - 1 = a + b := by {
      rw [Nat.add_right_comm, Nat.add_sub_cancel]
    }
    have hlt : (a + b) * m < (a + 1 + b) * vanEckNthTerm m := hsub ▸ hw.2
    have hcoef : (a + 1 + b) * a ≤ (a + 1) * (a + b) := by {
      have hdiff : (a + 1) * (a + b) = (a + 1 + b) * a + b := by { ring }
      rw [hdiff]
      exact Nat.le_add_right _ _
    }
    have hmul : (a + 1 + b) * (a * m) < (a + 1 + b) * ((a + 1) * vanEckNthTerm m) := by {
      calc (a + 1 + b) * (a * m)
          = ((a + 1 + b) * a) * m := by { ring }
        _ ≤ ((a + 1) * (a + b)) * m := Nat.mul_le_mul_right m hcoef
        _ = (a + 1) * ((a + b) * m) := by { ring }
        _ < (a + 1) * ((a + 1 + b) * vanEckNthTerm m) :=
            Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos a)
        _ = (a + 1 + b) * ((a + 1) * vanEckNthTerm m) := by { ring }
    }
    exact Nat.lt_of_mul_lt_mul_left hmul
}

/-- Unified `ValidGapState` prefix-oracle extraction hub: lifts a certified `ValidGapState` at
horizon `N` (`cr < N`, `V ≤ 2 ^ d`) to exact `2`-count, last-`2` index, `2`-free tail horizon
lower bound `N - 1 - cr ≤ N_0`, max `2`-free window gap `mr + 1`, and `[0, V)` surjectivity. -/
theorem b06_f2_gapState_surj_and_twos_bridge (d N cur : ℕ) (t : VanEckTrie) (acc cr mr V : ℕ)
    (hv : ValidGapState d (N, cur, t, acc, cr, mr)) (hcr : cr < N) (hV : V ≤ 2 ^ d)
    (hall : b06_f2_allSeenBelow d V t = true) :
    vanEckNthTerm N = cur ∧
      ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card = acc ∧
      vanEckNthTerm (N - 1 - cr) = 2 ∧
      (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → N - 1 - cr ≤ N_0) ∧
      (∀ a, a + (mr + 1) ≤ N →
        ∃ k, a ≤ k ∧ k < a + (mr + 1) ∧ vanEckNthTerm k = 2) ∧
      ∀ v < V, ∃ m < N, vanEckNthTerm m = v := by {
  have htwo : vanEckNthTerm (N - 1 - cr) = 2 := hv.2.2.2.1 hcr
  exact ⟨hv.1.1.symm, hv.1.2.2.symm, htwo,
    fun N_0 hno2 => Nat.le_of_not_lt (fun hlt => hno2 (N - 1 - cr) hlt htwo),
    hv.2.2.2.2, b06_f2_allSeenBelow_sound d N cur t acc V hv.1 hV hall⟩
}

/-- Unified `R08Sub08.ValidRecBox` high-ratio & surjectivity extraction hub: upgrades a
certified `ValidRecBox` checkpoint at depth `2 * q` to exact term & prefix-max values,
`IsStrictRatioRecordAt`, `IsStrictRecordAt`, forced next zero, full `(k' - 1) / k'` cascade
(`1 ≤ k' ≤ k`), exact first-crossing optimality, and `[0, V)` surjectivity. -/
theorem b06_f2_recBox_surj_and_ratio_bridge (q m cur pm bm bv k V : ℕ) (t : VanEckTrie)
    (hv : R08Sub08.ValidRecBox q (.mk m cur pm bm bv t)) (hV : V ≤ 2 ^ (2 * q))
    (hall : b06_f2_allSeenBelow (2 * q) V t = true)
    (ha : 1 ≤ m ∧ 0 < cur ∧ m * bv < bm * cur ∧
      k * bv ≤ (k - 1) * bm ∧ (k - 1) * m < k * cur) :
    vanEckNthTerm m = cur ∧
      vanEckPrefixMax (m - 1) = pm ∧
      R08Sub08.IsStrictRatioRecordAt vanEckNthTerm m ∧
      IsStrictRecordAt vanEckNthTerm m ∧
      vanEckNthTerm (m + 1) = 0 ∧
      (∀ k', 1 ≤ k' → k' ≤ k → (k' - 1) * m < k' * vanEckNthTerm m) ∧
      (∀ i < m, k * vanEckNthTerm i ≤ (k - 1) * i) ∧
      ∀ v < V, ∃ j < m, vanEckNthTerm j = v := by {
  let acc := ((Finset.range m).filter (fun n => vanEckNthTerm n = 2)).card
  have htwos : ValidTwosState (2 * q) (m, cur, t, acc) := ⟨hv.2.1, hv.2.2.2.2.2, rfl⟩
  have hcas := b06_f2_k_ratio_cascade_of_validTwosState (2 * q) m cur t acc k htwos ha.2.2.2.2
  have hb := R08Sub08.ratio_checkpoint_bridge m cur bm bv (k - 1) k hcas.1 hv.2.2.2.2.1
    ⟨ha.1, ha.2.1, hv.2.2.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
  have hpm : vanEckPrefixMax (m - 1) = pm :=
    (prefixMaxFn_vanEckNthTerm_eq (m - 1)).symm.trans hv.2.2.1.symm
  exact ⟨hcas.1, hpm, hb.1, hb.2.1, hb.2.2.1, hcas.2.2.2, hb.2.2.2.2,
    b06_f2_allSeenBelow_sound (2 * q) m cur t acc V htwos hV hall⟩
}
