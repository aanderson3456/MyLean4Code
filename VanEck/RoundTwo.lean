import InfiniteTwos
import CollisionLemma
import ReturnForestFrom
import Roads.Road01_ZeroCutCertificates

/-! # Pillowfight Round 2 — hard but (believed) doable targets. Replace every `sorry`. -/

/-- D1. Exact count of `2`s below `10000`, kernel-checked (no `native_decide`). -/
theorem round2_twos_count_lt_10000 :
    ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 := by {
  exact vanEck_twos_and_max_gap_lt_10000.1
}

/-- Check via depth-`10` `VanEckTrie` that all `v ≤ 50` occur before index `670`. -/
def checkSmall50In670 : Bool :=
  let t := (fastTwosBlocks 10 67 10 (0, 0, .empty, 0)).2.2.1
  (List.range 51).all (fun v => (trieGet 10 t v).isSome)

set_option maxRecDepth 100000 in
lemma checkSmall50In670_true : checkSmall50In670 = true := by {
  rfl
}

/-- D2. Partial surjectivity certificate: every `v ≤ 50` appears before index `670`. -/
theorem round2_small_values_appear :
    ∀ v ≤ 50, ∃ m < 670, vanEckNthTerm m = v := by {
  have hv0 : ValidTwosState 10 (0, 0, .empty, 0) :=
    ⟨rfl, fun u _ => trieGet_empty 10 u, rfl⟩
  have hrun := fastTwosRun_valid 10 (67 * 10) (0, 0, .empty, 0) (by { decide }) hv0
  rw [← fastTwosBlocks_eq_run] at hrun
  have h670 : 0 + 67 * 10 = 670 := rfl
  rw [h670] at hrun
  have ht := hrun.2.2.1
  rw [hrun.1] at ht
  have hall : ∀ x ∈ List.range 51,
      (trieGet 10 (fastTwosBlocks 10 67 10 (0, 0, .empty, 0)).2.2.1 x).isSome = true :=
    List.all_eq_true.mp checkSmall50In670_true
  intro v hv
  have hisSome := hall v (List.mem_range.mpr (by { omega }))
  rw [ht v (by { omega })] at hisSome
  cases hocc : lastOccBefore 670 v with
  | none =>
    rw [hocc] at hisSome
    nomatch hisSome
  | some m =>
    have hsp := lastOccBefore_eq_some_spec 670 v m hocc
    exact ⟨m, hsp.1, hsp.2.1⟩
}

/-- D3. The only eventually periodic orbit of the Van Eck rule is the constant-`1` tail. -/
theorem round2_periodic_tail_is_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  sorry
}

lemma vanEck_succ_eq_append_nth (n : ℕ) :
    vanEck (n + 1) = vanEck n ++ [vanEckNthTerm (n + 1)] := by {
  have h1 : vanEck (n + 1) = vanEck n ++ [vanEckNextTerm (vanEck n)] := rfl
  have h2 : vanEckNthTerm (n + 1) = vanEckNextTerm (vanEck n) := list_nth_VE_eq_VE_next n
  rw [h1, h2]
}

lemma mem_vanEck_iff_exists_lt (k x : ℕ) :
    x ∈ vanEck k ↔ ∃ j < k + 1, vanEckNthTerm j = x := by {
  constructor
  · intro hx
    rcases mem_listNth hx with ⟨j, hj_lt, rfl⟩
    rw [vanEckLength k] at hj_lt
    refine ⟨j, hj_lt, ?_⟩
    exact (VanEck_deterministic k j (Nat.le_of_lt_succ hj_lt)).symm
  · rintro ⟨j, hj_lt, rfl⟩
    have h_det : vanEckNthTerm j = listNth (vanEck k) j :=
      (VanEck_deterministic k j (Nat.le_of_lt_succ hj_lt)).symm
    rw [h_det]
    apply listNth_mem
    rw [vanEckLength k]
    exact hj_lt
}

lemma dedup_append_singleton_length (L : List ℕ) (x : ℕ) :
    (L ++ [x]).dedup.length = if x ∈ L then L.dedup.length else L.dedup.length + 1 := by {
  rw [← List.card_toFinset, ← List.card_toFinset]
  have h_fin : (L ++ [x]).toFinset = insert x L.toFinset := by {
    ext y
    simp [List.mem_toFinset]
  }
  rw [h_fin]
  split_ifs with hx
  · exact Finset.card_insert_of_mem (List.mem_toFinset.mpr hx)
  · exact Finset.card_insert_of_notMem (fun hm => hx (List.mem_toFinset.mp hm))
}

/-- D4. Zeros count first occurrences: `#0s in a(0..m) = #distinct values in a(0..m-1) + 1`. -/
theorem round2_count_zero_eq_distinct (m : ℕ) :
    (vanEck m).count 0 = (vanEck m).dropLast.dedup.length + 1 := by {
  induction m with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      have ha1 := vanEck_succ_eq_append_nth k
      have ha2 := vanEck_succ_eq_append_nth (k + 1)
      have hdl1 : (vanEck (k + 1)).dropLast = vanEck k := by {
        rw [ha1]
        simp
      }
      have hdl2 : (vanEck (k + 2)).dropLast = vanEck (k + 1) := by {
        rw [ha2]
        simp
      }
      rw [hdl1] at ih
      rw [hdl2, ha2, List.count_append, ih, ha1, dedup_append_singleton_length]
      have h_new := vanEck_mth_term_eq_zero_iff_prev_term_new k
      by_cases hmem : vanEckNthTerm (k + 1) ∈ vanEck k
      · rw [if_pos hmem]
        rcases (mem_vanEck_iff_exists_lt k _).mp hmem with ⟨j, hj, hjeq⟩
        have hnz : vanEckNthTerm (k + 2) ≠ 0 := fun hz => (h_new.mp hz) j hj hjeq
        have hc0 : [vanEckNthTerm (k + 2)].count 0 = 0 :=
          List.count_eq_zero.mpr (by { simp [hnz.symm] })
        rw [hc0, Nat.add_zero]
      · rw [if_neg hmem]
        have hz : vanEckNthTerm (k + 2) = 0 :=
          h_new.mpr (fun j hj hjeq => hmem ((mem_vanEck_iff_exists_lt k _).mpr ⟨j, hj, hjeq⟩))
        rw [hz]
        change (vanEck k).dedup.length + 1 + 1 = (vanEck k).dedup.length + 1 + 1
        rfl
}

/-- D5 (hardest; reported in the literature as `limsup a(n)/n = 1`): for every `k ≥ 1`,
infinitely many `m` satisfy `a(m) ≥ (1 - 1/k) * m`. -/
theorem round2_limsup_ratio_one (N k : ℕ) (hk : 1 ≤ k) :
    ∃ m > N, (k - 1) * m ≤ k * vanEckNthTerm m := by {
  sorry
}
