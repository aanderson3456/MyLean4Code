import Crystals.B06.F3
import Crystals.B06.F4
import Crystals.B06.F5

/-!
# Crystal Branch 06, Facet F7 — Algebraic Composite Prefix Synthesis (`F3 × F4 × F5`)

Synthesizes the three Layer-2 kernel certificates (`F3`: `N = 16,384`, `F4`: `N = 32,768`,
`F5`: `k = 27` ratio record at `m = 24,363`) using purely algebraic proofs without decision
procedures or linear-arithmetic automation:
1. `b06_f7_filter_range_split_Ico` & `b06_f7_ico_twos_count_16384_32768`: exact half-window
   `2`-count `145` on `[16384, 32768)` (`309 - 164 = 145`) and three-band `[10000, 32768)`
   decomposition (`59 + 145 = 204`).
2. `b06_f7_twos_cutoff_and_surjectivity_escalation`: monotone `[D1]` (`105 ≤ 164 < 309`,
   `N_0 ≥ 32704`, max gap `667`) and `[D2]` (`v < 379` to `v < 726`) milestone escalation.
3. `b06_f7_ratio_record_in_second_half` & `b06_f7_round2_D1_D2_D5_composite_hub`: places the
   `k = 27` strict ratio record (`m = 24,363`) inside `[16384, 32768)` with a forced post-zero
   `2` in `[24364, 25031)` and exports the unified `[D1] + [D2] + [D5](k ≤ 27)` frontier hub.
-/

/-- Exact half-open window count split: for any decidable predicate `P` and `a ≤ b`,
the filtered cardinality on `Finset.range b` decomposes as `range a` plus `Ico a b`. -/
lemma b06_f7_filter_range_split_Ico (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (hab : a ≤ b) :
    ((Finset.range a).filter P).card + ((Finset.Ico a b).filter P).card =
      ((Finset.range b).filter P).card := by {
  have hdisj : Disjoint ((Finset.range a).filter P) ((Finset.Ico a b).filter P) :=
    Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun _ hx1 hx2 =>
      Nat.not_lt.mpr (Finset.mem_Ico.mp hx2).1 (Finset.mem_range.mp hx1))
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b :=
    Finset.ext fun x => by {
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_range]
      exact ⟨fun h => h.elim (fun h1 => Nat.lt_of_lt_of_le h1 hab) And.right,
        fun hx => (Nat.lt_or_ge x a).imp id (fun hge => ⟨hge, hx⟩)⟩
    }
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hunion]
}

/-- Exact half-window `2`-count on `[16384, 32768)`: `309 - 164 = 145` occurrences of `2`,
derived purely algebraically from `F3` (`164`) and `F4` (`309`). -/
theorem b06_f7_ico_twos_count_16384_32768 :
    ((Finset.Ico 16384 32768).filter (fun n => vanEckNthTerm n = 2)).card = 145 := by {
  have hsplit := b06_f7_filter_range_split_Ico (fun n => vanEckNthTerm n = 2) 16384 32768
    (Nat.le_of_sub_eq_zero rfl)
  rw [b06_f3_vanEck_milestone_16384.2.1, b06_f4_depth15_milestone_32768.2.1] at hsplit
  exact Nat.add_left_cancel (hsplit.trans (rfl : 309 = 164 + 145))
}

/-- Three-band `2`-count decomposition across `[10000, 32768)`: `59` twos in `[10000, 16384)`,
`145` twos in `[16384, 32768)`, `204` twos in `[10000, 32768)`, and the strict `[D1]`
cardinality chain `105 ≤ 164 < 309`. -/
theorem b06_f7_ico_twos_cascade_10000_32768 :
    ((Finset.Ico 10000 16384).filter (fun n => vanEckNthTerm n = 2)).card = 59 ∧
      ((Finset.Ico 16384 32768).filter (fun n => vanEckNthTerm n = 2)).card = 145 ∧
      ((Finset.Ico 10000 32768).filter (fun n => vanEckNthTerm n = 2)).card = 204 ∧
      ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 ∧
      ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card ≤
        ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card ∧
      ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card <
        ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card := by {
  have h10 := vanEck_twos_and_max_gap_lt_10000.1
  have h16 := b06_f3_vanEck_milestone_16384.2.1
  have h32 := b06_f4_depth15_milestone_32768.2.1
  have hs1 := b06_f7_filter_range_split_Ico (fun n => vanEckNthTerm n = 2) 10000 16384
    (Nat.le_of_sub_eq_zero rfl)
  have hs2 := b06_f7_filter_range_split_Ico (fun n => vanEckNthTerm n = 2) 10000 32768
    (Nat.le_of_sub_eq_zero rfl)
  rw [h10, h16] at hs1
  rw [h10, h32] at hs2
  refine ⟨Nat.add_left_cancel (hs1.trans (rfl : 164 = 105 + 59)),
    b06_f7_ico_twos_count_16384_32768,
    Nat.add_left_cancel (hs2.trans (rfl : 309 = 105 + 204)), h10, ?_, ?_⟩
  · rw [h10, h16]
    exact Nat.le_of_sub_eq_zero rfl
  · rw [h16, h32]
    exact Nat.le_of_sub_eq_zero rfl
}

/-- Monotone milestone escalation from `N = 16,384` (`164` twos, `v < 379`) to `N = 32,768`
(`309` twos, `N_0 ≥ 32,704`, max gap `667`, `v < 726`), with explicit `[D1]` (`105 ≤ 164 < 309`,
all `N ≥ 32,768`) and `[D2]` (`v < 726`, all `N ≥ 32,768`) subsumption. -/
theorem b06_f7_twos_cutoff_and_surjectivity_escalation :
    ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card = 164 ∧
      (∀ v < 379, ∃ m < 16384, vanEckNthTerm m = v) ∧
      ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card = 309 ∧
      (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 32704 ≤ N_0) ∧
      (∀ a, a + 667 ≤ 32768 → ∃ k, a ≤ k ∧ k < a + 667 ∧ vanEckNthTerm k = 2) ∧
      (∀ v < 726, ∃ m < 32768, vanEckNthTerm m = v) ∧
      (((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 ∧
        ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card ≤
          ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card ∧
        ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card <
          ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card) ∧
      (∀ N ≥ 32768, 309 ≤ ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card) ∧
      ∀ N ≥ 32768, ∀ v < 726, ∃ m < N, vanEckNthTerm m = v := by {
  have h16 := b06_f3_vanEck_milestone_16384
  have h32 := b06_f4_depth15_milestone_32768
  have hhub := b06_f4_frontier_32768_hub
  have hcas := b06_f7_ico_twos_cascade_10000_32768
  exact ⟨h16.2.1, h16.2.2.2.2.2, h32.2.1, h32.2.2.2.1, h32.2.2.2.2.1, h32.2.2.2.2.2,
    ⟨hcas.2.2.2.1, hcas.2.2.2.2.1, hcas.2.2.2.2.2⟩, hhub.2.2.2.1, hhub.2.2.2.2.1⟩
}

/-- Cross-facet placement of `F5`'s `k = 27` strict ratio record inside `F4`'s second half-window
`[16384, 32768)`: certifies `24363 ∈ Finset.Ico 16384 32768`, `a(24363) = 23470`, `a(24364) = 0`,
a forced `2` in `[24364, 25031)` right after the zero, bounded & global `[D5]` (`k ≤ 27`)
crossings, and sharp `k = 27` first-crossing optimality `27 * a(i) ≤ 26 * i` for `i < 24363`. -/
theorem b06_f7_ratio_record_in_second_half :
    24363 ∈ Finset.Ico 16384 32768 ∧
      vanEckNthTerm 24363 = 23470 ∧
      vanEckNthTerm 24364 = 0 ∧
      (∃ k, 24364 ≤ k ∧ k < 25031 ∧ vanEckNthTerm k = 2) ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m < 32768, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      ∀ i < 24363, 27 * vanEckNthTerm i ≤ 26 * i := by {
  have hrec := b06_f5_ratio_record_24363
  have hd5 := b06_f5_round2_D5_up_to_27
  have hgen := b06_f5_dormant_generator_and_hub_24363
  have hmem : 24363 ∈ Finset.Ico 16384 32768 :=
    Finset.mem_Ico.mpr ⟨Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl⟩
  have hpost2 : ∃ k, 24364 ≤ k ∧ k < 25031 ∧ vanEckNthTerm k = 2 :=
    b06_f4_depth15_milestone_32768.2.2.2.2.1 24364 (Nat.le_of_sub_eq_zero rfl)
  exact ⟨hmem, hrec.1, hrec.2.2.2.2, hpost2,
    fun k' hk1 hk27 => ⟨24363, Nat.le_of_sub_eq_zero rfl, hd5.1 k' hk1 hk27⟩,
    hgen.2.2.2.2.1, hd5.2.1⟩
}

/-- Unified algebraic Layer-3 `[D1] + [D2] + [D5](k ≤ 27)` composite frontier hub combining
`F3`, `F4`, and `F5`: exports `N_0 ≥ 32,704`, exact `309` twos `< 32,768` and `145` twos in
`[16384, 32768)`, `[0, 726)` surjectivity `< 32,768`, `a(24363) = 23470`, `a(24364) = 0`,
existential `[D5]` up to `k = 27`, and sharp optimality `∀ i < 24363, 27 * a(i) ≤ 26 * i`. -/
theorem b06_f7_round2_D1_D2_D5_composite_hub :
    (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 32704 ≤ N_0) ∧
      ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card = 309 ∧
      ((Finset.Ico 16384 32768).filter (fun n => vanEckNthTerm n = 2)).card = 145 ∧
      (∀ v < 726, ∃ m < 32768, vanEckNthTerm m = v) ∧
      vanEckNthTerm 24363 = 23470 ∧
      vanEckNthTerm 24364 = 0 ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      ∀ i < 24363, 27 * vanEckNthTerm i ≤ 26 * i := by {
  have hesc := b06_f7_twos_cutoff_and_surjectivity_escalation
  have hrat := b06_f7_ratio_record_in_second_half
  exact ⟨hesc.2.2.2.1, hesc.2.2.1, b06_f7_ico_twos_count_16384_32768, hesc.2.2.2.2.2.1,
    hrat.2.1, hrat.2.2.1, hrat.2.2.2.2.2.1, hrat.2.2.2.2.2.2⟩
}
