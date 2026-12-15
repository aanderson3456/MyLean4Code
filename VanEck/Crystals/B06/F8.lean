import Crystals.B06.F6
import Crystals.B06.F7

/-!
# Crystal B06 / Facet F8 — Certified `N = 40,960` Frontier & `[D1 + D2 + D5(k ≤ 27)]` Crown

Purely algebraic apex convergence (`F6 × F7 → F8`): 4-band `2`-count partition (`105 + 59 + 145 +
76 = 385`, `[10000, 40960) = 280`), 4-tier `[D1]`/`[D2]` escalation (`N_0 ≥ 40,822`, `v < 726`),
`[0, 40960]` ratio supremacy with `(24363, 40960]` record exclusion & `k = 28` floor, and crown.
-/

/-- Purely algebraic 4-band `Finset` cardinality split (`a ≤ b ≤ c ≤ d`) via `F7`. -/
lemma b06_f8_filter_four_band_sum (P : ℕ → Prop) [DecidablePred P] (a b c d : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ((Finset.range a).filter P).card + ((Finset.Ico a b).filter P).card +
      ((Finset.Ico b c).filter P).card + ((Finset.Ico c d).filter P).card =
      ((Finset.range d).filter P).card ∧
      ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card +
        ((Finset.Ico c d).filter P).card = ((Finset.Ico a d).filter P).card ∧
      ((Finset.Ico b c).filter P).card + ((Finset.Ico c d).filter P).card =
        ((Finset.Ico b d).filter P).card := by {
  have h1 := b06_f7_filter_range_split_Ico P a b hab
  have h2 := b06_f7_filter_range_split_Ico P b c hbc
  have h3 := b06_f7_filter_range_split_Ico P c d hcd
  have h4 := b06_f7_filter_range_split_Ico P a d (Nat.le_trans hab (Nat.le_trans hbc hcd))
  have h5 := b06_f7_filter_range_split_Ico P b d (Nat.le_trans hbc hcd)
  have hfour : ((Finset.range a).filter P).card + ((Finset.Ico a b).filter P).card +
      ((Finset.Ico b c).filter P).card + ((Finset.Ico c d).filter P).card =
      ((Finset.range d).filter P).card := by { rw [h1, h2, h3] }
  refine ⟨hfour, Nat.add_left_cancel (n := ((Finset.range a).filter P).card) ?_,
    Nat.add_left_cancel (n := ((Finset.range b).filter P).card) ?_⟩
  · rw [← Nat.add_assoc, ← Nat.add_assoc, hfour, h4]
  · rw [← Nat.add_assoc, h2, h3, h5] }

/-- Exact 4-band `2`-count decomposition (`105 + 59 + 145 + 76 = 385`, `[10000, 40960) = 280`). -/
theorem b06_f8_four_band_twos_decomposition_40960 :
    ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 ∧
      ((Finset.Ico 10000 16384).filter (fun n => vanEckNthTerm n = 2)).card = 59 ∧
      ((Finset.Ico 16384 32768).filter (fun n => vanEckNthTerm n = 2)).card = 145 ∧
      ((Finset.Ico 32768 40960).filter (fun n => vanEckNthTerm n = 2)).card = 76 ∧
      ((Finset.range 40960).filter (fun n => vanEckNthTerm n = 2)).card = 385 ∧
      ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card +
        ((Finset.Ico 10000 16384).filter (fun n => vanEckNthTerm n = 2)).card +
        ((Finset.Ico 16384 32768).filter (fun n => vanEckNthTerm n = 2)).card +
        ((Finset.Ico 32768 40960).filter (fun n => vanEckNthTerm n = 2)).card =
        ((Finset.range 40960).filter (fun n => vanEckNthTerm n = 2)).card ∧
      ((Finset.Ico 10000 40960).filter (fun n => vanEckNthTerm n = 2)).card = 280 ∧
      ((Finset.Ico 16384 40960).filter (fun n => vanEckNthTerm n = 2)).card = 221 := by {
  have hcas := b06_f7_ico_twos_cascade_10000_32768
  have h145 := b06_f7_ico_twos_count_16384_32768
  rcases b06_f6_frontier_40960_diamond_hub with ⟨_, _, _, _, _, _, _, _, h385, h76, _⟩
  rcases b06_f8_filter_four_band_sum (fun n => vanEckNthTerm n = 2) 10000 16384 32768 40960
    (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl) (Nat.le_of_sub_eq_zero rfl)
    with ⟨hfour, h280, h221⟩
  rw [hcas.1, h145, h76] at h280
  rw [h145, h76] at h221
  exact ⟨hcas.2.2.2.1, hcas.1, h145, h76, h385, hfour, h280.symm, h221.symm⟩ }

/-- Strict 4-tier `[D1]`/`[D2]` escalation (`105 < 164 < 309 < 385`, `N_0 ≥ 40,822`, `v < 726`). -/
theorem b06_f8_four_tier_cutoff_and_surj_escalation :
    ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card <
      ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card ∧
      ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card <
        ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card ∧
      ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card <
        ((Finset.range 40960).filter (fun n => vanEckNthTerm n = 2)).card ∧
      40822 ∈ Finset.Ico 32768 40960 ∧ vanEckNthTerm 40822 = 2 ∧
      (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 40822 ≤ N_0) ∧
      (∀ a, a + 667 ≤ 40960 → ∃ k, a ≤ k ∧ k < a + 667 ∧ vanEckNthTerm k = 2) ∧
      (∀ N ≥ 40960, 385 ≤ ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card) ∧
      (∀ v < 726, ∃ m < 32768, vanEckNthTerm m = v) ∧
      (∀ N ≥ 40960, ∀ v < 726, ∃ m < N, vanEckNthTerm m = v) ∧
      vanEckPrefixMax 40959 = 37322 ∧ vanEckNthTerm 40960 = 13840 := by {
  have hdec := b06_f8_four_band_twos_decomposition_40960
  have hesc := b06_f7_twos_cutoff_and_surjectivity_escalation
  rcases b06_f6_frontier_40960_diamond_hub with
    ⟨_, _, ha40, _, h40822, hN0, hpm, hsurj40, _, _, hgap, h16_32, h32_40, hmono, _⟩
  have h10_16 : ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card <
      ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card := by {
    rw [hdec.1, hesc.1]
    exact Nat.le_of_sub_eq_zero rfl }
  exact ⟨h10_16, h16_32, h32_40,
    Finset.mem_Ico.mpr ⟨Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl⟩, h40822, hN0,
    hgap, hmono, hesc.2.2.2.2.2.1, hsurj40, hpm, ha40⟩ }

/-- Closed `[0, 40960]` ratio supremacy, `(24363, 40960]` record exclusion, & `k = 28` floor. -/
theorem b06_f8_ratio_record_exclusion_and_k28_floor :
    (∀ i ≤ 40960, 24363 * vanEckNthTerm i ≤ i * 23470 ∧ 28 * vanEckNthTerm i ≤ 27 * i) ∧
      (∀ m, 24363 < m → m ≤ 40960 → ¬ R08Sub08.IsStrictRatioRecordAt vanEckNthTerm m) ∧
      (∀ m, 24363 < m → R08Sub08.IsStrictRatioRecordAt vanEckNthTerm m → 40960 < m) ∧
      ∀ m, 27 * m < 28 * vanEckNthTerm m → 40960 < m := by {
  rcases b06_f6_frontier_40960_diamond_hub with ⟨_, hsup, ha40, _⟩
  have h24 := b06_f7_ratio_record_in_second_half.2.1
  have hle : ∀ i ≤ 40960,
      24363 * vanEckNthTerm i ≤ i * 23470 ∧ 28 * vanEckNthTerm i ≤ 27 * i := by {
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact hsup i hlt
    · rw [ha40]
      exact ⟨Nat.le_of_sub_eq_zero rfl, Nat.le_of_sub_eq_zero rfl⟩ }
  have hexcl : ∀ m, 24363 < m → m ≤ 40960 →
      ¬ R08Sub08.IsStrictRatioRecordAt vanEckNthTerm m := by {
    intro m hgt hbound hrec
    have hlt := hrec.2.2 24363 (Nat.le_of_sub_eq_zero rfl) hgt
    rw [h24] at hlt
    exact Nat.not_lt_of_ge (hle m hbound).1 hlt }
  exact ⟨hle, hexcl, fun m hgt hrec => Nat.lt_of_not_ge fun hle' => hexcl m hgt hle' hrec,
    fun m hlt => Nat.lt_of_not_ge fun hle' => Nat.not_lt_of_ge (hle m hle').2 hlt⟩ }

/-- Global `[0, 40960)` supremacy fused with `F7`'s `m = 24,363` `[D5](k ≤ 27)` & post-zero `2`. -/
theorem b06_f8_global_ratio_supremacy_and_D5_40960 :
    R08Sub08.IsStrictRatioRecordAt vanEckNthTerm 24363 ∧ 24363 ∈ Finset.Ico 16384 32768 ∧
      vanEckNthTerm 24363 = 23470 ∧ vanEckNthTerm 24364 = 0 ∧
      (∃ k, 24364 ≤ k ∧ k < 25031 ∧ vanEckNthTerm k = 2) ∧
      (∀ i < 40960, 24363 * vanEckNthTerm i ≤ i * 23470 ∧ 28 * vanEckNthTerm i ≤ 27 * i) ∧
      (∀ i < 24363, 27 * vanEckNthTerm i ≤ 26 * i) ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m < 32768, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m < 40960, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      (∀ m, 24363 < m → R08Sub08.IsStrictRatioRecordAt vanEckNthTerm m → 40960 < m) ∧
      ∀ m, 27 * m < 28 * vanEckNthTerm m → 40960 < m := by {
  rcases b06_f6_frontier_40960_diamond_hub with
    ⟨hrec, hsup, _, _, _, _, _, _, _, _, _, _, _, _, hd5_40⟩
  have hrat := b06_f7_ratio_record_in_second_half
  have hexcl := b06_f8_ratio_record_exclusion_and_k28_floor
  exact ⟨hrec, hrat.1, hrat.2.1, hrat.2.2.1, hrat.2.2.2.1, hsup, hrat.2.2.2.2.2.2,
    hrat.2.2.2.2.1, hd5_40, hexcl.2.2.1, hexcl.2.2.2⟩ }

/-- Apex Crown (`B06 / F8`): `N = 40,960` prefix-oracle & `[D1 + D2 + D5(k ≤ 27)]` hub. -/
theorem b06_f8_crown_prefix_oracle_40960 :
    (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 40822 ≤ N_0) ∧
      ((Finset.range 40960).filter (fun n => vanEckNthTerm n = 2)).card = 385 ∧
      ((Finset.Ico 10000 40960).filter (fun n => vanEckNthTerm n = 2)).card = 280 ∧
      (∀ a, a + 667 ≤ 40960 → ∃ k, a ≤ k ∧ k < a + 667 ∧ vanEckNthTerm k = 2) ∧
      vanEckPrefixMax 40959 = 37322 ∧ vanEckNthTerm 40960 = 13840 ∧
      (∀ v < 726, ∃ m < 32768, vanEckNthTerm m = v) ∧
      R08Sub08.IsStrictRatioRecordAt vanEckNthTerm 24363 ∧
      (∀ i < 40960, 24363 * vanEckNthTerm i ≤ i * 23470 ∧ 28 * vanEckNthTerm i ≤ 27 * i) ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      (∀ i < 24363, 27 * vanEckNthTerm i ≤ 26 * i) ∧
      (∀ m, 24363 < m → R08Sub08.IsStrictRatioRecordAt vanEckNthTerm m → 40960 < m) ∧
      ∀ m, 27 * m < 28 * vanEckNthTerm m → 40960 < m := by {
  have hdec := b06_f8_four_band_twos_decomposition_40960
  have hesc := b06_f8_four_tier_cutoff_and_surj_escalation
  have hsup := b06_f8_global_ratio_supremacy_and_D5_40960
  have hhub := b06_f7_round2_D1_D2_D5_composite_hub
  exact ⟨hesc.2.2.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2.2.1, hesc.2.2.2.2.2.2.1,
    hesc.2.2.2.2.2.2.2.2.2.2.1, hesc.2.2.2.2.2.2.2.2.2.2.2, hhub.2.2.2.1, hsup.1,
    hsup.2.2.2.2.2.1, hhub.2.2.2.2.2.2.1, hhub.2.2.2.2.2.2.2, hsup.2.2.2.2.2.2.2.2.2.1,
    hsup.2.2.2.2.2.2.2.2.2.2⟩ }
