import Crystals.B07.F6
import Crystals.B07.F7

/-! # Crystal B07 / Facet F8 — Unified Universal Zero-Cut Crown (`z_0 ≤ 13` & `z_0 ≤ 18`) -/

/-- Unconditional stutter-free upgrade of `F3`/`F7`'s `b07_f3_unifiedPreCutCheck` soundness for
any predicate `bad : ℕ → Bool`, fusing `F7`'s comparison hub with `F6`'s stutter elimination. -/
theorem b07_f8_unifiedPreCutCheck_sound_uncond (bad : ℕ → Bool) (useTwoMUC : Bool) (f : ℕ → ℕ)
    (d fuel steps z_0 : ℕ) (h_le : steps + 2 ≤ z_0) (hfl1 : 1 ≤ fuel) (hbnd : z_0 + fuel ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f (z_0 - (steps + 1)))
    (h_cert : b07_f3_unifiedPreCutCheck bad useTwoMUC d fuel steps z_0 = true) :
    ∃ k, z_0 - (steps + 1) ≤ k ∧ k ≤ z_0 + fuel ∧ bad (f k) = true :=
  (b07_f7_dual_zeroCut_comparison_hub f hf0 hf1).1 bad useTwoMUC d fuel steps z_0 h_le hfl1 hbnd
    hfz0 h_rec (fun j hj _ => b07_f6_no_stutter_from_zero hfz0 h_rec (Nat.sub_le z_0 _) j
      (Nat.le_trans (Nat.sub_le z_0 _) hj)) h_cert

/-- Exact window inclusion on `[3, 13]`: `F7`'s `W = 10` pre-cut boundary `z_0 - 10` lies strictly
below `F6`'s uniform `2`-free boundary `min 4 (z_0 - 2)`. -/
lemma b07_f8_window_inclusion_le_13 {z_0 : ℕ} (h3 : 3 ≤ z_0) (h13 : z_0 ≤ 13) :
    z_0 - 10 < min 4 (z_0 - 2) := by {
  have hlt4 : z_0 - 10 < 4 := Nat.lt_of_le_of_lt (Nat.sub_le_sub_right h13 10) (Nat.lt_succ_self 3)
  refine Nat.lt_min.mpr ⟨hlt4, ?_⟩
  rcases le_or_gt z_0 10 with hle10 | hgt10
  · rw [Nat.sub_eq_zero_of_le hle10]
    exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3)
  · exact Nat.lt_of_lt_of_le hlt4
      (Nat.le_trans (Nat.le_add_right 4 5) (Nat.sub_le_sub_right hgt10 2))
}

/-- **Stratified `F6 × F7` Overlap Synthesis (`3 ≤ z_0 ≤ 18`)**: on `3 ≤ z_0 ≤ 13`, `F6` upgrades
`F7`'s `W = 10` cuts to `f k = 2` hits past `z_0 - 10`, `F7` extends positive-even refutation to
`18`, and `OnlyOddsAndZerosFrom` excludes `2`. -/
theorem b07_f8_stratified_zeroCut_witness (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      (∃ k, z_0 - 10 < k ∧ k ≤ 385 ∧ f k = 2) ∧
      (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
      ¬ OnlyOddsAndZerosFrom f (z_0 - 10)) ∧
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 18 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      ((z_0 ≤ 13 ∧ ∃ k, z_0 - 10 < k ∧ k ≤ 385 ∧ f k = 2) ∨ (14 ≤ z_0 ∧ z_0 ≤ 18)) ∧
      (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
      ¬ OnlyOddsAndZerosFrom f (z_0 - 10)) ∧
    (∀ M, OnlyOddsAndZerosFrom f M → ∀ k, M < k → f k ≠ 2) := by {
  have hF6 := b07_f6_universal_twoFree_frontier f hf0 hf1
  have hF7 := b07_f7_universal_onlyOdds_frontier f hf0 hf1
  have hov z_0 (h3 : 3 ≤ z_0) (h13 : z_0 ≤ 13) (hfz : f z_0 = 0)
      (hr : IsVanEckFrom f (z_0 - 10)) :=
    let hlt := b07_f8_window_inclusion_le_13 h3 h13
    And.intro ((hF6.2.1 z_0 h3 h13 hfz fun m hm => hr m (Nat.le_trans (Nat.le_of_lt hlt) hm)).imp
      fun _ hk => And.intro (Nat.lt_of_lt_of_le hlt hk.1) hk.2)
      (hF7.1 z_0 h3 (Nat.le_trans h13 (Nat.le_add_right 13 5)) hfz hr)
  refine ⟨hov, fun z_0 h3 h18 hfz hr => ?_, fun M ho k hk h2 => (ho k hk).elim
    (fun h0 => Nat.noConfusion (h2.symm.trans h0))
    (fun h1 => Nat.noConfusion ((congrArg (· % 2) h2).symm.trans h1))⟩
  rcases le_or_gt z_0 13 with h13 | hgt13
  · exact ⟨Or.inl ⟨h13, (hov z_0 h3 h13 hfz hr).1⟩, (hov z_0 h3 h13 hfz hr).2⟩
  · exact ⟨Or.inr ⟨hgt13, h18⟩, hF7.1 z_0 h3 h18 hfz hr⟩
}

/-- **Dual Universal Zero-Cut Frontier (`2`-Free `3 ≤ z_0 ≤ 13` & `OnlyOdds` `3 ≤ z_0 ≤ 18`)**:
unites `F6`'s stutter-free `2`-free cuts (uniform `M_0 = 4`, `14 ≤ z_0` pushes) with `F7`'s
`OnlyOddsAndZeros` cuts (`W = 10`, `19 ≤ z_0` push) and `M_0 = 4` odd-tail push. -/
theorem b07_f8_dual_universal_zeroCut_frontier (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∀ z_0, 5 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f 4 →
      ∃ k, 4 ≤ k ∧ k ≤ 385 ∧ f k = 2) ∧
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f (min 4 (z_0 - 2)) →
      ∃ k, min 4 (z_0 - 2) ≤ k ∧ k ≤ 385 ∧ f k = 2) ∧
    (((∀ k, 4 ≤ k → k ≤ 385 → f k ≠ 2) → IsVanEckFrom f 4 →
        ∀ z_0, 5 ≤ z_0 → f z_0 = 0 → 14 ≤ z_0) ∧
      (∀ z_0, 3 ≤ z_0 → f z_0 = 0 → IsVanEckFrom f (min 4 (z_0 - 2)) →
        (∀ k, min 4 (z_0 - 2) ≤ k → k ≤ 385 → f k ≠ 2) → 14 ≤ z_0)) ∧
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 18 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
        ¬ OnlyOddsAndZerosFrom f (z_0 - 10)) ∧
    (∀ z_0, 3 ≤ z_0 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      OnlyOddsAndZerosFrom f (z_0 - 10) → 19 ≤ z_0) ∧
    (OnlyOddsAndZerosFrom f 3 → IsVanEckFrom f 4 → ∀ z_0, 5 ≤ z_0 → f z_0 = 0 → 14 ≤ z_0) :=
  let hF6 := b07_f6_universal_twoFree_frontier f hf0 hf1
  let hF7 := b07_f7_universal_onlyOdds_frontier f hf0 hf1
  ⟨hF6.1, hF6.2.1, ⟨hF6.2.2, fun z_0 h3 hfz hr hno2 => Nat.le_of_not_lt fun hlt =>
      (hF6.2.1 z_0 h3 (Nat.le_of_lt_succ hlt) hfz hr).elim fun _ hk => hno2 _ hk.1 hk.2.1 hk.2.2⟩,
    hF7.1, hF7.2, fun ho => hF6.2.2 fun k hk _ =>
      (b07_f8_stratified_zeroCut_witness f hf0 hf1).2.2 3 ho k hk⟩

/-- **Conditional `2`-Free Infinite-Tail Bridge (`F3 × F6 → InfiniteTwos`)**: any `F3` or `F4`/`F6`
`2`-free pre-cut certificate family for zeros `z_0 ≥ 14` yields `InfiniteTwos` (and hence
`InfinitePosEvens`) unconditionally, matching `F7`'s `z_0 ≥ 19 → InfinitePosEvens`. -/
theorem b07_f8_infiniteTwos_of_preCut_family_ge_14 :
    (∀ useTwoMUC st, (∀ z_0, 14 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
      ∃ d fl, 1 ≤ fl ∧ z_0 + fl ≤ 2 ^ d ∧ b07_f3_unifiedPreCutCheck (Nat.beq · 2) useTwoMUC d fl
        st z_0 = true) → InfiniteTwos) ∧
    (∀ st, (∀ z_0, 14 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
      ∃ d fl, 1 ≤ fl ∧ z_0 + 1 + fl ≤ 2 ^ d ∧ b07_f4_refuteTwoFreePreCut d st z_0 fl = true) →
      InfiniteTwos) ∧ (InfiniteTwos → InfinitePosEvens) := by {
  have hzero st N : ∃ z_0, 14 ≤ z_0 ∧ st + 2 ≤ z_0 ∧ N < z_0 - (st + 1) ∧
      vanEckNthTerm z_0 = 0 := by {
    rcases infinite_zeros_vanEck (max (N + 1 + (st + 1)) 14) with ⟨z_0, hgt, hz0⟩
    have hgeN := Nat.le_of_lt (Nat.lt_of_le_of_lt (le_max_left _ _) hgt)
    exact ⟨z_0, Nat.le_of_lt (Nat.lt_of_le_of_lt (le_max_right _ _) hgt),
      Nat.le_trans ((Nat.add_comm 1 (st + 1)).symm ▸
        Nat.add_le_add_right (Nat.le_add_left 1 N) (st + 1)) hgeN, Nat.le_sub_of_add_le hgeN, hz0⟩
  }
  refine ⟨fun u st h3 N => ?_, fun st h6 N => ?_, fun h2 N => (h2 N).imp fun _ ⟨hgt, heq⟩ =>
    ⟨hgt, heq.symm ▸ Nat.succ_pos 1, congrArg (· % 2) heq⟩⟩
  · rcases hzero st N with ⟨z_0, h14, hle, hN, hz0⟩
    rcases h3 z_0 h14 hle hz0 with ⟨d, fl, hfl1, hbnd, hcert⟩
    exact (b07_f8_unifiedPreCutCheck_sound_uncond (Nat.beq · 2) u vanEckNthTerm d fl st z_0 hle
      hfl1 hbnd rfl rfl hz0 (vanEckNthTerm_isVanEckFrom _) hcert).imp fun _ hk =>
      ⟨Nat.lt_of_lt_of_le hN hk.1, Nat.beq_eq.mp hk.2.2⟩
  · rcases hzero st N with ⟨z_0, h14, hle, hN, hz0⟩
    rcases h6 z_0 h14 hle hz0 with ⟨d, fl, hfl1, hbnd, hcert⟩
    exact (b07_f6_twoFreePreCut_sound_uncond vanEckNthTerm d st z_0 fl hle hfl1 hbnd rfl rfl hz0
      (vanEckNthTerm_isVanEckFrom _) hcert).imp fun _ hk => ⟨Nat.lt_of_lt_of_le hN hk.1, hk.2.2⟩
}

/-- **Apex Crown of Crystal B07 (`F6, F7 → F8`)**: unites universal `2`-free (`3 ≤ z_0 ≤ 13`) and
stratified `OnlyOdds` (`3 ≤ z_0 ≤ 18`) zero-cut frontiers, both lower pushes (`14 ≤ z_0`,
`19 ≤ z_0`), and both tail bridges (`z_0 ≥ 14 → InfiniteTwos`, `z_0 ≥ 19 → InfinitePosEvens`). -/
theorem b07_f8_crown_universal_zeroCuts (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    ((∀ z_0, 5 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f 4 →
        ∃ k, 4 ≤ k ∧ k ≤ 385 ∧ f k = 2) ∧
      (∀ z_0, 3 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f (min 4 (z_0 - 2)) →
        ∃ k, min 4 (z_0 - 2) ≤ k ∧ k ≤ 385 ∧ f k = 2)) ∧
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 18 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      ((z_0 ≤ 13 ∧ ∃ k, z_0 - 10 < k ∧ k ≤ 385 ∧ f k = 2) ∨ (14 ≤ z_0 ∧ z_0 ≤ 18)) ∧
      (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
      ¬ OnlyOddsAndZerosFrom f (z_0 - 10)) ∧
    (((∀ k, 4 ≤ k → k ≤ 385 → f k ≠ 2) → IsVanEckFrom f 4 →
        ∀ z_0, 5 ≤ z_0 → f z_0 = 0 → 14 ≤ z_0) ∧
      (∀ z_0, 3 ≤ z_0 → f z_0 = 0 → IsVanEckFrom f (min 4 (z_0 - 2)) →
        (∀ k, min 4 (z_0 - 2) ≤ k → k ≤ 385 → f k ≠ 2) → 14 ≤ z_0) ∧
      (∀ z_0, 3 ≤ z_0 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
        OnlyOddsAndZerosFrom f (z_0 - 10) → 19 ≤ z_0)) ∧
    ((∀ useTwoMUC st, (∀ z_0, 14 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
        ∃ d fl, 1 ≤ fl ∧ z_0 + fl ≤ 2 ^ d ∧ b07_f3_unifiedPreCutCheck (Nat.beq · 2) useTwoMUC d fl
          st z_0 = true) → InfiniteTwos) ∧
      (∀ st, (∀ z_0, 14 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
        ∃ d fl, 1 ≤ fl ∧ z_0 + 1 + fl ≤ 2 ^ d ∧ b07_f4_refuteTwoFreePreCut d st z_0 fl = true) →
        InfiniteTwos) ∧ (InfiniteTwos → InfinitePosEvens)) ∧
    ((∀ useTwoMUC st, (∀ z_0, 19 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
        ∃ d fl, 1 ≤ fl ∧ z_0 + fl ≤ 2 ^ d ∧ b07_f3_unifiedPreCutCheck
          (fun v => !Nat.beq v 0 && Nat.beq (v % 2) 0) useTwoMUC d fl st z_0 = true) →
        InfinitePosEvens) ∧
      (∀ st, 1 ≤ st → (∀ z_0, 19 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
        ∃ d fl, z_0 + 1 + fl ≤ 2 ^ d ∧ b07_f5_refuteOnlyOdds d st z_0 fl = true) →
        InfinitePosEvens)) :=
  let hD := b07_f8_dual_universal_zeroCut_frontier f hf0 hf1
  ⟨⟨hD.1, hD.2.1⟩, (b07_f8_stratified_zeroCut_witness f hf0 hf1).2.1,
    ⟨hD.2.2.1.1, hD.2.2.1.2, hD.2.2.2.2.1⟩, b07_f8_infiniteTwos_of_preCut_family_ge_14,
    ⟨fun u st => b07_f7_infinitePosEvens_of_zeroCut_family.1 u st 19,
      b07_f7_infinitePosEvens_of_zeroCut_family.2⟩⟩
