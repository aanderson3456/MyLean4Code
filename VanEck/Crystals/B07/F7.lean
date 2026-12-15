import Crystals.B07.F3
import Crystals.B07.F4
import Crystals.B07.F5

/-! # Crystal B07 / Facet F7 — Kernel-Certified `OnlyOddsAndZeros` Frontier (`z_0 = 18`) -/

/-- Splits a `List.all` check over `List.range b` at threshold `a` into two bounded shards. -/
lemma b07_f7_list_all_range_split (p : ℕ → Bool) (a b : ℕ) (h1 : (List.range a).all p = true)
    (h2 : (List.range b).all (fun i => if Nat.ble a i then p i else true) = true) :
    (List.range b).all p = true :=
  List.all_eq_true.mpr fun i hi => by {
    by_cases hlt : i < a
    · exact List.all_eq_true.mp h1 i (List.mem_range.mpr hlt)
    · have h := List.all_eq_true.mp h2 i hi
      rwa [Nat.ble_eq.mpr (Nat.le_of_not_lt hlt), if_pos rfl] at h
  }

/-- Sharded kernel certificate for `b07_f5_refuteOnlyOdds 6 9 18 14 = true` (`W = 10, M = 8`). -/
lemma b07_f7_refuteOnlyOdds_18_cert : b07_f5_refuteOnlyOdds 6 9 18 14 = true := by {
  refine b07_f7_list_all_range_split _ 10 18 (by { decide +kernel }) ?_
  have h2 : ((List.range 18).all fun zp =>
      if Nat.ble 10 zp && Nat.ble 1 zp && Nat.beq ((18 - zp) % 2) 1 then
        b07_f5_unwindOnlyOdds 6 18 14 9 18 zp [(18, 0), (zp, 0), (1, 0), (0, 0)]
          [(zp + 1, 18, 0)] [] else true) = true := by { decide +kernel }
  refine List.all_eq_true.mpr fun zp hzp => ?_
  have h := List.all_eq_true.mp h2 zp hzp
  cases h10 : Nat.ble 10 zp with
  | false => rfl
  | true =>
    rw [h10, Bool.true_and] at h
    exact h
}

/-- **Universal `OnlyOddsAndZeros` Zero Cut at `z_0 = 18`** (`W = 10`, `M = 8`, breaks `F5`). -/
theorem b07_f7_universal_onlyOdds_z0_eq_18 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf18 : f 18 = 0) (h_rec : IsVanEckFrom f 8) :
    (∃ k, 8 < k ∧ k ≤ 33 ∧ 0 < f k ∧ f k % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 8 :=
  b07_f5_onlyOddsPreCut_sound f 6 9 18 14 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf18 h_rec b07_f7_refuteOnlyOdds_18_cert

/-- **Unified `OnlyOddsAndZeros` Frontier (`3 ≤ z_0 ≤ 18` at `W = 10`)**: unites `R07Sub01`
(`3 ≤ z_0 ≤ 15`), `F5` (`z_0 = 16, 17`), and `F7` (`z_0 = 18`), pushing valid zeros to `19`. -/
theorem b07_f7_universal_onlyOdds_frontier (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 18 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
        ¬ OnlyOddsAndZerosFrom f (z_0 - 10)) ∧
    (∀ z_0, 3 ≤ z_0 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      OnlyOddsAndZerosFrom f (z_0 - 10) → 19 ≤ z_0) := by {
  have h18 : ∀ z_0, 3 ≤ z_0 → z_0 ≤ 18 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
      (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
        ¬ OnlyOddsAndZerosFrom f (z_0 - 10) := fun z_0 hge hle hfz hr => by {
    rcases Nat.eq_or_lt_of_le hle with rfl | h17
    · exact (b07_f7_universal_onlyOdds_z0_eq_18 f hf0 hf1 hfz hr).imp_left fun ⟨r, h1, h2, p, e⟩ =>
        ⟨r, h1, Nat.le_trans h2 (by { decide }), p, e⟩
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h17) with rfl | h16
      · exact (b07_f5_universal_onlyOdds_z0_eq_17 f hf0 hf1 hfz hr).imp_left
          fun ⟨r, h1, h2, p, e⟩ => ⟨r, h1, Nat.le_trans h2 (by { decide }), p, e⟩
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h16) with rfl | h15
        · exact (b07_f5_universal_onlyOdds_z0_eq_16 f hf0 hf1 hfz hr).imp_left
            fun ⟨r, h1, h2, p, e⟩ => ⟨r, h1, Nat.le_trans h2 (by { decide }), p, e⟩
        · have ⟨⟨r, h1, h2, p, e⟩, _⟩ := R07Sub01.only_odds_zero_cut_refuted_le_fifteen f z_0 hge
            (Nat.le_of_lt_succ h15) hf0 hf1 hfz
            (fun n hn => hr n (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_succ 9) z_0) hn))
          have hr' := Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_succ 9) z_0) h1
          exact ⟨⟨r, hr', h2, p, e⟩, fun ho => (ho r hr').elim (Nat.ne_of_gt p) fun h =>
            Nat.noConfusion (e.symm.trans h)⟩ }
  exact ⟨h18, fun z_0 hge hfz hr ho => Nat.le_of_not_lt fun hlt =>
    (h18 z_0 hge (Nat.le_of_lt_succ hlt) hfz hr).2 ho⟩
}

/-- **Conditional `[C1]` Bridge (`F3 × F5 → InfinitePosEvens`)**: either a uniform `F3` even
pre-cut family or a uniform `F5` family for zeros `z_0 ≥ 19` implies `InfinitePosEvens`. -/
theorem b07_f7_infinitePosEvens_of_zeroCut_family :
    (∀ useTwoMUC st Z_0, (∀ z_0, Z_0 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
      ∃ d fl, 1 ≤ fl ∧ z_0 + fl ≤ 2 ^ d ∧ b07_f3_unifiedPreCutCheck
        (fun v => !Nat.beq v 0 && Nat.beq (v % 2) 0) useTwoMUC d fl st z_0 = true) →
      InfinitePosEvens) ∧
    (∀ st, 1 ≤ st → (∀ z_0, 19 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
      ∃ d fl, z_0 + 1 + fl ≤ 2 ^ d ∧ b07_f5_refuteOnlyOdds d st z_0 fl = true) →
      InfinitePosEvens) := by {
  refine ⟨fun u st Z_0 h3 N => (b07_f3_infinite_bad_of_preCut_family
    (fun v => !Nat.beq v 0 && Nat.beq (v % 2) 0) u st Z_0 h3 N).imp fun k ⟨hgt, hb⟩ =>
      let ⟨h0, he⟩ := (Bool.and_eq_true _ _).mp hb
      ⟨hgt, Nat.pos_of_ne_zero fun hz =>
        Bool.noConfusion ((Nat.beq_eq.mpr hz ▸ h0 : (!true) = true)), Nat.beq_eq.mp he⟩,
    fun st hst h5 N => ?_⟩
  rcases infinite_zeros_vanEck (max (N + (st + 1)) 19) with ⟨z_0, hgt, hz0⟩
  have hgtN := Nat.lt_of_le_of_lt (le_max_left _ _) hgt
  have h19 := Nat.le_of_lt (Nat.lt_of_le_of_lt (le_max_right _ _) hgt)
  have hle : st + 2 ≤ z_0 := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (st + 1) N) 1) hgtN
  rcases h5 z_0 h19 hle hz0 with ⟨d, fl, hbnd, hcert⟩
  rcases (b07_f5_onlyOddsPreCut_sound vanEckNthTerm d st z_0 fl hst hle hbnd rfl rfl hz0
    (vanEckNthTerm_isVanEckFrom _) hcert).1 with ⟨k, hk1, _, hp, he⟩
  exact ⟨k, Nat.lt_of_le_of_lt (Nat.le_sub_of_add_le (Nat.le_of_lt hgtN)) hk1, hp, he⟩
}

/-- **Dual Zero-Cut Comparison Hub (`F3 × F4 × F5 × F7`)**: unites `F3` general `bad` soundness &
infinite-tail bridge, `F4` `2`-free cuts (`z_0 = 9, 10`) & soundness, `F5` `OnlyOdds` cuts
(`z_0 = 16, 17`) & soundness, and `F7` `OnlyOdds` `z_0 = 18` cut, `3 ≤ z_0 ≤ 18` frontier & `[C1]`
bridge. -/
theorem b07_f7_dual_zeroCut_comparison_hub (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∀ bad u d fl st z_0, st + 2 ≤ z_0 → 1 ≤ fl → z_0 + fl ≤ 2 ^ d → f z_0 = 0 →
      IsVanEckFrom f (z_0 - (st + 1)) →
      (∀ j, z_0 ≤ j → j < z_0 + fl → ¬ (f j = 1 ∧ f (j + 1) = 1)) →
      b07_f3_unifiedPreCutCheck bad u d fl st z_0 = true →
      ∃ k, z_0 - (st + 1) ≤ k ∧ k ≤ z_0 + fl ∧ bad (f k) = true) ∧
    (∀ d st z fl, st + 2 ≤ z → 1 ≤ fl → z + 1 + fl ≤ 2 ^ d → f z = 0 →
      IsVanEckFrom f (z - (st + 1)) →
      (∀ j, z - (st + 1) ≤ j → j < z + 1 + fl → ¬ (f j = 1 ∧ f (j + 1) = 1)) →
      b07_f4_refuteTwoFreePreCut d st z fl = true →
      ∃ k, z - (st + 1) ≤ k ∧ k ≤ z + 1 + fl ∧ f k = 2) ∧
    (IsVanEckFrom f 4 →
      (f 9 = 0 → (∀ j, 4 ≤ j → j < 75 → ¬ (f j = 1 ∧ f (j + 1) = 1)) →
        ∃ k, 4 ≤ k ∧ k ≤ 75 ∧ f k = 2) ∧
      (f 10 = 0 → (∀ j, 4 ≤ j → j < 192 → ¬ (f j = 1 ∧ f (j + 1) = 1)) →
        ∃ k, 4 ≤ k ∧ k ≤ 192 ∧ f k = 2)) ∧
    ((f 16 = 0 → IsVanEckFrom f 6 →
        (∃ k, 6 < k ∧ k ≤ 22 ∧ 0 < f k ∧ f k % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 6) ∧
      (f 17 = 0 → IsVanEckFrom f 7 →
        (∃ k, 7 < k ∧ k ≤ 26 ∧ 0 < f k ∧ f k % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 7) ∧
      (f 18 = 0 → IsVanEckFrom f 8 →
        (∃ k, 8 < k ∧ k ≤ 33 ∧ 0 < f k ∧ f k % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 8)) ∧
    ((∀ z_0, 3 ≤ z_0 → z_0 ≤ 18 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
        (∃ r, z_0 - 10 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
          ¬ OnlyOddsAndZerosFrom f (z_0 - 10)) ∧
      (∀ z_0, 3 ≤ z_0 → f z_0 = 0 → IsVanEckFrom f (z_0 - 10) →
        OnlyOddsAndZerosFrom f (z_0 - 10) → 19 ≤ z_0)) ∧
    (∀ st, 1 ≤ st → (∀ z_0, 19 ≤ z_0 → st + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 →
      ∃ d fl, z_0 + 1 + fl ≤ 2 ^ d ∧ b07_f5_refuteOnlyOdds d st z_0 fl = true) →
      InfinitePosEvens) :=
  ⟨fun bad u d fl st z h1 h2 h3 hz hr hn hc =>
      b07_f3_unifiedPreCutCheck_sound bad u f d fl st z h1 h2 h3 hf0 hf1 hz hr hn hc,
    fun d st z fl h1 h2 h3 hz hr hn hc =>
      b07_f4_twoFreePreCut_sound f d st z fl h1 h2 h3 hf0 hf1 hz hr hn hc,
    fun hr => ⟨fun hz hn => b07_f4_universal_twoFree_z0_eq_9 f hf0 hf1 hz hr hn,
      fun hz hn => b07_f4_universal_twoFree_z0_eq_10 f hf0 hf1 hz hr hn⟩,
    ⟨b07_f5_universal_onlyOdds_z0_eq_16 f hf0 hf1,
      b07_f5_universal_onlyOdds_z0_eq_17 f hf0 hf1,
      b07_f7_universal_onlyOdds_z0_eq_18 f hf0 hf1⟩,
    b07_f7_universal_onlyOdds_frontier f hf0 hf1,
    b07_f7_infinitePosEvens_of_zeroCut_family.2⟩
