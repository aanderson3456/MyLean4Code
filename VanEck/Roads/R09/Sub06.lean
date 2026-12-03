/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 09.06: Multi-Horizon Layer-Cake Tail-Distribution Synthesis (`H = 1..5` Fiber Bounds).
-/
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R09Sub06

open Road09

/-- Window indices `m ∈ [A, A + L)` with `k < g (m + 1)`. -/
def winGt (g : ℕ → ℕ) (A L k : ℕ) : Finset ℕ :=
  (Finset.Ico A (A + L)).filter (fun m => k < g (m + 1))

/-- Window indices `m ∈ [A, A + L)` with `a < g (m + 1) ≤ b`. -/
def winBand (g : ℕ → ℕ) (A L a b : ℕ) : Finset ℕ :=
  (Finset.Ico A (A + L)).filter (fun m => a < g (m + 1) ∧ g (m + 1) ≤ b)

/-- Window indices `m ∈ [A, A + L)` with `g (m + 1) = v`. -/
def winEq (g : ℕ → ℕ) (A L v : ℕ) : Finset ℕ :=
  (Finset.Ico A (A + L)).filter (fun m => g (m + 1) = v)

/-- Difference-of-tails identity: `#{g > a} - #{g > b} = #{a < g ≤ b}` (`a ≤ b`). -/
lemma winGt_card_sub_eq_winBand_card (g : ℕ → ℕ) (A L a b : ℕ) (hab : a ≤ b) :
    (winGt g A L a).card = (winBand g A L a b).card + (winGt g A L b).card ∧
      (winGt g A L a).card - (winGt g A L b).card = (winBand g A L a b).card ∧
      (b = a + 1 → winBand g A L a b = winEq g A L b) := by {
  have hpart := Finset.card_filter_add_card_filter_not (fun m => g (m + 1) ≤ b) (s := winGt g A L a)
  have hband : (winGt g A L a).filter (fun m => g (m + 1) ≤ b) = winBand g A L a b :=
    (Finset.filter_filter _ _ _).trans (Finset.filter_congr (fun _ _ => by { omega }))
  have htail : (winGt g A L a).filter (fun m => ¬ g (m + 1) ≤ b) = winGt g A L b :=
    (Finset.filter_filter _ _ _).trans (Finset.filter_congr (fun _ _ => by { omega }))
  rw [hband, htail] at hpart
  exact ⟨hpart.symm, by { omega }, fun hb1 => Finset.filter_congr (fun _ _ => by { omega })⟩
}

/-- Splitting any zero-vanishing step sum on `[A, A + L)` into `(0, K]` and `(K, ∞)`. -/
lemma sum_ico_split_band_gt (g f : ℕ → ℕ) (A L K : ℕ) (hf0 : ∀ m, g (m + 1) = 0 → f m = 0) :
    ∑ m ∈ Finset.Ico A (A + L), f m =
      (∑ m ∈ winBand g A L 0 K, f m) + ∑ m ∈ winGt g A L K, f m := by {
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Ico A (A + L)) (fun m => K < g (m + 1)) f
  let Sle := (Finset.Ico A (A + L)).filter (fun m => ¬ K < g (m + 1))
  have h2 := Finset.sum_filter_add_sum_filter_not Sle (fun m => 0 < g (m + 1)) f
  have hb : Sle.filter (fun m => 0 < g (m + 1)) = winBand g A L 0 K :=
    (Finset.filter_filter _ _ _).trans (Finset.filter_congr (fun _ _ => by { omega }))
  have hz : ∑ m ∈ Sle.filter (fun m => ¬ 0 < g (m + 1)), f m = 0 :=
    Finset.sum_eq_zero (fun m hm => hf0 m (by {
      have hnp := (Finset.mem_filter.mp hm).2
      omega
    }))
  change ∑ m ∈ winGt g A L K, f m + ∑ m ∈ Sle, f m = ∑ m ∈ Finset.Ico A (A + L), f m at h1
  rw [hb, hz, Nat.add_zero] at h2
  omega
}

/-- **Universal Truncated Discrete Layer-Cake Identities**: `∑_{k < K} #{g > k} = ∑ min(g, K) =
∑_{0 < g ≤ K} g + K * #{g > K} ≤ ∑ g` and `∑ g = ∑_{0 < g ≤ K} g + ∑_{g > K} g`. -/
theorem discrete_layer_cake_window_identities (g : ℕ → ℕ) (A L K : ℕ) :
    ∑ k ∈ Finset.range K, (winGt g A L k).card = ∑ m ∈ Finset.Ico A (A + L), min (g (m + 1)) K ∧
      ∑ k ∈ Finset.range K, (winGt g A L k).card =
        (∑ m ∈ winBand g A L 0 K, g (m + 1)) + K * (winGt g A L K).card ∧
      ∑ k ∈ Finset.range K, (winGt g A L k).card ≤ ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ∧
      ∑ m ∈ Finset.Ico A (A + L), g (m + 1) =
        (∑ m ∈ winBand g A L 0 K, g (m + 1)) + ∑ m ∈ winGt g A L K, g (m + 1) := by {
  have hpt : ∀ x n, ∑ k ∈ Finset.range n, (if k < x then 1 else 0) = min x n := fun x n => by {
    induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs with hnx
      · omega
      · omega
  }
  have hmin : ∑ k ∈ Finset.range K, (winGt g A L k).card =
      ∑ m ∈ Finset.Ico A (A + L), min (g (m + 1)) K := by {
    simp_rw [winGt, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m _ => hpt (g (m + 1)) K)
  }
  have hsp_min := sum_ico_split_band_gt g (fun m => min (g (m + 1)) K) A L K
    (fun m hm => by { simp [hm] })
  have hb_eq : ∑ m ∈ winBand g A L 0 K, min (g (m + 1)) K = ∑ m ∈ winBand g A L 0 K, g (m + 1) :=
    Finset.sum_congr rfl (fun m hm => Nat.min_eq_left (Finset.mem_filter.mp hm).2.2)
  have ht_eq : ∑ m ∈ winGt g A L K, min (g (m + 1)) K = K * (winGt g A L K).card := by {
    have hc : ∑ m ∈ winGt g A L K, min (g (m + 1)) K = ∑ _m ∈ winGt g A L K, K :=
      Finset.sum_congr rfl (fun m hm => Nat.min_eq_right (Nat.le_of_lt (Finset.mem_filter.mp hm).2))
    rw [hc, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  }
  have hle := Finset.sum_le_sum (s := Finset.Ico A (A + L))
    (fun m _ => Nat.min_le_left (g (m + 1)) K)
  have hsp_g := sum_ico_split_band_gt g (fun m => g (m + 1)) A L K (fun _ hm => hm)
  dsimp only at hsp_min hsp_g
  rw [hb_eq, ht_eq] at hsp_min
  exact ⟨hmin, hmin.trans hsp_min, hmin.symm ▸ hle, hsp_g⟩
}

/-- Unconditional telescoping fiber & escape-complement identities across horizons `0..5`. -/
lemma window_telescoping_fiber_laws (g : ℕ → ℕ) (A L H : ℕ) :
    ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ H < g (m + 1))).card +
        (winBand g A L 0 H).card = L ∧
      (winEq g A L 0).card + (winGt g A L 0).card = L ∧
      (winBand g A L 2 5).card =
        (winEq g A L 3).card + (winEq g A L 4).card + (winEq g A L 5).card ∧
      ∑ m ∈ winBand g A L 0 5, g (m + 1) =
        (winEq g A L 1).card + 2 * (winEq g A L 2).card + 3 * (winEq g A L 3).card +
          4 * (winEq g A L 4).card + 5 * (winEq g A L 5).card := by {
  have hlen : (Finset.Ico A (A + L)).card = L := by { simp }
  have hesc := Finset.card_filter_add_card_filter_not
    (fun m => g (m + 1) = 0 ∨ H < g (m + 1)) (s := Finset.Ico A (A + L))
  have hesc_c : (Finset.Ico A (A + L)).filter (fun m => ¬ (g (m + 1) = 0 ∨ H < g (m + 1))) =
      winBand g A L 0 H := Finset.filter_congr (fun _ _ => by { omega })
  have hz := Finset.card_filter_add_card_filter_not
    (fun m => g (m + 1) = 0) (s := Finset.Ico A (A + L))
  have hz_c : (Finset.Ico A (A + L)).filter (fun m => ¬ g (m + 1) = 0) = winGt g A L 0 :=
    Finset.filter_congr (fun _ _ => by { omega })
  have t0 := winGt_card_sub_eq_winBand_card g A L 0 1 (by { omega })
  have t1 := winGt_card_sub_eq_winBand_card g A L 1 2 (by { omega })
  have t2 := winGt_card_sub_eq_winBand_card g A L 2 3 (by { omega })
  have t3 := winGt_card_sub_eq_winBand_card g A L 3 4 (by { omega })
  have t4 := winGt_card_sub_eq_winBand_card g A L 4 5 (by { omega })
  have t25 := (winGt_card_sub_eq_winBand_card g A L 2 5 (by { omega })).1
  have hlc5 := (discrete_layer_cake_window_identities g A L 5).2.1
  rw [t0.2.2 rfl] at t0
  rw [t1.2.2 rfl] at t1
  rw [t2.2.2 rfl] at t2
  rw [t3.2.2 rfl] at t3
  rw [t4.2.2 rfl] at t4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hlc5
  rw [hesc_c, hlen] at hesc
  rw [← winEq, hz_c, hlen] at hz
  exact ⟨hesc, hz, by { omega }, by { omega }⟩
}

/-- Partition laws on `2`-free windows (`∀ m ∈ Ico A (A + L), g (m + 1) ≠ 2`). -/
lemma two_free_window_partition_laws (g : ℕ → ℕ) (A L H : ℕ)
    (hno2 : ∀ m ∈ Finset.Ico A (A + L), g (m + 1) ≠ 2) :
    (winEq g A L 2).card = 0 ∧ winGt g A L 1 = winGt g A L 2 ∧
      ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card =
        (winEq g A L 0).card + (winEq g A L 1).card ∧
      ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) ≤ 1)).card + (winGt g A L 2).card = L ∧
      (2 ≤ H → (winBand g A L 0 H).card = (winEq g A L 1).card + (winBand g A L 2 H).card) ∧
      L = (winEq g A L 0).card + (winEq g A L 1).card + (winEq g A L 3).card +
        (winEq g A L 4).card + (winEq g A L 5).card + (winGt g A L 5).card := by {
  have hc2 : (winEq g A L 2).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun m hm => hno2 m hm))
  have hgt12 : winGt g A L 1 = winGt g A L 2 := Finset.filter_congr (fun m hm => by {
    have hne := hno2 m hm
    omega
  })
  have hle1_p := Finset.card_filter_add_card_filter_not
    (fun m => g (m + 1) ≤ 1) (s := Finset.Ico A (A + L))
  have hle1_c : (Finset.Ico A (A + L)).filter (fun m => ¬ g (m + 1) ≤ 1) = winGt g A L 1 :=
    Finset.filter_congr (fun _ _ => by { omega })
  have hlen : (Finset.Ico A (A + L)).card = L := by { simp }
  have wt := window_telescoping_fiber_laws g A L H
  have t0 := winGt_card_sub_eq_winBand_card g A L 0 1 (by { omega })
  have t0H := (winGt_card_sub_eq_winBand_card g A L 0 H (by { omega })).1
  have t25 := (winGt_card_sub_eq_winBand_card g A L 2 5 (by { omega })).1
  rw [t0.2.2 rfl, hgt12] at t0
  rw [hle1_c, hgt12, hlen] at hle1_p
  refine ⟨hc2, hgt12, by { omega }, hle1_p, fun h2H => ?_, by { omega }⟩
  have t2H := (winGt_card_sub_eq_winBand_card g A L 2 H h2H).1
  omega
}

/-- **Multi-Horizon (`H = 0..5`) Strict Tail & Layer-Cake Sum Bounds**: upgrades `α_gt2` to `7/11`
and proves `161 * ∑_{k < 6} #{g > k} + 3112 ≥ 479 * L` (`479 / 161 ≈ 2.9752`). -/
theorem multi_horizon_strict_tail_and_layer_cake_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    5 * L ≤ 7 * (winGt g A L 0).card + 12 ∧ 7 * L ≤ 11 * (winGt g A L 1).card + 34 ∧
      7 * L ≤ 11 * (winGt g A L 2).card + 34 ∧ 4 * L ≤ 11 * (winGt g A L 3).card + 29 ∧
      4 * L ≤ 11 * (winGt g A L 4).card + 48 ∧ 6 * L ≤ 23 * (winGt g A L 5).card + 102 ∧
      22 * L ≤ 11 * ((winGt g A L 1).card + (winGt g A L 2).card +
        (winGt g A L 3).card + (winGt g A L 4).card) + 145 ∧
      19 * L ≤ 7 * (∑ k ∈ Finset.range 5, (winGt g A L k).card) + 104 ∧
      479 * L ≤ 161 * (∑ k ∈ Finset.range 6, (winGt g A L k).card) + 3112 := by {
  have hgt := horizon_strict_gtH_escape_hierarchy g M_0 A L h_rec hA hno2 hno11 hpost
  have hmom := horizon_H5_moment_and_density_bounds g M_0 A L h_rec hA hno2 hno11 hpost
  have hp := two_free_window_partition_laws g A L 5 (fun m hm => by {
    have hmi := Finset.mem_Ico.mp hm
    exact hno2 (m + 1) (by { omega }) (by { omega })
  })
  have hz_sum := (window_telescoping_fiber_laws g A L 5).2.1
  change _ ∧ _ ∧ 11 * _ ≤ 4 * L + 34 ∧ 7 * (winEq g A L 0).card ≤ 2 * L + 12 ∧ _ at hmom
  change _ ∧ 4 * L ≤ 11 * (winGt g A L 3).card + 29 ∧
    4 * L ≤ 11 * (winGt g A L 4).card + 48 ∧ 6 * L ≤ 23 * (winGt g A L 5).card + 102 at hgt
  have hgt1_eq : (winGt g A L 1).card = (winGt g A L 2).card := congrArg Finset.card hp.2.1
  have hr5 : ∑ k ∈ Finset.range 5, (winGt g A L k).card = (winGt g A L 0).card +
      (winGt g A L 1).card + (winGt g A L 2).card + (winGt g A L 3).card +
      (winGt g A L 4).card := by {
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  }
  have hr6 : ∑ k ∈ Finset.range 6, (winGt g A L k).card =
      (∑ k ∈ Finset.range 5, (winGt g A L k).card) + (winGt g A L 5).card :=
    Finset.sum_range_succ _ 5
  exact ⟨by { omega }, by { omega }, by { omega }, hgt.2.1, hgt.2.2.1, hgt.2.2.2,
    by { omega }, by { omega }, by { omega }⟩
}

/-- **Joint Frequency Envelopes on Intermediate Layers `#{g = 3}`, `#{3, 4}`, & `#{3, 4, 5}`**:
couples `#{g > a} - #{g > b} = #{a < g ≤ b}` with `H = 3, 4, 5` escape & strict-tail bounds. -/
theorem intermediate_layer_joint_frequency_envelopes (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    (winEq g A L 3).card = (winGt g A L 2).card - (winGt g A L 3).card ∧
      (winBand g A L 2 5).card = (winGt g A L 2).card - (winGt g A L 5).card ∧
      7 * L ≤ 11 * ((winEq g A L 3).card + (winGt g A L 3).card) + 34 ∧
      15 * ((winEq g A L 1).card + (winEq g A L 3).card) ≤ 7 * L + 51 ∧
      11 * ((winEq g A L 0).card + (winEq g A L 1).card + (winEq g A L 3).card) ≤ 7 * L + 29 ∧
      11 * ((winEq g A L 0).card + (winEq g A L 1).card + (winBand g A L 2 4).card) ≤ 7 * L + 48 ∧
      7 * L ≤ 11 * ((winBand g A L 2 5).card + (winGt g A L 5).card) + 34 ∧
      27 * ((winEq g A L 1).card + (winBand g A L 2 5).card) ≤ 19 * L + 139 ∧
      23 * ((winEq g A L 0).card + (winEq g A L 1).card + (winBand g A L 2 5).card) ≤
        17 * L + 102 := by {
  have hesc := horizon_escape_density_hierarchy g M_0 A L h_rec hA hno2 hno11 hpost
  have hst := multi_horizon_strict_tail_and_layer_cake_bounds g M_0 A L h_rec hA hno2 hno11 hpost
  have hno2_w : ∀ m ∈ Finset.Ico A (A + L), g (m + 1) ≠ 2 := fun m hm => by {
    have hmi := Finset.mem_Ico.mp hm
    exact hno2 (m + 1) (by { omega }) (by { omega })
  }
  have hp3 := two_free_window_partition_laws g A L 3 hno2_w
  have hp5 := two_free_window_partition_laws g A L 5 hno2_w
  have wt3 := (window_telescoping_fiber_laws g A L 3).1
  have wt5 := (window_telescoping_fiber_laws g A L 5).1
  have t23 := winGt_card_sub_eq_winBand_card g A L 2 3 (by { omega })
  have t24 := (winGt_card_sub_eq_winBand_card g A L 2 4 (by { omega })).1
  have t25 := winGt_card_sub_eq_winBand_card g A L 2 5 (by { omega })
  have b03 := hp3.2.2.2.2.1 (by { omega })
  have b05 := hp5.2.2.2.2.1 (by { omega })
  have h23 : winBand g A L 2 3 = winEq g A L 3 := t23.2.2 rfl
  rw [h23] at t23 b03
  exact ⟨t23.2.1.symm, t25.2.1.symm, by { omega }, by { omega }, by { omega },
    by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- **Tail Sum `∑_{g > 5} g`, Mean-3 Deficit Law, & Positive Fraction of Return-Forest Span**:
`23 * ∑_{g > 5} g + 612 ≥ 36 * L` and `∑_{g > 5} g` carries `≥ 972 / 3157` (`> 30.78%`) of total
window gap sum and return-forest span. -/
theorem tail_gt5_sum_and_forest_span_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    27 * (∑ m ∈ winBand g A L 0 5, g (m + 1)) ≤ 95 * L + 695 ∧
      36 * L ≤ 23 * (∑ m ∈ winGt g A L 5, g (m + 1)) + 612 ∧
      3 * (winEq g A L 0).card + 2 * (winEq g A L 1).card + 3 * (winGt g A L 5).card ≤
        (winEq g A L 4).card + 2 * (winEq g A L 5).card + (∑ m ∈ winGt g A L 5, g (m + 1)) + 12 ∧
      972 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) ≤
        3157 * (∑ m ∈ winGt g A L 5, g (m + 1)) + 83160 ∧
      972 * (∑ p ∈ fromLastIdx g A (A + L), p) ≤
        3157 * (∑ m ∈ winGt g A L 5, g (m + 1)) +
          972 * (∑ m ∈ fromZeroIdx g A (A + L), m +
            ∑ p ∈ fromPreAnchorIdx g A (A + L), p) + 83160 := by {
  have hmean := (horizon_H5_moment_and_density_bounds g M_0 A L h_rec hA hno2 hno11 hpost).1
  have hgt5 := (horizon_strict_gtH_escape_hierarchy g M_0 A L h_rec hA hno2 hno11 hpost).2.2.2
  have henv := intermediate_layer_joint_frequency_envelopes g M_0 A L h_rec hA hno2 hno11 hpost
  have wt := window_telescoping_fiber_laws g A L 5
  have hp := two_free_window_partition_laws g A L 5 (fun m hm => by {
    have hmi := Finset.mem_Ico.mp hm
    exact hno2 (m + 1) (by { omega }) (by { omega })
  })
  have hsplit := (discrete_layer_cake_window_identities g A L 5).2.2.2
  have hfor := isVanEckFrom_sum_succ_eq g M_0 A (A + L) h_rec hA
  have h6 : 6 * (winGt g A L 5).card ≤ ∑ m ∈ winGt g A L 5, g (m + 1) := by {
    have hc := Finset.sum_le_sum (s := winGt g A L 5) (fun m hm =>
      Nat.succ_le_of_lt (Finset.mem_filter.mp hm).2)
    rwa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hc
  }
  change 6 * L ≤ 23 * (winGt g A L 5).card + 102 at hgt5
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- **Unconditional Specialization to Every `2`-Free Window of `vanEckNthTerm` (`66 ≤ A`)**:
synthesizes multi-horizon layer-cake bounds, intermediate fiber envelopes on `#{g = 3}` and
`#{g ∈ {3, 4, 5}}`, and the `972 / 3157` tail-sum share of return-forest span. -/
theorem vanEck_two_free_layer_cake_tail_synthesis (A L : ℕ) (hA : 66 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) :
    7 * L ≤ 11 * (winGt vanEckNthTerm A L 2).card + 34 ∧
      479 * L ≤ 161 * (∑ k ∈ Finset.range 6, (winGt vanEckNthTerm A L k).card) + 3112 ∧
      15 * ((winEq vanEckNthTerm A L 1).card + (winEq vanEckNthTerm A L 3).card) ≤ 7 * L + 51 ∧
      11 * ((winEq vanEckNthTerm A L 0).card + (winEq vanEckNthTerm A L 1).card +
        (winEq vanEckNthTerm A L 3).card) ≤ 7 * L + 29 ∧
      7 * L ≤ 11 * ((winBand vanEckNthTerm A L 2 5).card + (winGt vanEckNthTerm A L 5).card) + 34 ∧
      27 * ((winEq vanEckNthTerm A L 1).card + (winBand vanEckNthTerm A L 2 5).card) ≤
        19 * L + 139 ∧
      23 * ((winEq vanEckNthTerm A L 0).card + (winEq vanEckNthTerm A L 1).card +
        (winBand vanEckNthTerm A L 2 5).card) ≤ 17 * L + 102 ∧
      36 * L ≤ 23 * (∑ m ∈ winGt vanEckNthTerm A L 5, vanEckNthTerm (m + 1)) + 612 ∧
      972 * (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) ≤
        3157 * (∑ m ∈ winGt vanEckNthTerm A L 5, vanEckNthTerm (m + 1)) + 83160 ∧
      972 * (∑ p ∈ fromLastIdx vanEckNthTerm A (A + L), p) ≤
        3157 * (∑ m ∈ winGt vanEckNthTerm A L 5, vanEckNthTerm (m + 1)) +
          972 * (∑ m ∈ fromZeroIdx vanEckNthTerm A (A + L), m +
            ∑ p ∈ fromPreAnchorIdx vanEckNthTerm A (A + L), p) + 83160 := by {
  have hno11 : ∀ j, A ≤ j → j < A + L → ¬ (vanEckNthTerm j = 1 ∧ vanEckNthTerm (j + 1) = 1) :=
    fun j _ _ => vanEck_no_consecutive_ones j
  have hpost : ∀ t < L, vanEckNthTerm (A + t) ≤ 5 → vanEckNthTerm (A + t + 1) ≠ 0 :=
    fun t _ hle => vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega }) (by { omega })
  have hst := multi_horizon_strict_tail_and_layer_cake_bounds vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 hno11 hpost
  have henv := intermediate_layer_joint_frequency_envelopes vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 hno11 hpost
  have htail := tail_gt5_sum_and_forest_span_bounds vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 hno11 hpost
  exact ⟨hst.2.2.1, hst.2.2.2.2.2.2.2.2, henv.2.2.2.1, henv.2.2.2.2.1,
    henv.2.2.2.2.2.2.1, henv.2.2.2.2.2.2.2.1, henv.2.2.2.2.2.2.2.2,
    htail.2.1, htail.2.2.2.1, htail.2.2.2.2⟩
}

end R09Sub06
