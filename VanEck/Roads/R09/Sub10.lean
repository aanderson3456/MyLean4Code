/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 09.10 — Multi-Horizon Escape-Depletion & Distinct-Large-Symbol Lower Bounds
Toward `InfiniteTwos`.
-/
import Roads.Road09_SymbolicAutomataAndEntropy
import Roads.Road08_DormancyAndGrowthJump

namespace R09Sub10

open Road09

/-!
## Section 1: Per-Symbol `2`-Free Cooldown Law for Symbols `v ≥ 5` (`3 * (#Occ_v - 1) ≤ L + 2`)
-/

/-- Consecutive occurrences `p < q` of a fixed symbol `v` in `g`. -/
def IsConsecVal (g : ℕ → ℕ) (v p q : ℕ) : Prop :=
  p < q ∧ g p = v ∧ g q = v ∧ ∀ k, p < k → k < q → g k ≠ v

/-- Occurrence fiber of symbol `v` inside `[B, E)`. -/
def occFiberIco (g : ℕ → ℕ) (B E v : ℕ) : Finset ℕ :=
  (Finset.Ico B E).filter (fun n => g n = v)

lemma large_symbol_gaps_no_init1_bound (m : ℕ) :
    ∀ d : ℕ → ℕ, (∀ r < m, d r = 1 ∨ 3 ≤ d r) →
      (∀ r, r + 1 < m → d (r + 1) = 1 → 5 ≤ d r) →
      (0 < m → d 0 ≠ 1) → 3 * m ≤ ∑ r ∈ Finset.range m, d r := by {
  refine Nat.strong_induction_on m (fun m ih d hge hstut hd0 => ?_)
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · by_cases hm1 : m = 1
    · subst hm1
      have h0 := hge 0 (by { omega })
      have hn1 := hd0 (by { omega })
      rw [Finset.sum_range_one]
      omega
    · have h0_ge3 : 3 ≤ d 0 := by {
        rcases hge 0 (by { omega }) with h1 | h3
        · exact False.elim (hd0 (by { omega }) h1)
        · exact h3
      }
      by_cases hd1 : d 1 = 1
      · have h0_ge5 : 5 ≤ d 0 := hstut 0 (by { omega }) hd1
        have hd2_ne1 : 0 < m - 2 → d (2 + 0) ≠ 1 := fun _ h2 => by {
          have h1_ge5 := hstut 1 (by { omega }) h2
          omega
        }
        have htail := ih (m - 2) (by { omega }) (fun r => d (2 + r))
          (fun r hr => hge (2 + r) (by { omega }))
          (fun r hr h1 => hstut (2 + r) (by { omega })
            ((by { omega } : 2 + (r + 1) = 2 + r + 1) ▸ h1)) hd2_ne1
        dsimp only at htail
        have hsplit := sum_range_split_head d 2 (m - 2)
        rw [(by { omega } : 2 + (m - 2) = m), Finset.sum_range_succ, Finset.sum_range_one] at hsplit
        omega
      · have htail := ih (m - 1) (by { omega }) (fun r => d (1 + r))
          (fun r hr => hge (1 + r) (by { omega }))
          (fun r hr h1 => hstut (1 + r) (by { omega })
            ((by { omega } : 1 + (r + 1) = 1 + r + 1) ▸ h1)) (fun _ => hd1)
        dsimp only at htail
        have hsplit := sum_range_split_head d 1 (m - 1)
        rw [(by { omega } : 1 + (m - 1) = m), Finset.sum_range_one] at hsplit
        omega
}

lemma consec_val_gap_props (g : ℕ → ℕ) (M_0 v K : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (hv : 5 ≤ v) (hM : M_0 ≤ q 0)
    (hchain : ∀ r < K, IsConsecVal g v (q r) (q (r + 1)))
    (hno2 : ∀ j, q 0 + 1 ≤ j → j ≤ q K + 1 → g j ≠ 2) :
    (∀ r < K, q (r + 1) - q r = 1 ∨ 3 ≤ q (r + 1) - q r) ∧
      ∀ r, r + 1 < K → q (r + 2) - q (r + 1) = 1 → 5 ≤ q (r + 1) - q r := by {
  rcases chain_strict_mono_bounds K q (fun r hr => (hchain r hr).1) with ⟨hq0_le, hqK_ge⟩
  have hem : ∀ r < K, g (q (r + 1) + 1) = q (r + 1) - q r := fun r hr => by {
    have hc := hchain r hr
    have hlt := hc.1
    have h0 := hq0_le r (by { omega })
    exact isVanEckFrom_eq_gap_of_consec g M_0 (q r) (q (r + 1)) h_rec (by { omega }) hlt
      (hc.2.1.trans hc.2.2.1.symm) (fun k hk1 hk2 hkeq => hc.2.2.2 k hk1 hk2 (hkeq.trans hc.2.2.1))
  }
  refine ⟨fun r hr => ?_, fun r hr h1 => ?_⟩
  · have hlt := (hchain r hr).1
    have h0 := hq0_le r (by { omega })
    have hK := hqK_ge (r + 1) (by { omega })
    have hne2 : q (r + 1) - q r ≠ 2 := fun h2 =>
      hno2 (q (r + 1) + 1) (by { omega }) (by { omega }) ((hem r hr).trans h2)
    omega
  · have hc0 := hchain r (by { omega })
    have hc1 := hchain (r + 1) hr
    have hq2_eq : q (r + 2) = q (r + 1) + 1 := by { omega }
    have hgv : g (q (r + 1) + 1) = v := hq2_eq ▸ hc1.2.2.1
    have hdr : q (r + 1) - q r = v := (hem r (by { omega })).symm.trans hgv
    omega
}

lemma consec_val_span_ge_three_mul_sub_two (g : ℕ → ℕ) (M_0 v K : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (hv : 5 ≤ v) (hM : M_0 ≤ q 0)
    (hchain : ∀ r < K, IsConsecVal g v (q r) (q (r + 1)))
    (hno2 : ∀ j, q 0 + 1 ≤ j → j ≤ q K + 1 → g j ≠ 2) :
    3 * K ≤ (q K - q 0) + 2 := by {
  rcases consec_val_gap_props g M_0 v K q h_rec hv hM hchain hno2 with ⟨hge, hstut⟩
  have htel := chain_diff_telescope q K (fun r hr => Nat.le_of_lt (hchain r hr).1)
  have hbnd : 3 * K ≤ (∑ r ∈ Finset.range K, (q (r + 1) - q r)) + 2 := by {
    cases K with
    | zero => simp
    | succ n =>
      by_cases hd0 : q (0 + 1) - q 0 = 1
      · have hd1 : 0 < n → q (1 + 0 + 1) - q (1 + 0) ≠ 1 := fun hn h1 => by {
          have h5 := hstut 0 (by { omega }) h1
          omega
        }
        have hsub := large_symbol_gaps_no_init1_bound n (fun r => q (1 + r + 1) - q (1 + r))
          (fun r hr => hge (1 + r) (by { omega }))
          (fun r hr h1 => by {
            dsimp only at h1 ⊢
            have ha2 : 1 + (r + 1) + 1 = 1 + r + 2 := by { omega }
            have ha1 : 1 + (r + 1) = 1 + r + 1 := by { omega }
            rw [ha2, ha1] at h1
            exact hstut (1 + r) (by { omega }) h1
          }) hd1
        dsimp only at hsub
        have hsplit := sum_range_split_head (fun r => q (r + 1) - q r) 1 n
        have hn1 : 1 + n = n + 1 := by { omega }
        rw [hn1, Finset.sum_range_one] at hsplit
        omega
      · have hsub := large_symbol_gaps_no_init1_bound (n + 1)
          (fun r => q (r + 1) - q r) hge hstut (fun _ => hd0)
        dsimp only at hsub
        omega
  }
  rwa [htel] at hbnd
}

lemma occFiberIco_order_chain (g : ℕ → ℕ) (B E v : ℕ)
    (hpos : 0 < (occFiberIco g B E v).card) :
    ∃ q : ℕ → ℕ, B ≤ q 0 ∧ q ((occFiberIco g B E v).card - 1) < E ∧
      ∀ r < (occFiberIco g B E v).card - 1, IsConsecVal g v (q r) (q (r + 1)) := by {
  set S := occFiberIco g B E v
  set e := S.orderEmbOfFin rfl
  have hmem : ∀ i : Fin S.card, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  let q : ℕ → ℕ := fun r => if hr : r < S.card then e ⟨r, hr⟩ else 0
  have himg : Finset.univ.image e = S := by {
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hmem j
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  }
  have hlast_lt : S.card - 1 < S.card := by { omega }
  refine ⟨q, ?_, ?_, fun r hr => ?_⟩
  · dsimp only [q]
    rw [dif_pos hpos]
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem ⟨0, hpos⟩)).1).1
  · dsimp only [q]
    rw [dif_pos hlast_lt]
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem ⟨S.card - 1, hlast_lt⟩)).1).2
  · have hr0 : r < S.card := by { omega }
    have hr1 : r + 1 < S.card := by { omega }
    dsimp only [q]
    rw [dif_pos hr0, dif_pos hr1]
    have h0 := Finset.mem_filter.mp (hmem ⟨r, hr0⟩)
    have h1 := Finset.mem_filter.mp (hmem ⟨r + 1, hr1⟩)
    refine ⟨e.strictMono (Nat.lt_succ_self r), h0.2, h1.2, fun k hk1 hk2 hkv => ?_⟩
    have hb0 := (Finset.mem_Ico.mp h0.1).1
    have hb1 := (Finset.mem_Ico.mp h1.1).2
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hkv⟩
    rcases Finset.mem_image.mp (himg ▸ hkS) with ⟨j, _, rfl⟩
    have hj1 : r < j.val := e.lt_iff_lt.mp hk1
    have hj2 : j.val < r + 1 := e.lt_iff_lt.mp hk2
    omega
}

/-- **Per-Symbol `2`-Free Cooldown Theorem (`v ≥ 5`)**:
along any `2`-free `IsVanEckFrom g M_0` segment (`M_0 ≤ A`), every symbol `v ≥ 5` (sharp threshold,
as `v = 4` hits `2/5`) obeys `3 * (#Occ_v - 1) ≤ L + 2` on `[A, A + L + 1)` and
`3 * (#Occ_v - 1) ≤ L + 1` (`3 * #Occ_v ≤ L + 4`) on `[A + 1, A + L + 1)`. -/
theorem isVanEckFrom_large_symbol_occ_cooldown (g : ℕ → ℕ) (M_0 A L v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hv : 5 ≤ v)
    (hno2 : ∀ j, A + 1 ≤ j → j ≤ A + L + 1 → g j ≠ 2) :
    3 * ((occFiberIco g A (A + L + 1) v).card - 1) ≤ L + 2 ∧
      3 * ((occFiberIco g (A + 1) (A + L + 1) v).card - 1) ≤ L + 1 ∧
      3 * (occFiberIco g (A + 1) (A + L + 1) v).card ≤ L + 4 := by {
  have hfull : 3 * ((occFiberIco g A (A + L + 1) v).card - 1) ≤ L + 2 := by {
    by_cases hpos : 0 < (occFiberIco g A (A + L + 1) v).card
    · rcases occFiberIco_order_chain g A (A + L + 1) v hpos with ⟨q, hq0, hqK, hch⟩
      have hsp := consec_val_span_ge_three_mul_sub_two g M_0 v
        ((occFiberIco g A (A + L + 1) v).card - 1) q h_rec hv (by { omega }) hch
        (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      omega
    · omega
  }
  have hshift : 3 * ((occFiberIco g (A + 1) (A + L + 1) v).card - 1) ≤ L + 1 ∧
      3 * (occFiberIco g (A + 1) (A + L + 1) v).card ≤ L + 4 := by {
    by_cases hpos : 0 < (occFiberIco g (A + 1) (A + L + 1) v).card
    · rcases occFiberIco_order_chain g (A + 1) (A + L + 1) v hpos with ⟨q, hq0, hqK, hch⟩
      have hsp := consec_val_span_ge_three_mul_sub_two g M_0 v
        ((occFiberIco g (A + 1) (A + L + 1) v).card - 1) q h_rec hv (by { omega }) hch
        (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      exact ⟨by { omega }, by { omega }⟩
    · exact ⟨by { omega }, by { omega }⟩
  }
  exact ⟨hfull, hshift⟩
}

/-!
## Section 2: `H = 5` Escape-Density vs. Large-Symbol Palette, Multiplicity & Generators
-/

/-- Distinct large symbols `v > 5` emitted on `[A + 1, A + L + 1)`. -/
def largePalette (g : ℕ → ℕ) (A L : ℕ) : Finset ℕ :=
  ((Finset.Ico (A + 1) (A + L + 1)).image g).filter (fun v => 5 < v)

/-- Distinct generator symbols `u = g m` triggering `> 5` return gaps on `[A, A + L)`. -/
def gtFiveGenPalette (g : ℕ → ℕ) (A L : ℕ) : Finset ℕ :=
  ((Finset.Ico A (A + L)).filter (fun m => 5 < g (m + 1))).image g

lemma gtFive_escape_eq_sum_largePalette (g : ℕ → ℕ) (A L : ℕ) :
    ((Finset.Ico A (A + L)).filter (fun m => 5 < g (m + 1))).card =
      ∑ v ∈ largePalette g A L, (occFiberIco g (A + 1) (A + L + 1) v).card := by {
  let E1 := (Finset.Ico (A + 1) (A + L + 1)).filter (fun n => 5 < g n)
  have hbij : ((Finset.Ico A (A + L)).filter (fun m => 5 < g (m + 1))).card = E1.card := by {
    refine Finset.card_nbij (fun m => m + 1) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmi, hgt⟩
      have hi := Finset.mem_Ico.mp hmi
      change m + 1 ∈ E1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hgt⟩
    · intro m1 _ m2 _ heq
      change m1 + 1 = m2 + 1 at heq
      omega
    · intro n hn
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hni, hgt⟩
      have hi := Finset.mem_Ico.mp hni
      have hadd : n - 1 + 1 = n := by { omega }
      refine ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hadd.symm ▸ hgt⟩), hadd⟩
  }
  have hmaps : ∀ n ∈ E1, g n ∈ largePalette g A L := fun n hn => by {
    rcases Finset.mem_filter.mp hn with ⟨hni, hgt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hni, hgt⟩
  }
  have hfib := Finset.card_eq_sum_card_fiberwise (f := g) (s := E1) (t := largePalette g A L) hmaps
  rw [hbij, hfib]
  refine Finset.sum_congr rfl (fun v hv => congrArg Finset.card ?_)
  have hv5 : 5 < v := (Finset.mem_filter.mp hv).2
  ext n
  simp only [E1, occFiberIco, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hv5⟩, h.2⟩⟩
}

/-- **Large-Symbol Palette Size vs. Multiplicity & Cooldown Tradeoff (`H = 5`)**:
couples Road 09's `6 * L ≤ 23 * #{g(m+1) > 5} + 102` with `3 * #Occ_v ≤ L + 4` (`v > 5`),
yielding linear distinct-large-symbol growth under bounded multiplicity, forced `> 5` emission for
`L ≥ 18`, and high-multiplicity pigeonhole concentration under `O(1)` large symbols. -/
theorem large_palette_multiplicity_and_cooldown_tradeoff (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    (∀ k, (∀ v ∈ largePalette g A L, (occFiberIco g (A + 1) (A + L + 1) v).card ≤ k) →
        6 * L ≤ 23 * k * (largePalette g A L).card + 102) ∧
      18 * L ≤ 23 * (largePalette g A L).card * (L + 4) + 306 ∧
      (18 ≤ L → 1 ≤ (largePalette g A L).card) ∧
      ∀ P k, (largePalette g A L).card ≤ P → 23 * P * k + 102 < 6 * L →
        ∃ v > 5, k + 1 ≤ (occFiberIco g (A + 1) (A + L + 1) v).card := by {
  have hesc := (horizon_strict_gtH_escape_hierarchy g M_0 A L h_rec hA hno2 hno11 hpost).2.2.2
  rw [gtFive_escape_eq_sum_largePalette] at hesc
  have hmul : ∀ k, (∀ v ∈ largePalette g A L, (occFiberIco g (A + 1) (A + L + 1) v).card ≤ k) →
      6 * L ≤ 23 * k * (largePalette g A L).card + 102 := fun k hcap => by {
    have hsum : (∑ v ∈ largePalette g A L, (occFiberIco g (A + 1) (A + L + 1) v).card) ≤
        ∑ _v ∈ largePalette g A L, k := Finset.sum_le_sum hcap
    rw [Finset.sum_const, smul_eq_mul] at hsum
    nlinarith
  }
  have hcool : 3 * (∑ v ∈ largePalette g A L, (occFiberIco g (A + 1) (A + L + 1) v).card) ≤
      (largePalette g A L).card * (L + 4) := by {
    rw [Finset.mul_sum]
    have hsum : (∑ v ∈ largePalette g A L, 3 * (occFiberIco g (A + 1) (A + L + 1) v).card) ≤
        ∑ _v ∈ largePalette g A L, (L + 4) := Finset.sum_le_sum (fun v hv => by {
      have hv5 : 5 ≤ v := Nat.le_of_lt (Finset.mem_filter.mp hv).2
      exact (isVanEckFrom_large_symbol_occ_cooldown g M_0 A L v h_rec hA hv5
        (fun j hj1 hj2 => hno2 j (by { omega }) hj2)).2.2
    })
    rwa [Finset.sum_const, smul_eq_mul] at hsum
  }
  refine ⟨hmul, by { nlinarith }, fun hL18 => ?_, fun P k hP hgt => ?_⟩
  · by_contra h0
    have hcz : (largePalette g A L).card = 0 := by { omega }
    have h18 : 18 * L ≤ 306 := by {
      rw [hcz] at hcool
      nlinarith
    }
    omega
  · by_contra hall
    push Not at hall
    have hb := hmul k (fun v hv => Nat.le_of_lt_succ (hall v (Finset.mem_filter.mp hv).2))
    have hpk : 23 * k * (largePalette g A L).card ≤ 23 * P * k := by { nlinarith }
    omega
}

/-- **Generator-Dormancy Escape Coupling (`36 * L ≤ 23 * #GenGt5 * (L + 5) + 612`)**:
couples Road 09's `H = 5` escape density with Road 08's `isVanEckFrom_palette_window_cooldown_bound`
(`H + 1 = 6`), proving `L ≥ 56 → 2 ≤ (gtFiveGenPalette g A L).card` (`36 / 23 > 1`). -/
theorem escape_dormancy_generator_palette_lower_bound (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    6 * ((Finset.Ico A (A + L)).filter (fun m => 5 < g (m + 1))).card ≤
        (gtFiveGenPalette g A L).card * (L + 5) ∧
      36 * L ≤ 23 * (gtFiveGenPalette g A L).card * (L + 5) + 612 ∧
      (56 ≤ L → 2 ≤ (gtFiveGenPalette g A L).card) := by {
  set E := (Finset.Ico A (A + L)).filter (fun m => 5 < g (m + 1))
  have h6 : 6 * E.card ≤ (gtFiveGenPalette g A L).card * (L + 5) := by {
    by_cases hL0 : L = 0
    · have hemp : E = ∅ := by { simp [E, hL0] }
      rw [hemp, Finset.card_empty]
      omega
    · let J := E.image (fun m => m + 2)
      have hJc : J.card = E.card := Finset.card_image_of_injective E (fun a b h => by {
        change a + 2 = b + 2 at h
        omega
      })
      have hdorm := isVanEckFrom_palette_window_cooldown_bound g M_0 5 (A + 2) (A + L + 1)
        (gtFiveGenPalette g A L) J h_rec (fun z hz => by {
          rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
          rcases Finset.mem_filter.mp hm with ⟨hmi, hgt⟩
          have hi := Finset.mem_Ico.mp hmi
          have hgm : g (m + 2 - 2) ∈ gtFiveGenPalette g A L := Finset.mem_image_of_mem g hm
          exact ⟨by { omega }, by { omega }, by { omega }, hgm, hgt⟩
        })
      have hsub : (A + L + 1 - (A + 2)) + 6 = L + 5 := by { omega }
      rw [hJc, hsub] at hdorm
      nlinarith
  }
  have hesc : 6 * L ≤ 23 * E.card + 102 :=
    (horizon_strict_gtH_escape_hierarchy g M_0 A L h_rec hA hno2 hno11 hpost).2.2.2
  have h36 : 36 * L ≤ 23 * (gtFiveGenPalette g A L).card * (L + 5) + 612 := by { nlinarith }
  refine ⟨h6, h36, fun hL56 => ?_⟩
  by_contra hlt2
  have hle1 : (gtFiveGenPalette g A L).card ≤ 1 := by { omega }
  have h1 : 23 * (gtFiveGenPalette g A L).card * (L + 5) ≤ 23 * (L + 5) := by { nlinarith }
  omega
}

/-!
## Section 3: Shift-Centered Return-Forest Conservation & Anchor-Depleted Window Caps
-/

lemma sum_sub_add_card_mul (S : Finset ℕ) (A : ℕ) (h : ∀ x ∈ S, A ≤ x) :
    ∑ x ∈ S, (x - A) + S.card * A = ∑ x ∈ S, x := by {
  have heq : ∑ x ∈ S, (x - A + A) = ∑ x ∈ S, x :=
    Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (h x hx))
  rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at heq
}

/-- **Shift-Centered Return-Forest Identity & Active-Chain Span Bound**:
cancels the cut offset `A` from `isVanEckFrom_sum_succ_eq` via `#Last = #Zero + #Pre`,
bounding `∑_{m ∈ [A, A + L)} g(m + 1) ≤ (#Zero + #Pre) * L + ∑_{p ∈ Pre} (A - p)`. -/
theorem isVanEckFrom_shift_centered_sum_eq_and_le (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A (A + L), g (m + 1) +
        ∑ m ∈ fromZeroIdx g A (A + L), (m - A) =
      ∑ p ∈ fromLastIdx g A (A + L), (p - A) +
        ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) ∧
    ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ≤
      ((fromZeroIdx g A (A + L)).card + (fromPreAnchorIdx g A (A + L)).card) * L +
        ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) := by {
  have hsum := isVanEckFrom_sum_succ_eq g M_0 A (A + L) h_rec hA
  have hcard := isVanEckFrom_lastIdx_card_eq g M_0 A (A + L) h_rec hA
  have hzA := sum_sub_add_card_mul (fromZeroIdx g A (A + L)) A
    (fun m hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
  have hlA := sum_sub_add_card_mul (fromLastIdx g A (A + L)) A
    (fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have hpA : ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) +
      ∑ p ∈ fromPreAnchorIdx g A (A + L), p = (fromPreAnchorIdx g A (A + L)).card * A := by {
    have heq : ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p + p) =
        ∑ _p ∈ fromPreAnchorIdx g A (A + L), A := Finset.sum_congr rfl (fun p hp =>
      Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)))
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at heq
  }
  have hmul : (fromLastIdx g A (A + L)).card * A =
      (fromZeroIdx g A (A + L)).card * A + (fromPreAnchorIdx g A (A + L)).card * A := by {
    rw [hcard, Nat.add_mul]
  }
  have hub : ∑ p ∈ fromLastIdx g A (A + L), (p - A) ≤
      ((fromZeroIdx g A (A + L)).card + (fromPreAnchorIdx g A (A + L)).card) * L := by {
    have hle : ∑ p ∈ fromLastIdx g A (A + L), (p - A) ≤ ∑ _p ∈ fromLastIdx g A (A + L), L :=
      Finset.sum_le_sum (fun p hp => by {
        have hpi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        omega
      })
    rwa [Finset.sum_const, smul_eq_mul, hcard] at hle
  }
  exact ⟨by { omega }, by { omega }⟩
}

/-- Post-stabilization pre-anchor confinement coupling Road 08's
`isVanEckFrom_no_cross_cut_after_stab` with `ReturnForestFrom.isVanEckFrom_backPtr_surj`. -/
lemma post_stab_preAnchor_lag_bounds (g : ℕ → ℕ) (M_0 A_0 N_stab A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA0 : M_0 ≤ A_0) (hstab_ge : A_0 ≤ N_stab)
    (h_stab : ∀ N ≥ N_stab, fromPreAnchorIdx g A_0 N = fromPreAnchorIdx g A_0 N_stab)
    (hA : N_stab ≤ A) :
    (fromPreAnchorIdx g A (A + L)).card ≤ A - A_0 ∧
      ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) ≤ (A - A_0) * (A - A_0) := by {
  have hsub : fromPreAnchorIdx g A (A + L) ⊆ Finset.Ico A_0 A := by {
    intro p hp
    have hpr : p < A := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    rcases isVanEckFrom_backPtr_surj g M_0 A (A + L) p h_rec (by { omega })
      (Finset.mem_union_right _ hp) with ⟨m, hm, hm_eq⟩
    rcases Finset.mem_filter.mp hm with ⟨hmi, hm_pos⟩
    have hm_ge : N_stab ≤ m := le_trans hA (Finset.mem_Ico.mp hmi).1
    have hcut := (isVanEckFrom_no_cross_cut_after_stab g M_0 A_0 N_stab m h_rec
      hA0 hstab_ge h_stab hm_ge).1 hm_pos
    exact Finset.mem_Ico.mpr ⟨hm_eq ▸ hcut, hpr⟩
  }
  have hc : (fromPreAnchorIdx g A (A + L)).card ≤ A - A_0 := by {
    have h1 := Finset.card_le_card hsub
    rwa [Nat.card_Ico] at h1
  }
  have hs : ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) ≤
      ∑ _p ∈ fromPreAnchorIdx g A (A + L), (A - A_0) :=
    Finset.sum_le_sum (fun p hp => by {
      have hp0 := (Finset.mem_Ico.mp (hsub hp)).1
      omega
    })
  rw [Finset.sum_const, smul_eq_mul] at hs
  exact ⟨hc, le_trans hs (Nat.mul_le_mul_right (A - A_0) hc)⟩
}

/-- **Unconditional `H = 5` Anchor-Depleted / Low-Zero Window Cap**:
combines Road 09 (`3 * L ≤ ∑ g(m + 1) + 12`) with the shift-centered forest bound, proving
`L ≤ 12` on any anchor-depleted post-birth `2`-free window with at most `2` zeros! -/
theorem horizon_H5_anchor_depleted_low_zero_cap (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (A + t) ≤ 5 → g (A + t + 1) ≠ 0) :
    ((fromZeroIdx g A (A + L)).card + (fromPreAnchorIdx g A (A + L)).card ≤ 2 →
        L ≤ ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) + 12) ∧
      (fromPreAnchorIdx g A (A + L) = ∅ → (fromZeroIdx g A (A + L)).card ≤ 2 → L ≤ 12) := by {
  have hmean := (horizon_H5_moment_and_density_bounds g M_0 A L h_rec hA hno2 hno11 hpost).1
  have hfor := (isVanEckFrom_shift_centered_sum_eq_and_le g M_0 A L h_rec hA).2
  have hlow : (fromZeroIdx g A (A + L)).card + (fromPreAnchorIdx g A (A + L)).card ≤ 2 →
      L ≤ ∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p) + 12 := fun h2 => by {
    have hmul : ((fromZeroIdx g A (A + L)).card + (fromPreAnchorIdx g A (A + L)).card) * L ≤
        2 * L := Nat.mul_le_mul_right L h2
    omega
  }
  refine ⟨hlow, fun hemp hz2 => ?_⟩
  have hb := hlow (by {
    rw [hemp, Finset.card_empty]
    omega
  })
  simpa [hemp] using hb
}

/-!
## Section 4: Multi-Scale Horizon Mean Growth (`∀ k, E[g] ≥ k`) & Bridges to `InfiniteTwos`
-/

/-- Multi-scale horizon cycle-mean growth hypothesis (`∀ k, μ_gap(H_k) ≥ k` on post-birth
`2`-free, `(1, 1)`-free `IsVanEckFrom` windows, verified up to `k = 3` at `H = 5` in Road 09). -/
def UnboundedHorizonMean : Prop :=
  ∀ k : ℕ, ∃ H C : ℕ, ∀ (g : ℕ → ℕ) (M_0 A L : ℕ),
    IsVanEckFrom g M_0 → M_0 ≤ A →
    (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) →
    (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
    (∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) →
    k * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + C

/-- Unconditional verification of `UnboundedHorizonMean`'s slope bound for all `k ≤ 3` (`H = 5`). -/
lemma horizon_mean_verified_le_three (k : ℕ) (hk : k ≤ 3) :
    ∃ H C : ℕ, ∀ (g : ℕ → ℕ) (M_0 A L : ℕ),
      IsVanEckFrom g M_0 → M_0 ≤ A →
      (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) →
      (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) →
      k * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + C := by {
  refine ⟨5, 12, fun g M_0 A L h_rec hA hno2 hno11 hpost => ?_⟩
  have h3 := (horizon_H5_moment_and_density_bounds g M_0 A L h_rec hA hno2 hno11 hpost).1
  have hkl : k * L ≤ 3 * L := Nat.mul_le_mul_right L hk
  omega
}

/-- **Multi-Scale Horizon Cap on Bounded-Amplitude & Anchor-Depleted / Bounded-Zero Windows**:
under `UnboundedHorizonMean`, both bounded-amplitude windows (`g(m+1) ≤ M`) and bounded-zero /
bounded-pre-lag windows (`#Zero ≤ Z`, `#Pre ≤ R`, `∑ (A - p) ≤ D`) have `O(1)` length! -/
theorem unbounded_horizon_mean_caps_depleted_and_bounded_windows (h_uhm : UnboundedHorizonMean) :
    (∀ M : ℕ, ∃ H C : ℕ, ∀ (g : ℕ → ℕ) (M_0 A L : ℕ),
      IsVanEckFrom g M_0 → M_0 ≤ A →
      (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) →
      (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) →
      (∀ m ∈ Finset.Ico A (A + L), g (m + 1) ≤ M) → L ≤ C) ∧
    (∀ Z R D : ℕ, ∃ H C : ℕ, ∀ (g : ℕ → ℕ) (M_0 A L : ℕ),
      IsVanEckFrom g M_0 → M_0 ≤ A →
      (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) →
      (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ t < L, g (A + t) ≤ H → g (A + t + 1) ≠ 0) →
      (fromZeroIdx g A (A + L)).card ≤ Z →
      (fromPreAnchorIdx g A (A + L)).card ≤ R →
      (∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p)) ≤ D → L ≤ D + C) := by {
  refine ⟨fun M => ?_, fun Z R D => ?_⟩
  · rcases h_uhm (M + 1) with ⟨H, C, hHC⟩
    refine ⟨H, C, fun g M_0 A L h_rec hA hno2 hno11 hpost hbdd => ?_⟩
    have hlb := hHC g M_0 A L h_rec hA hno2 hno11 hpost
    have hub : ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ≤ ∑ _m ∈ Finset.Ico A (A + L), M :=
      Finset.sum_le_sum hbdd
    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul] at hub
    nlinarith
  · rcases h_uhm (Z + R + 1) with ⟨H, C, hHC⟩
    refine ⟨H, C, fun g M_0 A L h_rec hA hno2 hno11 hpost hZ hR hD => ?_⟩
    have hlb := hHC g M_0 A L h_rec hA hno2 hno11 hpost
    have hub := (isVanEckFrom_shift_centered_sum_eq_and_le g M_0 A L h_rec hA).2
    have hZR : ((fromZeroIdx g A (A + L)).card + (fromPreAnchorIdx g A (A + L)).card) * L ≤
        (Z + R) * L := Nat.mul_le_mul_right L (Nat.add_le_add hZ hR)
    nlinarith
}

/-- **Master Multi-Scale Horizon Bridge to `InfiniteTwos`**:
combines `UnboundedHorizonMean`, Road 09's `exists_post_small_births_cut`, and Road 08's
`infinite_twos_of_no_unbounded_two_free_tail` to prove `InfiniteTwos` whenever unbounded `2`-free
tails admit arbitrarily long bounded-zero / bounded-pre-lag (e.g. anchor-depleted) windows. -/
theorem infinite_twos_of_unbounded_horizon_mean_and_depleted_windows
    (h_uhm : UnboundedHorizonMean)
    (h_win : ∀ (g : ℕ → ℕ) (M_0 : ℕ),
      g 0 = 0 → (∀ j ≥ 1, g j ≠ 2) → (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ B, ∃ j, B < g j) → IsVanEckFrom g M_0 →
      ∃ Z R D : ℕ, ∀ B W : ℕ, ∃ A ≥ B, ∃ L > W,
        (fromZeroIdx g A (A + L)).card ≤ Z ∧
        (fromPreAnchorIdx g A (A + L)).card ≤ R ∧
        (∑ p ∈ fromPreAnchorIdx g A (A + L), (A - p)) ≤ D) :
    (∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) ∧ InfiniteTwos := by {
  refine infinite_twos_of_no_unbounded_two_free_tail (fun g M_0 hg0 hno2 hno11 hunb h_rec => ?_)
  rcases h_win g M_0 hg0 hno2 hno11 hunb h_rec with ⟨Z, R, D, h_arb⟩
  rcases (unbounded_horizon_mean_caps_depleted_and_bounded_windows h_uhm).2 Z R D with ⟨H, C, hcap⟩
  rcases exists_post_small_births_cut g M_0 H h_rec with ⟨M_H, hMH_ge, hMH_post⟩
  rcases h_arb (max (M_H + 1) 1) (D + C) with ⟨A, hA_ge, L, hL_gt, hZ, hR, hD⟩
  have hle := hcap g M_0 A L h_rec (by { omega })
    (fun j hj1 _ => hno2 j (by { omega }))
    (fun j _ _ => hno11 j)
    (fun t _ hle => hMH_post (A + t) (by { omega }) hle)
    hZ hR hD
  omega
}

/-- **Unconditional Specialization to Every `2`-Free Window of `vanEckNthTerm` (`A ≥ 66`)**:
packages per-symbol `v ≥ 5` cooldown, multiplicity-vs-palette scaling, forced large symbols,
dual escape generators (`≥ 56`), and anchor-depleted low-zero cap (`≤ 12`) on `vanEckNthTerm`. -/
theorem vanEck_two_free_large_symbol_and_horizon_summary (A L : ℕ) (hA : 66 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) :
    (∀ v ≥ 5, 3 * ((occFiberIco vanEckNthTerm A (A + L + 1) v).card - 1) ≤ L + 2) ∧
      (∀ k, (∀ v ∈ largePalette vanEckNthTerm A L,
          (occFiberIco vanEckNthTerm (A + 1) (A + L + 1) v).card ≤ k) →
        6 * L ≤ 23 * k * (largePalette vanEckNthTerm A L).card + 102) ∧
      (18 ≤ L → 1 ≤ (largePalette vanEckNthTerm A L).card) ∧
      (56 ≤ L → 2 ≤ (gtFiveGenPalette vanEckNthTerm A L).card) ∧
      (fromPreAnchorIdx vanEckNthTerm A (A + L) = ∅ →
        (fromZeroIdx vanEckNthTerm A (A + L)).card ≤ 2 → L ≤ 12) := by {
  have hrec := vanEckNthTerm_isVanEckFrom 0
  have hno11 : ∀ j, A ≤ j → j < A + L → ¬ (vanEckNthTerm j = 1 ∧ vanEckNthTerm (j + 1) = 1) :=
    fun j _ _ => vanEck_no_consecutive_ones j
  have hpost : ∀ t < L, vanEckNthTerm (A + t) ≤ 5 → vanEckNthTerm (A + t + 1) ≠ 0 :=
    fun t _ hle => vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega }) (by { omega })
  have hpal := large_palette_multiplicity_and_cooldown_tradeoff vanEckNthTerm 0 A L
    hrec (Nat.zero_le A) hno2 hno11 hpost
  have hgen := escape_dormancy_generator_palette_lower_bound vanEckNthTerm 0 A L
    hrec (Nat.zero_le A) hno2 hno11 hpost
  have hcap := horizon_H5_anchor_depleted_low_zero_cap vanEckNthTerm 0 A L
    hrec (Nat.zero_le A) hno2 hno11 hpost
  refine ⟨fun v hv => (isVanEckFrom_large_symbol_occ_cooldown vanEckNthTerm 0 A L v
    hrec (Nat.zero_le A) hv (fun j hj1 hj2 => hno2 j (by { omega }) hj2)).1,
    hpal.1, hpal.2.2.1, hgen.2.2, hcap.2⟩
}

end R09Sub10
