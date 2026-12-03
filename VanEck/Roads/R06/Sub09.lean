/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 06.09: Complete Theory of `FiniteOnes`, Stutter-Free Tails & `F_1`-Boundedness.
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road04_SpectralMirskyNewman

namespace R06Sub09

/-- `FiniteOnes` asserts that `1` occurs only finitely many times in `vanEckNthTerm`. -/
def FiniteOnes : Prop := ∃ N_1, ∀ m > N_1, vanEckNthTerm m ≠ 1

/-- `FiniteTwos` asserts that `2` occurs only finitely many times in `vanEckNthTerm`. -/
def FiniteTwos : Prop := ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≠ 2

/-- Unique last occurrence `Z_last ≤ Z` (`Level3_Lemmas.finite_occurrences_implies_last_index`). -/
theorem exists_unique_last_occ_of_finite (g : ℕ → ℕ) (x Z : ℕ)
    (h_seen : ∃ k, g k = x) (h_fin : ∀ k > Z, g k ≠ x) :
    ∃ Z_last ≤ Z, g Z_last = x ∧ (∀ k > Z_last, g k ≠ x) ∧
      ∀ Z', (g Z' = x ∧ ∀ k > Z', g k ≠ x) → Z' = Z_last := by {
  classical
  let S := (Finset.range (Z + 1)).filter (fun k => g k = x)
  rcases h_seen with ⟨k_0, hk0⟩
  have hS : S.Nonempty := ⟨k_0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by_contra fun hgt => h_fin k_0 (by { omega }) hk0), hk0⟩⟩
  have hmax := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have h_after : ∀ k > S.max' hS, g k ≠ x := fun k hk hgk =>
    if hkZ : k ≤ Z then absurd (Finset.le_max' S k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega }), hgk⟩)) (by { omega })
    else h_fin k (by { omega }) hgk
  refine ⟨S.max' hS, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmax.1), hmax.2, h_after,
    fun Z' ⟨hZ'1, hZ'2⟩ => ?_⟩
  rcases lt_trichotomy Z' (S.max' hS) with hlt | heq | hgt
  · exact False.elim (hZ'2 (S.max' hS) hlt hmax.2)
  · exact heq
  · exact False.elim (h_after Z' hgt hZ'1)
}

/-- Forbidden-gap shielding equivalence (`Level3_Lemmas.never_appears_again_implies_no_gap_x`). -/
theorem isVanEckFrom_eventually_ne_iff_shielded_gap (g : ℕ → ℕ) (M_0 x Z : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hx : 1 ≤ x) (hM : M_0 ≤ Z) :
    (∀ m > Z, g m ≠ x) ↔
      ∀ k ≥ Z, x ≤ k → g (k - x) = g k → ∃ j, k - x < j ∧ j < k ∧ g j = g k := by {
  constructor
  · intro h_no k hk hxk heq
    by_contra h_unsh
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (k - x) k h_rec (by { omega }) (by { omega })
      heq (fun j hj1 hj2 hj_eq => h_unsh ⟨j, hj1, hj2, hj_eq⟩)
    exact h_no (k + 1) (by { omega }) (hgap.trans (by { omega }))
  · intro h_sh m hm hmx
    have hl := isVanEckFrom_pos_link g M_0 (m - 1) h_rec (by { omega })
      (((congrArg g (by { omega } : (m - 1) + 1 = m)).trans hmx).symm ▸ hx)
    rw [(by { omega } : (m - 1) + 1 = m), hmx] at hl
    rcases h_sh (m - 1) (by { omega }) hl.1 hl.2.1 with ⟨j, hj1, hj2, hj_eq⟩
    exact hl.2.2 j hj1 hj2 hj_eq
}

/-- Sharp `IsVanEckFrom` stutter-free tail equivalence (`M_0 ≤ N_1 + 1`). -/
theorem isVanEckFrom_eventually_ne_one_iff_no_stutter (g : ℕ → ℕ) (M_0 N_1 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ N_1 + 1) :
    (∀ m > N_1 + 1, g m ≠ 1) ↔ ∀ k ≥ N_1, g k ≠ g (k + 1) := by {
  constructor
  · intro h_no1 k hk heq
    have h1 := (isVanEckFrom_succ_eq_one_iff g M_0 (k + 1) h_rec
      (by { omega }) (by { omega })).mpr ((congrArg g (by { omega } : k + 1 - 1 = k)).trans heq)
    exact h_no1 (k + 2) (by { omega }) ((congrArg g (by { omega } : k + 2 = (k + 1) + 1)).trans h1)
  · intro h_nostut m hm h1
    have hst := (isVanEckFrom_succ_eq_one_iff g M_0 (m - 1) h_rec (by { omega }) (by { omega })).mp
      ((congrArg g (by { omega } : (m - 1) + 1 = m)).trans h1)
    rw [(by { omega } : m - 1 - 1 = m - 2), (by { omega } : m - 1 = (m - 2) + 1)] at hst
    exact h_nostut (m - 2) (by { omega }) hst
}

/-- Sharp `vanEckNthTerm` stutter-free tail equivalence (unconditional for all `N_1 : ℕ`). -/
theorem vanEck_eventually_ne_one_iff_no_stutter (N_1 : ℕ) :
    (∀ m > N_1 + 1, vanEckNthTerm m ≠ 1) ↔
      ∀ k ≥ N_1, vanEckNthTerm k ≠ vanEckNthTerm (k + 1) := by {
  exact isVanEckFrom_eventually_ne_one_iff_no_stutter vanEckNthTerm 0 N_1
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)
}

/-- 4-way `FiniteOnes` equivalence (`Level3_Lemmas.finite_ones_implies_no_consecutive_equal`). -/
theorem finiteOnes_equivalences :
    (FiniteOnes ↔ ¬ InfiniteOnes) ∧
      (FiniteOnes ↔ ∃ Z_1 ≥ 2, vanEckNthTerm Z_1 = 1 ∧ ∀ m > Z_1, vanEckNthTerm m ≠ 1) ∧
      (FiniteOnes ↔ ∃ Z, ∀ k > Z, vanEckNthTerm k ≠ vanEckNthTerm (k + 1)) ∧
      (FiniteOnes ↔ ∃ Z, ∀ m > Z, ¬ IsSelfResonantAt vanEckNthTerm m) := by {
  have h2 : vanEckNthTerm 2 = 1 := rfl
  refine ⟨⟨fun ⟨N_1, hN⟩ hinf => Exists.elim (hinf N_1) fun m ⟨hm, hm1⟩ => hN m hm hm1,
    fun hnot => by_contra fun hnf =>
      hnot fun N => by_contra fun hnone => hnf ⟨N, fun m hm hm1 => hnone ⟨m, hm, hm1⟩⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨fun ⟨N_1, hN⟩ => ?_, fun ⟨Z_1, _, _, h_after⟩ => ⟨Z_1, h_after⟩⟩
    rcases exists_unique_last_occ_of_finite vanEckNthTerm 1 N_1 ⟨2, h2⟩ hN with
      ⟨Z_1, _, hZ1, h_after, _⟩
    exact ⟨Z_1, by_contra fun hlt => h_after 2 (by { omega }) h2, hZ1, h_after⟩
  · refine ⟨fun ⟨N_1, hN⟩ => ⟨N_1, fun k hk => (vanEck_eventually_ne_one_iff_no_stutter N_1).mp
        (fun m hm => hN m (by { omega })) k (by { omega })⟩,
      fun ⟨Z, hZ⟩ => ⟨Z + 2, (vanEck_eventually_ne_one_iff_no_stutter (Z + 1)).mpr
        (fun k hk => hZ k (by { omega }))⟩⟩
  · refine ⟨fun ⟨N_1, hN⟩ => ⟨max N_1 1, fun m hm hsr => hN (m + 1) (by { omega })
        (((isVanEckFrom_succ_eq_one_iff_selfResonant vanEckNthTerm 0 m
          (vanEckNthTerm_isVanEckFrom 0) (by { omega })).mpr hsr).1)⟩,
      fun ⟨Z, hZ⟩ => ⟨max Z 1 + 1, fun m hm hm1 => hZ (m - 1) (by { omega })
        (((vanEck_succ_eq_one_iff_selfResonant (m - 1) (by { omega })).mp
          ((congrArg vanEckNthTerm (by { omega } : (m - 1) + 1 = m)).trans hm1)).2)⟩⟩
}

/-- Sharp `IsVanEckFrom` `{1, 2}`-free ↔ pairwise-distinct consecutive triples (`M_0 ≤ N + 1`). -/
theorem isVanEckFrom_one_two_free_iff_triple_pairwise (g : ℕ → ℕ) (M_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ N + 1) :
    ((∀ m > N + 1, g m ≠ 1) ∧ (∀ m > N + 2, g m ≠ 2)) ↔
      ∀ k ≥ N, List.Pairwise (· ≠ ·) [g k, g (k + 1), g (k + 2)] := by {
  rw [isVanEckFrom_eventually_ne_one_iff_no_stutter g M_0 N h_rec hM]
  constructor
  · rintro ⟨h_nostut, h_no2⟩ k hk
    have h02 : g k ≠ g (k + 2) := fun heq => h_no2 (k + 3) (by { omega })
      (isVanEckFrom_add_three_eq_two_of_ne g M_0 k h_rec (by { omega }) heq (h_nostut k hk).symm)
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr
      ⟨fun x hx => (List.mem_singleton.mp hx) ▸ h_nostut (k + 1) (by { omega }),
        List.pairwise_singleton _ _⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx2
    · exact h_nostut k hk
    · exact (List.mem_singleton.mp hx2) ▸ h02
  · intro h_pw
    refine ⟨fun k hk => (List.pairwise_cons.mp (h_pw k hk)).1 (g (k + 1)) (by { simp }), ?_⟩
    intro m hm h2
    have hm_eq : (m - 1) + 1 = m := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (m - 1) h_rec (by { omega })
      (((congrArg g hm_eq).trans h2).symm ▸ (by { omega } : 0 < 2))
    rw [hm_eq, h2, (by { omega } : m - 1 - 2 = m - 3), (by { omega } : m - 1 = (m - 3) + 2)] at hl
    exact (List.pairwise_cons.mp (h_pw (m - 3) (by { omega }))).1
      (g ((m - 3) + 2)) (by { simp }) hl.2.1
}

/-- `FiniteOnes ∧ FiniteTwos` triple-distinctness, `2/7` `{0, 1}` bound & `15/7` mean-gap bound. -/
theorem finiteOnes_and_finiteTwos_rigidity :
    ((FiniteOnes ∧ FiniteTwos) ↔ ∃ N, ∀ k ≥ N, List.Pairwise (· ≠ ·)
        [vanEckNthTerm k, vanEckNthTerm (k + 1), vanEckNthTerm (k + 2)]) ∧
      (FiniteOnes → FiniteTwos → ∃ N, (∀ k ≥ N, List.Pairwise (· ≠ ·)
          [vanEckNthTerm k, vanEckNthTerm (k + 1), vanEckNthTerm (k + 2)]) ∧
        ∀ a ≥ N, ∀ L,
          7 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 1)).card ≤
            2 * L + 6 ∧
          15 * L ≤ 7 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 18) := by {
  have h_iff := fun N => isVanEckFrom_one_two_free_iff_triple_pairwise vanEckNthTerm 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)
  refine ⟨⟨fun ⟨⟨N_1, h1⟩, ⟨N_0, h2⟩⟩ => ⟨max N_1 N_0, (h_iff (max N_1 N_0)).mp
      ⟨fun m hm => h1 m (by { omega }), fun m hm => h2 m (by { omega })⟩⟩,
    fun ⟨N, hpw⟩ => ⟨⟨N + 1, ((h_iff N).mpr hpw).1⟩, ⟨N + 2, ((h_iff N).mpr hpw).2⟩⟩⟩, ?_⟩
  rintro ⟨N_1, h1⟩ ⟨N_0, h2⟩
  let M := max N_0 N_1
  have hT := vanEck_postCutTwoFree M (fun m hm => h2 m (by { omega }))
  have h1A : ∀ n ≥ max M 3 + 1, vanEckNthTerm n ≠ 1 := fun n hn => h1 n (by { omega })
  refine ⟨max M 3 + 1, (h_iff (max M 3 + 1)).mp
    ⟨fun m hm => h1 m (by { omega }), fun m hm => h2 m (by { omega })⟩, fun a ha L => ?_⟩
  have hb7 := postCut_one_two_free_small_seven_window_bound hT h1A a L ha
  refine ⟨hb7, ?_⟩
  have h_pt : ∀ m ∈ Finset.Ico a (a + L),
      3 ≤ vanEckNthTerm (m + 1) + (if vanEckNthTerm (m + 1) ≤ 1 then 3 else 0) := fun m hm => by {
    have hne2 := hT.no_two (m + 1) (Nat.le_succ_of_le (le_trans ha (Finset.mem_Ico.mp hm).1))
    split_ifs
    · omega
    · omega
  }
  have h_sum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left,
    Finset.sum_add_distrib, Finset.sum_ite] at h_sum
  rw [ico_succ_filter_card_eq_icc_card (fun n => vanEckNthTerm n ≤ 1) a (a + L)
    (Nat.le_add_right a L), Nat.add_sub_cancel_left] at h_sum
  omega
}

/-- Unconditional `1/3` prefix `1`-fiber bound: `3 * (gapFiber M 1).card ≤ M + 1` (sharp at `2`). -/
lemma gapFiber_one_card_three_mul_le (M : ℕ) :
    3 * (gapFiber M 1).card ≤ M + 1 := by {
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM2 : M ≤ 2
    · interval_cases M
      · decide
      · decide
      · decide
    · let T := (Finset.Icc (M - 2) (M - 2 + 2)).filter (fun n => vanEckNthTerm n = 1)
      have hT : T.card ≤ 1 := icc_card_le_one_of_pair_span (fun n => vanEckNthTerm n = 1)
        (M - 2) 2 3 (by { omega }) (fun _ _ _ hxy ox oy => vanEck_one_gap_ge_three hxy ox oy)
      have hsub : gapFiber M 1 ⊆ gapFiber (M - 3) 1 ∪ T := fun n hn => by {
        rcases Finset.mem_filter.mp hn with ⟨hni, hnv⟩
        have hi := Finset.mem_Icc.mp hni
        exact if hle : n ≤ M - 3 then Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, hle⟩, hnv⟩)
        else Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hnv⟩)
      }
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h_prev := ih (M - 3) (by { omega })
      change (gapFiber M 1).card ≤ (gapFiber (M - 3) 1).card + T.card at hc
      omega
}

/-- Exact `F_1`-boundedness equivalences for `fromGapFiber g A N 1` and `gapFiber N 1`. -/
theorem finiteOnes_iff_gapFiber_one_card_bdd :
    (∀ (g : ℕ → ℕ) (A : ℕ),
      (∃ N_1, ∀ m > N_1, g m ≠ 1) ↔ ∃ B, ∀ N, (fromGapFiber g A N 1).card ≤ B) ∧
      (FiniteOnes ↔ ∃ B, ∀ N, (gapFiber N 1).card ≤ B) := by {
  have h_gen : ∀ (g : ℕ → ℕ) (A : ℕ),
      (∃ N_1, ∀ m > N_1, g m ≠ 1) ↔ ∃ B, ∀ N, (fromGapFiber g A N 1).card ≤ B := fun g A => by {
    refine ⟨fun ⟨N_1, hN⟩ => ⟨N_1, fun N => ?_⟩, fun ⟨B, hB⟩ => ?_⟩
    · simpa only [Finset.card_range] using Finset.card_le_card (s := fromGapFiber g A N 1)
        (fun m hm => Finset.mem_range.mpr
          (by_contra fun hge => hN (m + 1) (by { omega }) (Finset.mem_filter.mp hm).2))
    · by_contra hnf
      have h_grow : ∀ k, ∃ N ≥ A, k ≤ (fromGapFiber g A N 1).card := fun k => by {
        induction k with
        | zero => exact ⟨A, le_rfl, Nat.zero_le _⟩
        | succ k ih =>
          rcases ih with ⟨N, hAN, hk⟩
          rcases (by_contra fun hnone =>
              hnf ⟨N, fun m hm hm1 => hnone ⟨m, hm, hm1⟩⟩ : ∃ m > N, g m = 1) with ⟨m, hmN, hm1⟩
          have hq_not : m - 1 ∉ fromGapFiber g A N 1 := fun hmem =>
            absurd (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2 (by { omega })
          have hins : insert (m - 1) (fromGapFiber g A N 1) ⊆ fromGapFiber g A m 1 :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
                (congrArg g (by { omega } : (m - 1) + 1 = m)).trans hm1⟩,
              Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by { omega }))⟩
          have hc := Finset.card_le_card hins
          rw [Finset.card_insert_of_notMem hq_not] at hc
          exact ⟨m, by { omega }, by { omega }⟩
      }
      rcases h_grow (B + 1) with ⟨N, _, hgt⟩
      exact absurd (hB N) (by { omega })
  }
  refine ⟨h_gen, (h_gen vanEckNthTerm 0).trans ?_⟩
  have h_eq : ∀ N, (fromGapFiber vanEckNthTerm 0 N 1).card = (gapFiber N 1).card := fun N => by {
    simpa only [fromGapFiber, gapFiber, Nat.zero_add, Nat.sub_zero] using
      ico_succ_filter_card_eq_icc_card (fun n => vanEckNthTerm n = 1) 0 N (Nat.zero_le N)
  }
  simp only [h_eq]
}

/-- `F_1`-stabilization, `F_1`-frozen return-forest squeeze & pure `d ≥ 3` spectral collapse. -/
theorem no_ones_gapFiber_and_spectral_collapse (N_1 : ℕ) :
    ((∀ m > N_1, vanEckNthTerm m ≠ 1) →
      (∀ N ≥ N_1, gapFiber N 1 = gapFiber N_1 1) ∧ (∀ N, 3 * (gapFiber N 1).card ≤ N_1 + 1) ∧
        ∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → ∀ N,
          3 * (N - (posZeroIndices N).card - N_0) ≤
            (posZeroIndices N).card * (N - (posZeroIndices N).card) + 2 * (gapFiber N_1 1).card) ∧
      ∀ (g : ℕ → ℕ) (M_0 N_0 A N : ℕ), IsVanEckFrom g M_0 → M_0 ≤ A → N_1 ≤ A → N_0 ≤ A →
        (∀ m > N_1, g m ≠ 1) → (∀ m > N_0, g m ≠ 2) →
        fromGapFiber g A N 1 = ∅ ∧ ∀ z : ℂ, z ≠ 0 →
          ∑ d ∈ Finset.Icc 3 N, (1 - z⁻¹ ^ d) * fromGapPoly g A N d z =
            fromSpectralRHS g A N z := by {
  refine ⟨fun h_no1 => ?_, fun g M_0 N_0 A N h_rec hMA h1A h2A h_no1 h_no2 => ?_⟩
  · have h_sub : ∀ N, gapFiber N 1 ⊆ gapFiber N_1 1 := fun N n hn => Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
        by_contra fun hgt => h_no1 n (by { omega }) (Finset.mem_filter.mp hn).2⟩,
        (Finset.mem_filter.mp hn).2⟩
    refine ⟨fun N hN => Finset.Subset.antisymm (h_sub N)
        (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hN)),
      fun N => le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card (h_sub N)))
        (gapFiber_one_card_three_mul_le N_1), fun N_0 h_no2 N => ?_⟩
    have hsq := no_twos_return_forest_sum_squeeze N_0 N h_no2
    have hle := Finset.card_le_card (h_sub N)
    omega
  · have hemp : ∀ d, (∀ m > A, g m ≠ d) → fromGapFiber g A N d = ∅ := fun d hd =>
      Finset.eq_empty_iff_forall_notMem.mpr fun m hm =>
        hd (m + 1) (Nat.lt_succ_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
          (Finset.mem_filter.mp hm).2
    refine ⟨hemp 1 (fun m hm => h_no1 m (by { omega })), fun z hz => ?_⟩
    rw [← isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hMA z hz]
    unfold fromSpectralLHS
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by { omega })) (fun d hd hnot => ?_)
    have hi := Finset.mem_Icc.mp hd
    have hlt3 : d < 3 := by_contra fun h3 => hnot (Finset.mem_Icc.mpr ⟨by { omega }, hi.2⟩)
    rcases (by { omega } : d = 1 ∨ d = 2) with rfl | rfl
    · simp [fromGapPoly, hemp 1 (fun m hm => h_no1 m (by { omega }))]
    · simp [fromGapPoly, hemp 2 (fun m hm => h_no2 m (by { omega }))]
}

end R06Sub09
