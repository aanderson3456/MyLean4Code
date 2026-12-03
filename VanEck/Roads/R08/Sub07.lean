/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 08.07: Strict-Record Predecessor-Anchor Injectivity, Anti-Adjacency & Window Density.
-/
import Roads.Road08_DormancyAndGrowthJump

namespace R08Sub07

/-- Predecessor-anchor map `r ↦ r - 1 - g r` sending `r` to the prior occurrence of `g (r - 1)`. -/
def recordPredAnchor (g : ℕ → ℕ) (r : ℕ) : ℕ := r - 1 - g r
/-- Computable `Finset` of all strict-record indices in `[A, N)`. -/
def strictRecordIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun r => ∀ i ∈ Finset.range r, g i < g r)
/-- Computable `Finset` of all positive strict-record indices in `[A, N)`. -/
def posStrictRecordIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun r => 0 < g r ∧ ∀ i ∈ Finset.range r, g i < g r)

/-- Window membership characterizations for `strictRecordIdx` and `posStrictRecordIdx`. -/
lemma mem_posStrictRecordIdx_and_strictRecordIdx (g : ℕ → ℕ) (A N : ℕ) :
    (∀ r, r ∈ strictRecordIdx g A N ↔ A ≤ r ∧ r < N ∧ IsStrictRecordAt g r) ∧
      (∀ r, r ∈ posStrictRecordIdx g A N ↔ A ≤ r ∧ r < N ∧ 0 < g r ∧ IsStrictRecordAt g r) ∧
      posStrictRecordIdx g A N ⊆ strictRecordIdx g A N ∧
      (1 ≤ A → posStrictRecordIdx g A N = strictRecordIdx g A N) := by {
  have h_st : ∀ r, r ∈ strictRecordIdx g A N ↔ A ≤ r ∧ r < N ∧ IsStrictRecordAt g r := fun r => by {
    simp only [strictRecordIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range,
      IsStrictRecordAt]
    tauto
  }
  have h_pos : ∀ r, r ∈ posStrictRecordIdx g A N ↔
      A ≤ r ∧ r < N ∧ 0 < g r ∧ IsStrictRecordAt g r := fun r => by {
    simp only [posStrictRecordIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range,
      IsStrictRecordAt]
    tauto
  }
  have h_sub : posStrictRecordIdx g A N ⊆ strictRecordIdx g A N := fun r hr =>
    (h_st r).mpr ⟨((h_pos r).mp hr).1, ((h_pos r).mp hr).2.1, ((h_pos r).mp hr).2.2.2⟩
  refine ⟨h_st, h_pos, h_sub, fun hA => Finset.Subset.antisymm h_sub (fun r hr => ?_)⟩
  rcases (h_st r).mp hr with ⟨h1, h2, h3⟩
  exact (h_pos r).mpr ⟨h1, h2, Nat.lt_of_le_of_lt (Nat.zero_le (g 0)) (h3 0 (by { omega })), h3⟩
}

/-- **Strict-Record Predecessor-Anchor Injectivity** across `r ≥ M_0 + 1` and `[A, N)`. -/
theorem isVanEckFrom_recordPredAnchor_inj (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0) :
    (∀ r₁ r₂, M_0 + 1 ≤ r₁ → M_0 + 1 ≤ r₂ → 0 < g r₁ → 0 < g r₂ →
      r₁ - 1 - g r₁ = r₂ - 1 - g r₂ → r₁ = r₂) ∧
      (∀ r₁ r₂, M_0 + 1 ≤ r₁ → M_0 + 1 ≤ r₂ → IsStrictRecordAt g r₁ → IsStrictRecordAt g r₂ →
        recordPredAnchor g r₁ = recordPredAnchor g r₂ → r₁ = r₂) ∧
      ((M_0 + 1 ≤ A ∨ (M_0 = 0 ∧ g 0 = 0)) →
        Set.InjOn (recordPredAnchor g) (posStrictRecordIdx g A N : Set ℕ)) := by {
  have h_pos_inj : ∀ r₁ r₂, M_0 + 1 ≤ r₁ → M_0 + 1 ≤ r₂ → 0 < g r₁ → 0 < g r₂ →
      r₁ - 1 - g r₁ = r₂ - 1 - g r₂ → r₁ = r₂ := fun r₁ r₂ hr₁ hr₂ hp₁ hp₂ heq => by {
    have hs₁ : r₁ - 1 + 1 = r₁ := by { omega }
    have hs₂ : r₂ - 1 + 1 = r₂ := by { omega }
    have hm := isVanEckFrom_backPtr_inj g M_0 (r₁ - 1) (r₂ - 1) h_rec (by { omega }) (by { omega })
      (hs₁.symm ▸ hp₁) (hs₂.symm ▸ hp₂) (hs₁.symm ▸ hs₂.symm ▸ heq)
    omega
  }
  have h_rec_inj : ∀ r₁ r₂, M_0 + 1 ≤ r₁ → M_0 + 1 ≤ r₂ → IsStrictRecordAt g r₁ →
      IsStrictRecordAt g r₂ → recordPredAnchor g r₁ = recordPredAnchor g r₂ → r₁ = r₂ :=
    fun r₁ r₂ hr₁ hr₂ hst₁ hst₂ heq => h_pos_inj r₁ r₂ hr₁ hr₂
      (Nat.lt_of_le_of_lt (Nat.zero_le (g 0)) (hst₁ 0 (by { omega })))
      (Nat.lt_of_le_of_lt (Nat.zero_le (g 0)) (hst₂ 0 (by { omega }))) heq
  refine ⟨h_pos_inj, h_rec_inj, fun hcond r₁ hr₁ r₂ hr₂ heq => ?_⟩
  have hm := (mem_posStrictRecordIdx_and_strictRecordIdx g A N).2.1
  rcases (hm r₁).mp hr₁ with ⟨hA₁, _, hp₁, hst₁⟩
  rcases (hm r₂).mp hr₂ with ⟨hA₂, _, hp₂, hst₂⟩
  rcases hcond with hMA | ⟨rfl, hg0⟩
  · exact h_rec_inj r₁ r₂ (by { omega }) (by { omega }) hst₁ hst₂ heq
  · exact h_rec_inj r₁ r₂ (Nat.pos_of_ne_zero (fun h0 => absurd (hg0 ▸ h0 ▸ hp₁) (lt_irrefl 0)))
      (Nat.pos_of_ne_zero (fun h0 => absurd (hg0 ▸ h0 ▸ hp₂) (lt_irrefl 0))) hst₁ hst₂ heq
}

/-- **Backward Anti-Adjacency**: `g (r - 1) = g (r - 1 - g r)` occurred earlier, so `r - 1` is never
a strict record (or positive strict record) when `r ≥ M_0 + 1` (and hence `r ≥ M_0 + 2`). -/
theorem isVanEckFrom_pred_not_strictRecord (g : ℕ → ℕ) (M_0 r : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hr : M_0 + 1 ≤ r) (h_strict : IsStrictRecordAt g r) :
    2 ≤ r ∧ g r + recordPredAnchor g r = r - 1 ∧ r - 1 - g r < r - 1 ∧
      g (r - 1) = g (r - 1 - g r) ∧ ¬ IsStrictRecordAt g (r - 1) ∧
      ¬ (0 < g (r - 1) ∧ IsStrictRecordAt g (r - 1)) ∧
      (∀ A N, r - 1 ∉ posStrictRecordIdx g A N ∧ r - 1 ∉ strictRecordIdx g A N) := by {
  have hd := isVanEckFrom_strictRecord_generator_decomp g M_0 r h_rec hr h_strict
  have hs := isVanEckFrom_succ_le g M_0 (r - 1) h_rec (by { omega })
  have h1 : r - 1 + 1 = r := by { omega }
  rw [h1] at hs
  have hpos := hd.1
  have hnot_st : ¬ IsStrictRecordAt g (r - 1) := fun hst_pred =>
    absurd (hd.2.2.2.1 ▸ hst_pred (r - 1 - g r) hd.2.2.1) (lt_irrefl _)
  unfold recordPredAnchor
  refine ⟨by { omega }, by { omega }, hd.2.2.1, hd.2.2.2.1.symm, hnot_st, fun hp => hnot_st hp.2,
    fun A N => ?_⟩
  have hm := mem_posStrictRecordIdx_and_strictRecordIdx g A N
  exact ⟨fun hp => hnot_st ((hm.2.1 (r - 1)).mp hp).2.2.2,
    fun hs' => hnot_st ((hm.1 (r - 1)).mp hs').2.2⟩
}

/-- Distinct natural-number sum floor: `|S|(|S| - 1) ≤ 2 * ∑_{x ∈ S} f x` for injective `f`. -/
lemma finset_injOn_nat_sum_ge_choose_two {α : Type*} (S : Finset α) (f : α → ℕ)
    (h_inj : Set.InjOn f (S : Set α)) :
    S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, f x := by {
  have h_nat : ∀ n (T : Finset ℕ), T.card = n → n * (n - 1) ≤ 2 * ∑ y ∈ T, y := fun n => by {
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ k ih =>
      intro T hcard
      have hne : T.Nonempty := Finset.card_pos.mp (by { omega })
      let m := T.max' hne
      have hm_mem : m ∈ T := Finset.max'_mem T hne
      have hsub : T.erase m ⊆ Finset.range m := fun y hy => Finset.mem_range.mpr
        (lt_of_le_of_ne (Finset.le_max' T y (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy))
      have hk_card : (T.erase m).card = k := (Finset.card_erase_of_mem hm_mem).trans (by { omega })
      have hk_le_m : k ≤ m := hk_card ▸ (Finset.card_le_card hsub).trans_eq (Finset.card_range m)
      have hih := ih (T.erase m) hk_card
      have hsum : m + ∑ y ∈ T.erase m, y = ∑ y ∈ T, y := Finset.add_sum_erase T (fun y => y) hm_mem
      cases k with
      | zero => omega
      | succ k' =>
        change (k' + 2) * (k' + 1) ≤ 2 * ∑ y ∈ T, y
        change (k' + 1) * k' ≤ 2 * ∑ y ∈ T.erase m, y at hih
        nlinarith
  }
  have hb := h_nat S.card (S.image f) (Finset.card_image_of_injOn h_inj)
  rw [Finset.sum_image (fun _ hx _ hy hxy => h_inj hx hy hxy)] at hb
  exact hb
}

/-- **Predecessor-Anchor Sum Conservation & Quadratic Record-Height Cap**. -/
theorem isVanEckFrom_strictRecord_sum_and_height_cap (g : ℕ → ℕ) (M_0 : ℕ) (S : Finset ℕ)
    (h_rec : IsVanEckFrom g M_0) (hS : ∀ r ∈ S, M_0 + 1 ≤ r ∧ IsStrictRecordAt g r) :
    (∑ r ∈ S, g r) + (∑ r ∈ S, recordPredAnchor g r) = (∑ r ∈ S, (r - 1)) ∧
      S.card * (S.card - 1) ≤ 2 * (∑ r ∈ S, recordPredAnchor g r) ∧
      2 * (∑ r ∈ S, g r) + S.card * (S.card - 1) ≤ 2 * (∑ r ∈ S, (r - 1)) := by {
  have h_id : (∑ r ∈ S, g r) + (∑ r ∈ S, recordPredAnchor g r) = ∑ r ∈ S, (r - 1) := by {
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r hr =>
      (isVanEckFrom_pred_not_strictRecord g M_0 r h_rec (hS r hr).1 (hS r hr).2).2.1)
  }
  have h_inj : Set.InjOn (recordPredAnchor g) (S : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq =>
    (isVanEckFrom_recordPredAnchor_inj g M_0 0 0 h_rec).2.1 r₁ r₂
      (hS r₁ hr₁).1 (hS r₂ hr₂).1 (hS r₁ hr₁).2 (hS r₂ hr₂).2 heq
  have h_fl := finset_injOn_nat_sum_ge_choose_two S (recordPredAnchor g) h_inj
  exact ⟨h_id, h_fl, by { omega }⟩
}

/-- **Forward Anti-Adjacency (`g (r + 1) = 0`) & Pairwise Spacing `≥ 2`** on strict records. -/
theorem isVanEckFrom_succ_zero_and_min_spacing_two (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    (∀ r, M_0 ≤ r → IsStrictRecordAt g r → g (r + 1) = 0 ∧ ¬ IsStrictRecordAt g (r + 1) ∧
      ∀ A N, r + 1 ∉ posStrictRecordIdx g A N ∧ r + 1 ∉ strictRecordIdx g A N) ∧
      (∀ r₁ r₂, M_0 ≤ r₁ → r₁ < r₂ → IsStrictRecordAt g r₁ → IsStrictRecordAt g r₂ → r₁ + 2 ≤ r₂) ∧
      (∀ A N, M_0 ≤ A → strictRecordIdx g A N ⊆ fromZeroIdx g A N) := by {
  have h_succ : ∀ r, M_0 ≤ r → IsStrictRecordAt g r → g (r + 1) = 0 ∧ ¬ IsStrictRecordAt g (r + 1) ∧
      ∀ A N, r + 1 ∉ posStrictRecordIdx g A N ∧ r + 1 ∉ strictRecordIdx g A N :=
    fun r hr hst => by {
    have hz := isVanEckFrom_strictRecord_forces_next_zero g M_0 r h_rec hr hst
    have hnot : ¬ IsStrictRecordAt g (r + 1) := fun hst_s =>
      absurd (hst_s r (Nat.lt_succ_self r)) (by { omega })
    have hm := fun A N => mem_posStrictRecordIdx_and_strictRecordIdx g A N
    exact ⟨hz, hnot, fun A N => ⟨fun hp => hnot (((hm A N).2.1 (r + 1)).mp hp).2.2.2,
      fun hs => hnot (((hm A N).1 (r + 1)).mp hs).2.2⟩⟩
  }
  refine ⟨h_succ, fun r₁ r₂ hr₁ hlt hst₁ hst₂ => ?_, fun A N hA r hr => ?_⟩
  · have hne : r₂ ≠ r₁ + 1 := fun heq => (h_succ r₁ hr₁ hst₁).2.1 (heq ▸ hst₂)
    omega
  · rcases ((mem_posStrictRecordIdx_and_strictRecordIdx g A N).1 r).mp hr with ⟨hAr, hrN, hst⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hAr, hrN⟩,
      isVanEckFrom_strictRecord_forces_next_zero g M_0 r h_rec (hA.trans hAr) hst⟩
}

/-- General `d`-separated window packing: `d * S.card ≤ N - A + (d - 1)` on `[A, N)` (`1 ≤ d`). -/
lemma finset_ico_card_bound_of_min_spacing (d A N : ℕ) (S : Finset ℕ) (hd : 1 ≤ d)
    (h_sub : S ⊆ Finset.Ico A N) (h_sep : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ < r₂ → r₁ + d ≤ r₂) :
    d * S.card ≤ N - A + (d - 1) := by {
  by_cases hne : S.Nonempty
  · rcases hne with ⟨r₀, hr₀⟩
    have hr₀_ico := Finset.mem_Ico.mp (h_sub hr₀)
    let I : ℕ → Finset ℕ := fun r => Finset.Ico r (r + d)
    have hpw : (S : Set ℕ).PairwiseDisjoint I := fun r₁ hr₁ r₂ hr₂ hne_r => by {
      refine Finset.disjoint_left.mpr (fun x hx₁ hx₂ => ?_)
      have h1 := Finset.mem_Ico.mp hx₁
      have h2 := Finset.mem_Ico.mp hx₂
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact absurd (h_sep r₁ hr₁ r₂ hr₂ hlt) (by { omega })
      · exact hne_r rfl
      · exact absurd (h_sep r₂ hr₂ r₁ hr₁ hgt) (by { omega })
    }
    have hbi : S.biUnion I ⊆ Finset.Ico A (N + (d - 1)) := fun x hx => by {
      rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxI⟩
      have hri := Finset.mem_Ico.mp (h_sub hr)
      have hxi := Finset.mem_Ico.mp hxI
      exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
    }
    have hcard := Finset.card_le_card hbi
    have hc : ∀ r ∈ S, (I r).card = d := fun r _ => (Nat.card_Ico r (r + d)).trans (by { omega })
    rw [Finset.card_biUnion hpw, Nat.card_Ico, Finset.sum_congr rfl hc, Finset.sum_const,
      smul_eq_mul, Nat.mul_comm] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega
}

/-- **Unconditional Window Density `≤ 1/2` & Conditional Spacing-`3` Window Density `≤ 1/3`**. -/
theorem isVanEckFrom_posStrictRecordIdx_window_density (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    2 * (posStrictRecordIdx g A N).card ≤ N - A + 1 ∧
      2 * (strictRecordIdx g A N).card ≤ N - A + 1 ∧
      (posStrictRecordIdx g A N).card ≤ (fromZeroIdx g A N).card ∧
      ((∀ r₁ ∈ posStrictRecordIdx g A N, ∀ r₂ ∈ posStrictRecordIdx g A N, r₁ < r₂ → 3 ≤ r₂ - r₁) →
        3 * (posStrictRecordIdx g A N).card ≤ N - A + 2) := by {
  have hm := mem_posStrictRecordIdx_and_strictRecordIdx g A N
  have hsp2 := isVanEckFrom_succ_zero_and_min_spacing_two g M_0 h_rec
  have h_st_half : 2 * (strictRecordIdx g A N).card ≤ N - A + 1 :=
    finset_ico_card_bound_of_min_spacing 2 A N (strictRecordIdx g A N) (by { omega })
      (Finset.filter_subset _ _) (fun r₁ hr₁ r₂ hr₂ hlt => hsp2.2.1 r₁ r₂
        (hA.trans ((hm.1 r₁).mp hr₁).1) hlt ((hm.1 r₁).mp hr₁).2.2 ((hm.1 r₂).mp hr₂).2.2)
  have h_pos_le_st := Finset.card_le_card hm.2.2.1
  refine ⟨by { omega }, h_st_half,
    le_trans h_pos_le_st (Finset.card_le_card (hsp2.2.2 A N hA)), fun hgap3 => ?_⟩
  refine finset_ico_card_bound_of_min_spacing 3 A N (posStrictRecordIdx g A N) (by { omega })
    (Finset.filter_subset _ _) (fun r₁ hr₁ r₂ hr₂ hlt => ?_)
  have hg := hgap3 r₁ hr₁ r₂ hr₂ hlt
  omega
}

/-- **`2`-Free Strict-Record Spacing `≥ 3` & Unconditional Window Density `≤ 1/3`**. -/
theorem isVanEckFrom_two_free_strictRecord_density_third (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (hA : M_0 ≤ A) :
    (∀ r₁ r₂, M_0 ≤ r₁ → r₁ < r₂ → IsStrictRecordAt g r₁ → IsStrictRecordAt g r₂ → r₁ + 3 ≤ r₂) ∧
      3 * (posStrictRecordIdx g A N).card ≤ N - A + 2 ∧
      3 * (strictRecordIdx g A N).card ≤ N - A + 2 := by {
  have hsp2 := isVanEckFrom_succ_zero_and_min_spacing_two g M_0 h_rec
  have h_sep3 : ∀ r₁ r₂, M_0 ≤ r₁ → r₁ < r₂ → IsStrictRecordAt g r₁ → IsStrictRecordAt g r₂ →
      r₁ + 3 ≤ r₂ := fun r₁ r₂ hr₁ hlt hst₁ hst₂ => by {
    have hge2 := hsp2.2.1 r₁ r₂ hr₁ hlt hst₁ hst₂
    by_contra hlt3
    have heq : r₂ = r₁ + 2 := by { omega }
    have hz1 := isVanEckFrom_strictRecord_forces_next_zero g M_0 r₁ h_rec hr₁ hst₁
    have hz3 : g ((r₁ + 2) + 1) = 0 :=
      heq ▸ isVanEckFrom_strictRecord_forces_next_zero g M_0 r₂ h_rec (by { omega }) hst₂
    change g (r₁ + 3) = 0 at hz3
    have hpos2 : 0 < g (r₁ + 2) :=
      heq ▸ Nat.lt_of_le_of_lt (Nat.zero_le (g 0)) (hst₂ 0 (by { omega }))
    have hno0 : ∀ k, r₁ + 1 < k → k < r₁ + 3 → g k ≠ g (r₁ + 3) := fun k hk1 hk2 =>
      hz3 ▸ (congrArg g (by { omega } : k = r₁ + 2)).trans_ne (Nat.ne_of_gt hpos2)
    have hg4 := isVanEckFrom_eq_gap_of_consec g M_0 (r₁ + 1) (r₁ + 3) h_rec
      (by { omega }) (by { omega }) (hz1.trans hz3.symm) hno0
    change g (r₁ + 4) = (r₁ + 3) - (r₁ + 1) at hg4
    exact h_no2 (r₁ + 4) (by { omega }) (by { omega })
  }
  have hm := mem_posStrictRecordIdx_and_strictRecordIdx g A N
  have h_st3 : 3 * (strictRecordIdx g A N).card ≤ N - A + 2 :=
    finset_ico_card_bound_of_min_spacing 3 A N (strictRecordIdx g A N) (by { omega })
      (Finset.filter_subset _ _) (fun r₁ hr₁ r₂ hr₂ hlt => h_sep3 r₁ r₂
        (hA.trans ((hm.1 r₁).mp hr₁).1) hlt ((hm.1 r₁).mp hr₁).2.2 ((hm.1 r₂).mp hr₂).2.2)
  have h_le := Finset.card_le_card hm.2.2.1
  exact ⟨h_sep3, by { omega }, h_st3⟩
}

/-- **Unconditional `vanEckNthTerm` Strict-Record Bounds & Density-Deficit `2`-Witness**. -/
theorem vanEck_strictRecord_window_bounds_and_two_witness (N_0 A N : ℕ) :
    Set.InjOn (recordPredAnchor vanEckNthTerm) (posStrictRecordIdx vanEckNthTerm A N : Set ℕ) ∧
      2 * (posStrictRecordIdx vanEckNthTerm A N).card ≤ N - A + 1 ∧
      2 * (strictRecordIdx vanEckNthTerm A N).card ≤ N - A + 1 ∧
      (N_0 + 1 ≤ A → N - A + 2 < 3 * (posStrictRecordIdx vanEckNthTerm A N).card →
        ∃ m > N_0, vanEckNthTerm m = 2) := by {
  have h0 := vanEckNthTerm_isVanEckFrom 0
  have hinj := (isVanEckFrom_recordPredAnchor_inj vanEckNthTerm 0 A N h0).2.2 (Or.inr ⟨rfl, rfl⟩)
  have hd := isVanEckFrom_posStrictRecordIdx_window_density vanEckNthTerm 0 A N h0 (Nat.zero_le A)
  refine ⟨hinj, hd.1, hd.2.1, fun hA h_gt => ?_⟩
  by_contra h_none
  push Not at h_none
  have h3 := (isVanEckFrom_two_free_strictRecord_density_third vanEckNthTerm (N_0 + 1) A N
    (vanEckNthTerm_isVanEckFrom (N_0 + 1)) (fun j hj => h_none j (by { omega })) hA).2.1
  omega
}

end R08Sub07
