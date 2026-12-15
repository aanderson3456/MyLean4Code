/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import RoundTwo
import ReturnForestFrom
import InfiniteTwos

/-! # Crystal B01 / Facet F1: Distinct-Value Birth Capacity & Tail-Multiplicity Pigeonhole -/

/-- Every first occurrence in `[0, N]` lies in `fromZeroIdx g M_0 N`, `[0, M_0)`, or `{N}`. -/
lemma b01_f1_first_occ_subset (g : ℕ → ℕ) (M_0 N : ℕ) (h_rec : IsVanEckFrom g M_0) :
    (Finset.Icc 0 N).filter (fun m => ∀ i < m, g i ≠ g m) ⊆
      fromZeroIdx g M_0 N ∪ (Finset.range M_0 ∪ {N}) := by {
  intro m hm
  have hm_f := Finset.mem_filter.mp hm
  by_cases hM : m < M_0
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hM))
  · have hM_le : M_0 ≤ m := Nat.le_of_not_lt hM
    by_cases hN : m < N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hM_le, hN⟩,
          (isVanEckFrom_zero_iff_first_occ g M_0 m h_rec hM_le).mpr hm_f.2⟩)
    · have hEq : m = N := Nat.le_antisymm (Finset.mem_Icc.mp hm_f.1).2 (Nat.le_of_not_lt hN)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq))
}

/-- The number of distinct values of `g` on `[0, N]` is at most the number of first occurrences. -/
lemma b01_f1_image_card_le_first_occ (g : ℕ → ℕ) (N : ℕ) :
    ((Finset.Icc 0 N).image g).card ≤
      ((Finset.Icc 0 N).filter (fun m => ∀ i < m, g i ≠ g m)).card := by {
  refine Nat.le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := g))
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
  let S := (Finset.Icc 0 N).filter (fun j => g j = g k)
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem S hS)
  refine Finset.mem_image.mpr ⟨S.min' hS, Finset.mem_filter.mpr ⟨hmin.1, ?_⟩, hmin.2⟩
  intro i hi hgi
  have hi_le : i ≤ N := Nat.le_trans (Nat.le_of_lt hi) (Finset.mem_Icc.mp hmin.1).2
  have hi_mem : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi_le⟩, hgi.trans hmin.2⟩
  exact Nat.not_le_of_gt hi (Finset.min'_le S i hi_mem)
}

/-- Birth-capacity bound: distinct values of `g` on `[0, N]` are bounded by zeros plus `M_0 + 1`. -/
theorem b01_f1_distinct_card_le (g : ℕ → ℕ) (M_0 N : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ((Finset.Icc 0 N).image g).card ≤
      ((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1 := by {
  have h_ioc : ((Finset.Ioc M_0 N).filter (fun n => g n = 0)).card ≤
      ((Finset.Icc 0 N).filter (fun n => g n = 0)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (fun x hx =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le x, (Finset.mem_Ioc.mp hx).2⟩))
  calc ((Finset.Icc 0 N).image g).card
      ≤ ((Finset.Icc 0 N).filter (fun m => ∀ i < m, g i ≠ g m)).card :=
        b01_f1_image_card_le_first_occ g N
    _ ≤ (fromZeroIdx g M_0 N ∪ (Finset.range M_0 ∪ {N})).card :=
        Finset.card_le_card (b01_f1_first_occ_subset g M_0 N h_rec)
    _ ≤ (fromZeroIdx g M_0 N).card + ((Finset.range M_0).card + ({N} : Finset ℕ).card) :=
        Nat.le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ = ((Finset.Ioc M_0 N).filter (fun n => g n = 0)).card + M_0 + 1 := by {
        rw [fromZeroIdx_card_eq, Finset.card_range, Finset.card_singleton, ← Nat.add_assoc] }
    _ ≤ ((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right h_ioc M_0) 1
}

/-- Positive tail indices in `(N_0, N]` are bounded by `r` times the number of distinct values. -/
lemma b01_f1_pos_tail_card_le (g : ℕ → ℕ) (N_0 N r : ℕ)
    (h_mult : ∀ v > 0, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r) :
    ((Finset.Ioc N_0 N).filter (fun m => 0 < g m)).card ≤
      r * ((Finset.Icc 0 N).image g).card := by {
  let P := (Finset.Ioc N_0 N).filter (fun m => 0 < g m)
  have h_each : ∀ v ∈ P.image g, (P.filter (fun m => g m = v)).card ≤ r := by {
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    exact Nat.le_trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      (h_mult (g k) (Finset.mem_filter.mp hk).2)
  }
  have h_img : (P.image g).card ≤ ((Finset.Icc 0 N).image g).card :=
    Finset.card_le_card (Finset.image_subset_image (fun m hm =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le m, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2⟩))
  calc P.card
      = ∑ v ∈ P.image g, (P.filter (fun m => g m = v)).card :=
        Finset.card_eq_sum_card_fiberwise (fun m hm => Finset.mem_image_of_mem g hm)
    _ ≤ ∑ _v ∈ P.image g, r := Finset.sum_le_sum h_each
    _ = r * (P.image g).card := by { rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] }
    _ ≤ r * ((Finset.Icc 0 N).image g).card := Nat.mul_le_mul_left r h_img
}

/-- Tail-fiber pigeonhole: bounded positive tail multiplicity bounds `N - N_0` via zero count. -/
theorem b01_f1_tail_mult_pigeonhole (g : ℕ → ℕ) (M_0 N_0 N r : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_mult : ∀ v > 0, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r) :
    N - N_0 ≤ (r + 1) * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) := by {
  have h_part : ((Finset.Ioc N_0 N).filter (fun m => g m = 0)).card +
      ((Finset.Ioc N_0 N).filter (fun m => 0 < g m)).card = N - N_0 := by {
    have h_pos_eq : (Finset.Ioc N_0 N).filter (fun m => 0 < g m) =
        (Finset.Ioc N_0 N).filter (fun m => ¬ g m = 0) :=
      Finset.filter_congr (fun _ _ => Nat.pos_iff_ne_zero)
    rw [h_pos_eq, Finset.card_filter_add_card_filter_not, Nat.card_Ioc]
  }
  have h_z : ((Finset.Ioc N_0 N).filter (fun m => g m = 0)).card ≤
      ((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1 :=
    Nat.le_trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (fun x hx =>
        Finset.mem_Icc.mpr ⟨Nat.zero_le x, (Finset.mem_Ioc.mp hx).2⟩)))
      (Nat.le_trans (Nat.le_add_right _ M_0) (Nat.le_add_right _ 1))
  have h_p : ((Finset.Ioc N_0 N).filter (fun m => 0 < g m)).card ≤
      r * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) :=
    Nat.le_trans (b01_f1_pos_tail_card_le g N_0 N r h_mult)
      (Nat.mul_le_mul_left r (b01_f1_distinct_card_le g M_0 N h_rec))
  calc N - N_0
      = ((Finset.Ioc N_0 N).filter (fun m => g m = 0)).card +
          ((Finset.Ioc N_0 N).filter (fun m => 0 < g m)).card := h_part.symm
    _ ≤ (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) +
          r * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) :=
        Nat.add_le_add h_z h_p
    _ = (r + 1) * (((Finset.Icc 0 N).filter (fun m => g m = 0)).card + M_0 + 1) := by {
        rw [Nat.add_comm, ← Nat.succ_mul] }
}

/-- Distinct values of `vanEckNthTerm` on `[0, N]` are at most `Z_tot(N) + 1`. -/
theorem b01_f1_vanEck_distinct_card_le (N : ℕ) :
    ((Finset.Icc 0 N).image vanEckNthTerm).card ≤
      ((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card + 1 := by {
  simpa only [Nat.add_zero] using
    b01_f1_distinct_card_le vanEckNthTerm 0 N (vanEckNthTerm_isVanEckFrom 0)
}

/-- Tail-fiber pigeonhole on `vanEckNthTerm`: bounded positive multiplicity bounds `N - N_0`. -/
theorem b01_f1_vanEck_tail_mult_pigeonhole (N_0 N r : ℕ)
    (h_mult : ∀ v > 0,
      ((Finset.Ioc N_0 N).filter (fun m => vanEckNthTerm m = v)).card ≤ r) :
    N - N_0 ≤ (r + 1) *
      (((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card + 1) := by {
  simpa only [Nat.add_zero] using
    b01_f1_tail_mult_pigeonhole vanEckNthTerm 0 N_0 N r (vanEckNthTerm_isVanEckFrom 0) h_mult
}
