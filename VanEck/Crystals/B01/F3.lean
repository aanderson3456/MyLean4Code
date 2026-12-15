/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Crystal Branch 1, Facet F3 — Unconditional Unbounded Positive Tail Multiplicity Core.
-/
import Crystals.B01.F1
import Crystals.B01.F2

/-- Linear squeeze combining tail-fiber pigeonhole with the `(r + 2)`-scaled zero ceiling. -/
lemma b01_f3_linear_squeeze_bound (M_0 N_0 A r d Z : ℕ) (hN0A : N_0 ≤ A)
    (h_pig : (A + d) - N_0 ≤ (r + 1) * (Z + M_0 + 1))
    (h_ceil : (r + 2) * Z ≤ d + (r + 2) * (A + 2)) :
    d ≤ (r + 1) * (r + 2) * (A + M_0 + 3) := by {
  have hd_le : d ≤ (A + d) - N_0 :=
    (Nat.add_sub_cancel_left A d).symm.trans_le (Nat.sub_le_sub_left hN0A (A + d))
  have h_sum : (r + 1) * d + d ≤ (r + 1) * d + (r + 1) * (r + 2) * (A + M_0 + 3) :=
    calc (r + 1) * d + d
      _ = (r + 2) * d := by { ring }
      _ ≤ (r + 2) * ((A + d) - N_0) := Nat.mul_le_mul_left (r + 2) hd_le
      _ ≤ (r + 2) * ((r + 1) * (Z + M_0 + 1)) := Nat.mul_le_mul_left (r + 2) h_pig
      _ = (r + 1) * ((r + 2) * Z) + (r + 1) * (r + 2) * (M_0 + 1) := by { ring }
      _ ≤ (r + 1) * (d + (r + 2) * (A + 2)) + (r + 1) * (r + 2) * (M_0 + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) h_ceil) _
      _ = (r + 1) * d + (r + 1) * (r + 2) * (A + M_0 + 3) := by { ring }
  exact Nat.le_of_add_le_add_left h_sum
}

/-- No uniform bound `r` can cap the tail multiplicity of every positive value after `N_0`. -/
theorem b01_f3_uniform_tail_mult_impossible (g : ℕ → ℕ) (M_0 N_0 r : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ¬ ∀ v > 0, ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r := by {
  intro h_unif
  have h_small : ∀ j ∈ Finset.Icc 1 (r + 1),
      ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = j)).card ≤ r := fun j hj =>
    h_unif j (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj).1)
  rcases b01_f2_bounded_small_mult_zeros_ceiling g M_0 N_0 (r + 1) r h_rec h_small with
    ⟨A, hA_ge, _, h_ceil⟩
  let d := (r + 1) * (r + 2) * (A + M_0 + 3) + 1
  have h_pig := b01_f1_tail_mult_pigeonhole g M_0 N_0 (A + d) r h_rec
    (fun v hv => h_unif v hv (A + d))
  have h_ceil_d := h_ceil (A + d)
  rw [Nat.add_sub_cancel_left A d] at h_ceil_d
  have h_le := b01_f3_linear_squeeze_bound M_0 N_0 A r d
    ((Finset.Icc 0 (A + d)).filter (fun m => g m = 0)).card
    (le_trans (le_max_right M_0 N_0) hA_ge) h_pig h_ceil_d
  exact Nat.not_succ_le_self ((r + 1) * (r + 2) * (A + M_0 + 3)) h_le
}

/-- Unconditional unbounded positive tail multiplicity for every `IsVanEckFrom g M_0`. -/
theorem b01_f3_unbounded_pos_tail_mult (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∀ r N_0, ∃ v > 0, ∃ N, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card := by {
  intro r N_0
  by_contra h_neg
  refine b01_f3_uniform_tail_mult_impossible g M_0 N_0 r h_rec (fun v hv N => ?_)
  exact Nat.le_of_not_lt (fun hgt => h_neg ⟨v, hv, N, hgt⟩)
}

/-- `≥ r` formulation of unconditional unbounded positive tail multiplicity. -/
theorem b01_f3_unbounded_pos_occ_ge (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∀ r N_0, ∃ v > 0, ∃ N, r ≤ ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card := by {
  intro r N_0
  rcases b01_f3_unbounded_pos_tail_mult g M_0 h_rec r N_0 with ⟨v, hv, N, hlt⟩
  exact ⟨v, hv, N, Nat.le_of_lt hlt⟩
}

/-- Exact `r`-element tail occurrence set: every `IsVanEckFrom g M_0` admits `v > 0` with `r`
distinct occurrences strictly past `N_0`. -/
theorem b01_f3_exists_tail_occ_finset (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∀ r N_0, ∃ v > 0, ∃ S : Finset ℕ, S.card = r ∧ ∀ m ∈ S, N_0 < m ∧ g m = v := by {
  intro r N_0
  rcases b01_f3_unbounded_pos_occ_ge g M_0 h_rec r N_0 with ⟨v, hv, N, hle⟩
  rcases Finset.exists_subset_card_eq hle with ⟨S, hS_sub, hS_card⟩
  refine ⟨v, hv, S, hS_card, fun m hm => ?_⟩
  have hm_f := Finset.mem_filter.mp (hS_sub hm)
  exact ⟨(Finset.mem_Ioc.mp hm_f.1).1, hm_f.2⟩
}

/-- Unconditional unbounded positive tail multiplicity specialized to `vanEckNthTerm`. -/
theorem b01_f3_vanEck_unbounded_pos_tail_mult :
    ∀ r N_0, ∃ v > 0, ∃ N,
      r < ((Finset.Ioc N_0 N).filter (fun m => vanEckNthTerm m = v)).card := by {
  exact b01_f3_unbounded_pos_tail_mult vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0)
}

/-- `≥ r` formulation of unconditional unbounded positive tail multiplicity for `vanEckNthTerm`. -/
theorem b01_f3_vanEck_unbounded_pos_occ_ge :
    ∀ r N_0, ∃ v > 0, ∃ N,
      r ≤ ((Finset.Ioc N_0 N).filter (fun m => vanEckNthTerm m = v)).card := by {
  exact b01_f3_unbounded_pos_occ_ge vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0)
}
