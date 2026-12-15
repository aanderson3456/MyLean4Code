/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Crystal B04, Facet F2 (`OnlyEvenAfter` Structural Collapse):
Bounded-subtrack return-gap sum ceiling and linear `O(N)` cumulative prefix-sum bound.
-/
import Roads.R08.Sub06

/-- Full per-symbol dormancy gap sum on a window fiber `S ⊆ [A, N)` (`M_0 ≤ A`) is `≤ N`. -/
lemma b04_f2_fiber_gap_sum_le (g : ℕ → ℕ) (M_0 A N v : ℕ) (S : Finset ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hS : ∀ m ∈ S, A ≤ m ∧ m < N ∧ g m = v) :
    ∑ m ∈ S, g (m + 1) ≤ N := by {
  by_cases hne : S.Nonempty
  · have hm0 := hS (S.min' hne) (Finset.min'_mem S hne)
    have hm1 := hS (S.max' hne) (Finset.max'_mem S hne)
    have hfirst : g (S.min' hne + 1) ≤ S.min' hne :=
      isVanEckFrom_succ_le g M_0 (S.min' hne) h_rec (le_trans hA hm0.1)
    have hrest : ∑ m ∈ S.erase (S.min' hne), g (m + 1) ≤ S.max' hne - S.min' hne :=
      (R08Sub06.isVanEckFrom_per_symbol_dormancy_sum_le g M_0 A N v S h_rec hA hne hS).2.1
    rw [← Finset.add_sum_erase S (fun m => g (m + 1)) (Finset.min'_mem S hne)]
    calc g (S.min' hne + 1) + ∑ m ∈ S.erase (S.min' hne), g (m + 1)
        ≤ S.min' hne + (S.max' hne - S.min' hne) := Nat.add_le_add hfirst hrest
      _ = S.max' hne := Nat.add_sub_of_le (Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne))
      _ ≤ N := Nat.le_of_lt hm1.2.1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le N
}

/-- Opposite-parity indices in `[A + 1, N + 1)` are the `(· + 1)` image of `r_0`-parity `[A, N)`. -/
lemma b04_f2_opp_parity_window_eq_image (A N r_0 : ℕ) (hr_0 : r_0 < 2) :
    (Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 ≠ r_0) =
      ((Finset.Ico A N).filter (fun m => m % 2 = r_0)).image (· + 1) := by {
  have hpar : ∀ m, (m + 1) % 2 ≠ r_0 ↔ m % 2 = r_0 := fun m => by {
    rw [Nat.add_mod m 1 2]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [hm]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hr_0) with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => Nat.one_ne_zero⟩
      · exact ⟨fun h => absurd rfl h, fun h => absurd h Nat.zero_ne_one⟩
    · rw [hm]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hr_0) with rfl | rfl
      · exact ⟨fun h => absurd rfl h, fun h => absurd h Nat.one_ne_zero⟩
      · exact ⟨fun _ => rfl, fun _ => Nat.zero_ne_one⟩
  }
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨hnA, hnN⟩, hne⟩
    have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 A) hnA)
    refine ⟨n - 1, ⟨⟨Nat.le_of_succ_le_succ (hpred.symm ▸ hnA),
      Nat.lt_of_succ_lt_succ (hpred.symm ▸ hnN)⟩, (hpar (n - 1)).mp ?_⟩, hpred⟩
    rw [hpred]
    exact hne
  · rintro ⟨m, ⟨⟨hmA, hmN⟩, hmr⟩, rfl⟩
    exact ⟨⟨Nat.succ_le_succ hmA, Nat.succ_lt_succ hmN⟩, (hpar m).mpr hmr⟩
}

/-- Direct sum ceiling on `r_0`-parity indices in `[A + 1, N + 1)`: at most `B * (N - A)`. -/
lemma b04_f2_same_parity_window_sum_le (g : ℕ → ℕ) (A N r_0 B : ℕ)
    (hB : ∀ n ∈ Finset.Ico (A + 1) (N + 1), n % 2 = r_0 → g n ≤ B) :
    ∑ n ∈ (Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 = r_0), g n ≤ B * (N - A) := by {
  calc ∑ n ∈ (Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 = r_0), g n
      ≤ ∑ _n ∈ (Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 = r_0), B :=
        Finset.sum_le_sum (fun n hn => hB n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
    _ = ((Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 = r_0)).card * B := by {
        rw [Finset.sum_const, smul_eq_mul] }
    _ ≤ (Finset.Ico (A + 1) (N + 1)).card * B :=
        Nat.mul_le_mul_right B (Finset.card_le_card (Finset.filter_subset _ _))
    _ = B * (N - A) := by { rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.mul_comm] }
}

/-- **Bounded-Subtrack Return-Gap Sum Ceiling**: partitioning `r_0`-parity indices in `[A, N)` by
value `v ∈ [0, B]` bounds their successor-gap sum by `(B + 1) * N`. -/
theorem b04_f2_subtrack_gap_sum_le (g : ℕ → ℕ) (M_0 A N r_0 B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hB : ∀ m ∈ Finset.Ico A N, m % 2 = r_0 → g m ≤ B) :
    ∑ m ∈ (Finset.Ico A N).filter (fun m => m % 2 = r_0), g (m + 1) ≤ (B + 1) * N := by {
  let T := (Finset.Ico A N).filter (fun m => m % 2 = r_0)
  have hmaps : ∀ m ∈ T, g m ∈ Finset.Icc 0 B := fun m hm =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, hB m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2⟩
  change ∑ m ∈ T, g (m + 1) ≤ (B + 1) * N
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ v ∈ Finset.Icc 0 B, ∑ m ∈ T.filter (fun m => g m = v), g (m + 1)
      ≤ ∑ _v ∈ Finset.Icc 0 B, N := Finset.sum_le_sum (fun v _ =>
        b04_f2_fiber_gap_sum_le g M_0 A N v (T.filter (fun m => g m = v)) h_rec hA (fun m hm => by {
          have hmf := Finset.mem_filter.mp hm
          have hmt := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
          exact ⟨hmt.1, hmt.2, hmf.2⟩ }))
    _ = (B + 1) * N := by { rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, smul_eq_mul] }
}

/-- **Opposite-Parity Subtrack Window Sum Ceiling**: transporting `b04_f2_subtrack_gap_sum_le`
along `(· + 1)` bounds `∑ n ∈ [A + 1, N + 1) [n % 2 ≠ r_0], g n ≤ (B + 1) * N`. -/
theorem b04_f2_opp_parity_window_sum_le (g : ℕ → ℕ) (M_0 A N r_0 B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hr_0 : r_0 < 2)
    (hB : ∀ m ∈ Finset.Ico A N, m % 2 = r_0 → g m ≤ B) :
    ∑ n ∈ (Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 ≠ r_0), g n ≤ (B + 1) * N := by {
  rw [b04_f2_opp_parity_window_eq_image A N r_0 hr_0,
    Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  exact b04_f2_subtrack_gap_sum_le g M_0 A N r_0 B h_rec hA hB
}

/-- **Linear `O(N)` Window Sum Ceiling**: `∑ n ∈ [A + 1, N + 1), g n ≤ (2 * B + 1) * N`. -/
theorem b04_f2_total_window_sum_linear (g : ℕ → ℕ) (M_0 A N r_0 B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hr_0 : r_0 < 2)
    (hB : ∀ m ∈ Finset.Icc A N, m % 2 = r_0 → g m ≤ B) :
    ∑ n ∈ Finset.Ico (A + 1) (N + 1), g n ≤ (2 * B + 1) * N := by {
  have hB_eq : ∀ n ∈ Finset.Ico (A + 1) (N + 1), n % 2 = r_0 → g n ≤ B := fun n hn =>
    hB n (Finset.mem_Icc.mpr ⟨Nat.le_of_succ_le (Finset.mem_Ico.mp hn).1,
      Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2⟩)
  have hB_ico : ∀ m ∈ Finset.Ico A N, m % 2 = r_0 → g m ≤ B := fun m hm =>
    hB m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, Nat.le_of_lt (Finset.mem_Ico.mp hm).2⟩)
  have h_eq := b04_f2_same_parity_window_sum_le g A N r_0 B hB_eq
  have h_ne := b04_f2_opp_parity_window_sum_le g M_0 A N r_0 B h_rec hA hr_0 hB_ico
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (A + 1) (N + 1)) (fun n => n % 2 = r_0)]
  calc (∑ n ∈ (Finset.Ico (A + 1) (N + 1)).filter (fun n => n % 2 = r_0), g n) +
        (∑ n ∈ (Finset.Ico (A + 1) (N + 1)).filter (fun n => ¬ n % 2 = r_0), g n)
      ≤ B * (N - A) + (B + 1) * N := Nat.add_le_add h_eq h_ne
    _ ≤ B * N + (B + 1) * N := Nat.add_le_add_right (Nat.mul_le_mul_left B (Nat.sub_le N A)) _
    _ = (2 * B + 1) * N := by { ring }
}

/-- **Linear `O(N)` Cumulative Prefix-Sum Ceiling**: full prefix sum `∑_{n ≤ N} g n` is `O(N)`. -/
theorem b04_f2_prefix_sum_linear (g : ℕ → ℕ) (M_0 A N r_0 B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hr_0 : r_0 < 2)
    (hB : ∀ m ∈ Finset.Icc A N, m % 2 = r_0 → g m ≤ B) :
    ∑ n ∈ Finset.range (N + 1), g n ≤
      (∑ n ∈ Finset.range (A + 1), g n) + (2 * B + 1) * N := by {
  rcases le_total A N with hAN | hNA
  · rw [← Finset.sum_range_add_sum_Ico g (Nat.succ_le_succ hAN)]
    exact Nat.add_le_add_left (b04_f2_total_window_sum_linear g M_0 A N r_0 B h_rec hA hr_0 hB) _
  · exact le_trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hNA)))
      (Nat.le_add_right _ _)
}
