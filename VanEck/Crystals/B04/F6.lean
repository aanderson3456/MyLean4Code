/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B04 — Facet F6 (`OnlyEvenFrom` Collapse): Distinct-Value `O(√N)` & 6-Fold Structural Hub.
-/
import Crystals.B04.F3
import Crystals.B04.F4
import Crystals.B04.F5

open R05Sub05 Finset

/-- **Quadratic Sum Split**: `(x + y) ^ 2 ≤ 2 * (x * x) + 2 * (y * y)` for all naturals. -/
lemma b04_f6_add_sq_le (x y : ℕ) : (x + y) ^ 2 ≤ 2 * (x * x) + 2 * (y * y) := by {
  rcases le_total x y with h | h
  · rw [← Nat.add_sub_of_le h]
    exact le_trans (Nat.le_add_right _ ((y - x) * (y - x))) (le_of_eq (by { ring }))
  · rw [← Nat.add_sub_of_le h]
    exact le_trans (Nat.le_add_right _ ((x - y) * (x - y))) (le_of_eq (by { ring })) }

/-- **Additive-Shift Density Transfer**: if `f N ≤ h N + c` and `h` has density `0`, so does `f`. -/
lemma b04_f6_density_zero_of_le_add (f h : ℕ → ℕ) (c : ℕ) (hle : ∀ N, f N ≤ h N + c)
    (hh : ∀ K, ∃ N_K, ∀ N ≥ N_K, K * h N ≤ N) :
    ∀ K, ∃ N_K, ∀ N ≥ N_K, K * f N ≤ N := by {
  intro K
  rcases hh (2 * K) with ⟨N_1, hN1⟩
  refine ⟨N_1 + 2 * K * c, fun N hN => Nat.le_of_mul_le_mul_left (calc
    2 * (K * f N) ≤ 2 * (K * (h N + c)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K (hle N))
    _ = 2 * K * h N + 2 * K * c := by { ring }
    _ ≤ N + N := Nat.add_le_add (hN1 N (le_trans (Nat.le_add_right N_1 _) hN))
        (le_trans (Nat.le_add_left _ N_1) hN)
    _ = 2 * N := by { ring }) Nat.two_pos⟩ }

/-- **Distinct-Value Birth Bound**: distinct values in `[0, N]` exceed zeros by `≤ M_0 + 2`. -/
theorem b04_f6_distinct_image_card_le_zeros_add (g : ℕ → ℕ) (M_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ((range (N + 1)).image g).card ≤
      ((range (N + 1)).filter (fun n => g n = 0)).card + M_0 + 2 := by {
  let Z := (range (N + 1)).filter (fun n => g n = 0)
  let F := (range (N + 1)).filter (fun m => ∀ i < m, g i ≠ g m)
  have himg : (range (N + 1)).image g ⊆ F.image g := fun v hv => by {
    rcases mem_image.mp hv with ⟨n, hn, rfl⟩
    let S := (range (N + 1)).filter (fun k => g k = g n)
    have hne : S.Nonempty := ⟨n, mem_filter.mpr ⟨hn, rfl⟩⟩
    have hm := mem_filter.mp (min'_mem S hne)
    refine mem_image.mpr ⟨S.min' hne, mem_filter.mpr ⟨hm.1, fun i hi heq => ?_⟩, hm.2⟩
    exact Nat.lt_irrefl i (lt_of_lt_of_le hi (min'_le S i (mem_filter.mpr
      ⟨mem_range.mpr (lt_trans hi (mem_range.mp hm.1)), heq.trans hm.2⟩))) }
  have hF : F ⊆ Z.image (· - 1) ∪ range M_0 ∪ {N} := fun m hm => by {
    rcases mem_filter.mp hm with ⟨hmr, hfirst⟩
    rcases lt_or_ge m M_0 with hlt | hge
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr hlt))
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (mem_range.mp hmr)) with rfl | hmN
      · exact mem_union_right _ (mem_singleton_self m)
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨m + 1, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ hmN),
            (isVanEckFrom_zero_iff_first_occ g M_0 m h_rec hge).mpr hfirst⟩,
            Nat.add_sub_cancel m 1⟩)) }
  calc ((range (N + 1)).image g).card
      ≤ F.card := le_trans (card_le_card himg) card_image_le
    _ ≤ (Z.image (· - 1) ∪ range M_0 ∪ {N}).card := card_le_card hF
    _ ≤ (Z.image (· - 1) ∪ range M_0).card + 1 :=
        le_trans (card_union_le _ _) (le_of_eq (congrArg _ (card_singleton N)))
    _ ≤ (Z.image (· - 1)).card + M_0 + 1 := Nat.add_le_add_right
        (le_trans (card_union_le _ _) (le_of_eq (congrArg _ (card_range M_0)))) 1
    _ ≤ Z.card + M_0 + 2 :=
        le_trans (Nat.add_le_add_right (Nat.add_le_add_right card_image_le M_0) 1) (Nat.le_succ _) }

/-- **`O(√N)` Distinct-Value & Zero-Density Collapse**: under `OnlyEvenFrom g A` (`M_0 ≤ A`),
distinct values in `[0, N]` satisfy `#distinct^2 ≤ C_0 + C_1 * N` and `#distinct / N → 0`. -/
theorem b04_f6_onlyEvenFrom_distinct_sqrt_and_density_zero (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A) (hMA : M_0 ≤ A) :
    (∃ C_0 C_1, ∀ N, ((range (N + 1)).image g).card ^ 2 ≤ C_0 + C_1 * N) ∧
    (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).image g).card ≤ N) := by {
  have hle : ∀ N, ((range (N + 1)).image g).card ≤
      ((range (N + 1)).filter (fun n => g n = 0)).card + (M_0 + 2) := fun N => by {
    rw [← Nat.add_assoc]
    exact b04_f6_distinct_image_card_le_zeros_add g M_0 N h_rec }
  rcases (b04_f3_onlyEvenFrom_all_zeros_sqrt_cor g M_0 A h_rec h_ev hMA).1 with ⟨C_0, C_1, hC⟩
  refine ⟨⟨2 * C_0 + 2 * ((M_0 + 2) * (M_0 + 2)), 2 * C_1, fun N => ?_⟩,
    b04_f6_density_zero_of_le_add _ _ (M_0 + 2) hle
      (b04_f4_onlyEvenFrom_zero_density_vanishes g M_0 A h_rec h_ev hMA)⟩
  let z := ((range (N + 1)).filter (fun n => g n = 0)).card
  calc ((range (N + 1)).image g).card ^ 2 ≤ (z + (M_0 + 2)) ^ 2 := Nat.pow_le_pow_left (hle N) 2
    _ ≤ 2 * (z * z) + 2 * ((M_0 + 2) * (M_0 + 2)) := b04_f6_add_sq_le z (M_0 + 2)
    _ ≤ 2 * (C_0 + C_1 * N) + 2 * ((M_0 + 2) * (M_0 + 2)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hC N)) _
    _ = 2 * C_0 + 2 * ((M_0 + 2) * (M_0 + 2)) + 2 * C_1 * N := by { ring } }

/-- **Master 6-Fold Structural Collapse Under `OnlyEvenFrom`**: unites `F1–F5` and distinct-value
`O(√N)` collapse for any `OnlyEvenFrom g A` sequence anchored at a zero `z_0 ≥ A`. -/
theorem b04_f6_onlyEvenFrom_sixfold_collapse (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ((∀ z ≥ z_0, g z = 0 → z % 2 = z_0 % 2) ∧
      (∀ m, m % 2 = z_0 % 2 → g m ≤ prefixMaxFn g z_0) ∧ 0 < prefixMaxFn g z_0) ∧
    (∀ N, ∑ n ∈ range (N + 1), g n ≤
      (∑ n ∈ range (z_0 + 1), g n) + (2 * prefixMaxFn g z_0 + 1) * N) ∧
    ((∃ C_0 C_1, ∀ N, ((range (N + 1)).filter (fun n => g n = 0)).card ^ 2 ≤ C_0 + C_1 * N) ∧
      (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).filter (fun n => g n = 0)).card ≤ N)) ∧
    ((∃ C_0 C_1, ∀ N, ((range (N + 1)).image g).card ^ 2 ≤ C_0 + C_1 * N) ∧
      (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).image g).card ≤ N)) ∧
    (∀ L, ∃ a ≥ A, ∀ m ∈ Ico a (a + L), g m ≠ 0) ∧
    ((∀ N, 3 * N ≤ 4 * ((Ico (z_0 + 1) (N + 1)).filter
        (fun n => g n ≤ 4 * (prefixMaxFn g z_0 + 1))).card + 4 * z_0) ∧
      (∃ v ≤ 4 * (prefixMaxFn g z_0 + 1), v % 2 = 0 ∧
        (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
          ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
        (∀ N_0, ∃ m > N_0, g m = v))) := by {
  have hsub := b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev hMA hAz hz0
  refine ⟨⟨b04_f1_zeros_locked_to_parity g M_0 A z_0 h_rec h_ev hMA hAz hz0, hsub,
      Nat.pos_of_ne_zero (b04_f4_onlyEvenFrom_zero_prefixMax_false g M_0 A z_0 h_rec h_ev
        hMA hAz hz0)⟩,
    fun N => b04_f2_prefix_sum_linear g M_0 z_0 N (z_0 % 2) (prefixMaxFn g z_0) h_rec
      (le_trans hMA hAz) (Nat.mod_lt z_0 Nat.two_pos) (fun m _ hm => hsub m hm),
    ⟨⟨_, _, fun N => by {
      rw [sq]
      exact (b04_f3_onlyEvenFrom_zeros_sqrt_bound g M_0 A z_0 N h_rec h_ev hMA hAz hz0).2.2 }⟩,
      b04_f4_onlyEvenFrom_zero_density_vanishes g M_0 A h_rec h_ev hMA⟩,
    b04_f6_onlyEvenFrom_distinct_sqrt_and_density_zero g M_0 A h_rec h_ev hMA,
    b04_f4_onlyEvenFrom_arb_long_zero_free_runs g M_0 A h_rec h_ev hMA,
    fun N => Nat.le_of_add_le_add_right (le_trans (le_of_eq (by { ring }))
      (le_trans (b04_f5_opp_parity_bounded_fraction g M_0 A z_0 N h_rec h_ev hMA hAz hz0).2
        (le_of_eq (by { ring })))),
    b04_f5_onlyEvenFrom_pos_density_bounded_val g M_0 A z_0 h_rec h_ev hMA hAz hz0⟩ }

/-- **Unbounded `OnlyEvenFrom` 6-Fold Collapse Hub**: any unbounded `IsVanEckFrom g M_0` with
`OnlyEvenFrom g A` (`M_0 ≤ A`) yields a locking zero `z_0 ≥ A` carrying all 6 collapses. -/
theorem b04_f6_unbounded_onlyEvenFrom_sixfold_collapse (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (h_unb : ∀ B, ∃ j, B < g j) :
    ∃ z_0 ≥ A, g z_0 = 0 ∧
      ((∀ z ≥ z_0, g z = 0 → z % 2 = z_0 % 2) ∧
        (∀ m, m % 2 = z_0 % 2 → g m ≤ prefixMaxFn g z_0) ∧ 0 < prefixMaxFn g z_0) ∧
      (∀ N, ∑ n ∈ range (N + 1), g n ≤
        (∑ n ∈ range (z_0 + 1), g n) + (2 * prefixMaxFn g z_0 + 1) * N) ∧
      ((∃ C_0 C_1, ∀ N, ((range (N + 1)).filter (fun n => g n = 0)).card ^ 2 ≤ C_0 + C_1 * N) ∧
        (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).filter (fun n => g n = 0)).card ≤ N)) ∧
      ((∃ C_0 C_1, ∀ N, ((range (N + 1)).image g).card ^ 2 ≤ C_0 + C_1 * N) ∧
        (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).image g).card ≤ N)) ∧
      (∀ L, ∃ a ≥ A, ∀ m ∈ Ico a (a + L), g m ≠ 0) ∧
      ((∀ N, 3 * N ≤ 4 * ((Ico (z_0 + 1) (N + 1)).filter
          (fun n => g n ≤ 4 * (prefixMaxFn g z_0 + 1))).card + 4 * z_0) ∧
        (∃ v ≤ 4 * (prefixMaxFn g z_0 + 1), v % 2 = 0 ∧
          (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
            ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
          (∀ N_0, ∃ m > N_0, g m = v))) := by {
  rcases b04_f1_onlyEvenFrom_unbounded_locked_subtrack g M_0 A h_rec h_ev hMA h_unb with
    ⟨z_0, hAz, hz0, _⟩
  exact ⟨z_0, hAz, hz0,
    b04_f6_onlyEvenFrom_sixfold_collapse g M_0 A z_0 h_rec h_ev hMA hAz hz0⟩ }
