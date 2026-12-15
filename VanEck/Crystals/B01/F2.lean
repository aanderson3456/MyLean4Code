/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Crystal Branch 1, Facet F2 — Finite-Multiplicity Uniform Cutoff & `{1..K}`-Avoidance Zero Ceiling.
-/
import ReturnForestFrom
import InfiniteTwos
import Roads.Road05_ForbiddenSetsAndPalettes

/-- Observing `g m_1 = v` past `N_0` drops the tail multiplicity bound past `m_1` by `1`. -/
lemma b01_f2_tail_mult_drop (g : ℕ → ℕ) (N_0 m_1 v r : ℕ) (hm1 : N_0 < m_1) (hg : g m_1 = v)
    (h_bdd : ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r + 1) :
    ∀ N, ((Finset.Ioc m_1 N).filter (fun m => g m = v)).card ≤ r := by {
  intro N
  let S := (Finset.Ioc m_1 N).filter (fun m => g m = v)
  have hnot : m_1 ∉ S := fun h => lt_irrefl m_1 (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
  have hsub : insert m_1 S ⊆ (Finset.Ioc N_0 (max m_1 N)).filter (fun m => g m = v) := by {
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, le_max_left k N⟩, hg⟩
    · rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hk1).1 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨lt_trans hm1 h1, le_trans h2 (le_max_right m_1 N)⟩, (Finset.mem_filter.mp hk1).2⟩
  }
  exact Nat.le_of_succ_le_succ <| (Finset.card_insert_of_notMem hnot).symm.trans_le <|
    (Finset.card_le_card hsub).trans (h_bdd (max m_1 N))
}

/-- If `v` occurs `≤ r` times in every `(N_0, N]`, then `v` disappears after some `L_v ≥ N_0`. -/
theorem b01_f2_last_occ_of_bounded_tail_mult (g : ℕ → ℕ) (N_0 v r : ℕ)
    (h_bdd : ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r) :
    ∃ L_v ≥ N_0, ∀ m > L_v, g m ≠ v := by {
  induction r generalizing N_0 with
  | zero =>
    exact ⟨N_0, le_rfl, fun m hm hgv => Nat.not_lt_zero _ <| lt_of_lt_of_le
      (Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm, le_rfl⟩, hgv⟩⟩)
      (h_bdd m)⟩
  | succ r ih =>
    by_cases hex : ∃ m > N_0, g m = v
    · rcases hex with ⟨m_1, hm1, hgm1⟩
      rcases ih m_1 (b01_f2_tail_mult_drop g N_0 m_1 v r hm1 hgm1 h_bdd) with ⟨L_v, hLv, h_av⟩
      exact ⟨L_v, le_trans (le_of_lt hm1) hLv, h_av⟩
    · exact ⟨N_0, le_rfl, fun m hm hgv => hex ⟨m, hm, hgv⟩⟩
}

/-- Bounded tail multiplicity on `1..K` after `N_0` yields a cutoff `A ≥ N_0` avoiding `1..K`. -/
theorem b01_f2_uniform_small_range_cutoff (g : ℕ → ℕ) (N_0 K r : ℕ)
    (h_bdd : ∀ j ∈ Finset.Icc 1 K,
      ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = j)).card ≤ r) :
    ∃ A ≥ N_0, ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j := by {
  induction K with
  | zero =>
    exact ⟨N_0, le_rfl, fun _ _ _ h1 h0 => False.elim (Nat.not_succ_le_zero 0 (le_trans h1 h0))⟩
  | succ K ih =>
    have h_prev : ∀ j ∈ Finset.Icc 1 K,
        ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = j)).card ≤ r := fun j hj =>
      h_bdd j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
    rcases ih h_prev with ⟨A_1, hA1_ge, hA1_av⟩
    rcases b01_f2_last_occ_of_bounded_tail_mult g N_0 (K + 1) r
      (h_bdd (K + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos K, le_rfl⟩)) with ⟨L, _, hL_av⟩
    refine ⟨max A_1 L, le_trans hA1_ge (le_max_left A_1 L), fun m hm j h1 hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
    · exact hA1_av m (lt_of_le_of_lt (le_max_left A_1 L) hm) j h1 (Nat.le_of_lt_succ hj_lt)
    · exact hL_av m (lt_of_le_of_lt (le_max_right A_1 L) hm)
}

/-- Avoiding `{1..K}` past `A` yields the dichotomy `g m = 0 ∨ K < g m` for all `m > A`. -/
lemma b01_f2_avoid_small_imp_zero_or_gt (g : ℕ → ℕ) (A K : ℕ)
    (h_avoid : ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j) :
    ∀ m > A, g m = 0 ∨ K < g m := by {
  intro m hm
  rcases Nat.eq_zero_or_pos (g m) with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (lt_of_not_ge (fun hle => h_avoid m hm (g m) (Nat.succ_le_of_lt hpos) hle rfl))
}

/-- `{1..K}`-avoidance past `A` (`M_0 ≤ A`) forces `K + 1 ≤ z_2 - z_1` for zeros `A < z_1 < z_2`. -/
theorem b01_f2_small_avoid_zero_spacing (g : ℕ → ℕ) (M_0 A K z_1 z_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hMA : M_0 ≤ A)
    (h_avoid : ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j)
    (hz1 : A < z_1) (hlt : z_1 < z_2) (hg1 : g z_1 = 0) (hg2 : g z_2 = 0) :
    K + 1 ≤ z_2 - z_1 := by {
  have h_max : max M_0 A ≤ z_1 := max_le (le_trans hMA (le_of_lt hz1)) (le_of_lt hz1)
  have h_gt : z_1 + K < z_2 := lt_of_not_ge (fun hle =>
    isVanEckFrom_small_interval_free_window_inj g M_0 A K z_1 z_2 h_rec
      (b01_f2_avoid_small_imp_zero_or_gt g A K h_avoid) h_max hlt hle (hg1.trans hg2.symm))
  exact Nat.le_sub_of_add_le' (Nat.succ_le_of_lt h_gt)
}

/-- `{1..K}`-avoidance past `A` (`M_0 ≤ A`) bounds `(K + 1) * #zeros([0, N])` linearly in `N`. -/
theorem b01_f2_small_avoid_zeros_upper_bound (g : ℕ → ℕ) (M_0 A K N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hMA : M_0 ≤ A)
    (h_avoid : ∀ m > A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j) :
    (K + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤
      (N - A) + (K + 1) * (A + 2) := by {
  let Z_pre := (Finset.Icc 0 A).filter (fun m => g m = 0)
  let Z_post := (Finset.Icc (A + 1) (A + (N - A))).filter (fun m => g m = 0)
  have h_icc : Finset.Icc 0 N ⊆ Finset.Icc 0 A ∪ Finset.Icc (A + 1) (A + (N - A)) := by {
    intro m hm
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    by_cases hle : m ≤ A
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hle⟩)
    · have hAm : A < m := lt_of_not_ge hle
      exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hAm,
        (Nat.add_sub_of_le (le_trans (le_of_lt hAm) hmN)).symm ▸ hmN⟩)
  }
  have h_sub : (Finset.Icc 0 N).filter (fun m => g m = 0) ⊆ Z_pre ∪ Z_post := by {
    rw [← Finset.filter_union]
    exact Finset.filter_subset_filter _ h_icc
  }
  have hZ_le := (Finset.card_le_card h_sub).trans (Finset.card_union_le Z_pre Z_post)
  have h_pre : Z_pre.card ≤ A + 1 :=
    (Finset.card_filter_le _ _).trans_eq (by { rw [Nat.card_Icc, Nat.sub_zero] })
  have h_post : (K + 1) * Z_post.card ≤ (N - A) + K :=
    isVanEckFrom_small_interval_free_zeros_window_bound g M_0 A K A (N - A) h_rec
      (b01_f2_avoid_small_imp_zero_or_gt g A K h_avoid) (max_le hMA le_rfl)
  calc (K + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card
    _ ≤ (K + 1) * (Z_pre.card + Z_post.card) := Nat.mul_le_mul_left (K + 1) hZ_le
    _ = (K + 1) * Z_pre.card + (K + 1) * Z_post.card := Nat.mul_add (K + 1) _ _
    _ ≤ (K + 1) * (A + 1) + ((N - A) + K) := Nat.add_le_add (Nat.mul_le_mul_left _ h_pre) h_post
    _ ≤ (K + 1) * (A + 1) + ((N - A) + (K + 1)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_succ K) (N - A)) _
    _ = (N - A) + (K + 1) * (A + 2) := by { ring }
}

/-- Hub: bounded tail multiplicity on `1..K` forces `K + 1` zero spacing and global zero ceiling. -/
theorem b01_f2_bounded_small_mult_zeros_ceiling (g : ℕ → ℕ) (M_0 N_0 K r : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_bdd : ∀ j ∈ Finset.Icc 1 K,
      ∀ N, ((Finset.Ioc N_0 N).filter (fun m => g m = j)).card ≤ r) :
    ∃ A ≥ max M_0 N_0,
      (∀ z_1 z_2, A < z_1 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 → K + 1 ≤ z_2 - z_1) ∧
      ∀ N, (K + 1) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤
        (N - A) + (K + 1) * (A + 2) := by {
  rcases b01_f2_uniform_small_range_cutoff g N_0 K r h_bdd with ⟨A_0, hA0, h_av0⟩
  have hMA : M_0 ≤ max M_0 A_0 := le_max_left M_0 A_0
  have h_av : ∀ m > max M_0 A_0, ∀ j, 1 ≤ j → j ≤ K → g m ≠ j :=
    fun m hm => h_av0 m (lt_of_le_of_lt (le_max_right M_0 A_0) hm)
  exact ⟨max M_0 A_0, max_le hMA (le_trans hA0 (le_max_right M_0 A_0)),
    fun z_1 z_2 => b01_f2_small_avoid_zero_spacing g M_0 _ K z_1 z_2 h_rec hMA h_av,
    fun N => b01_f2_small_avoid_zeros_upper_bound g M_0 _ K N h_rec hMA h_av⟩
}
