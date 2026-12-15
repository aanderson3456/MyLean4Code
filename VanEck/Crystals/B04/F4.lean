/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B04 — Facet F4: Zero-Density Vanishing, Zero-Free Runs & `B = 0` Refutation. -/
import Crystals.B04.F1
import Crystals.B04.F2

open R05Sub05 Finset

/-- Distinct-elements triangular floor: `V.card * (V.card - 1) ≤ 2 * ∑ v ∈ V, v`. -/
lemma b04_f4_card_mul_pred_le_two_sum (V : Finset ℕ) :
    V.card * (V.card - 1) ≤ 2 * ∑ v ∈ V, v := by {
  refine induction_on_max V (Nat.zero_le _) (fun a s hgt ih => ?_)
  have hna : a ∉ s := fun ha => lt_irrefl a (hgt a ha)
  rw [card_insert_of_notMem hna, sum_insert hna, Nat.mul_add, Nat.add_sub_cancel]
  cases hc : s.card with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [hc, Nat.add_sub_cancel] at ih
    exact le_trans (le_of_eq (by { ring })) (Nat.add_le_add (Nat.mul_le_mul_left 2 ((by {
      simpa [hc] using card_le_card (fun x hx => mem_range.mpr (hgt x hx)) }) : j + 1 ≤ a)) ih)
}

/-- Distinct-birth quadratic ceiling on `fromZeroIdx g A N` under `OnlyEvenFrom g A`. -/
theorem b04_f4_onlyEvenFrom_tail_zeros_sq_le (g : ℕ → ℕ) (M_0 A z_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    (fromZeroIdx g A N).card * ((fromZeroIdx g A N).card - 1) ≤
      2 * (∑ n ∈ range (A + 1), g n) + 2 * (2 * prefixMaxFn g z_0 + 1) * N := by {
  let S := fromZeroIdx g A N
  have hf : ∀ m ∈ S, ∀ i < m, g i ≠ g m := fun m hm => (isVanEckFrom_zero_iff_first_occ g M_0 m
    h_rec (le_trans hMA (mem_Ico.mp (mem_filter.mp hm).1).1)).mp (mem_filter.mp hm).2
  have hinj : Set.InjOn g (S : Set ℕ) := fun x hx y hy heq => by {
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact False.elim (hf y hy x hlt heq)
    · rfl
    · exact False.elim (hf x hx y hgt heq.symm) }
  calc S.card * (S.card - 1) ≤ 2 * ∑ m ∈ S, g m := by {
        simpa [card_image_of_injOn hinj, sum_image hinj] using
          b04_f4_card_mul_pred_le_two_sum (S.image g) }
    _ ≤ 2 * ∑ n ∈ range (N + 1), g n := Nat.mul_le_mul_left 2 (sum_le_sum_of_subset
        (fun m hm => mem_range.mpr (Nat.lt_succ_of_lt (mem_Ico.mp (mem_filter.mp hm).1).2)))
    _ ≤ 2 * (∑ n ∈ range (A + 1), g n) + 2 * (2 * prefixMaxFn g z_0 + 1) * N :=
        le_trans (Nat.mul_le_mul_left 2 (b04_f2_prefix_sum_linear g M_0 A N (z_0 % 2)
          (prefixMaxFn g z_0) h_rec hMA (Nat.mod_lt z_0 Nat.two_pos) (fun m _ hm =>
            b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev hMA hAz hz0 m hm)))
          (le_of_eq (by { ring }))
}

/-- Quadratic-to-linear vanishing: `z * (z - 1) ≤ c + d * N` and `Z ≤ u + z` force `K * Z ≤ N`. -/
lemma b04_f4_quad_ceiling_imp_linear (K u c d N Z z : ℕ) (hZ : Z ≤ u + z)
    (hq : z * (z - 1) ≤ c + d * N) (hN : 2 * (K * (u + 1)) + 4 * K * K * (c + d) + 1 ≤ N) :
    K * Z ≤ N := by {
  by_contra hlt
  have hZ' : Z ≤ u + 1 + (z - 1) := le_trans hZ (le_trans
    (Nat.add_le_add_left (Nat.le_add_of_sub_le (le_refl (z - 1))) u) (le_of_eq (by { ring })))
  have hN1 : N ≤ 2 * K * (z - 1) := Nat.le_of_add_le_add_left (calc
    N + N ≤ 2 * (K * (u + 1 + (z - 1))) := le_trans (le_of_eq (by { ring })) (Nat.mul_le_mul_left 2
        (le_trans (le_of_lt (lt_of_not_ge hlt)) (Nat.mul_le_mul_left K hZ')))
    _ ≤ N + 2 * K * (z - 1) := le_trans (le_of_eq (by { ring })) (Nat.add_le_add_right
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_succ _) hN)) _))
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) hN
  exact not_lt_of_ge (Nat.le_of_mul_le_mul_right (calc
    N * N ≤ 4 * K * K * (z * (z - 1)) := le_trans (Nat.mul_le_mul (le_trans hN1
        (Nat.mul_le_mul_left _ (Nat.sub_le z 1))) hN1) (le_of_eq (by { ring }))
    _ ≤ (4 * K * K * (c + d)) * N := le_trans (Nat.mul_le_mul_left _ (le_trans hq
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right c hNpos) _))) (le_of_eq (by { ring })))
    hNpos) (lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left _ _)) hN)
}

/-- Zero-density vanishing under `OnlyEvenFrom`: for every `K`, eventually `K * Z(N) ≤ N`. -/
theorem b04_f4_onlyEvenFrom_zero_density_vanishes (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A) (hMA : M_0 ≤ A) :
    ∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).filter (fun n => g n = 0)).card ≤ N := by {
  intro K
  by_cases hex : ∃ z_0 ≥ A, g z_0 = 0
  · rcases hex with ⟨z_0, hAz, hz0⟩
    refine ⟨_, fun N hN => b04_f4_quad_ceiling_imp_linear K (A + 1)
      (2 * ∑ n ∈ range (A + 1), g n) (2 * (2 * prefixMaxFn g z_0 + 1)) N _ _ ?_
      (b04_f4_onlyEvenFrom_tail_zeros_sq_le g M_0 A z_0 N h_rec h_ev hMA hAz hz0) hN⟩
    refine le_trans (card_le_card (t := range (A + 1) ∪ (fromZeroIdx g A N).image (· + 1))
      (fun n hn => ?_)) (le_trans (card_union_le _ _)
        (by { simpa [card_range] using Nat.add_le_add_left card_image_le (A + 1) }))
    rcases n with _ | m
    · exact mem_union_left _ (mem_range.mpr (Nat.succ_pos A))
    · rcases lt_or_ge m A with h1 | h2
      · exact mem_union_left _ (mem_range.mpr (Nat.succ_lt_succ h1))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨h2,
          Nat.lt_of_succ_lt_succ (mem_range.mp (mem_filter.mp hn).1)⟩, (mem_filter.mp hn).2⟩))
  · refine ⟨K * A, fun N hN => le_trans (Nat.mul_le_mul_left K ?_) hN⟩
    simpa [card_range] using card_le_card (fun n hn => by_contra (fun hlt =>
      hex ⟨n, le_of_not_gt (mt mem_range.mpr hlt), (mem_filter.mp hn).2⟩))
}

/-- Arbitrarily long zero-free runs under `OnlyEvenFrom`: every length `L` occurs above `A`. -/
theorem b04_f4_onlyEvenFrom_arb_long_zero_free_runs (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A) (hMA : M_0 ≤ A) :
    ∀ L, ∃ a ≥ A, ∀ m ∈ Ico a (a + L), g m ≠ 0 := by {
  intro L
  rcases b04_f4_onlyEvenFrom_zero_density_vanishes g M_0 A h_rec h_ev hMA (2 * (L + 1)) with
    ⟨N_K, hNK⟩
  let T := N_K + A + 1
  let Z := (range (A + T * (L + 1) + 1)).filter (fun m => g m = 0)
  have hTm : T ≤ T * (L + 1) := Nat.le_mul_of_pos_right T (Nat.succ_pos L)
  have hs : ∀ k t, k < t → A + k * (L + 1) + L < A + t * (L + 1) := fun k t hkt =>
    lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_one L) _) (le_trans (le_of_eq (by { ring }))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_one_le_of_lt hkt)) A))
  by_contra hno
  have hex : ∀ j, ∃ m ∈ Ico (A + j * (L + 1)) (A + j * (L + 1) + L), g m = 0 := fun j =>
    by_contra (fun h => hno ⟨A + j * (L + 1), Nat.le_add_right A _, fun m hm hz => h ⟨m, hm, hz⟩⟩)
  have hmono : StrictMono (fun j => (hex j).choose) := fun i j hij => lt_of_lt_of_le (lt_trans
    (mem_Ico.mp (hex i).choose_spec.1).2 (hs i j hij)) (mem_Ico.mp (hex j).choose_spec.1).1
  have hT_le : T ≤ Z.card := by {
    rw [← card_range T, ← card_image_of_injective (range T) hmono.injective]
    refine card_le_card (fun m hm => ?_)
    rcases mem_image.mp hm with ⟨j, hj, rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (lt_trans
      (mem_Ico.mp (hex j).choose_spec.1).2 (hs j T (mem_range.mp hj)))), (hex j).choose_spec.2⟩ }
  exact Nat.not_succ_le_self A (le_trans (Nat.add_le_add_right (Nat.le_add_left A N_K) 1)
    (le_trans hTm (Nat.le_of_add_le_add_right (le_trans (le_of_eq (by { ring })) (le_trans
      (Nat.mul_le_mul_left _ hT_le) (hNK _ (le_trans (le_trans (Nat.le_add_right N_K A)
        (Nat.le_succ _)) (le_trans hTm (Nat.le_add_left _ A)))))))))
}

/-- `B = 0` subtrack refutation: zero-parity subtrack cannot vanish from `z_0` onward. -/
theorem b04_f4_onlyEvenFrom_zero_subtrack_false (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hsub0 : ∀ m ≥ z_0, m % 2 = z_0 % 2 → g m = 0) : False := by {
  have hze : ∀ k, g (z_0 + 2 * k) = 0 := fun k =>
    hsub0 _ (Nat.le_add_right z_0 _) (Nat.add_mul_mod_self_left z_0 2 k)
  have hgap2 : ∀ k, 0 < g (z_0 + 2 * k + 1) → g (z_0 + 2 * k + 3) = 2 := fun k hk => by {
    simpa [Nat.add_sub_cancel_left] using isVanEckFrom_eq_gap_of_consec g M_0 (z_0 + 2 * k)
      (z_0 + 2 * k + 2) h_rec (le_trans (le_trans hMA hAz) (le_trans (Nat.le_add_right z_0 _)
        (Nat.le_add_right _ 2))) (Nat.lt_add_of_pos_right Nat.two_pos)
      ((hze k).trans (hze (k + 1)).symm) (fun j hj1 hj2 => (Nat.le_antisymm
        (Nat.lt_succ_iff.mp hj2) hj1).symm ▸ (hze (k + 1)).symm ▸ Nat.ne_of_gt hk) }
  have hg3 : g (z_0 + 3) = 2 := hgap2 0 (b04_f1_zero_parity_pos_next_and_same_parity_anchor g M_0 A
    z_0 h_rec h_ev hMA hAz (hze 0) z_0 le_rfl rfl).2.1
  exact Nat.lt_irrefl 0 ((hze 3) ▸ (isVanEckFrom_pos_iff_seen g M_0 (z_0 + 5) h_rec (le_trans
    (le_trans hMA hAz) (Nat.le_add_right z_0 5))).mpr ⟨z_0 + 3, Nat.lt_add_of_pos_right
    Nat.two_pos, hg3.trans (hgap2 1 (hg3.symm ▸ Nat.two_pos)).symm⟩)
}

/-- `B = 0` prefix-max refutation: `prefixMaxFn g z_0 = 0` is impossible under `OnlyEvenFrom`. -/
theorem b04_f4_onlyEvenFrom_zero_prefixMax_false (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A) (hMA : M_0 ≤ A) (hAz : A ≤ z_0)
    (hz0 : g z_0 = 0) (hpm : prefixMaxFn g z_0 = 0) : False := by {
  exact b04_f4_onlyEvenFrom_zero_subtrack_false g M_0 A z_0 h_rec h_ev hMA hAz (fun m _ hm =>
    Nat.eq_zero_of_le_zero (hpm ▸ b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev
      hMA hAz hz0 m hm))
}
