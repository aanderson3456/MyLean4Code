/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B04 — Facet F3 (`OnlyEvenAfter` Collapse): `O(√N)` Zero-Count Collapse Under `OnlyEvenFrom`.
-/
import Crystals.B04.F1
import Crystals.B04.F2

open R05Sub05

/-- **Triangular Sum Floor on Distinct Naturals**: `S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x`. -/
theorem b04_f3_distinct_nat_sum_ge_tri (S : Finset ℕ) :
    S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by {
  induction hn : S.card generalizing S with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (hn.symm ▸ Nat.succ_pos k)
    let m := S.max' hne
    have hm : m ∈ S := Finset.max'_mem S hne
    have hcard : (S.erase m).card = k := by {
      rw [Finset.card_erase_of_mem hm, hn, Nat.add_sub_cancel] }
    have hkm : k ≤ m := le_trans (le_of_eq hcard.symm) (le_trans (Finset.card_le_card (fun x hx =>
      Finset.mem_range.mpr (lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx)))) (le_of_eq (Finset.card_range m)))
    have htri : (k + 1) * k = k * (k - 1) + 2 * k := by {
      rcases k with _ | j
      · rfl
      · rw [Nat.add_sub_cancel]
        ring }
    rw [Nat.add_sub_cancel, htri, ← Finset.add_sum_erase S (fun x => x) hm]
    exact le_trans (Nat.add_le_add (ih (S.erase m) hcard) (Nat.mul_le_mul_left 2 hkm))
      (le_of_eq (by { ring })) }

/-- **Triangular-to-`√` & Quadratic Transfer**: converts `t * (t - 1) ≤ K` into `√K` and `a^2`. -/
lemma b04_f3_tri_le_to_sqrt_and_sq (a t d K : ℕ) (ha : a ≤ t + d) (ht : t * (t - 1) ≤ K) :
    a ≤ Nat.sqrt K + (d + 1) ∧ a * a ≤ 2 * K + 2 * (d + 1) * (d + 1) := by {
  have ht1 : (t - 1) * (t - 1) ≤ K := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le t 1)) ht
  have ha' : a ≤ (t - 1) + (d + 1) := le_trans ha (le_trans
    (Nat.add_le_add_right (Nat.sub_le_iff_le_add.mp (le_refl (t - 1))) d) (le_of_eq (by { ring })))
  have hsq : ∀ x y : ℕ, (x + y) * (x + y) ≤ 2 * (x * x) + 2 * (y * y) := fun x y => by {
    rcases le_total x y with h | h
    · rw [← Nat.add_sub_of_le h]
      exact le_trans (Nat.le_add_right _ ((y - x) * (y - x))) (le_of_eq (by { ring }))
    · rw [← Nat.add_sub_of_le h]
      exact le_trans (Nat.le_add_right _ ((x - y) * (x - y))) (le_of_eq (by { ring })) }
  refine ⟨le_trans ha' (Nat.add_le_add_right (Nat.le_sqrt.mpr ht1) (d + 1)),
    le_trans (Nat.mul_le_mul ha' ha') (le_trans (hsq (t - 1) (d + 1)) ?_)⟩
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht1) _ }

/-- **Zero-Predecessor Injectivity & Triangular Sum Floor**: `z ↦ g (z - 1)` is injective on
`Z_tail = (Finset.Ioc z_0 N).filter (g · = 0)`, forcing `|Z_tail|(|Z_tail| - 1) ≤ 2 ∑_{n≤N} g`. -/
theorem b04_f3_zero_pred_values_inj_and_sum_lb (g : ℕ → ℕ) (M_0 z_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hMz : M_0 ≤ z_0) :
    Set.InjOn (fun z => g (z - 1)) (((Finset.Ioc z_0 N).filter (fun z => g z = 0)) : Set ℕ) ∧
      ((Finset.Ioc z_0 N).filter (fun z => g z = 0)).card *
        (((Finset.Ioc z_0 N).filter (fun z => g z = 0)).card - 1) ≤
        2 * ∑ n ∈ Finset.range (N + 1), g n := by {
  let Z := (Finset.Ioc z_0 N).filter (fun z => g z = 0)
  have hpred : ∀ z ∈ Z, 1 ≤ z ∧ z - 1 + 1 = z ∧ M_0 ≤ z - 1 ∧ z - 1 < N + 1 := fun z hz => by {
    have hzi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1
    have h1 : 1 ≤ z := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le z_0) hzi.1)
    exact ⟨h1, Nat.sub_add_cancel h1, Nat.le_trans hMz (Nat.le_pred_of_lt hzi.1),
      Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le z 1) hzi.2)⟩ }
  have hfirst : ∀ z ∈ Z, ∀ i < z - 1, g i ≠ g (z - 1) := fun z hz =>
    (isVanEckFrom_zero_iff_first_occ g M_0 (z - 1) h_rec (hpred z hz).2.2.1).mp
      ((hpred z hz).2.1.symm ▸ (Finset.mem_filter.mp hz).2)
  have hinj : Set.InjOn (fun z => g (z - 1)) (Z : Set ℕ) := fun z_1 hz1 z_2 hz2 heq => by {
    rcases lt_trichotomy z_1 z_2 with hlt | rfl | hgt
    · exact False.elim (hfirst z_2 (Finset.mem_coe.mp hz2) (z_1 - 1)
        (Nat.sub_lt_sub_right (hpred z_1 (Finset.mem_coe.mp hz1)).1 hlt) heq)
    · rfl
    · exact False.elim (hfirst z_1 (Finset.mem_coe.mp hz1) (z_2 - 1)
        (Nat.sub_lt_sub_right (hpred z_2 (Finset.mem_coe.mp hz2)).1 hgt) heq.symm) }
  have hpinj : Set.InjOn (fun z => z - 1) (Z : Set ℕ) := fun z_1 hz1 z_2 hz2 heq =>
    (hpred z_1 (Finset.mem_coe.mp hz1)).2.1.symm.trans
      ((congrArg (· + 1) heq).trans (hpred z_2 (Finset.mem_coe.mp hz2)).2.1)
  refine ⟨hinj, ?_⟩
  change Z.card * (Z.card - 1) ≤ 2 * ∑ n ∈ Finset.range (N + 1), g n
  rw [← Finset.card_image_of_injOn hinj]
  refine le_trans (b04_f3_distinct_nat_sum_ge_tri _) ?_
  rw [Finset.sum_image hinj, ← Finset.sum_image hpinj]
  exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (fun m hm => by {
    rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
    exact Finset.mem_range.mpr (hpred z hz).2.2.2 })) }

/-- **Prefix-Tail Zero Split**: zeros in `[0, N]` exceed tail zeros in `(z_0, N]` by `≤ z_0 + 1`. -/
lemma b04_f3_range_zeros_card_le_tail_add (g : ℕ → ℕ) (z_0 N : ℕ) :
    ((Finset.range (N + 1)).filter (fun z => g z = 0)).card ≤
      ((Finset.Ioc z_0 N).filter (fun z => g z = 0)).card + (z_0 + 1) := by {
  refine le_trans (Finset.card_le_card (fun z hz => ?_)) (le_trans (Finset.card_union_le
    ((Finset.Ioc z_0 N).filter (fun z => g z = 0)) (Finset.range (z_0 + 1)))
    (by { rw [Finset.card_range] }))
  rcases Finset.mem_filter.mp hz with ⟨hzr, hz0⟩
  rcases le_or_gt z z_0 with hle | hgt
  · exact Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hgt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hzr)⟩, hz0⟩) }

/-- **`O(√N)` Zero-Count Collapse Under `OnlyEvenFrom`**: unites `F1` & `F2` to cap all zeros. -/
theorem b04_f3_onlyEvenFrom_zeros_sqrt_bound (g : ℕ → ℕ) (M_0 A z_0 N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ((Finset.Ioc z_0 N).filter (fun z => g z = 0)).card *
        (((Finset.Ioc z_0 N).filter (fun z => g z = 0)).card - 1) ≤
      2 * (∑ n ∈ Finset.range (z_0 + 1), g n) + 2 * (2 * prefixMaxFn g z_0 + 1) * N ∧
    ((Finset.range (N + 1)).filter (fun z => g z = 0)).card ≤
      Nat.sqrt (2 * (∑ n ∈ Finset.range (z_0 + 1), g n) +
        2 * (2 * prefixMaxFn g z_0 + 1) * N) + (z_0 + 2) ∧
    ((Finset.range (N + 1)).filter (fun z => g z = 0)).card *
        ((Finset.range (N + 1)).filter (fun z => g z = 0)).card ≤
      4 * (∑ n ∈ Finset.range (z_0 + 1), g n) + 2 * (z_0 + 2) * (z_0 + 2) +
        4 * (2 * prefixMaxFn g z_0 + 1) * N := by {
  have hlin := b04_f2_prefix_sum_linear g M_0 z_0 N (z_0 % 2) (prefixMaxFn g z_0) h_rec
    (Nat.le_trans hMA hAz) (Nat.mod_lt z_0 Nat.zero_lt_two)
    (fun m _ hm => b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev hMA hAz hz0 m hm)
  have htail := le_trans (b04_f3_zero_pred_values_inj_and_sum_lb g M_0 z_0 N h_rec
    (Nat.le_trans hMA hAz)).2 (le_trans (Nat.mul_le_mul_left 2 hlin) (le_of_eq
      ((Nat.mul_add 2 _ _).trans (congrArg (2 * _ + ·) (Nat.mul_assoc 2 _ _).symm))))
  have htr := b04_f3_tri_le_to_sqrt_and_sq _ _ (z_0 + 1) _
    (b04_f3_range_zeros_card_le_tail_add g z_0 N) htail
  exact ⟨htail, htr.1, le_trans htr.2 (le_of_eq (by { ring }))⟩ }

/-- **Universal `O(√N)` Zero-Count & Zero-Density Collapse**: `Z(N)^2 = O(N)` and `Z(N) = o(N)`. -/
theorem b04_f3_onlyEvenFrom_all_zeros_sqrt_cor (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A) (hMA : M_0 ≤ A) :
    (∃ C_0 C_1, ∀ N, ((Finset.range (N + 1)).filter (fun z => g z = 0)).card *
        ((Finset.range (N + 1)).filter (fun z => g z = 0)).card ≤ C_0 + C_1 * N) ∧
    (∀ k, ∃ N_1, ∀ N ≥ N_1, k * ((Finset.range (N + 1)).filter (fun z => g z = 0)).card ≤ N) := by {
  let Z : ℕ → ℕ := fun N => ((Finset.range (N + 1)).filter (fun z => g z = 0)).card
  have hquad : ∃ C_0 C_1, ∀ N, Z N * Z N ≤ C_0 + C_1 * N := by {
    classical
    by_cases hz : ∃ z_0 ≥ A, g z_0 = 0
    · rcases hz with ⟨z_0, hAz, hz0⟩
      exact ⟨_, _, fun N =>
        (b04_f3_onlyEvenFrom_zeros_sqrt_bound g M_0 A z_0 N h_rec h_ev hMA hAz hz0).2.2⟩
    · refine ⟨A * A, 0, fun N => ?_⟩
      have hc : Z N ≤ A := le_trans (Finset.card_le_card (fun z hzm => Finset.mem_range.mpr
        (lt_of_not_ge (fun hle => hz ⟨z, hle, (Finset.mem_filter.mp hzm).2⟩))))
        (le_of_eq (Finset.card_range A))
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.mul_le_mul hc hc }
  rcases hquad with ⟨C_0, C_1, hC⟩
  refine ⟨⟨C_0, C_1, hC⟩, fun k => ⟨k * k * (C_0 + C_1) + 1, fun N hN =>
    le_of_not_gt (fun hlt => not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt hlt hlt) ?_)⟩⟩
  calc (k * Z N) * (k * Z N) = k * k * (Z N * Z N) := by { ring }
    _ ≤ k * k * (C_0 + C_1 * N) := Nat.mul_le_mul_left (k * k) (hC N)
    _ ≤ k * k * (C_0 * N + C_1 * N) := Nat.mul_le_mul_left (k * k) (Nat.add_le_add_right
        (Nat.le_mul_of_pos_right C_0 (lt_of_lt_of_le (Nat.succ_pos _) hN)) _)
    _ = (k * k * (C_0 + C_1)) * N := by { ring }
    _ ≤ N * N := Nat.mul_le_mul_right N (le_trans (Nat.le_succ _) hN) }
