/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 05.06: `{1..K}`-Free `(K + 1)`-Spaced Zeros & Upgraded `1 / (2(K + 2))` Quadratic Sum Cap.
-/
import Roads.Road05_ForbiddenSetsAndPalettes
import Roads.Road03_NonlinearForestPotentials

namespace R05Sub06
/-! ## Section 1: `{1..K}`-Free `(K + 1)`-Spaced Zeros & Shifted Birth-Index Sum Floor -/
/-- Consecutive zeros `z_1 < z_2` (`max M_0 N_0 ≤ z_2`) obey `g (z_2 + 1) = z_2 - z_1 ≥ K + 1`. -/
theorem small_interval_free_consec_zero_gap (g : ℕ → ℕ) (M_0 N_0 K z_1 z_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ m > N_0, g m = 0 ∨ K < g m)
    (hz2_cut : max M_0 N_0 ≤ z_2) (hlt : z_1 < z_2) (hz1 : g z_1 = 0) (hz2 : g z_2 = 0)
    (h_no_mid : ∀ k, z_1 < k → k < z_2 → g k ≠ 0) :
    g (z_2 + 1) = z_2 - z_1 ∧ K + 1 ≤ z_2 - z_1 := by {
  have h_gap : g (z_2 + 1) = z_2 - z_1 :=
    isVanEckFrom_eq_gap_of_consec g M_0 z_1 z_2 h_rec (by { omega }) hlt (hz1.trans hz2.symm)
      (fun k hk1 hk2 => hz2 ▸ h_no_mid k hk1 hk2)
  have h_fr := h_free (z_2 + 1) (by { omega })
  exact ⟨h_gap, by { omega }⟩
}

/-- Any two zeros `z_1 < z_2` (`max M_0 N_0 ≤ z_2`) satisfy `K + 1 ≤ z_2 - z_1`, making
`fromZeroIdx g A N` `(K + 1)`-spaced whenever `max M_0 N_0 ≤ A + 2`. -/
theorem small_interval_free_zero_dist_and_fromZeroIdx (g : ℕ → ℕ) (M_0 N_0 K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ m > N_0, g m = 0 ∨ K < g m) :
    (∀ z_1 z_2, max M_0 N_0 ≤ z_2 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 → K + 1 ≤ z_2 - z_1) ∧
      (∀ A N, max M_0 N_0 ≤ A + 2 →
        ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → K + 1 ≤ y - x) := by {
  have h_pair : ∀ z_1 z_2, max M_0 N_0 ≤ z_2 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 →
      K + 1 ≤ z_2 - z_1 := fun z_1 z_2 hz2_cut hlt hz1 hz2 => by {
    let Zprev := (Finset.Icc z_1 (z_2 - 1)).filter (fun k => g k = 0)
    have hne : Zprev.Nonempty :=
      ⟨z_1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by { omega }⟩, hz1⟩⟩
    have hzp_f := Finset.mem_filter.mp (Finset.max'_mem Zprev hne)
    have hzp_i := Finset.mem_Icc.mp hzp_f.1
    have hc := small_interval_free_consec_zero_gap g M_0 N_0 K (Zprev.max' hne) z_2 h_rec h_free
      hz2_cut (by { omega }) hzp_f.2 hz2 (fun k hk1 hk2 hgk0 => by {
        have hle := Finset.le_max' Zprev k
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hgk0⟩)
        omega })
    omega }
  refine ⟨h_pair, fun A N hA x hx y hy hxy => ?_⟩
  have hxf := Finset.mem_filter.mp hx
  have hxi := Finset.mem_Ico.mp hxf.1
  have h_z := h_pair (x + 1) (y + 1) (by { omega }) (by { omega }) hxf.2 (Finset.mem_filter.mp hy).2
  omega
}

/-- Maximum of a nonempty `d`-spaced `S : Finset ℕ` above `A` is at least `A + d * (|S| - 1)`. -/
lemma d_spaced_max_ge {S : Finset ℕ} {A d : ℕ} (hne : S.Nonempty)
    (hA : ∀ x ∈ S, A ≤ x) (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ y - x) :
    d * (S.card - 1) ≤ S.max' hne - A := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k' + 2 =>
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      let S' := S.erase m
      have hS'_card : S'.card = k' + 1 := (Finset.card_erase_of_mem hm_mem).trans (by { omega })
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by { omega })
      have h_ih := ih (k' + 1) (by { omega }) hS'_ne (fun x hx => hA x (Finset.erase_subset m S hx))
        (fun x hx y hy => hsp x (Finset.erase_subset m S hx) y (Finset.erase_subset m S hy))
        hS'_card
      have hm'_er := Finset.mem_erase.mp (Finset.max'_mem S' hS'_ne)
      have hm'_lt := Nat.lt_of_le_of_ne (Finset.le_max' S _ hm'_er.2) hm'_er.1
      have h_gap : d ≤ m - S'.max' hS'_ne := hsp _ hm'_er.2 m hm_mem hm'_lt
      have hm'_A : A ≤ S'.max' hS'_ne := hA _ hm'_er.2
      have h_alg : d * (k' + 1) = d * k' + d := by { ring }
      change d * k' ≤ S'.max' hS'_ne - A at h_ih
      change d * (k' + 1) ≤ m - A
      omega
}

/-- General `d`-spaced shifted sum floor: `d * |S| * (|S| - 1) ≤ 2 * ∑_{x ∈ S} (x - A)`. -/
theorem d_spaced_sum_sub_ge (S : Finset ℕ) (A d : ℕ)
    (hA : ∀ x ∈ S, A ≤ x) (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ y - x) :
    d * S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, (x - A) := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hm_ge := d_spaced_max_ge hne hA hsp
      rw [h_card, Nat.add_sub_cancel] at hm_ge
      have h_ih := ih k' (Nat.lt_succ_self k') (S.erase m)
        (fun x hx => hA x (Finset.erase_subset m S hx))
        (fun x hx y hy => hsp x (Finset.erase_subset m S hx) y (Finset.erase_subset m S hy))
        ((Finset.card_erase_of_mem hm_mem).trans (by { omega }))
      rw [← Finset.add_sum_erase S (fun x => x - A) hm_mem, Nat.add_sub_cancel]
      refine (le_of_eq ?_).trans ((Nat.add_le_add (Nat.mul_le_mul_left 2 hm_ge) h_ih).trans_eq
        (Nat.mul_add 2 _ _).symm)
      cases k' with
      | zero => simp
      | succ k'' =>
        rw [Nat.add_sub_cancel]
        ring
}

/-- `{1..K}`-free shifted birth-index sum floor: `(K + 1) * Z * (Z - 1) ≤ 2 * ∑ (m - A)`. -/
theorem small_interval_free_zero_shift_sum_ge (g : ℕ → ℕ) (M_0 N_0 K A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ m > N_0, g m = 0 ∨ K < g m)
    (hA : max M_0 N_0 ≤ A + 2) :
    (K + 1) * (fromZeroIdx g A N).card * ((fromZeroIdx g A N).card - 1) ≤
      2 * ∑ m ∈ fromZeroIdx g A N, (m - A) := by {
  exact d_spaced_sum_sub_ge (fromZeroIdx g A N) A (K + 1)
    (fun m hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
    ((small_interval_free_zero_dist_and_fromZeroIdx g M_0 N_0 K h_rec h_free).2 A N hA)
}

/-! ## Section 2: Upgraded `1 / (2(K + 2))` Quadratic Return-Forest Sum Cap -/
/-- General `(K + 1)`-spaced windowed return-forest packing bound on `[A, N)` (`M_0 ≤ A`). -/
theorem isVanEckFrom_window_sum_le_spaced (g : ℕ → ℕ) (M_0 K A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hsp : ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → K + 1 ≤ y - x) :
    2 * ∑ m ∈ Finset.Ico A N, g (m + 1) +
        (K + 1) * (fromZeroIdx g A N).card * ((fromZeroIdx g A N).card - 1) +
        (fromLastIdx g A N).card * ((fromLastIdx g A N).card - 1) ≤
      2 * ((fromLastIdx g A N).card * (N - A - 1)) +
        2 * ∑ p ∈ fromPreAnchorIdx g A N, (A - p) := by {
  have h_sum := isVanEckFrom_sum_succ_eq g M_0 A N h_rec hA
  have hZ_A : ∀ x ∈ fromZeroIdx g A N, A ≤ x :=
    fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
  have hZ_lo := d_spaced_sum_sub_ge (fromZeroIdx g A N) A (K + 1) hZ_A hsp
  have hL_hi := fromLastIdx_two_mul_sum_sub_le g A N
  have hZ_sh : ∑ x ∈ fromZeroIdx g A N, (x - A) + (fromZeroIdx g A N).card * A =
      ∑ x ∈ fromZeroIdx g A N, x := by {
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hZ_A x hx)) }
  have hL_sh : ∑ p ∈ fromLastIdx g A N, (p - A) + (fromLastIdx g A N).card * A =
      ∑ p ∈ fromLastIdx g A N, p := by {
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p hp =>
      Nat.sub_add_cancel (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1) }
  have hP_sh : ∑ p ∈ fromPreAnchorIdx g A N, (A - p) + ∑ p ∈ fromPreAnchorIdx g A N, p =
      (fromPreAnchorIdx g A N).card * A := by {
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun p hp =>
      Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)))).trans
        ((Finset.sum_const A).trans (smul_eq_mul _ _)) }
  have hLA : (fromLastIdx g A N).card * A =
      (fromZeroIdx g A N).card * A + (fromPreAnchorIdx g A N).card * A :=
    (congrArg (· * A) (isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA)).trans (add_mul _ _ A)
  omega
}

/-- Completing-the-square vertex cap `Z * (U - (K + 2) * Z) ≤ U ^ 2 / (4 * (K + 2))` & parabola. -/
lemma quad_vertex_and_parabola {M K U Z : ℕ} (hle : (K + 2) * Z ≤ U)
    (hcap : 2 * M ≤ Z * (U - (K + 2) * Z)) :
    Z * (U - (K + 2) * Z) ≤ U ^ 2 / (4 * (K + 2)) ∧
      4 * ((K : ℤ) + 2) * (2 * (M : ℤ)) + (2 * ((K : ℤ) + 2) * (Z : ℤ) - (U : ℤ)) ^ 2 ≤
        (U : ℤ) ^ 2 := by {
  have h_id : ((4 * (K + 2) * (Z * (U - (K + 2) * Z)) : ℕ) : ℤ) +
      (2 * ((K : ℤ) + 2) * (Z : ℤ) - (U : ℤ)) ^ 2 = ((U ^ 2 : ℕ) : ℤ) := by {
    push_cast [Int.ofNat_sub hle]
    ring }
  have h_sq : Z * (U - (K + 2) * Z) * (4 * (K + 2)) ≤ U ^ 2 := by {
    have h_nn : 0 ≤ (2 * ((K : ℤ) + 2) * (Z : ℤ) - (U : ℤ)) ^ 2 := sq_nonneg _
    have h1 : 4 * (K + 2) * (Z * (U - (K + 2) * Z)) ≤ U ^ 2 := Int.ofNat_le.mp (by { linarith })
    exact (by { ring } : Z * (U - (K + 2) * Z) * (4 * (K + 2)) = _).trans_le h1 }
  have hm : 2 * (M : ℤ) ≤ ((Z * (U - (K + 2) * Z) : ℕ) : ℤ) := by { exact_mod_cast hcap }
  push_cast at h_id
  exact ⟨(Nat.le_div_iff_mul_le (by { omega })).mpr h_sq, by { nlinarith }⟩
}

/-- Cardinality and `(K + 2) * Z ≤ 2 * W + K` non-truncation bounds for `(K + 1)`-spaced zeros. -/
lemma isVanEckFrom_spaced_zero_card_bound (g : ℕ → ℕ) (M_0 K A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hsp : ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → K + 1 ≤ y - x) :
    (fromZeroIdx g A N).card + (fromPreAnchorIdx g A N).card ≤ N - A ∧
      (K + 2) * (fromZeroIdx g A N).card ≤ 2 * (N - A) + K := by {
  have h_ZP_W : (fromZeroIdx g A N).card + (fromPreAnchorIdx g A N).card ≤ N - A := by {
    rw [← isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Nat.card_Ico A N) }
  refine ⟨h_ZP_W, ?_⟩
  match hZ : (fromZeroIdx g A N).card with
  | 0 => simp
  | 1 => omega
  | v + 2 =>
    have hne : (fromZeroIdx g A N).Nonempty := Finset.card_pos.mp (by { omega })
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).2
    have hmx := d_spaced_max_ge hne
      (fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1) hsp
    rw [hZ] at hmx
    change (K + 1) * (v + 1) ≤ _ at hmx
    have hid : (K + 2) * (v + 2) + K * v = 2 * ((K + 1) * (v + 1)) + 2 := by { ring }
    omega
}

/-- Post-depletion `(K + 1)`-spaced quadratic sum cap (`fromPreAnchorIdx g A N = ∅`):
`2 * ∑ g(m+1) ≤ Z * (2*W + K - (K + 2)*Z) ≤ (2*W + K)^2 / (4*(K + 2))` with exact `ℤ` parabola. -/
theorem isVanEckFrom_depletion_sum_cap_spaced (g : ℕ → ℕ) (M_0 K A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hsp : ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → K + 1 ≤ y - x)
    (hP0 : fromPreAnchorIdx g A N = ∅) :
    let W := N - A
    let Z := (fromZeroIdx g A N).card
    2 * ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ Z * (2 * W + K - (K + 2) * Z) ∧
      Z * (2 * W + K - (K + 2) * Z) ≤ (2 * W + K) ^ 2 / (4 * (K + 2)) ∧
      4 * ((K : ℤ) + 2) * (2 * ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ)) +
          (2 * ((K : ℤ) + 2) * (Z : ℤ) - (2 * (W : ℤ) + (K : ℤ))) ^ 2 ≤
        (2 * (W : ℤ) + (K : ℤ)) ^ 2 := by {
  have h_main := isVanEckFrom_window_sum_le_spaced g M_0 K A N h_rec hA hsp
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  rcases isVanEckFrom_spaced_zero_card_bound g M_0 K A N h_rec hA hsp with ⟨h_ZW, h_subZ⟩
  rw [hP0, Finset.card_empty, add_zero] at h_card h_ZW
  rw [hP0, Finset.sum_empty, mul_zero, add_zero, h_card] at h_main
  have hcap : 2 * ∑ m ∈ Finset.Ico A N, g (m + 1) ≤
      (fromZeroIdx g A N).card * (2 * (N - A) + K - (K + 2) * (fromZeroIdx g A N).card) := by {
    have hs := h_subZ
    generalize (fromZeroIdx g A N).card = Z at h_main h_ZW hs
    generalize N - A = W at h_main h_ZW hs
    cases Z with
    | zero => omega
    | succ u =>
      have h_eq : 2 * ((u + 1) * (W - 1)) = (u + 1) * (2 * W + K - (K + 2) * (u + 1)) +
          ((K + 1) * (u + 1) * u + (u + 1) * u) := Int.ofNat_inj.mp (by {
        push_cast [Int.ofNat_sub (by { omega } : 1 ≤ W), Int.ofNat_sub hs]
        ring })
      rw [Nat.add_sub_cancel] at h_main
      omega }
  have hvp := quad_vertex_and_parabola h_subZ hcap
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hvp
  exact ⟨hcap, hvp.1, hvp.2⟩
}

/-! ## Section 3: `{1..K}`-Free Window Sandwich & Post-Depletion Cap -/

/-- `{1..K}`-free window sandwich on `[A, A + W)` (`max M_0 N_0 ≤ A`): couples
`(K + 1) * (W - Z) ≤ ∑ g(m+1)` (`≥ K * (W - 1)`) with the `1 / (2(K + 2))` post-depletion cap. -/
theorem small_interval_free_window_sandwich (g : ℕ → ℕ) (M_0 N_0 K A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ m > N_0, g m = 0 ∨ K < g m) (hA : max M_0 N_0 ≤ A) :
    let Z := (fromZeroIdx g A (A + W)).card
    let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
    (K + 1) * Z ≤ W + K ∧ (K + 1) * (W - Z) ≤ M_1 ∧ K * (W - 1) ≤ M_1 ∧
      (fromPreAnchorIdx g A (A + W) = ∅ → 2 * M_1 ≤ Z * (2 * W + K - (K + 2) * Z) ∧
        Z * (2 * W + K - (K + 2) * Z) ≤ (2 * W + K) ^ 2 / (4 * (K + 2))) := by {
  have hZ_bd : (K + 1) * (fromZeroIdx g A (A + W)).card ≤ W + K := by {
    rw [fromZeroIdx_card_eq, Finset.ext (fun _ => by {
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega } : ∀ x, x ∈ Finset.Ioc A (A + W) ↔ x ∈ Finset.Icc (A + 1) (A + W))]
    exact isVanEckFrom_small_interval_free_zeros_window_bound g M_0 N_0 K A W h_rec h_free hA }
  have hPZ := sum_fromPosIdx_add_fromZeroIdx g A (A + W) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico, Nat.add_sub_cancel_left] at hPZ
  have h_pos_lo : (K + 1) * (W - (fromZeroIdx g A (A + W)).card) ≤
      ∑ m ∈ Finset.Ico A (A + W), g (m + 1) := by {
    rw [(by { omega } : W - (fromZeroIdx g A (A + W)).card = (fromPosIdx g A (A + W)).card),
      ← sum_fromPosIdx_add_fromZeroIdx g A (A + W) (fun m => g (m + 1))]
    refine ((by { rw [Finset.sum_const, smul_eq_mul, mul_comm] } :
      (K + 1) * (fromPosIdx g A (A + W)).card = ∑ _m ∈ fromPosIdx g A (A + W), (K + 1)).trans_le
        (Finset.sum_le_sum (fun m hm => ?_))).trans (Nat.le_add_right _ _)
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hpos := (Finset.mem_filter.mp hm).2
    have hfr := h_free (m + 1) (by { omega })
    omega }
  have hK_lo : K * (W - 1) ≤ (K + 1) * (W - (fromZeroIdx g A (A + W)).card) := by {
    cases W with
    | zero => simp
    | succ w =>
      have h_id : (K + 1) * (w + 1 - (fromZeroIdx g A (A + (w + 1))).card) +
          (K + 1) * (fromZeroIdx g A (A + (w + 1))).card = K * w + K + w + 1 := by {
        rw [← Nat.mul_add, Nat.sub_add_cancel (by { omega })]
        ring }
      rw [Nat.add_sub_cancel]
      omega }
  refine ⟨hZ_bd, h_pos_lo, hK_lo.trans h_pos_lo, fun hP0 => ?_⟩
  have hd := isVanEckFrom_depletion_sum_cap_spaced g M_0 K A (A + W) h_rec (by { omega })
    ((small_interval_free_zero_dist_and_fromZeroIdx g M_0 N_0 K h_rec h_free).2 A (A + W)
      (by { omega })) hP0
  simp only [Nat.add_sub_cancel_left] at hd
  exact ⟨hd.1, hd.2.1⟩
}
end R05Sub06
