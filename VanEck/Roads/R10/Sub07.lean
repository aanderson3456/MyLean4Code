/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.07: Bounded Consecutive-Gap Hypothesis (`BoundedSymbolGaps g v B`). -/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road02_SwapEchoDynamics

namespace R10Sub07

/-- `BoundedSymbolGaps g v B`: `v` recurs infinitely and consecutive gaps are eventually `≤ B`. -/
def BoundedSymbolGaps (g : ℕ → ℕ) (v B : ℕ) : Prop :=
  (∀ N, ∃ m > N, g m = v) ∧ ∃ N_0, ∀ p q, N_0 ≤ p → p < q → g p = v → g q = v →
    (∀ k, p < k → k < q → g k ≠ v) → q - p ≤ B
/-- Windowed index set `{m ∈ [A, N) | 1 ≤ g m ∧ g m ≤ B}` of positive `[1, B]`-bounded terms. -/
def smallValIdx (g : ℕ → ℕ) (B A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => 1 ≤ g m ∧ g m ≤ B)

/-- **Positivity, Monotonicity & Hitting-Window Characterization of `BoundedSymbolGaps`**. -/
theorem boundedSymbolGaps_iff_hitting_windows (g : ℕ → ℕ) (v B : ℕ) :
    (BoundedSymbolGaps g v B → 1 ≤ B) ∧
      (∀ B', B ≤ B' → BoundedSymbolGaps g v B → BoundedSymbolGaps g v B') ∧
      (BoundedSymbolGaps g v B ↔ ∃ M, ∀ a ≥ M, ∃ q, a < q ∧ q ≤ a + B ∧ g q = v) := by {
  have h_iff : BoundedSymbolGaps g v B ↔ ∃ M, ∀ a ≥ M, ∃ q, a < q ∧ q ≤ a + B ∧ g q = v := by {
    classical
    refine ⟨?_, fun ⟨M, hM⟩ => ⟨fun N => (hM (max M N) (le_max_left M N)).elim (fun q hq =>
      ⟨q, lt_of_le_of_lt (le_max_right M N) hq.1, hq.2.2⟩), M, fun p q hpM _ _ _ hno =>
      (hM p hpM).elim (fun r hr => by {
        have hqr : q ≤ r := by_contra (fun _ => hno r hr.1 (by { omega }) hr.2.2)
        omega })⟩⟩
    rintro ⟨h_inf, N_0, h_gap⟩
    rcases h_inf N_0 with ⟨p_0, hp0_gt, hp0_v⟩
    refine ⟨p_0, fun a ha => ?_⟩
    let S := (Finset.Icc p_0 a).filter (fun m => g m = v)
    have hS : S.Nonempty := ⟨p_0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ha⟩, hp0_v⟩⟩
    have hp := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hp_icc := Finset.mem_Icc.mp hp.1
    have hex := h_inf (S.max' hS)
    have hq := Nat.find_spec hex
    have hle_B : Nat.find hex - S.max' hS ≤ B := h_gap _ _ (by { omega }) hq.1 hp.2 hq.2
      (fun k hpk hkq hkv => Nat.find_min hex hkq ⟨hpk, hkv⟩)
    have ha_lt : a < Nat.find hex := by_contra (fun _ => absurd (Finset.le_max' S _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hq.2⟩))
      (by { omega }))
    exact ⟨Nat.find hex, ha_lt, by { omega }, hq.2⟩ }
  exact ⟨fun hbg => (h_iff.mp hbg).elim (fun M hM => (hM M le_rfl).elim (fun _ _ => by { omega })),
    fun B' hBB' ⟨hi, N, hg⟩ => ⟨hi, N, fun p q hp l v1 v2 hn => (hg p q hp l v1 v2 hn).trans hBB'⟩,
    h_iff⟩ }
/-- **Unconditional Refutation of `BoundedSymbolGaps vanEckNthTerm 0 B` for Every `B`**. -/
theorem vanEck_not_boundedSymbolGaps_zero :
    (∀ N_0 B, ∃ p q, N_0 ≤ p ∧ p < q ∧ vanEckNthTerm p = 0 ∧ vanEckNthTerm q = 0 ∧
      (∀ k, p < k → k < q → vanEckNthTerm k ≠ 0) ∧ B < q - p) ∧
      (∀ B, ¬ BoundedSymbolGaps vanEckNthTerm 0 B) := by {
  have h_tail : ∀ N_0 B, ∃ p q, N_0 ≤ p ∧ p < q ∧ vanEckNthTerm p = 0 ∧ vanEckNthTerm q = 0 ∧
      (∀ k, p < k → k < q → vanEckNthTerm k ≠ 0) ∧ B < q - p := fun N_0 B => by {
    rcases infinite_zeros_vanEck N_0 with ⟨z_nx, hznx_gt, hznx_0⟩
    rcases vanEck_zero_gaps_unbounded (B + z_nx) with ⟨Z1, Z2, hZ1_0, hZ2_0, hZ_lt, hZ_bet, hZ_gt⟩
    have hZ1_ge : z_nx ≤ Z1 := by_contra (fun _ => hZ_bet z_nx (by { omega }) (by { omega }) hznx_0)
    exact ⟨Z1, Z2, by { omega }, hZ_lt, hZ1_0, hZ2_0, hZ_bet, by { omega }⟩ }
  exact ⟨h_tail, fun B ⟨_, N, hb⟩ => (h_tail N B).elim (fun p ⟨q, h1, h2, h3, h4, h5, _⟩ =>
    absurd (hb p q h1 h2 h3 h4 h5) (by { omega }))⟩ }
/-- Symbol-occurrence count floor across arbitrary `[A', U)` windows via hitting blocks. -/
lemma hitting_windows_symbol_count_lower_bound (g : ℕ → ℕ) (v B M : ℕ) (hB : 1 ≤ B)
    (h_hit : ∀ a ≥ M, ∃ q, a < q ∧ q ≤ a + B ∧ g q = v) :
    ∀ A' ≥ M + 1, ∀ U, U - A' ≤ B * ((Finset.Ico A' U).filter (fun q => g q = v)).card + (B - 1) :=
  by {
  intro A' hA' U
  let ind : ℕ → ℕ := fun n => if g n = v then 0 else 1
  have h_ind : ∀ a ≥ A' - 1, ∃ n, a < n ∧ n ≤ a + B ∧ ind n = 0 := fun a ha =>
    (h_hit a (by { omega })).elim (fun q hq => ⟨q, hq.1, hq.2.1, if_pos hq.2.2⟩)
  have hK_le := bounded_zero_gaps_lower_bounds_zero_count ind (A' - 1) B h_ind ((U - A') / B)
  have hKB : ((U - A') / B) * B ≤ U - A' := Nat.div_mul_le_self (U - A') B
  have hsub : (Finset.Ioc (A' - 1) (A' - 1 + ((U - A') / B) * B)).filter (fun n => ind n = 0) ⊆
      (Finset.Ico A' U).filter (fun q => g q = v) := fun q hq => by {
    rcases Finset.mem_filter.mp hq with ⟨hqi, hq0⟩
    have hi := Finset.mem_Ioc.mp hqi
    have hqv : g q = v := by_contra (fun hne => Nat.one_ne_zero ((if_neg hne).symm.trans hq0))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hqv⟩ }
  have hmul : B * ((U - A') / B) ≤ B * ((Finset.Ico A' U).filter (fun q => g q = v)).card :=
    Nat.mul_le_mul_left B (le_trans hK_le (Finset.card_le_card hsub))
  have hdiv := Nat.div_add_mod (U - A') B
  have hmod := Nat.mod_lt (U - A') hB
  omega }
/-- Anchor extraction for `BoundedSymbolGaps`: every `q > p_0` with `g q = v` emits `[1, B]`. -/
lemma isVanEckFrom_boundedSymbolGaps_succ_bounds (g : ℕ → ℕ) (M_0 K_0 v B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_bg : BoundedSymbolGaps g v B) :
    ∃ p_0, max M_0 K_0 ≤ p_0 ∧ g p_0 = v ∧ (∀ a ≥ p_0, ∃ q, a < q ∧ q ≤ a + B ∧ g q = v) ∧
      (∀ q > p_0, g q = v → 1 ≤ g (q + 1) ∧ g (q + 1) ≤ B) := by {
  rcases And.intro ((boundedSymbolGaps_iff_hitting_windows g v B).2.2.mp h_bg) h_bg with
    ⟨⟨M_hit, h_hit⟩, h_inf, N_0, h_gap⟩
  rcases h_inf (max (max M_0 K_0) (max M_hit N_0)) with ⟨p_0, hp0_gt, hp0_v⟩
  refine ⟨p_0, by { omega }, hp0_v, fun a ha => h_hit a (by { omega }), fun q hq_gt hqv => ?_⟩
  let S := (Finset.Ico p_0 q).filter (fun m => g m = v)
  have hS : S.Nonempty := ⟨p_0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hq_gt⟩, hp0_v⟩⟩
  have hp := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hp_ico := Finset.mem_Ico.mp hp.1
  have hno : ∀ k, S.max' hS < k → k < q → g k ≠ v := fun k hpk hkq hkv => absurd
    (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, hkq⟩, hkv⟩))
    (by { omega })
  have hge := isVanEckFrom_eq_gap_of_consec g M_0 (S.max' hS) q h_rec (by { omega }) hp_ico.2
    (hp.2.trans hqv.symm) (fun k hpk hkq hkeq => hno k hpk hkq (hkeq.trans hqv))
  have hleB := h_gap (S.max' hS) q (by { omega }) hp_ico.2 hp.2 hqv hno
  exact ⟨by { omega }, by { omega }⟩ }
/-- **Small-Value Forcing & Window Density (`B * #{1 ≤ g ≤ B} ≥ L - C`)** on `IsVanEckFrom`. -/
theorem isVanEckFrom_boundedSymbolGaps_small_val_density (g : ℕ → ℕ) (M_0 v B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_bg : BoundedSymbolGaps g v B) :
    1 ≤ B ∧ (∀ N, ∃ m > N, 1 ≤ g m ∧ g m ≤ B) ∧
      (∃ A_0, ∀ A ≥ A_0, ∀ L, L - B ≤ B * (smallValIdx g B A (A + L)).card) ∧
      (∃ C, ∀ A L, L - C ≤ B * (smallValIdx g B A (A + L)).card ∧
        L ≤ B * (smallValIdx g B A (A + L)).card + C) := by {
  have hB : 1 ≤ B := (boundedSymbolGaps_iff_hitting_windows g v B).1 h_bg
  rcases isVanEckFrom_boundedSymbolGaps_succ_bounds g M_0 0 v B h_rec h_bg with
    ⟨p_0, _, _, h_hit, h_succ⟩
  have h_cnt := hitting_windows_symbol_count_lower_bound g v B p_0 hB h_hit
  have h_win : ∀ A L, (A + L - 1) - max A (p_0 + 1) ≤
      B * (smallValIdx g B A (A + L)).card + (B - 1) := fun A L => by {
    let A' := max A (p_0 + 1)
    let V := (Finset.Ico A' (A + L - 1)).filter (fun q => g q = v)
    have hsub : V.image (· + 1) ⊆ smallValIdx g B A (A + L) := fun m hm => by {
      rcases Finset.mem_image.mp hm with ⟨q, hqV, rfl⟩
      rcases Finset.mem_filter.mp hqV with ⟨hqi, hqv⟩
      have hi := Finset.mem_Ico.mp hqi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
        h_succ q (by { omega }) hqv⟩ }
    have hV_le : V.card ≤ (smallValIdx g B A (A + L)).card :=
      (Finset.card_image_of_injective V Nat.succ_injective).symm.trans_le (Finset.card_le_card hsub)
    have hc : (A + L - 1) - A' ≤ B * V.card + (B - 1) :=
      h_cnt A' (le_max_right A (p_0 + 1)) (A + L - 1)
    have hmul := Nat.mul_le_mul_left B hV_le
    omega }
  refine ⟨hB, fun N => (h_hit (max p_0 N) (le_max_left p_0 N)).elim (fun q hq =>
    ⟨q + 1, by { omega }, h_succ q (by { omega }) hq.2.2⟩), ⟨p_0 + 1, fun A hA L => ?_⟩,
    ⟨p_0 + B + 1, fun A L => ?_⟩⟩
  · have hw := max_eq_left hA ▸ h_win A L
    omega
  · have hw := h_win A L
    exact ⟨by { omega }, by { omega }⟩ }
/-- **Constructive `B = 2` Local Forcing for `v ≠ 1`** (`g(p+1) ∈ {1, 2}`, `2` at `+1` or `+3`). -/
theorem isVanEckFrom_boundedSymbolGaps_two_ne_one_forces_twos (g : ℕ → ℕ) (M_0 v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hv_ne1 : v ≠ 1) (h_bg : BoundedSymbolGaps g v 2) :
    (∃ p_0 ≥ M_0, g p_0 = v ∧ (∀ a ≥ p_0, ∃ q, a < q ∧ q ≤ a + 2 ∧ g q = v) ∧
      ∀ p > p_0, g p = v → (g (p + 1) = 1 ∨ g (p + 1) = 2) ∧
        (g (p + 1) ≠ v → g (p + 2) = v ∧ g (p + 3) = 2) ∧
        (g (p + 1) = 2 ∨ (g (p + 2) = v ∧ g (p + 3) = 2))) ∧ (∀ N, ∃ m > N, g m = 2) := by {
  rcases isVanEckFrom_boundedSymbolGaps_succ_bounds g M_0 0 v 2 h_rec h_bg with
    ⟨p_0, hp0_ge, hp0_v, h_hit, h_succ⟩
  have h_loc : ∀ p > p_0, g p = v → (g (p + 1) = 1 ∨ g (p + 1) = 2) ∧
      (g (p + 1) ≠ v → g (p + 2) = v ∧ g (p + 3) = 2) ∧
      (g (p + 1) = 2 ∨ (g (p + 2) = v ∧ g (p + 3) = 2)) := fun p hp_gt hpv => by {
    have hb := h_succ p hp_gt hpv
    have h12 : g (p + 1) = 1 ∨ g (p + 1) = 2 := by { omega }
    have h_nev : g (p + 1) ≠ v → g (p + 2) = v ∧ g (p + 3) = 2 := fun hnev => by {
      rcases h_hit p (by { omega }) with ⟨q, hpq, hq2, hqv⟩
      have hq_ne1 : q ≠ p + 1 := fun he => hnev (he ▸ hqv)
      have hp2_v : g (p + 2) = v := (by { omega } : q = p + 2) ▸ hqv
      exact ⟨hp2_v, isVanEckFrom_eq_two_of_step_two_ne g M_0 p h_rec (by { omega })
        (hpv.trans hp2_v.symm) (fun hm => hnev (hm.trans hpv))⟩ }
    exact ⟨h12, h_nev, h12.elim (fun h1 => Or.inr (h_nev (fun h => hv_ne1 (h.symm.trans h1))))
      Or.inl⟩ }
  refine ⟨⟨p_0, by { omega }, hp0_v, h_hit, h_loc⟩, fun N => ?_⟩
  rcases h_hit (max p_0 N) (le_max_left p_0 N) with ⟨p, hp_gt, _, hpv⟩
  exact ((h_loc p (by { omega }) hpv).2.2).elim (fun h2 => ⟨p + 1, by { omega }, h2⟩)
    (fun ⟨_, hp3_2⟩ => ⟨p + 3, by { omega }, hp3_2⟩) }
/-- **`v = 1, B = 2` Rigidity & `(1, 1)`-Free Impossibility** on `IsVanEckFrom`. -/
theorem isVanEckFrom_boundedSymbolGaps_one_two_iff_const_one (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ((∃ N_1, ∀ i ≥ N_1, ¬ (g i = 1 ∧ g (i + 1) = 1)) → ¬ BoundedSymbolGaps g 1 2) ∧
      (BoundedSymbolGaps g 1 2 ↔ ∃ K, ∀ m ≥ K, g m = 1) ∧
      (IsVanEckFrom g 0 → ¬ BoundedSymbolGaps g 1 2) := by {
  have h_no11 : (∃ N_1, ∀ i ≥ N_1, ¬ (g i = 1 ∧ g (i + 1) = 1)) → ¬ BoundedSymbolGaps g 1 2 :=
    fun ⟨N_1, h_free⟩ h_bg => by {
      rcases isVanEckFrom_boundedSymbolGaps_succ_bounds g M_0 N_1 1 2 h_rec h_bg with
        ⟨p, hp_ge, hp_1, h_hit, _⟩
      have hp1_ne1 : g (p + 1) ≠ 1 := fun h1 => h_free p (by { omega }) ⟨hp_1, h1⟩
      rcases h_hit p le_rfl with ⟨q, hpq, hq2, hq_1⟩
      have hq_ne1 : q ≠ p + 1 := fun he => hp1_ne1 (he ▸ hq_1)
      have hp2_1 : g (p + 2) = 1 := (by { omega } : q = p + 2) ▸ hq_1
      have hp3_2 : g (p + 3) = 2 := isVanEckFrom_eq_two_of_step_two_ne g M_0 p h_rec
        (by { omega }) (hp_1.trans hp2_1.symm) (fun hm => hp1_ne1 (hm.trans hp_1))
      rcases h_hit (p + 2) (by { omega }) with ⟨r, hpr, hr4, hr_1⟩
      have hr_ne3 : r ≠ p + 3 := fun he => absurd ((he ▸ hr_1).symm.trans hp3_2) (by { decide })
      have hp4_1 : g (p + 4) = 1 := (by { omega } : r = p + 4) ▸ hr_1
      have heq := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (p + 2) h_rec (by { omega })).mp hp4_1
      exact absurd (hp2_1.symm.trans (heq.trans hp3_2)) (by { decide }) }
  have h_iff : BoundedSymbolGaps g 1 2 ↔ ∃ K, ∀ m ≥ K, g m = 1 := by {
    refine ⟨fun h_bg => ?_, fun ⟨K, hK⟩ => (boundedSymbolGaps_iff_hitting_windows g 1 2).2.2.mpr
      ⟨K, fun a ha => ⟨a + 1, by { omega }, by { omega }, hK (a + 1) (by { omega })⟩⟩⟩
    rcases (by_contra (fun hnot => h_no11 ⟨M_0, fun i hi h11 => hnot ⟨i, hi, h11⟩⟩ h_bg) :
        ∃ K ≥ M_0, g K = 1 ∧ g (K + 1) = 1) with ⟨K, hKM, hK0, hK1⟩
    have hall : ∀ t, g (K + t) = 1 ∧ g (K + t + 1) = 1 := fun t => by {
      induction t with
      | zero => exact ⟨hK0, hK1⟩
      | succ s ih => exact ⟨ih.2, (by { omega } : K + s + 2 = K + (s + 1) + 1) ▸
          isVanEckFrom_consec_eq_emits_one g M_0 (K + s) h_rec (by { omega })
            (ih.1.trans ih.2.symm)⟩ }
    exact ⟨K, fun m hm => (by { omega } : K + (m - K) = m) ▸ (hall (m - K)).1⟩ }
  refine ⟨h_no11, h_iff, fun h_rec0 h_bg => (h_iff.mp h_bg).elim (fun K hK => ?_)⟩
  have hg1 := (isVanEckFrom_zero_iff_first_occ g 0 0 h_rec0 le_rfl).mpr (fun _ h => by { omega })
  exact isVanEckFrom_no_periodic_tail_of_post_cut_zero g 0 1 K 1 h_rec0 (Nat.zero_le 1) hg1
    (Nat.zero_le K) le_rfl (fun t => (hK _ (by { omega })).trans (hK _ (by { omega })).symm) }
/-- Refutation of `BoundedSymbolGaps g v 2` for every `v ∉ {1, 2}` (`v = 0` and `v ≥ 3`). -/
lemma isVanEckFrom_not_boundedSymbolGaps_two_of_ne_one_two (g : ℕ → ℕ) (M_0 v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hv1 : v ≠ 1) (hv2 : v ≠ 2) :
    ¬ BoundedSymbolGaps g v 2 := by {
  intro h_bg
  rcases (isVanEckFrom_boundedSymbolGaps_two_ne_one_forces_twos g M_0 v h_rec hv1 h_bg).1 with
    ⟨p_0, hp0_ge, _, h_hit, h_loc⟩
  have h_step : ∀ p > p_0, g p = v → g (p + 2) = v ∧ g (p + 3) = 2 := fun p hp_gt hpv =>
    (h_loc p hp_gt hpv).2.1 ((h_loc p hp_gt hpv).1.elim (fun h1 h => hv1 (h.symm.trans h1))
      (fun h2 h => hv2 (h.symm.trans h2)))
  rcases h_hit p_0 le_rfl with ⟨p, hp_gt, _, hpv⟩
  have hs1 := h_step p hp_gt hpv
  have hs2 := h_step (p + 2) (by { omega }) hs1.1
  have hp4_v : g (p + 4) = v := (by { omega } : p + 2 + 2 = p + 4) ▸ hs2.1
  have hp5_2 : g (p + 5) = 2 := (by { omega } : p + 2 + 3 = p + 5) ▸ hs2.2
  have hp6 : g (p + 6) = v := (by { omega } : p + 4 + 2 = p + 6) ▸ (h_step _ (by { omega }) hp4_v).1
  have hp6_2 : g (p + 3 + 3) = 2 := isVanEckFrom_eq_two_of_step_two_ne g M_0 (p + 3) h_rec
    (by { omega }) (hs1.2.trans hp5_2.symm) (fun hm => hv2 (hp4_v.symm.trans (hm.trans hs1.2)))
  exact hv2 (hp6.symm.trans ((by { omega } : p + 3 + 3 = p + 6) ▸ hp6_2)) }
/-- **Complete `B = 2` Classification for `IsVanEckFrom`**: `v = 1` and eventually constant `1`. -/
theorem isVanEckFrom_boundedSymbolGaps_two_iff_const_one (g : ℕ → ℕ) (M_0 v : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    (v ≠ 1 → ¬ BoundedSymbolGaps g v 2) ∧
      (BoundedSymbolGaps g v 2 ↔ v = 1 ∧ ∃ K, ∀ m ≥ K, g m = 1) := by {
  have h_ne1 : v ≠ 1 → ¬ BoundedSymbolGaps g v 2 := fun hv1 h_bg => by {
    by_cases hv2 : v = 2
    · rw [hv2] at h_bg
      rcases (isVanEckFrom_boundedSymbolGaps_two_ne_one_forces_twos g M_0 2 h_rec
        (by { decide }) h_bg).1 with ⟨p_0, hp0_ge, _, h_hit, h_loc⟩
      rcases h_hit p_0 le_rfl with ⟨p, hp_gt, _, hp2⟩
      have hex : ∃ u ≥ p_0, g u = 2 ∧ g (u + 1) = 2 := ((h_loc p hp_gt hp2).2.2).elim
        (fun h1 => ⟨p, by { omega }, hp2, h1⟩) (fun ⟨h22, h23⟩ => ⟨p + 2, by { omega }, h22, h23⟩)
      rcases hex with ⟨u, hu_ge, hu0, hu1⟩
      have hu2 : g (u + 2) = 1 := isVanEckFrom_consec_eq_emits_one g M_0 u h_rec
        (by { omega }) (hu0.trans hu1.symm)
      rcases h_hit (u + 1) (by { omega }) with ⟨q, hq1, hq2, hq_v⟩
      have hq_ne2 : q ≠ u + 2 := fun he => absurd ((he ▸ hq_v).symm.trans hu2) (by { decide })
      have hu3 : g (u + 3) = 2 := (by { omega } : q = u + 3) ▸ hq_v
      have hu4 : g (u + 4) = 2 := (by { omega } : u + 1 + 3 = u + 4) ▸
        isVanEckFrom_eq_two_of_step_two_ne g M_0 (u + 1) h_rec (by { omega })
          (hu1.trans hu3.symm) (fun hm => absurd (hu2.symm.trans (hm.trans hu1)) (by { decide }))
      have hu5 : g (u + 5) = 1 := (by { omega } : u + 3 + 2 = u + 5) ▸
        isVanEckFrom_consec_eq_emits_one g M_0 (u + 3) h_rec (by { omega }) (hu3.trans hu4.symm)
      have hu6 : g (u + 6) = 3 := ((by { omega } : u + 5 + 1 = u + 6) ▸
        isVanEckFrom_eq_gap_of_consec g M_0 (u + 2) (u + 5) h_rec (by { omega }) (by { omega })
          (hu2.trans hu5.symm) (fun k hk1 hk2 hke => (by { omega } : k = u + 3 ∨ k = u + 4).elim
            (fun e => absurd (hu3.symm.trans ((e ▸ hke).trans hu5)) (by { decide }))
            (fun e => absurd (hu4.symm.trans ((e ▸ hke).trans hu5)) (by { decide })))).trans
        (by { omega })
      rcases h_hit (u + 4) (by { omega }) with ⟨r, hr1, hr2, hr_v⟩
      exact (by { omega } : r = u + 5 ∨ r = u + 6).elim
        (fun e => absurd (hr_v.symm.trans (e ▸ hu5)) (by { decide }))
        (fun e => absurd (hr_v.symm.trans (e ▸ hu6)) (by { decide }))
    · exact isVanEckFrom_not_boundedSymbolGaps_two_of_ne_one_two g M_0 v h_rec hv1 hv2 h_bg }
  refine ⟨h_ne1, ⟨fun hb => ?_, fun ⟨hv1, hK⟩ =>
    hv1.symm ▸ (isVanEckFrom_boundedSymbolGaps_one_two_iff_const_one g M_0 h_rec).2.1.mpr hK⟩⟩
  have hv1 : v = 1 := by_contra (fun hne => h_ne1 hne hb)
  exact ⟨hv1, (isVanEckFrom_boundedSymbolGaps_one_two_iff_const_one _ _ h_rec).2.1.mp (hv1 ▸ hb)⟩ }
/-- **Capstone Synthesis on `vanEckNthTerm`**: `B = 2 → InfiniteTwos`, `B ≤ 2` & `v = 0` refuted. -/
theorem vanEck_boundedSymbolGaps_two_implies_infiniteTwos :
    (∀ v, BoundedSymbolGaps vanEckNthTerm v 2 → InfiniteTwos) ∧
      (∀ v B, B ≤ 2 → ¬ BoundedSymbolGaps vanEckNthTerm v B) ∧
      (∀ B, ¬ BoundedSymbolGaps vanEckNthTerm 0 B) ∧
      (∀ v B, BoundedSymbolGaps vanEckNthTerm v B →
        1 ≤ B ∧ (∀ N, ∃ m > N, 1 ≤ vanEckNthTerm m ∧ vanEckNthTerm m ≤ B) ∧
          ∃ C, ∀ A L, L - C ≤ B * (smallValIdx vanEckNthTerm B A (A + L)).card) := by {
  have h0 := vanEckNthTerm_isVanEckFrom 0
  have h_no2 : ∀ v, ¬ BoundedSymbolGaps vanEckNthTerm v 2 := fun v h_bg => by {
    rcases (isVanEckFrom_boundedSymbolGaps_two_iff_const_one vanEckNthTerm 0 v h0).2.mp h_bg with
      ⟨rfl, _⟩
    exact (isVanEckFrom_boundedSymbolGaps_one_two_iff_const_one vanEckNthTerm 0 h0).2.2 h0 h_bg }
  refine ⟨fun v h_bg => ?_, fun v B hB2 h_bg => h_no2 v
    ((boundedSymbolGaps_iff_hitting_windows vanEckNthTerm v B).2.1 2 hB2 h_bg),
    vanEck_not_boundedSymbolGaps_zero.2, fun v B h_bg => ?_⟩
  · by_cases hv1 : v = 1
    · exact False.elim (h_no2 v h_bg)
    · exact (isVanEckFrom_boundedSymbolGaps_two_ne_one_forces_twos vanEckNthTerm 0 v h0 hv1 h_bg).2
  · rcases isVanEckFrom_boundedSymbolGaps_small_val_density vanEckNthTerm 0 v B h0 h_bg with
      ⟨hB, h_inf, _, C, hC⟩
    exact ⟨hB, h_inf, C, fun A L => (hC A L).1⟩ }

end R10Sub07
