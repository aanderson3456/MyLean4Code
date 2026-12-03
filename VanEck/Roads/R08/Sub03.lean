/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 08.03: Window Tradeoffs Between `fromZeroIdx`, `fromPreAnchorIdx`, and `prefixMaxFn`.
-/
import Roads.Road08_DormancyAndGrowthJump
import Roads.Road03_NonlinearForestPotentials

namespace R08Sub03

/-! ## Section 1: Universal Window-Sum Sandwich via `fromPosIdx` and `prefixMaxFn` -/
/-- **Universal Window-Sum Sandwich**: `N - A - Z ≤ ∑ g(m+1) ≤ (N - A - Z) * prefixMaxFn g N`. -/
theorem window_sum_succ_sandwich_prefixMax (g : ℕ → ℕ) (A N : ℕ) :
    (fromPosIdx g A N).card = N - A - (fromZeroIdx g A N).card ∧
      N - A - (fromZeroIdx g A N).card ≤ ∑ m ∈ Finset.Ico A N, g (m + 1) ∧
      ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ (N - A - (fromZeroIdx g A N).card) * prefixMaxFn g N := by {
  have hcard := sum_fromPosIdx_add_fromZeroIdx g A N (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at hcard
  have hsum := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => g (m + 1))
  have hz := Finset.sum_eq_zero (s := fromZeroIdx g A N) (fun m hm => (Finset.mem_filter.mp hm).2)
  have hp_eq : (fromPosIdx g A N).card = N - A - (fromZeroIdx g A N).card := by { omega }
  have hpm := le_prefixMaxFn_and_mono g
  rw [hz, add_zero] at hsum
  rw [← hsum, ← hp_eq]
  refine ⟨rfl, ?_, ?_⟩
  · simpa using Finset.sum_le_sum (s := fromPosIdx g A N) (fun m hm =>
      Nat.succ_le_of_lt (Finset.mem_filter.mp hm).2)
  · simpa using Finset.sum_le_sum (s := fromPosIdx g A N) (fun m hm => le_trans (hpm.1 (m + 1))
      (hpm.2 (m + 1) N (Nat.succ_le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2)))
}

/-! ## Section 2: Pre-Cut Anchor Depth, Palette Ceiling & `(1, 1)` Tightness -/
/-- Every `p ∈ fromPreAnchorIdx g A N` (`M_0 ≤ A`) satisfies `1 ≤ A - p ≤ prefixMaxFn g N`. -/
lemma isVanEckFrom_preAnchor_depth_le_prefixMax (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∀ p ∈ fromPreAnchorIdx g A N, 1 ≤ A - p ∧ A - p ≤ prefixMaxFn g N := fun p hp => by {
  have hpm := le_prefixMaxFn_and_mono g
  have hf := Finset.mem_filter.mp hp
  have hpA : p < A := Finset.mem_range.mp hf.1
  rcases hf.2.2 with ⟨q0, hq0, hq0_eq⟩
  rcases exists_next_occ_from g p A N ⟨q0, by { have hi := Finset.mem_Ico.mp hq0
                                                omega },
    (Finset.mem_Ico.mp hq0).1, (Finset.mem_Ico.mp hq0).2, hq0_eq⟩ with ⟨m, hlt, _, hmN, heq, hmin⟩
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p m h_rec (by { omega }) hlt heq.symm
    (fun k hpk hkm => heq ▸ if hkA : A ≤ k then hmin k hpk hkA hkm
      else hf.2.1 k (Finset.mem_Ioo.mpr ⟨hpk, by { omega }⟩))
  have hm_le := le_trans (hpm.1 (m + 1)) (hpm.2 (m + 1) N (by { omega }))
  exact ⟨by { omega }, by { omega }⟩
}

/-- **Pre-Anchor Packing & Window Palette Ceiling** (`Z + P ≤ min (N - A) (prefixMax + 1)`). -/
theorem isVanEckFrom_preAnchor_and_palette_bounds (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    let Z := (fromZeroIdx g A N).card
    let P := (fromPreAnchorIdx g A N).card
    P ≤ prefixMaxFn g N ∧
      2 * ∑ p ∈ fromPreAnchorIdx g A N, (A - p) + P * (P - 1) ≤ 2 * (P * prefixMaxFn g N) ∧
      Z + P = ((Finset.Ico A N).image g).card ∧ Z + P ≤ N - A ∧ Z + P ≤ prefixMaxFn g N + 1 := by {
  dsimp only
  set P := fromPreAnchorIdx g A N
  set M := prefixMaxFn g N
  have hdepth := isVanEckFrom_preAnchor_depth_le_prefixMax g M_0 A N h_rec hA
  have hpm := le_prefixMaxFn_and_mono g
  have hinj : Set.InjOn (fun p => M - (A - p)) P := fun x hx y hy heq => by {
    change M - (A - x) = M - (A - y) at heq
    have hxM := hdepth x hx
    have hyM := hdepth y hy
    omega }
  have hsubP : P.image (fun p => M - (A - p)) ⊆ Finset.range M := fun u hu => by {
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    have hd := hdepth p hp
    exact Finset.mem_range.mpr (by { omega }) }
  have hlo := card_mul_pred_le_two_mul_sum (P.image (fun p => M - (A - p)))
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hlo
  have hadd : ∑ p ∈ P, (M - (A - p)) + ∑ p ∈ P, (A - p) = P.card * M := by {
    rw [← Finset.sum_add_distrib, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel (hdepth p hp).2) }
  have heq := (isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA).symm.trans
    (fromLastIdx_card_eq_image_card g A N)
  have hsubI : (Finset.Ico A N).image g ⊆ Finset.range (M + 1) := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_trans (hpm.1 m) (hpm.2 m N (Nat.le_of_lt (Finset.mem_Ico.mp hm).2)))) }
  exact ⟨by { rw [← Finset.card_image_of_injOn hinj]
              exact (Finset.card_le_card hsubP).trans_eq (Finset.card_range M) },
    by { omega }, heq, heq.trans_le (Finset.card_image_le.trans_eq (Nat.card_Ico A N)),
    heq.trans_le ((Finset.card_le_card hsubI).trans_eq (Finset.card_range _))⟩
}

/-- **`(1, 1)`-Free Collapse (`Z + P ≤ 1 → N - A ≤ 2`) vs Constant-`1` Equality Witness**. -/
theorem isVanEckFrom_no_one_stutter_collapse_and_tightness :
    (∀ (g : ℕ → ℕ) (M_0 A N : ℕ), IsVanEckFrom g M_0 → M_0 ≤ A →
      (∀ j ≥ A, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (fromZeroIdx g A N).card + (fromPreAnchorIdx g A N).card ≤ 1 → N - A ≤ 2) ∧
    (IsVanEckFrom (fun _ => 1) 1 ∧ ∀ N ≥ 2,
      (fromZeroIdx (fun _ => 1) 1 N).card = 0 ∧ (fromPreAnchorIdx (fun _ => 1) 1 N).card = 1 ∧
      prefixMaxFn (fun _ => 1) N = 1 ∧ ∑ m ∈ Finset.Ico 1 N, (fun _ : ℕ => 1) (m + 1) =
        (N - 1 - (fromZeroIdx (fun _ => 1) 1 N).card) * prefixMaxFn (fun _ => 1) N) := by {
  refine ⟨fun g M_0 A N h_rec hA hno11 hle1 => by_contra (fun hgt2 => ?_), ?_⟩
  · have hall := Finset.card_le_one.mp
      ((isVanEckFrom_preAnchor_and_palette_bounds g M_0 A N h_rec hA).2.2.1 ▸ hle1)
    have hmem (k : ℕ) (hk : k < N) (hAk : A ≤ k) :=
      Finset.mem_image_of_mem g (Finset.mem_Ico.mpr ⟨hAk, hk⟩)
    have hg1 := hall _ (hmem (A + 1) (by { omega }) (by { omega })) _ (hmem A (by { omega }) le_rfl)
    have hg2 := hall _ (hmem (A + 2) (by { omega }) (by { omega })) _ (hmem A (by { omega }) le_rfl)
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 A (A + 1) h_rec (by { omega }) (by { omega })
      hg1.symm (fun _ hk1 hk2 => by { omega })
    change g (A + 2) = A + 1 - A at hgap
    exact hno11 A le_rfl ⟨by { omega }, by { omega }⟩
  · have hrec1 : IsVanEckFrom (fun _ => 1) 1 := fun m hm => by {
      rw [lastOccBeforeFn_eq_some_of_prev (fun _ => 1) m (m - 1) 1 (by { omega }) rfl
        (fun _ hk1 hk2 => by { omega })]
      change 1 = m - (m - 1)
      omega }
    refine ⟨hrec1, fun N hN => ?_⟩
    have hz0 : (fromZeroIdx (fun _ => 1) 1 N).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun _ _ h => Nat.one_ne_zero h))
    have himg1 : ((Finset.Ico 1 N).image (fun _ => 1)).card = 1 := by {
      rw [Finset.image_const (Finset.nonempty_Ico.mpr hN), Finset.card_singleton] }
    have hpb1 := (isVanEckFrom_preAnchor_and_palette_bounds (fun _ => 1) 1 1 N hrec1 le_rfl).2.2.1
    have hpm1 : prefixMaxFn (fun _ => 1) N = 1 :=
      le_antisymm ((prefixMaxFn_le_iff (fun _ => 1) N 1).mpr (fun _ _ => le_rfl))
        ((le_prefixMaxFn_and_mono (fun _ => 1)).2 0 N (Nat.zero_le N))
    exact ⟨hz0, by { omega }, hpm1, by { rw [hz0, hpm1]
                                         simp [Nat.card_Ico] }⟩
}

/-! ## Section 3: Forest-Span Identity Coupling & Windowed Lower Bounds on `prefixMaxFn` -/
/-- **Shifted Forest-Span Identity & `prefixMaxFn` Coupling** around the cut `A`. -/
theorem isVanEckFrom_shifted_forest_span_and_prefixMax (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∑ m ∈ Finset.Ico A N, g (m + 1) + ∑ m ∈ fromZeroIdx g A N, (m - A) =
        ∑ p ∈ fromLastIdx g A N, (p - A) + ∑ p ∈ fromPreAnchorIdx g A N, (A - p)) ∧
      (∑ p ∈ fromLastIdx g A N, p ≤ (N - A - (fromZeroIdx g A N).card) * prefixMaxFn g N +
          ∑ m ∈ fromZeroIdx g A N, m + ∑ p ∈ fromPreAnchorIdx g A N, p) ∧
      (∑ p ∈ fromLastIdx g A N, (p - A) + ∑ p ∈ fromPreAnchorIdx g A N, (A - p) ≤
        (N - A - (fromZeroIdx g A N).card) * prefixMaxFn g N +
          ∑ m ∈ fromZeroIdx g A N, (m - A)) := by {
  have hsum := isVanEckFrom_sum_succ_eq g M_0 A N h_rec hA
  have hcard := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  have hup := (window_sum_succ_sandwich_prefixMax g A N).2.2
  have hsh (S : Finset ℕ) (hS : ∀ x ∈ S, A ≤ x) : ∑ x ∈ S, (x - A) + S.card * A = ∑ x ∈ S, x := by {
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hS x hx)) }
  have hZ := hsh (fromZeroIdx g A N) (fun m hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
  have hL := hsh (fromLastIdx g A N) (fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have hP : ∑ p ∈ fromPreAnchorIdx g A N, (A - p) + ∑ p ∈ fromPreAnchorIdx g A N, p =
      (fromPreAnchorIdx g A N).card * A := by {
    rw [← Finset.sum_add_distrib, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun p hp =>
      Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))) }
  have hLA : (fromLastIdx g A N).card * A =
      (fromZeroIdx g A N).card * A + (fromPreAnchorIdx g A N).card * A := by { rw [hcard, add_mul] }
  exact ⟨by { omega }, by { omega }, by { omega }⟩
}

/-- Exact `ℕ` polynomial identity combining frontier, birth, and pre-anchor quadratic slack. -/
lemma quad_span_algebra_eq (Z P u M : ℕ) (hpos : 1 ≤ Z + P) :
    (Z + P) * (Z + P - 1) + Z * (Z - 1) + P * (P - 1) + 2 * (Z * u + P * (u + Z + M)) =
      2 * ((Z + P) * (u + Z + P - 1)) + 2 * (P * M) := by {
  rcases Z with _ | z'
  · rcases P with _ | p'
    · omega
    · simp only [zero_add, add_zero, zero_mul, Nat.add_sub_cancel]
      rw [(by { omega } : u + (p' + 1) - 1 = u + p')]
      ring
  · rcases P with _ | p'
    · simp only [add_zero, zero_mul, mul_zero, Nat.add_sub_cancel]
      rw [(by { omega } : u + (z' + 1) - 1 = u + z')]
      ring
    · simp only [Nat.add_sub_cancel]
      rw [(by { omega } : z' + 1 + (p' + 1) - 1 = z' + p' + 1),
        (by { omega } : u + (z' + 1) + (p' + 1) - 1 = u + z' + p' + 1)]
      ring
}

/-- **Windowed Chain-Span + Pre-Anchor Depth Cap** generalizing `sum_vanEck_le_zeros_mul_complement`
to post-cut windows `[A, N)` with pre-cut anchors. -/
theorem isVanEckFrom_window_sum_le_span_and_prefixMax (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    let Z := (fromZeroIdx g A N).card
    let P := (fromPreAnchorIdx g A N).card
    ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ Z * (N - A - Z - P) + P * (N - A + prefixMaxFn g N - P) ∧
      ∑ m ∈ Finset.Ico A N, g (m + 1) ≤
        (Z + P) * (N - A - Z - P) + P * (prefixMaxFn g N + Z) := by {
  dsimp only
  have hsh := (isVanEckFrom_shifted_forest_span_and_prefixMax g M_0 A N h_rec hA).1
  have hcard := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  have hpb := isVanEckFrom_preAnchor_and_palette_bounds g M_0 A N h_rec hA
  dsimp only at hpb
  have hL_hi := fromLastIdx_two_mul_sum_sub_le g A N
  have hZ_inj : Set.InjOn (fun m => m - A) (fromZeroIdx g A N) := fun x hx y hy heq => by {
    change x - A = y - A at heq
    have hxA := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
    have hyA := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
    omega }
  have hZ_lo := card_mul_pred_le_two_mul_sum ((fromZeroIdx g A N).image (fun m => m - A))
  rw [Finset.card_image_of_injOn hZ_inj, Finset.sum_image hZ_inj] at hZ_lo
  rw [hcard] at hL_hi
  set Z := (fromZeroIdx g A N).card
  set P := (fromPreAnchorIdx g A N).card
  set M := prefixMaxFn g N
  have hZP_le := hpb.2.2.2.1
  have hP_hi := hpb.2.1
  have hu1 : N - A + M - P = (N - A - Z - P) + Z + M := by { omega }
  have hmain : ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ Z * (N - A - Z - P) + P * (N - A + M - P) := by {
    by_cases h0 : Z + P = 0
    · rw [Finset.image_eq_empty.mp (Finset.card_eq_zero.mp (hpb.2.2.1.symm.trans h0))]
      simp
    · have halg := quad_span_algebra_eq Z P (N - A - Z - P) M (by { omega })
      rw [(by { omega } : N - A - 1 = (N - A - Z - P) + Z + P - 1)] at hL_hi
      rw [hu1]
      omega }
  refine ⟨hmain, hmain.trans_eq ?_⟩
  rw [hu1]
  ring
}

/-- **Explicit Window Lower Bounds on `prefixMaxFn g N` When `#zeros + #preAnchors` Is Small**. -/
theorem isVanEckFrom_prefixMax_lower_bounds_of_sum_floor (g : ℕ → ℕ) (M_0 A N S : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hS : S ≤ ∑ m ∈ Finset.Ico A N, g (m + 1)) :
    let Z := (fromZeroIdx g A N).card
    let P := (fromPreAnchorIdx g A N).card
    S ≤ (N - A - Z) * prefixMaxFn g N ∧
      S - (Z + P) * (N - A - Z - P) ≤ P * (prefixMaxFn g N + Z) ∧
      ((Z + P) * (N - A - Z - P) < S → 1 ≤ P ∧ 1 ≤ prefixMaxFn g N) ∧
      (∀ k : ℕ, k * (N - A) ≤ S → Z + P ≤ k →
        (k - (Z + P)) * (N - A) + (Z + P) ^ 2 ≤ P * (prefixMaxFn g N + Z)) := by {
  dsimp only
  have h1 := le_trans hS (window_sum_succ_sandwich_prefixMax g A N).2.2
  have h2 := le_trans hS (isVanEckFrom_window_sum_le_span_and_prefixMax g M_0 A N h_rec hA).2
  have hZP_le := (isVanEckFrom_preAnchor_and_palette_bounds g M_0 A N h_rec hA).2.2.2.1
  set Z := (fromZeroIdx g A N).card
  set P := (fromPreAnchorIdx g A N).card
  refine ⟨h1, by { omega }, fun hlt => ?_, fun k hkS hkZP => ?_⟩
  · have hP1 : 1 ≤ P := by_contra (fun hP0 => by {
      have hpz : P = 0 := by { omega }
      rw [hpz] at h2 hlt
      omega })
    rcases Finset.card_pos.mp hP1 with ⟨p0, hp0⟩
    have hd := isVanEckFrom_preAnchor_depth_le_prefixMax g M_0 A N h_rec hA p0 hp0
    exact ⟨hP1, le_trans hd.1 hd.2⟩
  · have hW : (N - A - Z - P) + (Z + P) = N - A := by { omega }
    have hexp : k * ((N - A - Z - P) + (Z + P)) = (k - (Z + P)) * ((N - A - Z - P) + (Z + P)) +
        (Z + P) * (N - A - Z - P) + (Z + P) ^ 2 := by {
      calc k * ((N - A - Z - P) + (Z + P))
        _ = ((k - (Z + P)) + (Z + P)) * ((N - A - Z - P) + (Z + P)) := by {
          rw [Nat.sub_add_cancel hkZP] }
        _ = _ := by { ring } }
    rw [hW] at hexp
    omega
}

/-! ## Section 4: Zero-Anchored Telescoping Span & Global `[0, N)` `prefixMaxFn` Bounds -/
/-- **Generalized Zero-Anchored Window Telescoping** for any `A ≥ M_0` with `g A = 0`. -/
lemma isVanEckFrom_window_zero_span_le (g : ℕ → ℕ) (M_0 A V n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hgA : g A = 0) :
    A < n → g n = 0 → (∀ i, A < i → i ≤ n + 1 → g i ≤ V) →
      n - A ≤ (fromZeroIdx g A n).card * V := by {
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hAn hzn hbnd
    rw [fromZeroIdx_card_eq]
    cases h_occ : lastOccBeforeFn g n 0 with
    | none => exact False.elim (((lastOccBeforeFn_eq_none_iff g n 0).mp h_occ) A hAn hgA)
    | some zp =>
      have hsp := lastOccBeforeFn_eq_some_spec g n 0 zp h_occ
      have hAzp : A ≤ zp := by_contra (fun hlt => hsp.2.2 A (by { omega }) hAn hgA)
      have hgap := isVanEckFrom_eq_gap_of_consec g M_0 zp n h_rec (by { omega }) hsp.1
        (hsp.2.1.trans hzn.symm) (fun k hk1 hk2 hk0 => hsp.2.2 k hk1 hk2 (hk0.trans hzn))
      have hstep : n - zp ≤ V := hgap ▸ hbnd (n + 1) (by { omega }) le_rfl
      by_cases hzp_eq : zp = A
      · have hn_mem : n ∈ (Finset.Ioc A n).filter (fun k => g k = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hAn, le_rfl⟩, hzn⟩
        have h1V := Nat.mul_le_mul_right V (Finset.card_pos.mpr ⟨n, hn_mem⟩)
        omega
      · have hih := ih zp hsp.1 (by { omega }) hsp.2.1 (fun i hi1 hi2 => hbnd i hi1 (by { omega }))
        rw [fromZeroIdx_card_eq] at hih
        have hmul := Nat.mul_le_mul_right V (ioc_zero_card_succ_le g A zp n hAn hsp.1 hzn)
        rw [Nat.succ_mul] at hmul
        omega
}

/-- **Zero-Anchored Window & Global `[0, N)` Bounds (`N ≤ (#zeros + 1) * (prefixMax + 1)`)**. -/
theorem isVanEckFrom_global_and_window_zero_prefixMax_bounds :
    (∀ (g : ℕ → ℕ) (M_0 A N z : ℕ), IsVanEckFrom g M_0 → M_0 ≤ A → g A = 0 →
      A ≤ z → z < N → g z = 0 → z - A ≤ (fromZeroIdx g A N).card * prefixMaxFn g N ∧
        (N - z ≤ prefixMaxFn g N + 1 →
          N - A ≤ ((fromZeroIdx g A N).card + 1) * (prefixMaxFn g N + 1))) ∧
    (∀ (g : ℕ → ℕ) (N : ℕ), g 0 = 0 → IsVanEckFrom g 0 → (N = 0 ∨ g (N - 1) = 0) →
      N ≤ ((fromZeroIdx g 0 N).card + 1) * (prefixMaxFn g N + 1)) ∧
    (∀ N : ℕ, (1 ≤ N →
        lastZero (N - 1) ≤ (fromZeroIdx vanEckNthTerm 0 N).card * prefixMaxFn vanEckNthTerm N) ∧
      ((N = 0 ∨ N - lastZero (N - 1) ≤ prefixMaxFn vanEckNthTerm N + 1) →
        N ≤ ((fromZeroIdx vanEckNthTerm 0 N).card + 1) * (prefixMaxFn vanEckNthTerm N + 1))) := by {
  have hwin (g : ℕ → ℕ) (M_0 A N z : ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
      (hgA : g A = 0) (hAz : A ≤ z) (hzN : z < N) (hgz : g z = 0) :
      z - A ≤ (fromZeroIdx g A N).card * prefixMaxFn g N ∧
        (N - z ≤ prefixMaxFn g N + 1 →
          N - A ≤ ((fromZeroIdx g A N).card + 1) * (prefixMaxFn g N + 1)) := by {
    have hpm := le_prefixMaxFn_and_mono g
    have hsub : fromZeroIdx g A z ⊆ fromZeroIdx g A N := fun m hm => Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1,
        lt_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2 hzN⟩,
        (Finset.mem_filter.mp hm).2⟩
    have hzA : z - A ≤ (fromZeroIdx g A N).card * prefixMaxFn g N := by {
      rcases eq_or_lt_of_le hAz with rfl | hlt
      · simp
      · exact le_trans (isVanEckFrom_window_zero_span_le g M_0 A (prefixMaxFn g N) z h_rec hA hgA
          hlt hgz (fun i _ hi2 => le_trans (hpm.1 i) (hpm.2 i N (by { omega }))))
          (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)) }
    exact ⟨hzA, fun htail => by { have hadd : N - A = (z - A) + (N - z) := by { omega }
                                  nlinarith }⟩ }
  refine ⟨hwin, fun g N hg0 hrec0 hcond => ?_, fun N => ?_⟩
  · rcases hcond with rfl | hzn1
    · omega
    · by_cases hN0 : N = 0
      · omega
      · simpa using (hwin g 0 0 N (N - 1) hrec0 le_rfl hg0 (Nat.zero_le _)
          (by { omega }) hzn1).2 (by { omega })
  · rcases eq_or_ne N 0 with rfl | hN0
    · exact ⟨fun _ => by { omega }, fun _ => by { omega }⟩
    · have hve := hwin vanEckNthTerm 0 0 N (lastZero (N - 1)) (vanEckNthTerm_isVanEckFrom 0)
        le_rfl rfl (Nat.zero_le _) (lt_of_le_of_lt (lastZero_le (N - 1)) (by { omega }))
        (vanEck_lastZero_is_zero (N - 1))
      exact ⟨fun _ => by { simpa using hve.1 },
        fun hc => by { simpa using hve.2 (hc.elim (fun h0 => False.elim (hN0 h0)) id) }⟩
}

end R08Sub03
