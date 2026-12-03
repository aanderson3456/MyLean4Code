/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 05.09 — `{2, 3}`-Free Tail Rigidity (`1` Allowed, `{2, 3}` Excluded).
-/
import Roads.Road05_ForbiddenSetsAndPalettes
import Roads.Road06_OnesZerosTwosTriad

namespace R05Sub09

/-- Post-cut `{2, 3}`-free `(1, 1)`-free tail invariants on `[A, ∞)` for `IsVanEckFrom g M_0`. -/
structure PostCutTwoThreeFree (g : ℕ → ℕ) (M_0 A : ℕ) : Prop extends PostCutTwoFree g M_0 A where
  no_three : ∀ n ≥ A, g n ≠ 3

/-- Palette trichotomy (`0`, `1`, or `≥ 4`), `4`-floor self-resonance, and ray instantiations. -/
theorem postCutTwoThreeFree_trichotomy_and_ray :
    (∀ {g M_0 A}, PostCutTwoThreeFree g M_0 A →
      (∀ n ≥ A, (g n = 0 ∨ g n = 1 ∨ 4 ≤ g n) ∧ (g n ≤ 1 → 4 ≤ g (n + 1))) ∧
        ∀ m ≥ A + 1, g (m + 1) = 1 ↔ 4 ≤ g m ∧ IsSelfResonantAt g m) ∧
    (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2 ∧ vanEckNthTerm m ≠ 3) →
      PostCutTwoThreeFree vanEckNthTerm 0 (max N_0 3 + 1)) ∧
    ∀ g M_0 N_0, IsVanEckFrom g M_0 → g 0 = 0 → (∀ k > N_0, g k ≠ 2 ∧ g k ≠ 3) →
      (∀ k, ¬ (g k = 1 ∧ g (k + 1) = 1)) → ∃ A, PostCutTwoThreeFree g M_0 A := by {
  refine ⟨fun {g M_0 A} hT => ⟨fun n hn => ⟨?_, fun hle => ?_⟩, fun m hm => ?_⟩,
    fun N_0 h23 => ⟨vanEck_postCutTwoFree N_0 (fun m hm => (h23 m hm).1),
      fun n hn => (h23 n (by { omega })).2⟩, fun g M_0 N_0 h_rec hg0 h23 h_no11 => ?_⟩
  · have h23 := And.intro (hT.no_two n hn) (hT.no_three n hn)
    omega
  · have h34 := And.intro (hT.small_next_ge_three n hn hle) (hT.no_three (n + 1) (by { omega }))
    omega
  · have hne3 := hT.no_three m (by { omega })
    exact (postCut_succ_eq_one_iff_selfResonant hT.toPostCutTwoFree hm).trans
      ⟨fun h => ⟨by { omega }, h.2⟩, fun h => ⟨by { omega }, h.2⟩⟩
  · rcases exists_postCutTwoFree_of_ray g M_0 N_0 h_rec hg0 (fun k hk => (h23 k hk).1) h_no11 with
      ⟨A_0, hT0⟩
    have hc := hT0.cut_le
    rcases hT0.zero_seen with ⟨z_0, hz0_lt, hz0⟩
    exact ⟨max A_0 (N_0 + 1), ⟨hT0.rec_from, by { omega }, ⟨z_0, by { omega }, hz0⟩,
      fun n hn => hT0.no_two n (by { omega }), fun n hn => hT0.no_one_stutter n (by { omega }),
      fun n hn => hT0.small_next_ge_three n (by { omega })⟩, fun n hn => (h23 n (by { omega })).2⟩
}

/-- Distinct post-cut `1`s satisfy `4 ≤ q_2 - q_1`, forcing `4 * #1s ≤ L + 3` on every window. -/
theorem two_three_free_one_gap_and_quarter_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoThreeFree g M_0 A) :
    (∀ q_1 q_2, A ≤ q_1 → q_1 < q_2 → g q_1 = 1 → g q_2 = 1 → 4 ≤ q_2 - q_1) ∧
      ∀ a L, A ≤ a →
        4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ L + 3 := by {
  have h_gap : ∀ q_1 q_2, A ≤ q_1 → q_1 < q_2 → g q_1 = 1 → g q_2 = 1 → 4 ≤ q_2 - q_1 :=
    fun q_1 q_2 hq1 hlt ho1 ho2 => by {
      have hd3 := postCut_one_gap_ge_three hT.toPostCutTwoFree hq1 hlt ho1 ho2
      by_contra hlt4
      exact hT.no_three (q_1 + 4) (by { omega }) (postCut_step_three_one_emits_three
        hT.toPostCutTwoFree hq1 ho1 ((by { omega } : q_1 + 3 = q_2) ▸ ho2)) }
  have h_blk : ∀ m ≥ A, ((Finset.Icc m (m + 3)).filter (fun n => g n = 1)).card ≤ 1 :=
    fun m hm => icc_card_le_one_of_pair_span (fun n => g n = 1) m 3 4 (by { omega })
      (fun x y hx hxy ox oy => h_gap x y (by { omega }) hxy ox oy)
  refine ⟨h_gap, fun a L ha => by {
    simpa only [one_mul] using window_linear_bound_of_block (fun n => g n = 1) a 4 1 3
      (by { omega }) (fun r hr => by {
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · have hc := (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.Icc_subset_Icc_right (by { omega } : a + r ≤ a + 1 + 3)))).trans
            (h_blk (a + 1) (by { omega }))
          omega }) (fun m hm => h_blk m (by { omega })) L }⟩
}

/-- Any three post-cut `1`s satisfy `9 ≤ q_3 - q_1` (`(4, 4)` consecutive `1`-gaps impossible). -/
theorem two_three_free_three_ones_span_ge_nine {g : ℕ → ℕ} {M_0 A q_1 q_2 q_3 : ℕ}
    (hT : PostCutTwoThreeFree g M_0 A) (hq1 : A ≤ q_1) (h12 : q_1 < q_2) (h23 : q_2 < q_3)
    (o1 : g q_1 = 1) (o2 : g q_2 = 1) (o3 : g q_3 = 1) : 9 ≤ q_3 - q_1 := by {
  have h_pair := (two_three_free_one_gap_and_quarter_bound hT).1
  have h_cut := hT.cut_le
  have hd := And.intro (h_pair q_1 q_2 hq1 h12 o1 o2) (h_pair q_2 q_3 (by { omega }) h23 o2 o3)
  by_contra hlt9
  have hg5 : g (q_1 + 5) = 4 := (isVanEckFrom_consec_gap_at g M_0 q_1 q_2 (q_1 + 5) hT.rec_from
    (by { omega }) h12 (by { omega }) (o1.trans o2.symm) (fun k hk1 hk2 hk =>
      absurd (h_pair q_1 k hq1 hk1 o1 (hk.trans o2)) (by { omega }))).trans (by { omega })
  have hg9 : g (q_1 + 9) = 4 := (isVanEckFrom_consec_gap_at g M_0 q_2 q_3 (q_1 + 9) hT.rec_from
    (by { omega }) h23 (by { omega }) (o2.trans o3.symm) (fun k hk1 _ hk =>
      absurd (h_pair q_2 k (by { omega }) hk1 o2 (hk.trans o3))
        (by { omega }))).trans (by { omega })
  have hst : g (q_1 + 6) = g (q_1 + 7) := (by { omega } : q_1 + 7 - 1 = q_1 + 6) ▸
    (isVanEckFrom_succ_eq_one_iff g M_0 (q_1 + 7) hT.rec_from (by { omega }) (by { omega })).mp
      ((by { omega } : q_1 + 7 + 1 = q_3).symm ▸ o3)
  by_cases hg6 : g (q_1 + 6) = 4
  · have h7 := (isVanEckFrom_succ_eq_one_iff g M_0 (q_1 + 6) hT.rec_from (by { omega })
      (by { omega })).mpr ((by { omega } : q_1 + 6 - 1 = q_1 + 5).symm ▸ (hg5.trans hg6.symm))
    rw [(by { omega } : q_1 + 6 + 1 = q_1 + 7)] at h7
    omega
  · have hg10 : g (q_1 + 10) = 4 := (isVanEckFrom_consec_gap_at g M_0 (q_1 + 5) (q_1 + 9)
      (q_1 + 10) hT.rec_from (by { omega }) (by { omega }) (by { omega }) (hg5.trans hg9.symm)
      (fun k hk1 hk2 hk => by {
        rw [hg9] at hk
        rcases (by { omega } : k = q_1 + 6 ∨ k = q_1 + 7 ∨ k = q_3) with rfl | rfl | rfl
        · exact hg6 hk
        · exact hg6 (hst.trans hk)
        · omega })).trans (by { omega })
    have hg11 : g (q_1 + 11) = 1 := (by { omega } : q_1 + 10 + 1 = q_1 + 11) ▸
      (isVanEckFrom_succ_eq_one_iff g M_0 (q_1 + 10) hT.rec_from (by { omega }) (by { omega })).mpr
        ((by { omega } : q_1 + 10 - 1 = q_1 + 9).symm ▸ (hg9.trans hg10.symm))
    exact absurd (h_pair q_3 (q_1 + 11) (by { omega }) (by { omega }) o3 hg11) (by { omega })
}

/-- Post-cut `0`s force `4 ≤ g (z + 1), g (z + 2)`, `g (z + 3) ≠ 0`, and classify `g (z + 3)`. -/
theorem two_three_free_zero_three_step_clearance {g : ℕ → ℕ} {M_0 A z : ℕ}
    (hT : PostCutTwoThreeFree g M_0 A) (hz_ge : A ≤ z) (hz : g z = 0) :
    4 ≤ g (z + 1) ∧ 4 ≤ g (z + 2) ∧ g (z + 3) ≠ 0 ∧ (g (z + 3) = 1 ∨ 4 ≤ g (z + 3)) ∧
      (g (z + 3) = 1 ↔ g (z + 1) = g (z + 2)) ∧ (g (z + 1) ≠ g (z + 2) → 4 ≤ g (z + 3)) ∧
      (g (z + 3) = 1 → g (z - g (z + 1)) = 0 ∧ g (z + 1 - g (z + 1)) = g (z + 1) ∧
        (M_0 ≤ z - g (z + 1) → g (z - 2 * g (z + 1)) = 0)) := by {
  have h_cut := hT.cut_le
  have hclr2 := postCut_zero_two_step_clearance hT.toPostCutTwoFree hz_ge hz
  have hn := And.intro (hT.no_three (z + 1) (by { omega }))
    (And.intro (hT.no_three (z + 2) (by { omega }))
      (And.intro (hT.no_two (z + 3) (by { omega })) (hT.no_three (z + 3) (by { omega }))))
  have hz3_ne0 : g (z + 3) ≠ 0 := fun hz3 => hT.no_three (z + 4) (by { omega })
    (postCut_step_three_zero_emits_three hT.toPostCutTwoFree hz_ge hz hz3)
  have hiff : g (z + 3) = 1 ↔ g (z + 1) = g (z + 2) := (by { omega } : z + 2 + 1 = z + 3) ▸
    ((by { omega } : z + 2 - 1 = z + 1) ▸
      isVanEckFrom_succ_eq_one_iff g M_0 (z + 2) hT.rec_from (by { omega }) (by { omega }))
  refine ⟨by { omega }, by { omega }, hz3_ne0, by { omega }, hiff, fun hne => by {
    have hn1 : g (z + 3) ≠ 1 := fun h1 => hne (hiff.mp h1)
    omega }, fun h1 => ?_⟩
  have heq := hiff.mp h1
  have hl0 := isVanEckFrom_pos_link g M_0 z hT.rec_from (by { omega }) (by { omega })
  have hl1 := isVanEckFrom_pos_link g M_0 (z + 1) hT.rec_from (by { omega })
    ((by { omega } : z + 1 + 1 = z + 2).symm ▸ (by { omega } : 0 < g (z + 2)))
  rw [(by { omega } : z + 1 + 1 = z + 2), ← heq] at hl1
  refine ⟨hl0.2.1.trans hz, hl1.2.1, fun hm_prev => ?_⟩
  have h_succ : z - g (z + 1) + 1 = z + 1 - g (z + 1) := by { omega }
  have hl2 := isVanEckFrom_pos_link g M_0 (z - g (z + 1)) hT.rec_from hm_prev
    (h_succ.symm ▸ (hl1.2.1.symm ▸ (by { omega } : 0 < g (z + 1))))
  rw [h_succ, hl1.2.1, (by { omega } : z - g (z + 1) - g (z + 1) = z - 2 * g (z + 1))] at hl2
  exact hl2.2.1.trans (hl0.2.1.trans hz)
}

/-- Distinct post-cut `0`s satisfy `4 ≤ z_2 - z_1`, forcing `4 * #0s ≤ L + 3` on every window. -/
theorem two_three_free_zero_gap_and_quarter_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoThreeFree g M_0 A) :
    (∀ z_1 z_2, A ≤ z_1 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 → 4 ≤ z_2 - z_1) ∧
      ∀ a L, A ≤ a →
        4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ L + 3 := by {
  have h_gap : ∀ z_1 z_2, A ≤ z_1 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 → 4 ≤ z_2 - z_1 :=
    fun z_1 z_2 hz1 hlt gz1 gz2 => by {
      have hclr := two_three_free_zero_three_step_clearance hT hz1 gz1
      by_contra hlt4
      rcases (by { omega } : z_2 = z_1 + 1 ∨ z_2 = z_1 + 2 ∨ z_2 = z_1 + 3) with rfl | rfl | rfl
      · omega
      · omega
      · exact hclr.2.2.1 gz2 }
  have h_blk : ∀ m ≥ A, ((Finset.Icc m (m + 3)).filter (fun n => g n = 0)).card ≤ 1 :=
    fun m hm => icc_card_le_one_of_pair_span (fun n => g n = 0) m 3 4 (by { omega })
      (fun x y hx hxy zx zy => h_gap x y (by { omega }) hxy zx zy)
  refine ⟨h_gap, fun a L ha => by {
    simpa only [one_mul] using window_linear_bound_of_block (fun n => g n = 0) a 4 1 3
      (by { omega }) (fun r hr => by {
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · have hc := (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.Icc_subset_Icc_right (by { omega } : a + r ≤ a + 1 + 3)))).trans
            (h_blk (a + 1) (by { omega }))
          omega }) (fun m hm => h_blk m (by { omega })) L }⟩
}

/-- `(1, X, 0)` motifs obey `9 ≤ q_2 - q_1`, with equality forcing `4` to be born at `q_2 + 1`. -/
lemma two_three_free_one_zero_nine_birth_four {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoThreeFree g M_0 A) (hq1 : A ≤ q_1) (hlt : q_1 < q_2) (ho1 : g q_1 = 1)
    (hz1 : g (q_1 + 2) = 0) (ho2 : g q_2 = 1) (hz2 : g (q_2 + 2) = 0) :
    9 ≤ q_2 - q_1 ∧ (A + 2 ≤ q_1 → q_2 - q_1 = 9 → g (q_2 + 1) = 4 ∧ ∀ j < q_2 + 1, g j ≠ 4) := by {
  have h_cut := hT.cut_le
  have h1_gap := (two_three_free_one_gap_and_quarter_bound hT).1
  have h0_gap := (two_three_free_zero_gap_and_quarter_bound hT).1
  rcases postCut_parallel_one_zero_needs_intermediate hT.toPostCutTwoFree hq1 hlt ho1 hz1 ho2 hz2
    with ⟨u, hu1, hu2, hu_le⟩
  rcases (by { omega } : g u = 0 ∨ g u = 1) with hu0 | hu1_eq
  · have d0 := h0_gap (q_1 + 2) u (by { omega }) hu1 hz1 hu0
    have hcu := postCut_zero_two_step_clearance hT.toPostCutTwoFree (by { omega }) hu0
    have hne : q_2 ≠ u + 1 ∧ q_2 ≠ u + 2 :=
      ⟨fun e => absurd hcu.1 (e ▸ by { omega }), fun e => absurd hcu.2 (e ▸ by { omega })⟩
    refine ⟨by { omega }, fun hq1_2 hd9 => ?_⟩
    have hu0' : g (q_1 + 6) = 0 := (by { omega } : u = q_1 + 6) ▸ hu0
    have hg7 : g (q_1 + 7) = 4 := (isVanEckFrom_consec_gap_at g M_0 (q_1 + 2) (q_1 + 6) (q_1 + 7)
      hT.rec_from (by { omega }) (by { omega }) (by { omega }) (hz1.trans hu0'.symm)
      (fun k hk1 _ hk => absurd (h0_gap (q_1 + 2) k (by { omega }) hk1 hz1 (hk.trans hu0'))
        (by { omega }))).trans (by { omega })
    have hz_back := ((two_three_free_zero_three_step_clearance hT (by { omega })
      hu0').2.2.2.2.2.2 ((by { omega } : q_1 + 6 + 3 = q_2).symm ▸ ho2)).2.2 (by {
        rw [(by { omega } : q_1 + 6 + 1 = q_1 + 7), hg7]
        omega })
    rw [(by { omega } : q_1 + 6 + 1 = q_1 + 7), hg7,
      (by { omega } : q_1 + 6 - 2 * 4 = q_1 - 2)] at hz_back
    exact False.elim (postCut_no_small_step_two_one hT.toPostCutTwoFree
      (by { omega } : A ≤ q_1 - 2) (by { omega }) ((by { omega } : q_1 - 2 + 2 = q_1).symm ▸ ho1))
  · have d1 := h1_gap u q_2 (by { omega }) hu2 hu1_eq ho2
    have hclr1 := postCut_zero_two_step_clearance hT.toPostCutTwoFree (by { omega }) hz1
    have hne : u ≠ q_1 + 3 ∧ u ≠ q_1 + 4 :=
      ⟨fun e => absurd hclr1.1 ((by { omega } : q_1 + 2 + 1 = q_1 + 3).symm ▸ (e ▸ by { omega })),
        fun e => absurd hclr1.2 ((by { omega } : q_1 + 2 + 2 = q_1 + 4).symm ▸ (e ▸ by { omega }))⟩
    refine ⟨by { omega }, fun _ hd9 => ?_⟩
    have hg_q2 : g (q_2 + 1) = 4 := (isVanEckFrom_consec_gap_at g M_0 u q_2 (q_2 + 1) hT.rec_from
      (by { omega }) hu2 rfl (hu1_eq.trans ho2.symm) (fun k hk1 _ hk =>
        absurd (h1_gap u k (by { omega }) hk1 hu1_eq (hk.trans ho2)) (by { omega }))).trans
      (by { omega })
    exact ⟨hg_q2, fun j hj => hg_q2 ▸ (postCut_one_zero_mid_new_and_ge_three
      hT.toPostCutTwoFree (by { omega }) ho2 hz2).2 j hj⟩
}

/-- `(1, X, 0)` separation upgrades to `≥ 10` once `4` is seen (`max (N_0 + 3) 16` in `vanEck`). -/
theorem two_three_free_one_zero_dist_ge_ten :
    (∀ {g M_0 A q_1 q_2}, PostCutTwoThreeFree g M_0 A → A + 2 ≤ q_1 → q_1 < q_2 →
      g q_1 = 1 → g (q_1 + 2) = 0 → g q_2 = 1 → g (q_2 + 2) = 0 →
      (∃ j < q_2 + 1, g j = 4) → 10 ≤ q_2 - q_1) ∧
    (∀ {g M_0 A q_1 q_2 q_3}, PostCutTwoThreeFree g M_0 A → A + 2 ≤ q_1 → q_1 < q_2 →
      q_2 < q_3 → g q_1 = 1 → g (q_1 + 2) = 0 → g q_2 = 1 → g (q_2 + 2) = 0 → g q_3 = 1 →
      g (q_3 + 2) = 0 → (10 ≤ q_2 - q_1 ∨ 10 ≤ q_3 - q_2) ∧ 19 ≤ q_3 - q_1) ∧
    ∀ N_0 q_1 q_2, (∀ m > N_0, vanEckNthTerm m ≠ 2 ∧ vanEckNthTerm m ≠ 3) →
      max (N_0 + 3) 16 ≤ q_1 → q_1 < q_2 → vanEckNthTerm q_1 = 1 → vanEckNthTerm (q_1 + 2) = 0 →
      vanEckNthTerm q_2 = 1 → vanEckNthTerm (q_2 + 2) = 0 → 10 ≤ q_2 - q_1 := by {
  have h_ten : ∀ {g M_0 A q_1 q_2}, PostCutTwoThreeFree g M_0 A → A + 2 ≤ q_1 → q_1 < q_2 →
      g q_1 = 1 → g (q_1 + 2) = 0 → g q_2 = 1 → g (q_2 + 2) = 0 → (∃ j < q_2 + 1, g j = 4) →
      10 ≤ q_2 - q_1 := fun hT hq1 hlt ho1 hz1 ho2 hz2 ⟨j, hj_lt, hj4⟩ => by {
    have hb := two_three_free_one_zero_nine_birth_four hT (by { omega }) hlt ho1 hz1 ho2 hz2
    by_contra hlt10
    exact (hb.2 hq1 (by { omega })).2 j hj_lt hj4 }
  refine ⟨h_ten, fun {g M_0 A q_1 q_2 q_3} hT hq1 h12 h23 o1 z1 o2 z2 o3 z3 => ?_,
    fun N_0 q_1 q_2 h23 hq1 hlt o1 z1 o2 z2 => h_ten
      (postCutTwoThreeFree_trichotomy_and_ray.2.1 N_0 h23) (by { omega }) hlt o1 z1 o2 z2
      ⟨16, by { omega }, rfl⟩⟩
  have hb12 := two_three_free_one_zero_nine_birth_four hT (by { omega }) h12 o1 z1 o2 z2
  have hb23 := two_three_free_one_zero_nine_birth_four hT (by { omega }) h23 o2 z2 o3 z3
  by_cases hd9 : q_2 - q_1 = 9
  · have hd23 := h_ten hT (by { omega }) h23 o2 z2 o3 z3 ⟨q_2 + 1, by { omega }, (hb12.2 hq1 hd9).1⟩
    exact ⟨Or.inr hd23, by { omega }⟩
  · exact ⟨Or.inl (by { omega }), by { omega }⟩
}

/-- Windowed `{2, 3}`-free `21/8 = 2.625` uniform mean-gap lower bound on `[a, N)`. -/
theorem two_three_free_window_mean_gap {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoThreeFree g M_0 A) (ha : A ≤ a) (hN : a ≤ N) :
    21 * (N - a) ≤ 8 * ∑ m ∈ Finset.Ico a N, g (m + 1) + 27 := by {
  have hs := Finset.sum_le_sum (s := Finset.Ico a N) (fun m hm => (by {
    have mi := Finset.mem_Ico.mp hm
    have hn := And.intro (hT.no_two (m + 1) (by { omega })) (hT.no_three (m + 1) (by { omega }))
    rcases (by { omega } : g (m + 1) = 0 ∨ g (m + 1) = 1 ∨ 4 ≤ g (m + 1)) with h0 | h1 | h4
    · simp [h0]
    · simp [h1]
    · omega
  } : 4 ≤ g (m + 1) + (if g (m + 1) ≤ 1 then 3 else 0) + (if g (m + 1) = 0 then 1 else 0)))
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Finset.sum_add_distrib,
    Finset.sum_ite] at hs
  rw [ico_succ_filter_card_eq_icc_card (fun n => g n ≤ 1) a N hN,
    ico_succ_filter_card_eq_icc_card (fun n => g n = 0) a N hN] at hs
  have hb01 := postCut_small_eight_window_bound hT.toPostCutTwoFree a (N - a) ha
  have hb0 := (two_three_free_zero_gap_and_quarter_bound hT).2 a (N - a) ha
  omega
}

/-- Global `4`-floor return-forest squeeze `|F_1| + 4 * (N - Z - |F_1| - N_0) ≤ Z * (N - Z)`. -/
theorem no_two_three_return_forest_sum_squeeze (N_0 N : ℕ)
    (h_no_23 : ∀ m > N_0, vanEckNthTerm m ≠ 2 ∧ vanEckNthTerm m ≠ 3) :
    (gapFiber N 1).card + 4 * (N - (posZeroIndices N).card - (gapFiber N 1).card - N_0) ≤
      (posZeroIndices N).card * (N - (posZeroIndices N).card) := by {
  have hs := Finset.sum_le_sum (s := Finset.Icc 1 N) (fun n _ => (by {
    by_cases hn0 : n ≤ N_0
    · simp [hn0]
    · have h23 := h_no_23 n (by { omega })
      rcases (by { omega } : vanEckNthTerm n = 0 ∨ vanEckNthTerm n = 1 ∨ 4 ≤ vanEckNthTerm n)
        with h0 | h1 | h4
      · simp [h0]
      · simp [h1]
      · omega } : 4 ≤ vanEckNthTerm n + (if vanEckNthTerm n = 0 then 4 else 0) +
        (if vanEckNthTerm n = 1 then 3 else 0) + (if n ≤ N_0 then 4 else 0)))
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Finset.sum_add_distrib,
    Finset.sum_ite] at hs
  have h_cut_le : ((Finset.Icc 1 N).filter (fun n => n ≤ N_0)).card ≤ (Finset.Icc 1 N_0).card :=
    Finset.card_le_card (fun n hn => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩)
  simp only [Nat.card_Icc] at h_cut_le
  have h_eq := Finset.sum_congr (s₁ := gapFiber N 1) rfl (fun n hn => (Finset.mem_filter.mp hn).2)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h_eq
  have h_one_le : (gapFiber N 1).card ≤ ∑ n ∈ Finset.Icc 1 N, vanEckNthTerm n := h_eq ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le _)
  have h_up := sum_vanEck_le_zeros_mul_complement N
  rw [← posZeroIndices, ← gapFiber] at hs
  omega
}

end R05Sub09
