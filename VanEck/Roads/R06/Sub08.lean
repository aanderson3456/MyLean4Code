/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 06.08: Combined `{0, 1, 3}` Triad-Plus-Three Window Density Bounds in `2`-Free Tails
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road02_SwapEchoDynamics
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R06Sub08

/-- Index set of in-window `(3, *, 0)` distance-2 pairs in `[a + 1, a + L]`. -/
def threeZeroPairs (g : ℕ → ℕ) (a L : ℕ) : Finset ℕ :=
  (Finset.Icc (a + 1) (a + L)).filter (fun q => q + 2 ≤ a + L ∧ g q = 3 ∧ g (q + 2) = 0)

/-- In any `PostCutTwoFree` tail (`A ≤ m`), four consecutive terms `≤ 3` equal `(0, 3, 3, 1)`. -/
theorem postCut_le_three_quad_unique {g : ℕ → ℕ} {M_0 A m : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hm : A ≤ m)
    (h0 : g m ≤ 3) (h1 : g (m + 1) ≤ 3) (h2 : g (m + 2) ≤ 3) (h3 : g (m + 3) ≤ 3) :
    g m = 0 ∧ g (m + 1) = 3 ∧ g (m + 2) = 3 ∧ g (m + 3) = 1 := by {
  have h_cut := hT.cut_le
  have n2 : g m ≠ 2 ∧ g (m + 1) ≠ 2 ∧ g (m + 2) ≠ 2 ∧ g (m + 3) ≠ 2 :=
    ⟨hT.no_two m hm, hT.no_two (m + 1) (by { omega }),
      hT.no_two (m + 2) (by { omega }), hT.no_two (m + 3) (by { omega })⟩
  have nr0 := postCut_no_step_two_repeat hT (by { omega } : A ≤ m + 2)
  have nr1 := postCut_no_step_two_repeat hT (by { omega } : A ≤ (m + 1) + 2)
  have gm1 : g (m + 1) = 3 := by {
    by_contra hne
    have hge2 := (by { omega } : m + 1 + 1 = m + 2) ▸
      hT.small_next_ge_three (m + 1) (by { omega }) (by { omega })
    have hns0 : ¬ (g m ≤ 1) := fun hs0 => absurd (hT.small_next_ge_three m hm hs0) (by { omega })
    exact nr0 (by { omega })
  }
  have gm2 : g (m + 2) = 3 := by {
    by_contra hne
    have hge3 := (by { omega } : m + 2 + 1 = m + 3) ▸
      hT.small_next_ge_three (m + 2) (by { omega }) (by { omega })
    exact nr1 ((by { omega } : (m + 1) + 2 = m + 3).symm ▸ by { omega })
  }
  have gm3 : g (m + 3) = 1 := (by { omega } : (m + 1) + 2 = m + 3) ▸
    isVanEckFrom_consec_eq_emits_one g M_0 (m + 1) hT.rec_from (by { omega }) (gm1.trans gm2.symm)
  have hne1 : g m ≠ 1 := fun ho =>
    isVanEckFrom_one_skip_three_impossible g M_0 m hT.rec_from (by { omega }) ho gm2
  exact ⟨by { omega }, gm1, gm2, gm3⟩
}

/-- No five consecutive terms from `A` onward in `PostCutTwoFree` can all satisfy `g n ≤ 3`. -/
theorem postCut_no_five_le_three {g : ℕ → ℕ} {M_0 A m : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hm : A ≤ m) :
    ¬ (g m ≤ 3 ∧ g (m + 1) ≤ 3 ∧ g (m + 2) ≤ 3 ∧ g (m + 3) ≤ 3 ∧ g (m + 4) ≤ 3) := by {
  rintro ⟨h0, h1, h2, h3, h4⟩
  have q0 := postCut_le_three_quad_unique hT hm h0 h1 h2 h3
  have q1 := postCut_le_three_quad_unique hT (by { omega } : A ≤ m + 1) h1
    ((by { omega } : m + 2 = m + 1 + 1) ▸ h2) ((by { omega } : m + 3 = m + 1 + 2) ▸ h3)
    ((by { omega } : m + 4 = m + 1 + 3) ▸ h4)
  omega
}

/-- Exact partition between `3 < g (m + 1)` on `[a, a + L)` and `g n ≤ 3` on `[a + 1, a + L]`. -/
lemma ico_gt_three_add_icc_le_three (g : ℕ → ℕ) (a L : ℕ) :
    ((Finset.Ico a (a + L)).filter (fun m => 3 < g (m + 1))).card +
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 3)).card = L := by {
  let A1 := (Finset.Ico a (a + L)).filter (fun m => 3 < g (m + 1))
  let B1 := (Finset.Icc (a + 1) (a + L)).filter (fun n => 3 < g n)
  have hinj : Set.InjOn (fun m => m + 1) (A1 : Set ℕ) := fun x _ y _ (h : x + 1 = y + 1) =>
    by { omega }
  have himg : A1.image (fun m => m + 1) = B1 := by {
    ext n
    simp only [A1, B1, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    refine ⟨fun ⟨m, ⟨⟨hm1, hm2⟩, hg⟩, hm_eq⟩ => ⟨⟨by { omega }, by { omega }⟩, hm_eq ▸ hg⟩,
      fun ⟨⟨hn1, hn2⟩, hg⟩ => ⟨n - 1, ⟨⟨by { omega }, by { omega }⟩,
        (by { omega } : n - 1 + 1 = n).symm ▸ hg⟩, by { omega }⟩⟩
  }
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc (a + 1) (a + L))
    (fun n => 3 < g n)
  dsimp only [A1, B1] at himg hinj
  rw [← Finset.card_image_of_injOn hinj, himg, ← Finset.filter_congr (fun _ _ => not_lt)]
  simp only [Nat.card_Icc] at hpart
  omega
}

/-- Post-birth `7/11` window bound: `11 * #{g ≤ 3} ≤ 7 * L + 29` on `[a + 1, a + L]`. -/
theorem postCut_postBirth_le_three_eleven_bound (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a)
    (hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, a ≤ j → j < a + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < L, g (a + t) ≤ 3 → g (a + t + 1) ≠ 0) :
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 3)).card ≤ 7 * L + 29 := by {
  have h3 := (Road09.verified_horizon_all8_bounds g M_0 3 7 a L Road09.spec_H3
    Road09.mtree_H3 Road09.initIds_H3 (by { omega }) h_rec ha Road09.cert_H3_all8_ok
    hno2 hno11 hpost).2.1
  dsimp only [Road09.spec_H3] at h3
  have hpart := ico_gt_three_add_icc_le_three g a L
  omega
}

/-- **Unconditional Sharp `7/11` Linear Window Bound on `{0, 1, 3}`**: `11 * #{g ≤ 3} ≤ 7 * L + 62`
unconditionally (`≤ 7 * L + 29` post-birth), strictly beating `3/8 + 3/10 = 27/40`. -/
theorem postCut_le_three_eleven_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    ((∃ r < a, g r = 3) →
      11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 3)).card ≤ 7 * L + 29) ∧
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 3)).card ≤ 7 * L + 62 := by {
  have h_cut := hT.cut_le
  have h_no30 : ∀ b K, A ≤ b → (∀ m, b ≤ m → m < b + K → ¬ (g m = 3 ∧ g (m + 1) = 0)) →
      11 * ((Finset.Icc (b + 1) (b + K)).filter (fun n => g n ≤ 3)).card ≤ 7 * K + 29 :=
    fun b K hb hno => postCut_postBirth_le_three_eleven_bound g M_0 b K hT.rec_from (by { omega })
      (fun j hj _ => hT.no_two j (by { omega })) (fun j hj _ => hT.no_one_stutter j (by { omega }))
      (fun t ht hle hz => by {
        have hn2 := hT.no_two (b + t) (by { omega })
        have sm := hT.small_next_ge_three (b + t) (by { omega })
        exact hno (b + t) (by { omega }) (by { omega }) ⟨by { omega }, hz⟩
      })
  have h_seen : ∀ c K, A ≤ c → (∃ r < c, g r = 3) →
      11 * ((Finset.Icc (c + 1) (c + K)).filter (fun n => g n ≤ 3)).card ≤ 7 * K + 29 :=
    fun c K hc ⟨r, hr, hr3⟩ => h_no30 c K hc (fun m hm _ ⟨hm3, hz⟩ =>
      (isVanEckFrom_zero_iff_first_occ g M_0 m hT.rec_from (by { omega })).mp hz r
        (by { omega }) (hr3.trans hm3.symm))
  refine ⟨h_seen a L ha, ?_⟩
  by_cases hb_ex : ∃ b, a ≤ b ∧ b < a + L ∧ g b = 3 ∧ g (b + 1) = 0
  · rcases hb_ex with ⟨b, hab, hbL, hb3, hbz⟩
    have hfirst := (isVanEckFrom_zero_iff_first_occ g M_0 b hT.rec_from (by { omega })).mp hbz
    have h1 := h_no30 a (b - a) ha (fun m _ _ ⟨hm3, _⟩ =>
      hfirst m (by { omega }) (hm3.trans hb3.symm))
    have h2 := h_seen (b + 1) (a + L - (b + 1)) (by { omega }) ⟨b, by { omega }, hb3⟩
    let S1 := (Finset.Icc (a + 1) (a + (b - a))).filter (fun n => g n ≤ 3)
    let S2 := (Finset.Icc (b + 1 + 1) (b + 1 + (a + L - (b + 1)))).filter (fun n => g n ≤ 3)
    have hsub : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 3) ⊆ insert (b + 1) (S1 ∪ S2) :=
      fun x hx => by {
        have fx := Finset.mem_filter.mp hx
        have ix := Finset.mem_Icc.mp fx.1
        rcases lt_trichotomy x (b + 1) with hlt | rfl | hgt
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ix.1, by { omega }⟩, fx.2⟩)))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, fx.2⟩)))
      }
    have hc1 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hc2 := Finset.card_union_le S1 S2
    dsimp only [S1, S2] at hc1 hc2
    omega
  · exact le_trans (h_no30 a L ha (fun m hm1 hm2 h => hb_ex ⟨m, hm1, hm2, h.1, h.2⟩)) (by { omega })
}

/-- Brand-new `3`-return link specification for each `q ∈ threeZeroPairs \ {min}`. -/
lemma postCut_threeZeroPairs_prev_spec {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hne : (threeZeroPairs g a L).Nonempty)
    {q : ℕ} (hq : q ∈ (threeZeroPairs g a L).erase ((threeZeroPairs g a L).min' hne)) :
    g (q + 1) ≤ q ∧ 3 ≤ g (q + 1) ∧ (threeZeroPairs g a L).min' hne ≤ q - g (q + 1) ∧
      (∀ j < q + 1, g j ≠ g (q + 1)) ∧ (∀ k, q - g (q + 1) < k → k < q → g k ≠ 3) := by {
  have h_cut := hT.cut_le
  have hq0_f := Finset.mem_filter.mp (Finset.min'_mem (threeZeroPairs g a L) hne)
  have qQ := Finset.mem_of_mem_erase hq
  have fq := Finset.mem_filter.mp qQ
  have iq := Finset.mem_Icc.mp fq.1
  have hgt : (threeZeroPairs g a L).min' hne < q :=
    lt_of_le_of_ne (Finset.min'_le _ q qQ) (Finset.ne_of_mem_erase hq).symm
  have hpos := (isVanEckFrom_pos_iff_seen g M_0 q hT.rec_from (by { omega })).mpr
    ⟨_, hgt, hq0_f.2.2.1.trans fq.2.2.1.symm⟩
  have hl := isVanEckFrom_pos_link g M_0 q hT.rec_from (by { omega }) hpos
  have hn1 : ¬ (g (q + 1) ≤ 1) := fun hs => absurd
    (hT.small_next_ge_three (q + 1) (by { omega }) hs)
    ((by { omega } : q + 1 + 1 = q + 2).symm ▸ by { omega })
  have hn2 := hT.no_two (q + 1) (by { omega })
  refine ⟨hl.1, by { omega }, ?_, (isVanEckFrom_zero_iff_first_occ g M_0 (q + 1) hT.rec_from
    (by { omega })).mp ((by { omega } : q + 1 + 1 = q + 2).symm ▸ fq.2.2.2),
    fun k hk1 hk2 hk3 => hl.2.2 k hk1 hk2 (hk3.trans fq.2.2.1.symm)⟩
  by_contra hlt
  exact hl.2.2 _ (by { omega }) hgt (hq0_f.2.2.1.trans fq.2.2.1.symm)
}

/-- Disjointness and span bound of `3`-return intervals ending at `threeZeroPairs \ {min}`. -/
lemma postCut_threeZeroPairs_erase_sum_le {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hne : (threeZeroPairs g a L).Nonempty) :
    ∑ q ∈ (threeZeroPairs g a L).erase ((threeZeroPairs g a L).min' hne), g (q + 1) ≤ L := by {
  let q0 := (threeZeroPairs g a L).min' hne
  have hq0_i := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  have h_disj : (((threeZeroPairs g a L).erase q0 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun q => Finset.Ico (q - g (q + 1)) q) := fun q1 hq1 q2 hq2 hne12 =>
    Finset.disjoint_left.mpr (fun k hk1 hk2 => by {
      have i1 := Finset.mem_Ico.mp hk1
      have i2 := Finset.mem_Ico.mp hk2
      rcases lt_trichotomy q1 q2 with hlt | heq | hgt
      · exact (postCut_threeZeroPairs_prev_spec hT ha hne hq2).2.2.2.2 q1 (by { omega }) hlt
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1)).2.2.1
      · exact hne12 heq
      · exact (postCut_threeZeroPairs_prev_spec hT ha hne hq1).2.2.2.2 q2 (by { omega }) hgt
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq2)).2.2.1
    })
  have h_sub : ((threeZeroPairs g a L).erase q0).biUnion
      (fun q => Finset.Ico (q - g (q + 1)) q) ⊆ Finset.Ico q0 (a + L) := fun k hk => by {
    rcases Finset.mem_biUnion.mp hk with ⟨q, hq, hkq⟩
    have hi := Finset.mem_Ico.mp hkq
    have hs := (postCut_threeZeroPairs_prev_spec hT ha hne hq).2.2.1
    have hqi := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1
    exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
  }
  have hc := Finset.card_le_card h_sub
  rw [Finset.card_biUnion h_disj] at hc
  simp only [Nat.card_Ico] at hc
  have hsum : ∑ q ∈ (threeZeroPairs g a L).erase q0, (q - (q - g (q + 1))) =
      ∑ q ∈ (threeZeroPairs g a L).erase q0, g (q + 1) :=
    Finset.sum_congr rfl (fun q hq => by {
      have h := (postCut_threeZeroPairs_prev_spec hT ha hne hq).1
      omega
    })
  rw [hsum] at hc
  dsimp only [q0] at hq0_i hc ⊢
  omega
}

/-- **Quadratic `threeZeroPairs` Depletion Bound**: `(|Q_3| - 1) * (|Q_3| + 4) ≤ 2 * L`. -/
theorem postCut_threeZeroPairs_quad_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    ((threeZeroPairs g a L).card - 1) * ((threeZeroPairs g a L).card + 4) ≤ 2 * L := by {
  let Q := threeZeroPairs g a L
  by_cases hne : Q.Nonempty
  · let Q' := Q.erase (Q.min' hne)
    have hinj : Set.InjOn (fun q => g (q + 1)) (Q' : Set ℕ) := fun q1 hq1 q2 hq2 heq => by {
      rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
      · exact absurd heq ((postCut_threeZeroPairs_prev_spec hT ha hne hq2).2.2.2.1 _ (by { omega }))
      · rfl
      · exact absurd heq.symm
          ((postCut_threeZeroPairs_prev_spec hT ha hne hq1).2.2.2.1 _ (by { omega }))
    }
    have hq := finset_sum_ge_three_quad_lower (Q'.image (fun q => g (q + 1))) (fun v hv => by {
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      exact (postCut_threeZeroPairs_prev_spec hT ha hne hq).2.1
    })
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hq
    have hce : Q'.card = Q.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem Q hne)
    have hup := postCut_threeZeroPairs_erase_sum_le hT ha hne
    have hpos_c : 1 ≤ Q.card := Finset.card_pos.mpr hne
    dsimp only [Q, Q'] at hce hup hq hpos_c ⊢
    rw [hce, (by { omega } : (threeZeroPairs g a L).card - 1 + 5 =
      (threeZeroPairs g a L).card + 4)] at hq
    omega
  · dsimp only [Q] at hne
    rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
    simp
}

/-- **Unconditional Finite-Window `7/11` `{0, 1, 3}` Bound for `vanEckNthTerm` (`a ≥ 66`)**. -/
theorem vanEck_two_free_window_le_three_eleven_bound (a L : ℕ) (ha : 66 ≤ a)
    (hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → vanEckNthTerm j ≠ 2) :
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 3)).card ≤
      7 * L + 29 := by {
  exact postCut_postBirth_le_three_eleven_bound vanEckNthTerm 0 a L (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le a) hno2 (fun j _ _ => vanEck_no_consecutive_ones j) (fun t _ _ =>
      Road09.vanEckNthTerm_post_small_births_le_eight (a + t) (by { omega }) (by { omega }))
}

/-- **`{0, 1, 3}` Density Trap → `InfiniteTwos` & Global `vanEckNthTerm` Tail Specialization**. -/
theorem no_twos_vanEck_le_three_eleven_and_bridge :
    (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 3 + 1 ≤ a →
      11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 3)).card ≤
        7 * L + 62) ∧
    ((∀ N_0, ∃ a ≥ max N_0 3 + 1, ∃ L, 7 * L + 62 <
        11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 3)).card) →
      InfiniteTwos) := by {
  refine ⟨fun N_0 a L h_no_twos ha =>
    (postCut_le_three_eleven_window_bound (vanEck_postCutTwoFree N_0 h_no_twos) a L ha).2,
    fun h_exceed N_0 => ?_⟩
  by_contra h_none
  push Not at h_none
  rcases h_exceed N_0 with ⟨a, ha, L, hgt⟩
  exact absurd ((postCut_le_three_eleven_window_bound
    (vanEck_postCutTwoFree N_0 h_none) a L ha).2) (by { omega })
}

end R06Sub08
