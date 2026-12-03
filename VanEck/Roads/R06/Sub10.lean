/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 06.10: Self-Paying `(1, X, 0)` Motifs & Exact `3 · L` Elementary Gap-Sum Floors.
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road02_SwapEchoDynamics
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R06Sub10

/-- Canonical `{0, 1, 2}`-triad Lyapunov potential (`0 ≤ triadPot y z ≤ 5`). -/
def triadPot (y z : ℕ) : ℕ :=
  if z = 1 ∧ y = 3 then 5 else if z ≤ 1 then 3 else 9 - max y 3 - z

/-- General integer Lyapunov telescoping inequality on `Finset.Icc (a + 1) (a + L)`. -/
lemma icc_potential_telescope (U f : ℕ → ℕ) (a L p : ℕ)
    (h_step : ∀ m, a ≤ m → m < a + L → p + U m ≤ f (m + 1) + U (m + 1)) :
    p * L + U a ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), f n) + U (a + L) := by {
  induction L with
  | zero =>
    rw [Finset.Icc_eq_empty (by { omega })]
    simp
  | succ k ih =>
    have h_prev := ih (fun m hm1 hm2 => h_step m hm1 (by { omega }))
    have h_st := h_step (a + k) (by { omega }) (by { omega })
    rw [(by { omega } : a + (k + 1) = a + k + 1), Finset.sum_Icc_succ_top (by { omega }),
      Nat.mul_succ]
    omega
}

/-- Universal zero-predecessor injectivity and `{3, 4, 5}` birth-slack cap on post-cut zeros. -/
lemma zero_pred_inj_and_birth_slack_sum (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, M_0 + 1 ≤ z ∧ g z = 0 ∧ 3 ≤ g (z - 1)) :
    Set.InjOn (fun z => g (z - 1)) (Z : Set ℕ) ∧ (Z.filter (fun z => g (z - 1) ≤ 5)).card ≤ 3 ∧
      (∑ z ∈ Z, (6 - g (z - 1))) ≤ 6 ∧ 6 * Z.card ≤ (∑ z ∈ Z, g (z - 1)) + 6 := by {
  have h_lt : ∀ x ∈ Z, ∀ y ∈ Z, x < y → g (x - 1) ≠ g (y - 1) := fun x hx y hy hxy heq => by {
    have sx := hZ x hx
    have sy := hZ y hy
    exact (isVanEckFrom_zero_iff_first_occ g M_0 (y - 1) h_rec (by { omega })).mp
      ((by { omega } : y - 1 + 1 = y).symm ▸ sy.2.1) (x - 1) (by { omega }) heq
  }
  have h_inj : Set.InjOn (fun z => g (z - 1)) (Z : Set ℕ) := fun z_1 hz1 z_2 hz2 heq =>
    (lt_trichotomy z_1 z_2).elim (fun h => absurd heq (h_lt z_1 hz1 z_2 hz2 h))
      (Or.elim · id (fun h => absurd heq.symm (h_lt z_2 hz2 z_1 hz1 h)))
  set Z5 := Z.filter (fun z => g (z - 1) ≤ 5)
  have h_inj5 : Set.InjOn (fun z => g (z - 1)) (Z5 : Set ℕ) := h_inj.mono (Finset.filter_subset _ Z)
  have h_sub5 : Z5.image (fun z => g (z - 1)) ⊆ Finset.Icc 3 5 := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    exact Finset.mem_Icc.mpr ⟨(hZ z (Finset.mem_filter.mp hz).1).2.2, (Finset.mem_filter.mp hz).2⟩
  }
  have h_sp := Finset.sum_filter_add_sum_filter_not Z
    (fun z => g (z - 1) ≤ 5) (fun z => 6 - g (z - 1))
  have hz0 : ∑ z ∈ Z.filter (fun z => ¬ g (z - 1) ≤ 5), (6 - g (z - 1)) = 0 :=
    Finset.sum_eq_zero (fun _ hz => Nat.sub_eq_zero_of_le
      (Nat.lt_of_not_le (Finset.mem_filter.mp hz).2))
  have h_bs : (∑ z ∈ Z, (6 - g (z - 1))) ≤ 6 := by {
    rw [← h_sp, hz0, add_zero, ← Finset.sum_image h_inj5]
    exact le_trans (Finset.sum_le_sum_of_subset h_sub5) (by { decide })
  }
  have h_pt : ∑ _z ∈ Z, 6 ≤ ∑ z ∈ Z, (g (z - 1) + (6 - g (z - 1))) :=
    Finset.sum_le_sum (fun _ _ => by { omega })
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h_pt
  exact ⟨h_inj, le_trans (Finset.card_image_of_injOn h_inj5 ▸ Finset.card_le_card h_sub5)
    (by { decide }), h_bs, by { omega }⟩
}

/-- Window `{3, 4, 5}` birth-slack cap (`≤ 6`, and `= 0` once `{3, 4, 5}` occurred before `a`). -/
lemma icc_birth_slack_cap (g : ℕ → ℕ) (M_0 a L : ℕ) (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a)
    (h_no2 : ∀ j, a ≤ j → j ≤ a + L → g j ≠ 2)
    (h_small3 : ∀ n, a ≤ n → n + 1 ≤ a + L → g n ≤ 1 → 3 ≤ g (n + 1)) :
    (∑ z ∈ (Finset.Icc (a + 1) (a + L)).filter (fun z => g z = 0), (6 - g (z - 1))) ≤ 6 ∧
      ((∀ v, 3 ≤ v → v ≤ 5 → ∃ i < a, g i = v) →
        ∑ z ∈ (Finset.Icc (a + 1) (a + L)).filter (fun z => g z = 0), (6 - g (z - 1)) = 0) := by {
  set Z := (Finset.Icc (a + 1) (a + L)).filter (fun z => g z = 0)
  have hZ3 : ∀ z ∈ Z, 3 ≤ g (z - 1) := fun z hz => Nat.not_lt.mp (fun hlt3 => by {
    have zf := Finset.mem_filter.mp hz
    have zi := Finset.mem_Icc.mp zf.1
    have hn2 := h_no2 (z - 1) (by { omega }) (by { omega })
    have hg3 := h_small3 (z - 1) (by { omega }) (by { omega }) (by { omega })
    rw [(by { omega } : z - 1 + 1 = z), zf.2] at hg3
    omega
  })
  refine ⟨(zero_pred_inj_and_birth_slack_sum g M_0 h_rec Z (fun z hz => by {
    have zi := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    exact ⟨by { omega }, (Finset.mem_filter.mp hz).2, hZ3 z hz⟩
  })).2.2.1, fun h_seen => Finset.sum_eq_zero (fun z hz => ?_)⟩
  have zf := Finset.mem_filter.mp hz
  have zi := Finset.mem_Icc.mp zf.1
  by_contra hne0
  rcases h_seen (g (z - 1)) (hZ3 z hz) (by { omega }) with ⟨i, hi_lt, hi_eq⟩
  exact (isVanEckFrom_zero_iff_first_occ g M_0 (z - 1) h_rec (by { omega })).mp
    ((by { omega } : z - 1 + 1 = z).symm ▸ zf.2) i (by { omega }) hi_eq
}

/-- **Self-Paying `(1, X, 0)` Motifs**: global injectivity, `≤ 3` in `{3, 4, 5}`, and sum `≥ 7`. -/
theorem postCut_selfPaying_oneZeroPairs {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    Set.InjOn (fun q => g (q + 1)) (oneZeroPairs g a L : Set ℕ) ∧
      ((oneZeroPairs g a L).filter (fun q => g (q + 1) ≤ 5)).card ≤ 3 ∧
      (∀ q ∈ oneZeroPairs g a L, ¬ g (q + 1) ≤ 5 →
        6 ≤ g (q + 1) ∧ 7 ≤ g q + g (q + 1) + g (q + 2)) ∧
      7 * (oneZeroPairs g a L).card ≤
        (∑ q ∈ oneZeroPairs g a L, (g q + g (q + 1) + g (q + 2))) + 6 := by {
  have h_cut := hT.cut_le
  set Q := oneZeroPairs g a L
  have h_sh : Set.InjOn (fun q => q + 2) (Q : Set ℕ) := fun _ _ _ _ => Nat.add_right_cancel
  have hZ := zero_pred_inj_and_birth_slack_sum g M_0 hT.rec_from (Q.image (fun q => q + 2))
    (fun z hz => by {
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      have fq := Finset.mem_filter.mp hq
      have iq := Finset.mem_Icc.mp fq.1
      exact ⟨by { omega }, fq.2.2.2, (by { omega } : q + 2 - 1 = q + 1).symm ▸
        hT.small_next_ge_three q (by { omega }) (by { omega })⟩
    })
  have h_inj : Set.InjOn (fun q => g (q + 1)) (Q : Set ℕ) := fun q_1 hq1 q_2 hq2 heq =>
    Nat.add_right_cancel (hZ.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq1))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq2))
      (((congrArg g (by { omega } : q_1 + 2 - 1 = q_1 + 1)).trans heq).trans
        (congrArg g (by { omega } : q_2 + 1 = q_2 + 2 - 1))))
  have h_blk : ∑ q ∈ Q, (g q + g (q + 1) + g (q + 2)) = Q.card + ∑ q ∈ Q, g (q + 1) := by {
    rw [Finset.sum_congr rfl (fun q hq => by {
      have fq := (Finset.mem_filter.mp hq).2.2
      exact (by { omega } : g q + g (q + 1) + g (q + 2) = 1 + g (q + 1))
    }), Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  }
  have hz6 := hZ.2.2.2
  rw [Finset.card_image_of_injOn h_sh, Finset.sum_image h_sh,
    Finset.sum_congr rfl (fun q _ => congrArg g (by { omega } : q + 2 - 1 = q + 1))] at hz6
  refine ⟨h_inj, le_trans (Finset.card_le_card_of_injOn (fun q => q + 2) (fun q hq => ?_)
      (fun _ _ _ _ => Nat.add_right_cancel)) hZ.2.1, fun q hq _ => by {
        have fq := (Finset.mem_filter.mp hq).2.2
        exact ⟨by { omega }, by { omega }⟩
      }, by { omega }⟩
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_filter.mp hq).1, (by { omega } : q + 2 - 1 = q + 1).symm ▸
      (Finset.mem_filter.mp hq).2⟩)
}

/-- **Zero-Compensated Triad Sum & Pure `Road06` Floors (`27/11 · L` and `7/3 · L`)**. -/
theorem postCut_triad_ones_and_linear_floors {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) +
        2 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card + 9 ∧
      27 * L ≤ 11 * (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 119 ∧
      7 * L ≤ 3 * (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 33 := by {
  have h_cut := hT.cut_le
  have hL := icc_potential_telescope (fun m => 6 - max (g m) 3)
    (fun n => g n + (if g n = 0 then 6 - g (n - 1) else 0) + (if g n = 1 then 2 else 0)) a L 3
    (fun m hm1 _ => by {
      dsimp only
      have hn2_m := hT.no_two m (by { omega })
      have hn2_s := hT.no_two (m + 1) (by { omega })
      have h_sm := hT.small_next_ge_three m (by { omega })
      rw [(by { omega } : m + 1 - 1 = m)]
      split_ifs
      · omega
      · omega
      · omega
      · omega
    })
  dsimp only at hL
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero,
    add_zero] at hL
  have h_11 := postCut_ones_eleven_window_bound hT a L ha
  have hZ_bs := (icc_birth_slack_cap g M_0 a L hT.rec_from (by { omega })
    (fun j hj1 _ => hT.no_two j (by { omega }))
    (fun n hn1 _ => hT.small_next_ge_three n (by { omega }))).1
  exact ⟨by { omega }, by { omega }, by { omega }⟩
}

/-- Pointwise upper bound (`≤ 5`) and one-step Lyapunov inequality for `triadPot`. -/
lemma triadPot_step_and_bdd :
    (∀ y z, triadPot y z ≤ 5) ∧
      ∀ y z v : ℕ, z ≠ 2 → v ≠ 2 → (z ≤ 1 → 3 ≤ v) → (v = 0 → 3 ≤ z) →
        (v = 1 → y = z ∧ 3 ≤ z) → (y = 3 ∧ z = 1 → 8 ≤ v) →
        3 + triadPot y z ≤ v + (if v = 0 then 6 - z else 0) + triadPot z v := by {
  refine ⟨fun y z => ?_, fun y z v hz2 hv2 hzv hv0 hv1 h31 => ?_⟩
  · unfold triadPot
    split_ifs
    · omega
    · omega
    · omega
  · unfold triadPot
    by_cases hsm : z ≤ 1
    · have hv3 := hzv hsm
      rw [if_neg (by { omega } : v ≠ 0), if_neg (by { omega } : ¬ (v = 1 ∧ z = 3)),
        if_neg (by { omega } : ¬ v ≤ 1), if_pos hsm]
      split_ifs with hzy
      · have hv8 := h31 ⟨hzy.2, hzy.1⟩
        omega
      · omega
    · rw [if_neg (by { omega } : ¬ (z = 1 ∧ y = 3)), if_neg hsm]
      by_cases hv1' : v = 1
      · have hyz := hv1 hv1'
        rw [hv1', if_neg (by { omega } : (1 : ℕ) ≠ 0), if_pos (by { omega } : (1 : ℕ) ≤ 1)]
        split_ifs
        · omega
        · omega
      · rw [if_neg (by { omega } : ¬ (v = 1 ∧ z = 3))]
        split_ifs
        · omega
        · omega
        · omega
        · omega
}

/-- **Local `2`-Free `3 · L` Lyapunov Floor (`3 * L ≤ ∑ g + 11`, and `+ 5` Post-`{3, 4, 5}`)**. -/
theorem isVanEckFrom_three_mul_window_sum_floor (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 + 10 ≤ a) (h_no2 : ∀ j, a ≤ j → j ≤ a + L → g j ≠ 2)
    (h_small3 : ∀ n, a - 1 ≤ n → n + 1 ≤ a + L → g n ≤ 1 → 3 ≤ g (n + 1)) :
    3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 11 ∧
      ((∀ v, 3 ≤ v → v ≤ 5 → ∃ i < a, g i = v) →
        3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 5) := by {
  have hL := icc_potential_telescope (fun m => triadPot (g (m - 1)) (g m))
    (fun n => g n + if g n = 0 then 6 - g (n - 1) else 0) a L 3 (fun m hm1 hm2 => by {
      dsimp only
      have hn2m := h_no2 m hm1 (by { omega })
      have h_cur : g m ≤ 1 → 3 ≤ g (m + 1) := h_small3 m (by { omega }) (by { omega })
      have h_prv : g (m - 1) ≤ 1 → 3 ≤ g m := fun hle =>
        (by { omega } : m - 1 + 1 = m) ▸ h_small3 (m - 1) (by { omega }) (by { omega }) hle
      rw [(by { omega } : m + 1 - 1 = m)]
      refine triadPot_step_and_bdd.2 (g (m - 1)) (g m) (g (m + 1)) hn2m
        (h_no2 (m + 1) (by { omega }) (by { omega })) h_cur
        (fun hz => Nat.not_lt.mp (fun hlt3 => absurd (h_cur (by { omega })) (by { omega })))
        (fun ho => by {
          have heq := (isVanEckFrom_succ_eq_one_iff g M_0 m h_rec (by { omega })
            (by { omega })).mp ho
          exact ⟨heq, Nat.not_lt.mp (fun hlt3 => absurd (h_prv (by { omega })) (by { omega }))⟩
        }) (fun ⟨hm1_3, hm_1⟩ => ?_)
      have heq2 := (isVanEckFrom_succ_eq_one_iff g M_0 (m - 1) h_rec (by { omega })
        (by { omega })).mp ((by { omega } : m - 1 + 1 = m).symm ▸ hm_1)
      rw [(by { omega } : m - 1 - 1 = m - 2), hm1_3] at heq2
      have hforb := isVanEckFrom_stutter_next_forbidden_master g M_0 (m - 2) h_rec (by { omega })
        (by { omega }) (heq2.trans (((by { omega } : m - 2 + 1 = m - 1).symm ▸ hm1_3).symm))
      rw [(by { omega } : m - 2 + 3 = m + 1), heq2] at hforb
      have hge3 := h_cur (by { omega })
      omega
    })
  dsimp only at hL
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero] at hL
  have h_pot_bdd := triadPot_step_and_bdd.1 (g (a + L - 1)) (g (a + L))
  have hZ := icc_birth_slack_cap g M_0 a L h_rec (by { omega }) h_no2
    (fun n hn1 hn2 => h_small3 n (by { omega }) hn2)
  have hZ1 := hZ.1
  refine ⟨by { omega }, fun h_seen => ?_⟩
  rw [hZ.2 h_seen] at hL
  omega
}

/-- **`PostCutTwoFree` Uniform `3 · L` Gap-Sum & Return-Forest Frontier Squeeze**. -/
theorem postCut_three_mul_window_and_forest_floor {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) :
    (∀ a L, A + 8 ≤ a → 3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 11) ∧
      (∀ a L, A ≤ a → 3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 35) ∧
      (∀ a N, A + 8 ≤ a → a ≤ N →
        3 * (N - a) + ∑ m ∈ fromZeroIdx g a N, m + ∑ p ∈ fromPreAnchorIdx g a N, p ≤
          (∑ p ∈ fromLastIdx g a N, p) + 11) := by {
  have h_cut := hT.cut_le
  have h_core : ∀ a L, A + 8 ≤ a → 3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), g n) + 11 :=
    fun a L ha8 => (isVanEckFrom_three_mul_window_sum_floor g M_0 a L hT.rec_from (by { omega })
      (fun j hj1 _ => hT.no_two j (by { omega }))
      (fun n hn1 _ => hT.small_next_ge_three n (by { omega }))).1
  refine ⟨h_core, fun a L ha => ?_, fun a N ha8 hN => ?_⟩
  · by_cases hL8 : L ≤ 8
    · omega
    · have h_le := Finset.sum_le_sum_of_subset (f := g)
        (s := Finset.Icc (a + 8 + 1) (a + 8 + (L - 8))) (t := Finset.Icc (a + 1) (a + L))
        (fun x hx => by {
          have xi := Finset.mem_Icc.mp hx
          exact Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩
        })
      have h_sh := h_core (a + 8) (L - 8) (by { omega })
      omega
  · have h_cons := isVanEckFrom_sum_succ_eq g M_0 a N hT.rec_from (by { omega })
    have h_ico : Finset.Ico (a + 1) (N + 1) = Finset.Icc (a + 1) (a + (N - a)) := by {
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    }
    rw [Finset.sum_Ico_add' g a N 1, h_ico] at h_cons
    have hc := h_core a (N - a) ha8
    omega
}

/-- **Unconditional `vanEckNthTerm` Local `2`-Free Floor (`+ 5`), `(46, 4)` Equality & Bridge**. -/
theorem vanEck_local_two_free_window_floor_and_sharp :
    (∀ a L, 20 ≤ a → (∀ j, a ≤ j → j ≤ a + L → vanEckNthTerm j ≠ 2) →
      3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), vanEckNthTerm n) + 5) ∧
      ((∀ j, 46 ≤ j → j ≤ 50 → vanEckNthTerm j ≠ 2) ∧
        3 * 4 = (∑ n ∈ Finset.Icc (46 + 1) (46 + 4), vanEckNthTerm n) + 5) ∧
      ((∀ N_0, ∃ a ≥ max N_0 20, ∃ L,
        (∑ n ∈ Finset.Icc (a + 1) (a + L), vanEckNthTerm n) + 5 < 3 * L) → InfiniteTwos) := by {
  have h46 := Road09.vanEck_eval_via_trie 46 8 (by { omega }) rfl
  have h47 := Road09.vanEck_eval_via_trie 47 0 (by { omega }) rfl
  have h48 := Road09.vanEck_eval_via_trie 48 3 (by { omega }) rfl
  have h49 := Road09.vanEck_eval_via_trie 49 3 (by { omega }) rfl
  have h50 := Road09.vanEck_eval_via_trie 50 1 (by { omega }) rfl
  have h_loc : ∀ a L, 20 ≤ a → (∀ j, a ≤ j → j ≤ a + L → vanEckNthTerm j ≠ 2) →
      3 * L ≤ (∑ n ∈ Finset.Icc (a + 1) (a + L), vanEckNthTerm n) + 5 := fun a L ha h_no2 =>
    (isVanEckFrom_three_mul_window_sum_floor vanEckNthTerm 0 a L (vanEckNthTerm_isVanEckFrom 0)
      (by { omega }) h_no2 (fun n hn1 hn2 hle => by {
        have hn2_s := h_no2 (n + 1) (by { omega }) (by { omega })
        rcases (by { omega } : vanEckNthTerm n = 0 ∨ vanEckNthTerm n = 1) with hz | ho
        · have hp := isVanEckFrom_zero_next_pos vanEckNthTerm 0 n
            (vanEckNthTerm_isVanEckFrom 0) rfl (by { omega }) hz
          have hn1_s : vanEckNthTerm (n + 1) ≠ 1 := fun e1 => vanEck_no_zero_step_two_one (n - 1)
            (by { omega }) (((vanEck_succ_eq_one_iff n (by { omega })).mp e1).trans hz)
            ((by { omega } : n - 1 + 2 = n + 1).symm ▸ e1)
          omega
        · have hp : 0 < vanEckNthTerm (n + 1) := (isVanEckFrom_pos_iff_seen vanEckNthTerm 0 n
            (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le n)).mpr
            ⟨2, by { omega }, (rfl : vanEckNthTerm 2 = 1).trans ho.symm⟩
          have hn1_s : vanEckNthTerm (n + 1) ≠ 1 := fun e1 => vanEck_no_consecutive_ones n ⟨ho, e1⟩
          omega
      })).2 (fun v hv3 hv5 => by {
        interval_cases v
        · exact ⟨19, by { omega }, Road09.vanEck_eval_via_trie 19 3 (by { omega }) rfl⟩
        · exact ⟨16, by { omega }, Road09.vanEck_eval_via_trie 16 4 (by { omega }) rfl⟩
        · exact ⟨11, by { omega }, Road09.vanEck_eval_via_trie 11 5 (by { omega }) rfl⟩
      })
  refine ⟨h_loc, ⟨fun j hj1 hj2 => ?_, ?_⟩, fun h_def N_0 => ?_⟩
  · interval_cases j
    · omega
    · omega
    · omega
    · omega
    · omega
  · rw [(by { decide } : Finset.Icc (46 + 1) (46 + 4) = ({47, 48, 49, 50} : Finset ℕ))]
    simp [h47, h48, h49, h50]
  · by_contra h_none
    push Not at h_none
    rcases h_def (N_0 + 1) with ⟨a, ha, L, hlt⟩
    exact absurd (h_loc a L (by { omega }) (fun j hj1 _ => h_none j (by { omega }))) (by { omega })
}

end R06Sub10
