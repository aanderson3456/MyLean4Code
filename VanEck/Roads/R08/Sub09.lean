/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 08.09: Coupling `prefixMaxFn` With `2`-Free Gap-Sum Floors & Record Lower Bounds. -/
import Roads.Road08_DormancyAndGrowthJump
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R08Sub09
/-- Number of zeros `g n = 0` inside the post-step window `[a + 1, a + L]`. -/
abbrev winZeros (g : ℕ → ℕ) (a L : ℕ) : ℕ := ((Finset.Icc (a + 1) (a + L)).filter (g · = 0)).card

/-- **Window Nonzero & Triad `{0, 1}` Ceiling**: `∑ g(m+1) + O * (M - 1) ≤ (L - Z) * M`. -/
theorem window_sum_succ_le_nonzeros_mul_prefixMaxFn (g : ℕ → ℕ) (a L : ℕ) :
    winZeros g a L = (fromZeroIdx g a (a + L)).card ∧
      ∑ m ∈ Finset.Ico a (a + L), g (m + 1) + ((Finset.Icc (a + 1) (a + L)).filter (g · = 1)).card *
        (prefixMaxFn g (a + L) - 1) ≤ (L - winZeros g a L) * prefixMaxFn g (a + L) ∧
      ∑ m ∈ Finset.Ico a (a + L), g (m + 1) ≤ (L - winZeros g a L) * prefixMaxFn g (a + L) := by {
  have hpm := le_prefixMaxFn_and_mono g
  set M := prefixMaxFn g (a + L)
  have h_pt : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) + (if g (m + 1) = 0 then M else 0) +
      (if g (m + 1) = 1 then M - 1 else 0) ≤ M := fun m hm => by {
    have hle : g (m + 1) ≤ M := le_trans (hpm.1 _) (hpm.2 _ _ (Finset.mem_Ico.mp hm).2)
    by_cases h0 : g (m + 1) = 0
    · simp [h0]
    · by_cases h1 : g (m + 1) = 1
      · simp [h1]
        omega
      · simpa [h0, h1] using hle }
  have h_sum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, Nat.card_Ico, add_tsub_cancel_left] at h_sum
  have hz := ico_succ_filter_card_eq_icc_card (g · = 0) a (a + L) (Nat.le_add_right a L)
  have ho := ico_succ_filter_card_eq_icc_card (g · = 1) a (a + L) (Nat.le_add_right a L)
  rw [add_tsub_cancel_left] at hz ho
  rw [hz, ho] at h_sum
  dsimp only [winZeros]
  have hc := Finset.card_filter_le (Finset.Icc (a + 1) (a + L)) (g · = 0)
  rw [Nat.card_Icc] at hc
  have hmul : (L - ((Finset.Icc (a + 1) (a + L)).filter (g · = 0)).card) * M +
      ((Finset.Icc (a + 1) (a + L)).filter (g · = 0)).card * M = L * M :=
    (Nat.add_mul _ _ M).symm.trans (congrArg (· * M) (Nat.sub_add_cancel (by { omega })))
  exact ⟨hz.symm, by { omega }, by { omega }⟩
}

/-- **Sharp `Z ≤ prefixMaxFn - 2` Birth Cap, `3 * Z ≤ L + 2` Spacing & `3 ≤ prefixMaxFn` Floor**. -/
theorem postCut_zeros_le_prefixMaxFn_sub_two {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    winZeros g a L ≤ prefixMaxFn g (a + L) - 2 ∧ 3 * winZeros g a L ≤ L + 2 ∧
      (1 ≤ L → 3 ≤ prefixMaxFn g (a + L)) := by {
  have ⟨h_cut, hpm⟩ := And.intro hT.cut_le (le_prefixMaxFn_and_mono g)
  have h_inj : Set.InjOn g (fromZeroIdx g a (a + L)) := fun m_1 hm1 m_2 hm2 heq => by {
    have ⟨i1, i2⟩ := And.intro (Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1).1
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1).1
    exact Road09.isVanEckFrom_birth_val_inj g M_0 m_1 m_2 hT.rec_from (by { omega })
      (by { omega }) (Finset.mem_filter.mp hm1).2 (Finset.mem_filter.mp hm2).2 heq }
  have h_sub : (fromZeroIdx g a (a + L)).image g ⊆
      Finset.Icc 3 (prefixMaxFn g (a + L)) := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases And.intro (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1) (Finset.mem_filter.mp hm).2
      with ⟨⟨mi1, mi2⟩, hm0⟩
    refine Finset.mem_Icc.mpr ⟨by {
      have hn1 : ¬ (g m ≤ 1) := fun hle =>
        absurd (hT.small_next_ge_three m (by { omega }) hle) (by { omega })
      have hn2 := hT.no_two m (by { omega })
      omega }, le_trans (hpm.1 m) (hpm.2 m (a + L) (by { omega }))⟩ }
  have hc := Finset.card_le_card h_sub
  rw [Finset.card_image_of_injOn h_inj, Nat.card_Icc,
    ← (window_sum_succ_le_nonzeros_mul_prefixMaxFn g a L).1] at hc
  have hblk (m d : ℕ) (hm : a + 1 ≤ m) (hd : d < 3) :=
    icc_card_le_one_of_pair_span (g · = 0) m d 3 hd
      (fun x y hx hxy => postCut_zero_gap_ge_three hT (by { omega }) hxy)
  have hsp := window_linear_bound_of_block (g · = 0) a 3 1 2 (by { omega }) (fun r hr => by {
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have h1 := (by { omega } : a + 1 + (r - 1) = a + r) ▸
        hblk (a + 1) (r - 1) le_rfl (by { omega })
      omega }) (fun m hm => hblk m 2 hm (by { omega })) L
  dsimp only [winZeros] at hc ⊢
  refine ⟨by { omega }, by { omega }, fun hL1 => ?_⟩
  by_cases hga : 3 ≤ g a
  · exact le_trans hga (le_trans (hpm.1 a) (hpm.2 a (a + L) (by { omega })))
  · have hn2 := hT.no_two a ha
    exact le_trans (hT.small_next_ge_three a ha (by { omega }))
      (le_trans (hpm.1 (a + 1)) (hpm.2 (a + 1) (a + L) (by { omega })))
}

/-- Two zeros in `[a + 1, a + 4]` force `5 ≤ prefixMaxFn g (a + 4)` (`{3, 4}` step-2 pigeonhole). -/
lemma postCut_two_zeros_len_four_forces_five {g : ℕ → ℕ} {M_0 A a : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hZ2 : winZeros g a 4 = 2) :
    5 ≤ prefixMaxFn g (a + 4) := by {
  have ⟨h_cut, hpm⟩ := And.intro hT.cut_le (le_prefixMaxFn_and_mono g)
  dsimp only [winZeros] at hZ2
  by_contra hlt5
  rcases finset_exists_two_of_one_lt_card ((Finset.Icc (a + 1) (a + 4)).filter (g · = 0))
    (by { omega }) with ⟨z_1, hz1, z_2, hz2, h12⟩
  rcases And.intro (Finset.mem_filter.mp hz1) (Finset.mem_filter.mp hz2) with ⟨⟨i1, f1⟩, ⟨i2, f2⟩⟩
  have ⟨_, _⟩ := And.intro (Finset.mem_Icc.mp i1) (Finset.mem_Icc.mp i2)
  have hd := postCut_zero_gap_ge_three hT (by { omega }) h12 f1 f2
  have ⟨gz1, gz4⟩ : g (a + 1) = 0 ∧ g (a + 4) = 0 :=
    ⟨(by { omega } : z_1 = a + 1) ▸ f1, (by { omega } : z_2 = a + 4) ▸ f2⟩
  have ⟨s0, n0⟩ := And.intro (hT.small_next_ge_three a ha) (hT.no_two a ha)
  have c2 := (by { omega } : a + 1 + 1 = a + 2) ▸
    (postCut_zero_two_step_clearance hT (by { omega }) gz1).1
  have ⟨n3, s3⟩ := And.intro (hT.no_two (a + 3) (by { omega }))
    ((by { omega } : a + 3 + 1 = a + 4) ▸ hT.small_next_ge_three (a + 3) (by { omega }))
  have hnew := (isVanEckFrom_zero_iff_first_occ g M_0 (a + 3) hT.rec_from (by { omega })).mp
    ((by { omega } : a + 3 + 1 = a + 4).symm ▸ gz4)
  have b (k : ℕ) (hk : k ≤ a + 4) := le_trans (hpm.1 k) (hpm.2 k (a + 4) hk)
  have ⟨b0, b2, b3⟩ := And.intro (b a (by { omega }))
    (And.intro (b (a + 2) (by { omega })) (b (a + 3) (by { omega })))
  have ⟨ne03, ne23⟩ := And.intro (hnew a (by { omega })) (hnew (a + 2) (by { omega }))
  exact postCut_no_step_two_repeat hT (by { omega } : A ≤ a + 2) (by { omega })
}

/-- **Exact Sharp `C = 3` Quantitative Tradeoff (`3 * L - 3 ≤ (L - Z) * prefixMaxFn`)**. -/
theorem postCut_sharp_three_mul_le_nonzeros_prefixMaxFn {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    3 * L ≤ (L - winZeros g a L) * prefixMaxFn g (a + L) + 3 ∧
      3 * L - 3 ≤ (L - winZeros g a L) * prefixMaxFn g (a + L) := by {
  rcases postCut_zeros_le_prefixMaxFn_sub_two hT a L ha with ⟨hZM, hZL, hM3_fn⟩
  set Z := winZeros g a L
  set M := prefixMaxFn g (a + L)
  suffices h_main : 3 * L ≤ (L - Z) * M + 3 from ⟨h_main, by { omega }⟩
  rcases eq_or_ne L 0 with rfl | hLpos
  · omega
  · have hM3 : 3 ≤ M := hM3_fn (by { omega })
    by_cases hZ1 : Z ≤ 1
    · have hLZ : (L - Z) + Z = L := by { omega }
      nlinarith
    · by_cases hZ2 : Z = 2
      · rcases eq_or_lt_of_le (by { omega } : 4 ≤ L) with rfl | hL5
        · have hM5 := postCut_two_zeros_len_four_forces_five hT ha hZ2
          rw [hZ2]
          change 3 * 4 ≤ (4 - 2) * prefixMaxFn g (a + 4) + 3
          omega
        · have ⟨hM4, hL2⟩ : 4 ≤ M ∧ (L - 2) + 2 = L := ⟨by { omega }, by { omega }⟩
          rw [hZ2]
          nlinarith
      · have ⟨hZ3, hMZ⟩ : 3 ≤ Z ∧ Z + 2 ≤ M := ⟨by { omega }, by { omega }⟩
        set d := L - (3 * Z - 2)
        have hd : L + 2 = 3 * Z + d ∧ (L - Z) + 2 = 2 * Z + d := ⟨by { omega }, by { omega }⟩
        nlinarith
}

/-- **Coupled Gap-Sum Floors (`39/20` Triad & `H = 5` `3 * L - 12`) With `{0, 1}` Ceiling**. -/
theorem postCut_gap_sum_coupled_prefixMaxFn_bounds {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    39 * L ≤ 20 * ((L - winZeros g a L) * prefixMaxFn g (a + L)) + 53 ∧
      ((∀ t < L, g (a + t) ≤ 5 → g (a + t + 1) ≠ 0) →
        3 * L ≤ (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 12 ∧
          3 * L + ((Finset.Icc (a + 1) (a + L)).filter (g · = 1)).card *
            (prefixMaxFn g (a + L) - 1) ≤ (L - winZeros g a L) * prefixMaxFn g (a + L) + 12) := by {
  have h_cut := hT.cut_le
  have h39 := postCut_window_gap_sum_thirty_nine_bound hT ha (Nat.le_add_right a L)
  rw [add_tsub_cancel_left] at h39
  rcases window_sum_succ_le_nonzeros_mul_prefixMaxFn g a L with ⟨_, h_zo_ceil, h_z_ceil⟩
  refine ⟨by { omega }, fun hpost => ?_⟩
  have hH5 := (Road09.horizon_H5_moment_and_density_bounds g M_0 a L hT.rec_from (by { omega })
    (fun j hj1 _ => hT.no_two j (by { omega }))
    (fun j hj1 _ => hT.no_one_stutter j (by { omega })) hpost).1
  exact ⟨hH5, by { omega }⟩
}

/-- **Sharp 5-Term Local Value Floor**: `[b, b + 4]` (`A ≤ b`) always contains a term `≥ 4`. -/
theorem postCut_exists_ge_four_in_five_block {g : ℕ → ℕ} {M_0 A b : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hb : A ≤ b) :
    ∃ n ∈ Finset.Icc b (b + 4), 4 ≤ g n := by {
  by_contra h_none
  push Not at h_none
  have hm (x : ℕ) (h1 : b ≤ x) (h2 : x ≤ b + 4) : g x < 4 ∧ g x ≠ 2 :=
    ⟨h_none x (Finset.mem_Icc.mpr ⟨h1, h2⟩), hT.no_two x (by { omega })⟩
  have ⟨u0, u1⟩ := And.intro (hm b le_rfl (by { omega })) (hm (b + 1) (by { omega }) (by { omega }))
  have ⟨u2, u3⟩ := And.intro (hm (b + 2) (by { omega }) (by { omega }))
    (hm (b + 3) (by { omega }) (by { omega }))
  have ⟨u4, s0⟩ := And.intro (hm (b + 4) (by { omega }) le_rfl) (hT.small_next_ge_three b hb)
  have r0 := postCut_no_step_two_repeat hT (by { omega } : A ≤ b + 2)
  have r1 := (by { omega } : (b + 1) + 2 = b + 3) ▸
    postCut_no_step_two_repeat hT (by { omega } : A ≤ (b + 1) + 2)
  have r2 := (by { omega } : (b + 2) + 2 = b + 4) ▸
    postCut_no_step_two_repeat hT (by { omega } : A ≤ (b + 2) + 2)
  have s1 := (by { omega } : b + 1 + 1 = b + 2) ▸ hT.small_next_ge_three (b + 1) (by { omega })
  have s2 := (by { omega } : b + 2 + 1 = b + 3) ▸ hT.small_next_ge_three (b + 2) (by { omega })
  have s3 := (by { omega } : b + 3 + 1 = b + 4) ▸ hT.small_next_ge_three (b + 3) (by { omega })
  omega
}

/-- Partitioning `[a + 1, a + L]` at `≤ K` zeros when zero-free subwindows have length `≤ W_max`. -/
lemma window_length_le_of_zero_free_cap (g : ℕ → ℕ) (W_max K : ℕ) :
    ∀ a L, winZeros g a L ≤ K →
      (∀ b W, a ≤ b → b + W ≤ a + L → (∀ k, 1 ≤ k → k ≤ W → g (b + k) ≠ 0) → W ≤ W_max) →
      L ≤ (K + 1) * W_max + K := by {
  induction K with
  | zero =>
    intro a L h0 hzf
    have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    exact le_trans (hzf a L le_rfl le_rfl (fun k hk1 hk2 hz => Finset.notMem_empty (a + k)
      (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hz⟩)))
      (by { omega })
  | succ K ih =>
    intro a L hK hzf
    dsimp only [winZeros] at ih hK
    let S := (Finset.Icc (a + 1) (a + L)).filter (g · = 0)
    rw [Nat.add_mul, one_mul]
    by_cases hne : S.Nonempty
    · let z := S.min' hne
      have hz_mem : z ∈ S := Finset.min'_mem S hne
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hz_mem).1 with ⟨hz1, hz2⟩
      have hw1 := hzf a (z - 1 - a) le_rfl (by { omega }) (fun k hk1 hk2 hk0 =>
        absurd (Finset.min'_le S (a + k) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hk0⟩)) (by { omega }))
      have hsub : (Finset.Icc (z + 1) (z + (a + L - z))).filter (g · = 0) ⊆ S.erase z :=
        Finset.subset_erase.mpr ⟨Finset.filter_subset_filter _ (Finset.Icc_subset_Icc
          (by { omega }) (by { omega })), fun hz' =>
          absurd (Finset.mem_Icc.mp (Finset.mem_filter.mp hz').1).1 (by { omega })⟩
      have ⟨hc1, hc2⟩ := And.intro (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hz_mem)
      have hw2 := ih z (a + L - z) (by {
        change S.card ≤ K + 1 at hK
        omega }) (fun b W hb hbW => hzf b W (by { omega }) (by { omega }))
      omega
    · exact le_trans (ih a L ((Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hne)).symm ▸ Nat.zero_le K) hzf) (by { omega })
}

/-- **Explicit `prefixMaxFn` Escalation Ladder (`≥ 3, ≥ 4, ≥ 5, ≥ 6`)** on `[a, a + L)`. -/
theorem postCut_prefixMaxFn_explicit_lower_bounds {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    (1 ≤ L → 3 ≤ prefixMaxFn g (a + L)) ∧ (4 ≤ L → 4 ≤ prefixMaxFn g (a + L)) ∧
      (5 ≤ L → ∃ n ∈ Finset.Icc (a + 1) (a + L), 4 ≤ g n) ∧
      (33 ≤ L → 5 ≤ prefixMaxFn g (a + L)) ∧ (52 ≤ L → 6 ≤ prefixMaxFn g (a + L)) := by {
  have ⟨h_cut, hpm⟩ := And.intro hT.cut_le (le_prefixMaxFn_and_mono g)
  rcases postCut_zeros_le_prefixMaxFn_sub_two hT a L ha with ⟨hZ, _, hM3_fn⟩
  have hpref (H i : ℕ) (hM : prefixMaxFn g (a + L) ≤ H) (hi : i ≤ a + L) : g i ≤ H :=
    le_trans (le_trans (hpm.1 i) (hpm.2 i (a + L) hi)) hM
  have hzf_pair (b W : ℕ) (hb : a ≤ b) (hzf : ∀ k, 1 ≤ k → k ≤ W → g (b + k) ≠ 0) :=
    (Road09.zero_free_window_max_length_bounds g M_0 b W hT.rec_from (by { omega })
      (fun j hj1 _ => hT.no_two j (by { omega }))
      (fun j hj1 _ => hT.no_one_stutter j (by { omega })) hzf).2.2
  refine ⟨hM3_fn, fun hL4 => ?_, fun hL5 => ?_, fun hL33 => ?_, fun hL52 => ?_⟩
  · rcases postCut_exists_ge_four_in_five_block hT ha with ⟨n, hn, hn4⟩
    exact le_trans hn4 (le_trans (hpm.1 n) (hpm.2 n (a + L)
      (le_trans (Finset.mem_Icc.mp hn).2 (by { omega }))))
  · rcases postCut_exists_ge_four_in_five_block hT (by { omega } : A ≤ a + 1) with ⟨n, hn, hn4⟩
    rcases Finset.mem_Icc.mp hn with ⟨hi1, hi2⟩
    exact ⟨n, Finset.mem_Icc.mpr ⟨hi1, by { omega }⟩, hn4⟩
  · by_contra hlt5
    exact absurd (window_length_le_of_zero_free_cap g 10 2 a L (by { omega }) (fun b W hb _ hzf =>
      (hzf_pair b W hb hzf).1 (fun i hi => hpref 4 i (by { omega }) (by { omega })))) (by { omega })
  · by_contra hlt6
    exact absurd (window_length_le_of_zero_free_cap g 12 3 a L (by { omega }) (fun b W hb _ hzf =>
      (hzf_pair b W hb hzf).2 (fun i hi => hpref 5 i (by { omega }) (by { omega })))) (by { omega })
}

/-- **Concrete `vanEckPrefixMax` & `2`-Free Window Tradeoffs for `vanEckNthTerm`**. -/
theorem no_twos_vanEck_prefixMax_window_tradeoffs (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 + 1 ≤ a) :
    ∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ≤
        (L - winZeros vanEckNthTerm a L) * vanEckPrefixMax (a + L) ∧
      3 * L ≤ (L - winZeros vanEckNthTerm a L) * vanEckPrefixMax (a + L) + 3 ∧
      winZeros vanEckNthTerm a L ≤ vanEckPrefixMax (a + L) - 2 ∧
      (5 ≤ L → ∃ n ∈ Finset.Icc (a + 1) (a + L), 4 ≤ vanEckNthTerm n) := by {
  have hT := vanEck_postCutTwoFree N_0 h_no_twos
  rw [← prefixMaxFn_vanEckNthTerm_eq]
  exact ⟨(window_sum_succ_le_nonzeros_mul_prefixMaxFn vanEckNthTerm a L).2.2,
    (postCut_sharp_three_mul_le_nonzeros_prefixMaxFn hT a L ha).1,
    (postCut_zeros_le_prefixMaxFn_sub_two hT a L ha).1,
    (postCut_prefixMaxFn_explicit_lower_bounds hT a L ha).2.2.1⟩
}

/-- **Bridge (`vanEckPrefixMax` Nonzero-Product Deficit → `InfiniteTwos`)**. -/
theorem infinite_twos_of_prefixMax_nonzeros_deficit
    (h_deficit : ∀ N_0, ∃ a ≥ max N_0 3 + 1, ∃ L,
      (L - winZeros vanEckNthTerm a L) * vanEckPrefixMax (a + L) + 3 < 3 * L) :
    InfiniteTwos := by {
  intro N_0
  by_contra h_none
  push Not at h_none
  rcases h_deficit N_0 with ⟨a, ha, L, hlt⟩
  exact absurd (no_twos_vanEck_prefixMax_window_tradeoffs N_0 a L h_none ha).2.1 (by { omega })
}
end R08Sub09
