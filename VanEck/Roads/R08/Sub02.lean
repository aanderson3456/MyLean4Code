/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 08.02: Iterated Stabilization Tower (`stabTower`) & Two-Epoch Non-Crossing Theorem
-/
import Roads.Road08_DormancyAndGrowthJump

namespace R08Sub02

/-- Universal existence of a strict stabilization horizon `N_stab > A` for any sequence `g`. -/
lemma exists_strict_preAnchor_stab (g : ℕ → ℕ) (A : ℕ) :
    ∃ N_stab, A < N_stab ∧
      ∀ N ≥ N_stab, fromPreAnchorIdx g A N = fromPreAnchorIdx g A N_stab := by {
  rcases exists_preAnchor_stabilization_horizon g A with ⟨N_0, _, h_stab0, _⟩
  refine ⟨max N_0 (A + 1), lt_of_lt_of_le (Nat.lt_succ_self A) (le_max_right N_0 (A + 1)), ?_⟩
  exact fun N hN =>
    (h_stab0 N (le_trans (le_max_left _ _) hN)).trans (h_stab0 _ (le_max_left _ _)).symm
}

/-- Minimal strict stabilization horizon `stabStep g A > A` of `fromPreAnchorIdx g A ·`. -/
noncomputable def stabStep (g : ℕ → ℕ) (A : ℕ) : ℕ :=
  by { classical exact Nat.find (exists_strict_preAnchor_stab g A) }

/-- Iterated Stabilization Tower `stabTower g M_0 k`, starting at `M_0` and iterating `stabStep`. -/
noncomputable def stabTower (g : ℕ → ℕ) (M_0 : ℕ) : ℕ → ℕ
  | 0 => M_0
  | k + 1 => stabStep g (stabTower g M_0 k)

/-- Specification of `stabStep`: strict progress, stabilization, extinction, and cut barrier. -/
theorem stabStep_spec_and_barrier (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    A < stabStep g A ∧
      (∀ N ≥ stabStep g A, fromPreAnchorIdx g A N = fromPreAnchorIdx g A (stabStep g A)) ∧
      (∀ p ∈ fromLastIdx g 0 A \ fromPreAnchorIdx g A (stabStep g A), ∀ m ≥ A, g m ≠ g p) ∧
      (∀ m ≥ stabStep g A, (0 < g (m + 1) → A ≤ m - g (m + 1)) ∧ g (m + 1) ≤ m - A) := by {
  classical
  have hsp : A < stabStep g A ∧
      ∀ N ≥ stabStep g A, fromPreAnchorIdx g A N = fromPreAnchorIdx g A (stabStep g A) :=
    Nat.find_spec (exists_strict_preAnchor_stab g A)
  refine ⟨hsp.1, hsp.2, ?_, fun m hm => isVanEckFrom_no_cross_cut_after_stab g M_0 A
    (stabStep g A) m h_rec hA (Nat.le_of_lt hsp.1) hsp.2 hm⟩
  rcases exists_preAnchor_stabilization_horizon g A with ⟨N_0, _, h_stab0, h_ext0⟩
  rw [(hsp.2 (max (stabStep g A) N_0) (le_max_left _ _)).symm.trans
    (h_stab0 (max (stabStep g A) N_0) (le_max_right _ _))]
  exact h_ext0
}

/-- Strict Pre-Anchor Stabilization Cutoff (`N_stab > A`) blocking return links `< A`. -/
theorem exists_preAnchor_stabilization_cutoff (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∃ N_stab > A,
      (∀ N ≥ N_stab, fromPreAnchorIdx g A N = fromPreAnchorIdx g A N_stab) ∧
      (∀ p ∈ fromLastIdx g 0 A \ fromPreAnchorIdx g A N_stab, ∀ m ≥ A, g m ≠ g p) ∧
      (∀ m ≥ N_stab, (0 < g (m + 1) → A ≤ m - g (m + 1)) ∧ g (m + 1) ≤ m - A) := by {
  exact ⟨stabStep g A, stabStep_spec_and_barrier g M_0 A h_rec hA⟩
}

/-- Strict monotonicity, `k + M_0 ≤ stabTower g M_0 k`, and single-epoch barrier of `stabTower`. -/
theorem stabTower_strictMono_and_bounds (g : ℕ → ℕ) (M_0 : ℕ) :
    (∀ k, stabTower g M_0 k < stabTower g M_0 (k + 1)) ∧
      StrictMono (stabTower g M_0) ∧
      (∀ k, k + M_0 ≤ stabTower g M_0 k) ∧
      (IsVanEckFrom g M_0 → ∀ k m, stabTower g M_0 (k + 1) ≤ m →
        (0 < g (m + 1) → stabTower g M_0 k ≤ m - g (m + 1)) ∧
          g (m + 1) ≤ m - stabTower g M_0 k) := by {
  have hstep : ∀ k, stabTower g M_0 k < stabTower g M_0 (k + 1) := fun k => by {
    classical
    exact (Nat.find_spec (exists_strict_preAnchor_stab g (stabTower g M_0 k))).1
  }
  have hfloor : ∀ k, k + M_0 ≤ stabTower g M_0 k := fun k => by {
    induction k with
    | zero => simp [stabTower]
    | succ k ih => exact Nat.succ_add k M_0 ▸ Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep k))
  }
  refine ⟨hstep, strictMono_nat_of_lt_succ hstep, hfloor, fun h_rec k m hm => ?_⟩
  exact (stabStep_spec_and_barrier g M_0 (stabTower g M_0 k) h_rec
    (le_trans (Nat.le_add_left M_0 k) (hfloor k))).2.2.2 m hm
}

/-- **Epoch Independence (Two-Epoch Non-Crossing Theorem)**: every pre-anchor of
`stabTower g M_0 (k + 1)` lies strictly in `[stabTower g M_0 k, stabTower g M_0 (k + 1))`. -/
theorem stabTower_epoch_independence (g : ℕ → ℕ) (M_0 k N : ℕ) (h_rec : IsVanEckFrom g M_0) :
    fromPreAnchorIdx g (stabTower g M_0 (k + 1)) N ⊆
        fromLastIdx g (stabTower g M_0 k) (stabTower g M_0 (k + 1)) ∧
      (∀ p ∈ fromPreAnchorIdx g (stabTower g M_0 (k + 1)) N,
        stabTower g M_0 k ≤ p ∧ p < stabTower g M_0 (k + 1)) ∧
      (fromPreAnchorIdx g (stabTower g M_0 (k + 1)) N).card ≤
        ((Finset.Ico (stabTower g M_0 k) (stabTower g M_0 (k + 1))).image g).card ∧
      (fromPreAnchorIdx g (stabTower g M_0 (k + 1)) N).card ≤
        stabTower g M_0 (k + 1) - stabTower g M_0 k := by {
  have htb := stabTower_strictMono_and_bounds g M_0
  have hM1 : M_0 ≤ stabTower g M_0 (k + 1) := le_trans (Nat.le_add_left M_0 (k + 1)) (htb.2.2.1 _)
  have hloc : ∀ p ∈ fromPreAnchorIdx g (stabTower g M_0 (k + 1)) N,
      stabTower g M_0 k ≤ p ∧ p < stabTower g M_0 (k + 1) := fun p hp => by {
    rcases isVanEckFrom_backPtr_surj g M_0 (stabTower g M_0 (k + 1)) N p h_rec hM1
      (Finset.mem_union_right _ hp) with ⟨m, hm, hm_eq⟩
    have hmf := Finset.mem_filter.mp hm
    exact ⟨hm_eq ▸ (htb.2.2.2 h_rec k m (Finset.mem_Ico.mp hmf.1).1).1 hmf.2,
      Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩
  }
  have hsub : fromPreAnchorIdx g (stabTower g M_0 (k + 1)) N ⊆
      fromLastIdx g (stabTower g M_0 k) (stabTower g M_0 (k + 1)) := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (hloc p hp), (Finset.mem_filter.mp hp).2.1⟩
  have hc1 := fromLastIdx_card_eq_image_card g (stabTower g M_0 k) (stabTower g M_0 (k + 1)) ▸
    Finset.card_le_card hsub
  exact ⟨hsub, hloc, hc1, le_trans hc1 (le_trans Finset.card_image_le (by { rw [Nat.card_Ico] }))⟩
}

/-- **Epoch-Skipping Forever-Death**: any value seen before `stabTower g M_0 k` and absent from
`[stabTower g M_0 k, stabTower g M_0 (k + 1))` never recurs at or after `stabTower g M_0 k`. -/
theorem stabTower_epoch_absence_forever_death (g : ℕ → ℕ) (M_0 k v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_seen : ∃ i < stabTower g M_0 k, g i = v)
    (h_abs : ∀ j, stabTower g M_0 k ≤ j → j < stabTower g M_0 (k + 1) → g j ≠ v) :
    ∀ m ≥ stabTower g M_0 k, g m ≠ v := by {
  intro m hm h_eq
  by_cases hm1 : m < stabTower g M_0 (k + 1)
  · exact h_abs m hm hm1 h_eq
  · classical
    rcases h_seen with ⟨i0, hi0, hi0_eq⟩
    let S := (Finset.range (stabTower g M_0 k)).filter (fun i => g i = v)
    have hSne : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hi0_eq⟩⟩
    have hpf := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hp_lt0 : S.max' hSne < stabTower g M_0 k := Finset.mem_range.mp hpf.1
    have hp_pre : S.max' hSne ∈ fromPreAnchorIdx g (stabTower g M_0 (k + 1)) (m + 1) := by {
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_trans hp_lt0 ((stabTower_strictMono_and_bounds g M_0).1 k)), fun q hq => ?_,
        ⟨m, Finset.mem_Ico.mpr ⟨by { omega }, Nat.lt_succ_self m⟩, h_eq.trans hpf.2.symm⟩⟩
      rw [hpf.2]
      by_cases hq0 : q < stabTower g M_0 k
      · exact fun hqv => absurd (Finset.le_max' S q
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq0, hqv⟩))
          (Nat.not_le.mpr (Finset.mem_Ioo.mp hq).1)
      · exact h_abs q (by { omega }) (Finset.mem_Ioo.mp hq).2
    }
    exact absurd ((stabTower_epoch_independence g M_0 k (m + 1) h_rec).2.1 _ hp_pre).1
      (Nat.not_le.mpr hp_lt0)
}

/-- Boundary Trigger Lemma: nonempty `fromPreAnchorIdx g A (stabStep g A)` wakes its final anchor
at `stabStep g A - 1`, forcing `stabStep g A - A ≤ g (stabStep g A)`. -/
lemma stabStep_trigger (g : ℕ → ℕ) (M_0 A : ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hne : (fromPreAnchorIdx g A (stabStep g A)).Nonempty) :
    stabStep g A - A ≤ g (stabStep g A) ∧
      (stabStep g A - 1) - g (stabStep g A) ∈ fromPreAnchorIdx g A (stabStep g A) := by {
  classical
  have hsp := stabStep_spec_and_barrier g M_0 A h_rec hA
  have hex : ∃ p ∈ fromPreAnchorIdx g A (stabStep g A),
      p ∉ fromPreAnchorIdx g A (stabStep g A - 1) := by {
    by_contra hall
    push Not at hall
    have heq := Finset.Subset.antisymm (fromPreAnchorIdx_mono g A (by { omega })) hall
    by_cases hS1 : stabStep g A = A + 1
    · rcases hne with ⟨p, hp⟩
      rw [← heq, hS1, Nat.add_sub_cancel] at hp
      rcases (Finset.mem_filter.mp hp).2.2 with ⟨q, hq, _⟩
      exact absurd (Finset.mem_Ico.mp hq).2 (Nat.not_lt.mpr (Finset.mem_Ico.mp hq).1)
    · refine Nat.find_min (exists_strict_preAnchor_stab g A)
        (by { omega } : stabStep g A - 1 < stabStep g A) ⟨by { omega }, fun N hN => ?_⟩
      by_cases hNS : N = stabStep g A - 1
      · rw [hNS]
      · exact (hsp.2.1 N (by { omega })).trans heq.symm
  }
  rcases hex with ⟨p, hpS, hp_not⟩
  have hpf := Finset.mem_filter.mp hpS
  have hp_lt : p < A := Finset.mem_range.mp hpf.1
  rcases isVanEckFrom_backPtr_surj g M_0 A (stabStep g A) p h_rec hA
    (Finset.mem_union_right _ hpS) with ⟨m, hm, hm_eq⟩
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp hmf.1
  have hl := hm_eq ▸ isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) hmf.2
  have hm_last : m = stabStep g A - 1 := by {
    by_contra hne_m
    exact hp_not (Finset.mem_filter.mpr
      ⟨hpf.1, hpf.2.1, ⟨m, Finset.mem_Ico.mpr ⟨hmi.1, by { omega }⟩, hl.2.1.symm⟩⟩)
  }
  rw [hm_last, (by { omega } : stabStep g A - 1 + 1 = stabStep g A)] at hm_eq hl
  exact ⟨by { omega }, hm_eq.symm ▸ hpS⟩
}

/-- **Two-Epoch Value Sandwich**: nonempty `fromPreAnchorIdx` across `stabTower (k + 1)` bounds
`g (stabTower (k + 2))` between `stabTower (k + 2) - stabTower (k + 1)` and
`stabTower (k + 2) - 1 - stabTower k`. -/
theorem stabTower_boundary_sandwich (g : ℕ → ℕ) (M_0 k : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hne : (fromPreAnchorIdx g (stabTower g M_0 (k + 1)) (stabTower g M_0 (k + 2))).Nonempty) :
    stabTower g M_0 (k + 2) - stabTower g M_0 (k + 1) ≤ g (stabTower g M_0 (k + 2)) ∧
      g (stabTower g M_0 (k + 2)) ≤ stabTower g M_0 (k + 2) - 1 - stabTower g M_0 k := by {
  have htb := stabTower_strictMono_and_bounds g M_0
  have hM1 : M_0 ≤ stabTower g M_0 (k + 1) := le_trans (Nat.le_add_left M_0 (k + 1)) (htb.2.2.1 _)
  have ht := stabStep_trigger g M_0 (stabTower g M_0 (k + 1)) h_rec hM1 hne
  change stabTower g M_0 (k + 2) - stabTower g M_0 (k + 1) ≤ g (stabTower g M_0 (k + 2)) ∧
    (stabTower g M_0 (k + 2) - 1) - g (stabTower g M_0 (k + 2)) ∈
      fromPreAnchorIdx g (stabTower g M_0 (k + 1)) (stabTower g M_0 (k + 2)) at ht
  have hep := (stabTower_epoch_independence g M_0 k (stabTower g M_0 (k + 2)) h_rec).2.1 _ ht.2
  have hlt12 : stabTower g M_0 (k + 1) < stabTower g M_0 (k + 2) := htb.1 (k + 1)
  have hle_m := (by { omega } : stabTower g M_0 (k + 2) - 1 + 1 = stabTower g M_0 (k + 2)) ▸
    isVanEckFrom_succ_le g M_0 (stabTower g M_0 (k + 2) - 1) h_rec (by { omega })
  exact ⟨ht.1, by { omega }⟩
}

/-- Seen `0` before `A` in unbounded `IsVanEckFrom` forces a zero in `[A, stabStep g A)`. -/
lemma zero_in_stabStep_of_seen_zero (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_unb : ∀ B, ∃ j, B < g j) (h_z0 : ∃ i < A, g i = 0) :
    (∃ z ∈ Finset.Ico A (stabStep g A), g z = 0) ∧
      (fromPreAnchorIdx g A (stabStep g A)).Nonempty := by {
  classical
  rcases h_z0 with ⟨i0, hi0, hi0_eq⟩
  let S0 := (Finset.range A).filter (fun i => g i = 0)
  have hSne : S0.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hi0_eq⟩⟩
  have hpf := Finset.mem_filter.mp (Finset.max'_mem S0 hSne)
  rcases isVanEckFrom_infinite_zeros_of_unbounded g M_0 h_rec h_unb A with ⟨z1, hz1_gt, hz1_eq⟩
  have hex_z : ∃ z, A ≤ z ∧ g z = 0 := ⟨z1, Nat.le_of_lt hz1_gt, hz1_eq⟩
  have hz_sp := Nat.find_spec hex_z
  have hp_in : S0.max' hSne ∈ fromPreAnchorIdx g A (Nat.find hex_z + 1) := Finset.mem_filter.mpr
    ⟨hpf.1, fun q hq hq0 => absurd (Finset.le_max' S0 q (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_Ioo.mp hq).2, hq0.trans hpf.2⟩))
      (Nat.not_le.mpr (Finset.mem_Ioo.mp hq).1),
    ⟨Nat.find hex_z, Finset.mem_Ico.mpr ⟨hz_sp.1, Nat.lt_succ_self _⟩, hz_sp.2.trans hpf.2.symm⟩⟩
  have hsp : A < stabStep g A ∧
      ∀ N ≥ stabStep g A, fromPreAnchorIdx g A N = fromPreAnchorIdx g A (stabStep g A) :=
    Nat.find_spec (exists_strict_preAnchor_stab g A)
  have hz_lt : Nat.find hex_z < stabStep g A := Nat.lt_of_not_ge (fun hge => by {
    have hp_stab := hsp.2 (Nat.find hex_z + 1) (by { omega }) ▸ hp_in
    rcases (Finset.mem_filter.mp hp_stab).2.2 with ⟨q, hq, hq_eq⟩
    exact Nat.find_min hex_z (lt_of_lt_of_le (Finset.mem_Ico.mp hq).2 hge)
      ⟨(Finset.mem_Ico.mp hq).1, hq_eq.trans hpf.2⟩
  })
  exact ⟨⟨Nat.find hex_z, Finset.mem_Ico.mpr ⟨hz_sp.1, hz_lt⟩, hz_sp.2⟩,
    ⟨S0.max' hSne, fromPreAnchorIdx_mono g A (by { omega }) hp_in⟩⟩
}

/-- **Unbounded Tower Growth & Zero-Per-Epoch Theorem**: for unbounded `IsVanEckFrom g M_0`, epoch
spans and `g (stabTower k)` are unbounded, and `g 0 = 0` forces a zero in every tower epoch. -/
theorem unbounded_stabTower_epochs_and_boundaries (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_unb : ∀ B, ∃ j, B < g j) :
    (g 0 = 0 → ∀ k, ∃ z ∈ Finset.Ico (stabTower g M_0 k) (stabTower g M_0 (k + 1)), g z = 0) ∧
      (∀ B, ∃ k, B < stabTower g M_0 (k + 1) - stabTower g M_0 k) ∧
      (∀ B, ∃ k, B < g (stabTower g M_0 k)) := by {
  have htb := stabTower_strictMono_and_bounds g M_0
  have hz_ep : g 0 = 0 →
      ∀ k, ∃ z ∈ Finset.Ico (stabTower g M_0 k) (stabTower g M_0 (k + 1)), g z = 0 := fun hg0 k =>
    if hpos : 0 < stabTower g M_0 k then
      (zero_in_stabStep_of_seen_zero g M_0 (stabTower g M_0 k) h_rec h_unb ⟨0, hpos, hg0⟩).1
    else ⟨0, Finset.mem_Ico.mpr ⟨by { omega }, (by { omega } : stabTower g M_0 k = 0) ▸ htb.1 k⟩,
      hg0⟩
  have hbig : ∀ B, ∃ k, (∃ z0 < stabTower g M_0 k, g z0 = 0) ∧
      B < stabTower g M_0 (k + 1) - stabTower g M_0 k := fun B => by {
    classical
    rcases isVanEckFrom_infinite_zeros_of_unbounded g M_0 h_rec h_unb 0 with ⟨z0, _, hz0⟩
    rcases h_unb (max (prefixMaxFn g (stabTower g M_0 (z0 + 2))) (2 * B)) with ⟨n, hn_gt⟩
    have hn_T : stabTower g M_0 (z0 + 2) < n := Nat.lt_of_not_ge (fun hle => not_lt_of_ge
      (le_trans ((le_prefixMaxFn_and_mono g).1 n) ((le_prefixMaxFn_and_mono g).2 n _ hle))
      (lt_of_le_of_lt (le_max_left _ (2 * B)) hn_gt))
    have hex_m : ∃ m, n ≤ stabTower g M_0 m := ⟨n, le_trans (Nat.le_add_right n M_0) (htb.2.2.1 n)⟩
    let m := Nat.find hex_m
    have hm_le : n ≤ stabTower g M_0 m := Nat.find_spec hex_m
    have hK_lt : z0 + 2 < m := htb.2.1.lt_iff_lt.mp (lt_of_lt_of_le hn_T hm_le)
    have hm1_lt := Nat.lt_of_not_ge (Nat.find_min hex_m (by { omega } : m - 1 < m))
    have hm_ge : stabTower g M_0 (m - 2 + 1) ≤ n - 1 :=
      (congrArg (stabTower g M_0) (by { omega } : m - 2 + 1 = m - 1)).trans_le (by { omega })
    have hbar := (by { omega } : n - 1 + 1 = n) ▸ (htb.2.2.2 h_rec (m - 2) (n - 1) hm_ge).2
    have h2B : 2 * B < g n := lt_of_le_of_lt (le_max_right _ (2 * B)) hn_gt
    have hle2 := htb.2.1.monotone (by { omega } : m - 2 ≤ m - 1)
    rcases (by { omega } : B < stabTower g M_0 m - stabTower g M_0 (m - 1) ∨
        B < stabTower g M_0 (m - 1) - stabTower g M_0 (m - 2)) with h1 | h2
    · exact ⟨m - 1, ⟨z0, lt_of_lt_of_le (by { omega }) (htb.2.2.1 (m - 1)), hz0⟩,
        (congrArg (stabTower g M_0) (by { omega } : (m - 1) + 1 = m)).symm ▸ h1⟩
    · exact ⟨m - 2, ⟨z0, lt_of_lt_of_le (by { omega }) (htb.2.2.1 (m - 2)), hz0⟩,
        (congrArg (stabTower g M_0) (by { omega } : (m - 2) + 1 = m - 1)).symm ▸ h2⟩
  }
  refine ⟨hz_ep, fun B => ⟨(hbig B).choose, (hbig B).choose_spec.2⟩, fun B => ?_⟩
  rcases hbig B with ⟨k, hz0, hkB⟩
  have hne := (zero_in_stabStep_of_seen_zero g M_0 (stabTower g M_0 k) h_rec h_unb hz0).2
  exact ⟨k + 1, lt_of_lt_of_le hkB (stabStep_trigger g M_0 (stabTower g M_0 k) h_rec
    (le_trans (Nat.le_add_left M_0 k) (htb.2.2.1 k)) hne).1⟩
}

/-- **`[D5]` Equivalence with `stabStep` Ratio**: `HasLimSupRatioOne g` holds iff `stabStep g A / A`
is unbounded across cuts `A`. -/
theorem limsup_ratio_one_iff_unbounded_stabStep_ratio (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    HasLimSupRatioOne g ↔ ∀ N r, 1 ≤ r → ∃ A > N, r * A < stabStep g A := by {
  rw [isVanEckFrom_limsup_ratio_one_iff_unbounded_wakeup g M_0 h_rec]
  constructor
  · intro hw N r hr
    rcases hw N r hr with ⟨A, hAN, hAM, M, hMr, hss⟩
    refine ⟨A, hAN, Nat.lt_of_not_ge (fun hle => ?_)⟩
    have hsp := (stabStep_spec_and_barrier g M_0 A h_rec hAM).2.1
    exact ne_of_ssubset hss ((hsp (r * A) hle).trans (hsp M (by { omega })).symm)
  · intro hs N r hr
    classical
    rcases hs (max N M_0) (r + 1) (by { omega }) with ⟨A, hA_gt, hr_lt⟩
    have hAN : N < A := lt_of_le_of_lt (le_max_left N M_0) hA_gt
    have hAM : M_0 ≤ A := Nat.le_of_lt (lt_of_le_of_lt (le_max_right N M_0) hA_gt)
    have hA1 : 1 ≤ A := lt_of_le_of_lt (Nat.zero_le _) hA_gt
    have hAr : r * A + A < stabStep g A := (Nat.succ_mul r A) ▸ hr_lt
    have hAr_le : A ≤ r * A := Nat.le_mul_of_pos_left A hr
    have hsp := (stabStep_spec_and_barrier g M_0 A h_rec hAM).2.1
    have hne_prev : fromPreAnchorIdx g A (stabStep g A - 1) ≠
        fromPreAnchorIdx g A (stabStep g A) := fun heq => by {
      refine Nat.find_min (exists_strict_preAnchor_stab g A)
        (by { omega } : stabStep g A - 1 < stabStep g A) ⟨by { omega }, fun M hM => ?_⟩
      by_cases hMS : M = stabStep g A - 1
      · rw [hMS]
      · exact (hsp M (by { omega })).trans heq.symm
    }
    refine ⟨A, hAN, hAM, stabStep g A, by { omega },
      Finset.ssubset_iff_subset_ne.mpr ⟨fromPreAnchorIdx_mono g A (by { omega }), fun heq => ?_⟩⟩
    exact hne_prev (Finset.Subset.antisymm (fromPreAnchorIdx_mono g A (by { omega }))
      (heq ▸ fromPreAnchorIdx_mono g A (by { omega } : r * A ≤ stabStep g A - 1)))
}

/-- Exact criterion pinning `stabStep g A = N_0` upon full wakeup of `fromLastIdx g 0 A`. -/
lemma stabStep_eq_of_full_wakeup (g : ℕ → ℕ) (A N_0 : ℕ) (hlt : A < N_0)
    (h_full : fromPreAnchorIdx g A N_0 = fromLastIdx g 0 A)
    (h_min : N_0 = A + 1 ∨ fromPreAnchorIdx g A (N_0 - 1) ≠ fromLastIdx g 0 A) :
    stabStep g A = N_0 := by {
  classical
  have hle : stabStep g A ≤ N_0 := Nat.find_min' (exists_strict_preAnchor_stab g A) ⟨hlt,
    fun N hN => Finset.Subset.antisymm (h_full ▸ fromPreAnchorIdx_subset_lastIdx_zero g A N)
      (fromPreAnchorIdx_mono g A hN)⟩
  have hsp : A < stabStep g A ∧
      ∀ N ≥ stabStep g A, fromPreAnchorIdx g A N = fromPreAnchorIdx g A (stabStep g A) :=
    Nat.find_spec (exists_strict_preAnchor_stab g A)
  by_contra hne
  rcases h_min with rfl | h_not
  · omega
  · exact h_not (((hsp.2 (N_0 - 1) (by { omega })).trans (hsp.2 N_0 (by { omega })).symm).trans
      h_full)
}

/-- **Unconditional `vanEckNthTerm` Stabilization Tower & Epoch Independence Theorem**, together
with exact kernel-verified initial tower epochs `0, 1, 2, 4, 9`. -/
theorem vanEck_stabTower_epoch_independence_and_initial :
    (∀ k, stabTower vanEckNthTerm 0 k < stabTower vanEckNthTerm 0 (k + 1)) ∧
    (∀ k, k ≤ stabTower vanEckNthTerm 0 k) ∧
    (∀ k N, stabTower vanEckNthTerm 0 (k + 1) ≤ N →
      ∀ p ∈ fromPreAnchorIdx vanEckNthTerm (stabTower vanEckNthTerm 0 (k + 1)) N,
        stabTower vanEckNthTerm 0 k ≤ p ∧ p < stabTower vanEckNthTerm 0 (k + 1)) ∧
    (∀ k, ∃ z ∈ Finset.Ico (stabTower vanEckNthTerm 0 k) (stabTower vanEckNthTerm 0 (k + 1)),
      vanEckNthTerm z = 0) ∧
    (∀ B, ∃ k, B < vanEckNthTerm (stabTower vanEckNthTerm 0 k)) ∧
    (stabTower vanEckNthTerm 0 0 = 0 ∧ stabTower vanEckNthTerm 0 1 = 1 ∧
      stabTower vanEckNthTerm 0 2 = 2 ∧ stabTower vanEckNthTerm 0 3 = 4 ∧
      stabTower vanEckNthTerm 0 4 = 9) := by {
  have hrec := vanEckNthTerm_isVanEckFrom 0
  have htb := stabTower_strictMono_and_bounds vanEckNthTerm 0
  have hunb := unbounded_stabTower_epochs_and_boundaries vanEckNthTerm 0 hrec vanEck_unbounded
  have ht1 : stabTower vanEckNthTerm 0 1 = 1 :=
    stabStep_eq_of_full_wakeup vanEckNthTerm 0 1 (by { omega }) (by { decide }) (Or.inl rfl)
  have ht2 : stabTower vanEckNthTerm 0 2 = 2 := (congrArg (stabStep vanEckNthTerm) ht1).trans
    (stabStep_eq_of_full_wakeup vanEckNthTerm 1 2 (by { omega }) (by { decide }) (Or.inl rfl))
  have ht3 : stabTower vanEckNthTerm 0 3 = 4 := (congrArg (stabStep vanEckNthTerm) ht2).trans
    (stabStep_eq_of_full_wakeup vanEckNthTerm 2 4 (by { omega }) (by { decide })
      (Or.inr (by { decide })))
  have ht4 : stabTower vanEckNthTerm 0 4 = 9 := (congrArg (stabStep vanEckNthTerm) ht3).trans
    (stabStep_eq_of_full_wakeup vanEckNthTerm 4 9 (by { omega }) (by { decide })
      (Or.inr (by { decide })))
  refine ⟨htb.1, fun k => (Nat.add_zero k) ▸ htb.2.2.1 k,
    fun k N _ p hp => (stabTower_epoch_independence vanEckNthTerm 0 k N hrec).2.1 p hp,
    hunb.1 rfl, hunb.2.2, ⟨rfl, ht1, ht2, ht3, ht4⟩⟩
}

end R08Sub02
