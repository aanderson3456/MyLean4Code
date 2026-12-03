/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 10.09: Zero-Birth vs Zero-Gap Anti-Collision Law & Injectivity Dichotomy.
-/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R10Sub09

/-- **Zero-Birth vs Zero-Gap Collision Equivalence**: at consecutive zeros `z_prev < z` (`M_0 ≤ z`),
`g (z + 1) = z - z_prev`, `g (z + 2) ≠ 1`, and `g (z - 1) = z - z_prev ↔ g (z + 2) = 2`. -/
theorem consec_zero_birth_eq_gap_iff_step_two_eq_two (g : ℕ → ℕ) (M_0 z_prev z : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz_M : M_0 ≤ z) (h_lt : z_prev < z)
    (hzp : g z_prev = 0) (hz : g z = 0) (h_gap : ∀ k, z_prev < k → k < z → g k ≠ 0) :
    g (z + 1) = z - z_prev ∧ g (z + 2) ≠ 1 ∧ (g (z - 1) = z - z_prev ↔ g (z + 2) = 2) := by {
  have hgz1 : g (z + 1) = z - z_prev := isVanEckFrom_eq_gap_of_consec g M_0 z_prev z h_rec hz_M
    h_lt (hzp.trans hz.symm) (fun k hk1 hk2 => hz.symm ▸ h_gap k hk1 hk2)
  have ha2 : z + 1 + 1 = z + 2 := by { omega }
  have hne1 : g (z + 2) ≠ 1 := fun h1 => by {
    have hl := (isVanEckFrom_pos_link g M_0 (z + 1) h_rec (by { omega })
      (ha2.symm ▸ h1.symm ▸ Nat.one_pos)).2.1
    rw [ha2, h1, (by { omega } : z + 1 - 1 = z), hz, hgz1] at hl
    omega
  }
  refine ⟨hgz1, hne1, ⟨fun hbg => ?_, fun hz2 => ?_⟩⟩
  · have hc := isVanEckFrom_eq_gap_of_consec g M_0 (z - 1) (z + 1) h_rec (by { omega })
      (by { omega }) (hbg.trans hgz1.symm)
      (fun k hk1 hk2 => ((by { omega } : k = z) ▸ hz).trans_ne (hgz1.symm ▸ by { omega }))
    rw [ha2] at hc
    omega
  · have hl := (isVanEckFrom_pos_link g M_0 (z + 1) h_rec (by { omega })
      (ha2.symm ▸ hz2.symm ▸ by { decide })).2.1
    rw [ha2, hz2, (by { omega } : z + 1 - 2 = z - 1), hgz1] at hl
    exact hl
}

/-- **Three-Way Birth Trichotomy for `g (z + 2)`**: `= 0` iff `z - z_prev` is new at `z + 1`
(forcing `g (z + 3) = 2`), `= 2` iff `g (z - 1) = z - z_prev`, and `≥ 3` iff seen `< z - 1`. -/
theorem consec_zero_post_step_two_trichotomy (g : ℕ → ℕ) (M_0 z_prev z : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz_M : M_0 + 1 ≤ z) (h_lt : z_prev < z)
    (hzp : g z_prev = 0) (hz : g z = 0) (h_gap : ∀ k, z_prev < k → k < z → g k ≠ 0) :
    ((g (z + 2) = 0 ↔ ∀ i ≤ z, g i ≠ z - z_prev) ∧ (g (z + 2) = 0 → g (z + 3) = 2)) ∧
      (g (z + 2) = 2 ↔ g (z - 1) = z - z_prev) ∧
      (3 ≤ g (z + 2) ↔ ∃ i < z - 1, g i = z - z_prev) := by {
  have h1 := consec_zero_birth_eq_gap_iff_step_two_eq_two g M_0 z_prev z h_rec
    (by { omega }) h_lt hzp hz h_gap
  have h_bnew : ∀ i < z - 1, g i ≠ g (z - 1) := (isVanEckFrom_zero_iff_first_occ g M_0 (z - 1)
    h_rec (by { omega })).mp ((by { omega } : z - 1 + 1 = z).symm ▸ hz)
  have ha2 : z + 1 + 1 = z + 2 := by { omega }
  have hz2_zero : g (z + 2) = 0 ↔ ∀ i ≤ z, g i ≠ z - z_prev := by {
    rw [← ha2, isVanEckFrom_zero_iff_first_occ g M_0 (z + 1) h_rec (by { omega }), h1.1]
    exact ⟨fun h i hi => h i (by { omega }), fun h i hi => h i (by { omega })⟩
  }
  refine ⟨⟨hz2_zero, fun hz2 => ?_⟩, h1.2.2.symm, ⟨fun hge3 => ?_, fun ⟨i, hi_lt, hi_eq⟩ => ?_⟩⟩
  · have hc := isVanEckFrom_eq_gap_of_consec g M_0 z (z + 2) h_rec (by { omega }) (by { omega })
      (hz.trans hz2.symm)
      (fun k hk1 hk2 => ((by { omega } : k = z + 1) ▸ h1.1).trans_ne (hz2.symm ▸ by { omega }))
    rw [(by { omega } : z + 2 + 1 = z + 3)] at hc
    omega
  · have hl := isVanEckFrom_pos_link g M_0 (z + 1) h_rec (by { omega }) (ha2.symm ▸ by { omega })
    rw [ha2] at hl
    exact ⟨z + 1 - g (z + 2), by { omega }, hl.2.1.trans h1.1⟩
  · have hne0 : g (z + 2) ≠ 0 := fun hz2 => hz2_zero.mp hz2 i (by { omega }) hi_eq
    have hne2 : g (z + 2) ≠ 2 := fun hz2 => h_bnew i hi_lt (hi_eq.trans (h1.2.2.mpr hz2).symm)
    have hne1 := h1.2.1
    omega
}

/-- **Unconditional `vanEckNthTerm` Birth-vs-Gap Law, `(1, 3)` vs `(3, 5)` & `(17, 20)` Witnesses,
and `z ≥ 67` Small-Gap Cutoff (`9 ≤ z - lastZero (z - 1)`)**. -/
theorem vanEck_zero_birth_eq_gap_witnesses_and_cutoff :
    (∀ z, 1 ≤ z → vanEckNthTerm z = 0 →
      vanEckNthTerm (z + 1) = z - lastZero (z - 1) ∧ vanEckNthTerm (z + 2) ≠ 1 ∧
        (vanEckNthTerm (z - 1) = z - lastZero (z - 1) ↔ vanEckNthTerm (z + 2) = 2)) ∧
      (lastZero 2 = 1 ∧ vanEckNthTerm 3 = 0 ∧ vanEckNthTerm 2 = 1 ∧
        vanEckNthTerm 4 = 2 ∧ vanEckNthTerm 5 = 0 ∧ vanEckNthTerm 6 = 2) ∧
      (lastZero 4 = 3 ∧ vanEckNthTerm 5 = 0 ∧ vanEckNthTerm 4 = 2 ∧ vanEckNthTerm 6 = 2 ∧
        vanEckNthTerm 7 = 2 ∧ prefixMaxFn vanEckNthTerm 2 < 2 ∧ 2 ≤ prefixMaxFn vanEckNthTerm 5) ∧
      (lastZero 19 = 17 ∧ vanEckNthTerm 20 = 0 ∧ vanEckNthTerm 19 = 3 ∧
        vanEckNthTerm 21 = 3 ∧ vanEckNthTerm 22 = 2) ∧
      (∀ z, 67 ≤ z → vanEckNthTerm z = 0 → 9 ≤ vanEckNthTerm (z - 1) ∧
        (vanEckNthTerm (z - 1) = z - lastZero (z - 1) → 9 ≤ z - lastZero (z - 1))) := by {
  have h_u : ∀ z, 1 ≤ z → vanEckNthTerm z = 0 →
      vanEckNthTerm (z + 1) = z - lastZero (z - 1) ∧ vanEckNthTerm (z + 2) ≠ 1 ∧
        (vanEckNthTerm (z - 1) = z - lastZero (z - 1) ↔ vanEckNthTerm (z + 2) = 2) :=
    fun z hz1 hz0 => consec_zero_birth_eq_gap_iff_step_two_eq_two vanEckNthTerm 0 (lastZero (z - 1))
      z (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le z)
      (lt_of_le_of_lt (lastZero_le (z - 1)) (by { omega })) (vanEck_lastZero_is_zero (z - 1)) hz0
      (fun k hk1 hk2 => no_zero_after_lastZero (z - 1) k hk1 (by { omega }))
  have h19 := Road09.vanEck_eval_via_trie 19 3 (by { omega }) rfl
  have h20 := Road09.vanEck_eval_via_trie 20 0 (by { omega }) rfl
  have h21 := Road09.vanEck_eval_via_trie 21 3 (by { omega }) rfl
  have h22 := Road09.vanEck_eval_via_trie 22 2 (by { omega }) rfl
  have hlz19 : 20 - lastZero 19 = 3 := h21.symm.trans (h_u 20 (by { omega }) h20).1
  refine ⟨h_u, by { decide }, ⟨by { decide }, rfl, rfl, rfl, rfl, by { decide }, by { decide }⟩,
    ⟨by { omega }, h20, h19, h21, h22⟩, fun z hz67 hz0 => ?_⟩
  have h9 : 9 ≤ vanEckNthTerm (z - 1) := Nat.not_lt.mp (fun hlt =>
    Road09.vanEckNthTerm_post_small_births_le_eight (z - 1) (by { omega }) (by { omega })
      ((by { omega } : z - 1 + 1 = z).symm ▸ hz0))
  exact ⟨h9, fun heq => heq ▸ h9⟩
}

/-- **Zero-Birth vs Zero-Gap Anti-Collision & Pre-`z_prev` Ancestor Law**: when `g (z + 2) ≠ 2` and
`g (z + 3) ≠ 2` (`M_0 ≤ z_prev < z`), `g (z - 1) ≠ z - z_prev`, `3 ≤ g (z + 2)`, and the birth `b`
of `z - z_prev` satisfies `b < z_prev` (yielding an earlier zero `b + 1 ≤ z_prev` if `M_0 ≤ b`). -/
theorem two_free_zero_birth_ne_gap_and_pre_zprev_birth (g : ℕ → ℕ) (M_0 z_prev z : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hzp_M : M_0 ≤ z_prev) (h_lt : z_prev < z)
    (hzp : g z_prev = 0) (hz : g z = 0) (h_gap : ∀ k, z_prev < k → k < z → g k ≠ 0)
    (hne2_2 : g (z + 2) ≠ 2) (hne2_3 : g (z + 3) ≠ 2) :
    g (z - 1) ≠ z - z_prev ∧ 3 ≤ g (z + 2) ∧ 1 ≤ z_prev ∧
      z - z_prev ≤ prefixMaxFn g (z_prev - 1) ∧
      ∃ b < z_prev, g b = z - z_prev ∧ (∀ i < b, g i ≠ z - z_prev) ∧
        (b < M_0 ∨ (g (b + 1) = 0 ∧ b + 1 ≤ z_prev)) := by {
  classical
  have htri := consec_zero_post_step_two_trichotomy g M_0 z_prev z h_rec
    (by { omega }) h_lt hzp hz h_gap
  have hne_bg : g (z - 1) ≠ z - z_prev := fun h => hne2_2 (htri.2.1.mpr h)
  have hne0_2 : g (z + 2) ≠ 0 := fun hz2 => hne2_3 (htri.1.2 hz2)
  have hne1_2 := (consec_zero_birth_eq_gap_iff_step_two_eq_two g M_0 z_prev z h_rec
    (by { omega }) h_lt hzp hz h_gap).2.1
  have hge3 : 3 ≤ g (z + 2) := by { omega }
  rcases htri.2.2.mp hge3 with ⟨i0, hi0_lt, hi0_eq⟩
  have hex : ∃ i, g i = z - z_prev := ⟨i0, hi0_eq⟩
  let b := Nat.find hex
  have hb_eq : g b = z - z_prev := Nat.find_spec hex
  have hb_min : ∀ i < b, g i ≠ z - z_prev := fun i hi => Nat.find_min hex hi
  have hb_lt_z1 : b < z - 1 := lt_of_le_of_lt (Nat.find_min' hex hi0_eq) hi0_lt
  have hb_lt_zp : b < z_prev := Nat.not_le.mp (fun hb_ge => by {
    rcases eq_or_lt_of_le hb_ge with heq | hb_gt
    · rw [← heq, hzp] at hb_eq
      omega
    · exact h_gap (b + 1) (by { omega }) (by { omega }) ((isVanEckFrom_zero_iff_first_occ g M_0 b
        h_rec (by { omega })).mpr (fun i hi => hb_eq.symm ▸ hb_min i hi))
  })
  have hpm := le_prefixMaxFn_and_mono g
  refine ⟨hne_bg, hge3, by { omega }, hb_eq ▸ le_trans (hpm.1 b) (hpm.2 b (z_prev - 1)
    (by { omega })), b, hb_lt_zp, hb_eq, hb_min, ?_⟩
  by_cases hbM : b < M_0
  · exact Or.inl hbM
  · exact Or.inr ⟨(isVanEckFrom_zero_iff_first_occ g M_0 b h_rec (by { omega })).mpr
      (fun i hi => hb_eq.symm ▸ hb_min i hi), by { omega }⟩
}

/-- **Tail-Level `2`-Free Anti-Collision Law & Sharpened Bridges to `InfiniteTwos`**. -/
theorem two_free_tail_anti_collision_and_twos_bridges :
    (∀ (g : ℕ → ℕ) (M_0 z_prev z : ℕ), IsVanEckFrom g M_0 → (∀ m > M_0, g m ≠ 2) →
      M_0 ≤ z_prev → z_prev < z → g z_prev = 0 → g z = 0 → (∀ k, z_prev < k → k < z → g k ≠ 0) →
      g (z - 1) ≠ z - z_prev ∧ 3 ≤ g (z + 2) ∧ z - z_prev ≤ prefixMaxFn g (z_prev - 1) ∧
        ∃ b < z - 1, b < z_prev ∧ g b = z - z_prev ∧ ∀ i < b, g i ≠ z - z_prev) ∧
      ((∀ N, ∃ z > N, 1 ≤ z ∧ vanEckNthTerm z = 0 ∧
        vanEckNthTerm (z - 1) = z - lastZero (z - 1)) → InfiniteTwos) ∧
      ((∀ N, ∃ z_prev z, N < z_prev ∧ z_prev < z ∧ vanEckNthTerm z_prev = 0 ∧
        vanEckNthTerm z = 0 ∧ (∀ k, z_prev < k → k < z → vanEckNthTerm k ≠ 0) ∧
        prefixMaxFn vanEckNthTerm (z_prev - 1) < z - z_prev) → InfiniteTwos) := by {
  refine ⟨fun g M_0 zp z h_rec h_no2 hzpM hlt hzp hz hgap => ?_, fun h_hit N => ?_,
    fun h_rg N => ?_⟩
  · rcases two_free_zero_birth_ne_gap_and_pre_zprev_birth g M_0 zp z h_rec hzpM hlt hzp hz hgap
      (h_no2 (z + 2) (by { omega })) (h_no2 (z + 3) (by { omega })) with
      ⟨hne, hge3, _, hpm, b, hbzp, hbeq, hbmin, _⟩
    exact ⟨hne, hge3, hpm, b, by { omega }, hbzp, hbeq, hbmin⟩
  · rcases h_hit N with ⟨z, hz_gt, hz1, hz0, heq⟩
    exact ⟨z + 2, by { omega },
      (vanEck_zero_birth_eq_gap_witnesses_and_cutoff.1 z hz1 hz0).2.2.mp heq⟩
  · by_contra h_not
    push Not at h_not
    rcases h_rg N with ⟨zp, z, hzp_gt, hlt, hzp, hz, hgap, hgt⟩
    have hb := (two_free_zero_birth_ne_gap_and_pre_zprev_birth vanEckNthTerm N zp z
      (vanEckNthTerm_isVanEckFrom N) (by { omega }) hlt hzp hz hgap
      (h_not (z + 2) (by { omega })) (h_not (z + 3) (by { omega }))).2.2.2.1
    omega
}

/-- **Global Injectivity & Exact Image of `z ↦ g (z - 1)`** (bijecting onto `Set.range`). -/
theorem zero_birth_map_injOn_and_vanEck_bijOn_range :
    (∀ (g : ℕ → ℕ) (M_0 : ℕ), IsVanEckFrom g M_0 →
      Set.InjOn (fun z => g (z - 1)) {z : ℕ | M_0 + 1 ≤ z ∧ g z = 0} ∧
        (fun z => g (z - 1)) '' {z : ℕ | M_0 + 1 ≤ z ∧ g z = 0} =
          {v : ℕ | (∃ m ≥ M_0, g m = v) ∧ ∀ i < M_0, g i ≠ v}) ∧
      Set.BijOn (fun z => vanEckNthTerm (z - 1))
        {z : ℕ | 1 ≤ z ∧ vanEckNthTerm z = 0} (Set.range vanEckNthTerm) := by {
  have h_gen : ∀ (g : ℕ → ℕ) (M_0 : ℕ), IsVanEckFrom g M_0 →
      Set.InjOn (fun z => g (z - 1)) {z : ℕ | M_0 + 1 ≤ z ∧ g z = 0} ∧
        (fun z => g (z - 1)) '' {z : ℕ | M_0 + 1 ≤ z ∧ g z = 0} =
          {v : ℕ | (∃ m ≥ M_0, g m = v) ∧ ∀ i < M_0, g i ≠ v} := fun g M_0 h_rec => by {
    classical
    have h_lt : ∀ x y, M_0 + 1 ≤ x → M_0 + 1 ≤ y → g y = 0 → x < y → g (x - 1) ≠ g (y - 1) :=
      fun x y _ hy hy0 hxy => (isVanEckFrom_zero_iff_first_occ g M_0 (y - 1) h_rec
        (by { omega })).mp ((by { omega } : y - 1 + 1 = y).symm ▸ hy0) (x - 1) (by { omega })
    refine ⟨fun z_1 hz1 z_2 hz2 heq => ?_, Set.ext (fun v => ⟨?_, ?_⟩)⟩
    · rcases lt_trichotomy z_1 z_2 with h | rfl | h
      · exact False.elim (h_lt z_1 z_2 hz1.1 hz2.1 hz2.2 h heq)
      · rfl
      · exact False.elim (h_lt z_2 z_1 hz2.1 hz1.1 hz1.2 h heq.symm)
    · rintro ⟨z, ⟨hzM, hz0⟩, rfl⟩
      exact ⟨⟨z - 1, by { omega }, rfl⟩, fun i hi => (isVanEckFrom_zero_iff_first_occ g M_0 (z - 1)
        h_rec (by { omega })).mp ((by { omega } : z - 1 + 1 = z).symm ▸ hz0) i (by { omega })⟩
    · rintro ⟨⟨m, _, hm_eq⟩, h_pre⟩
      have hex : ∃ k, g k = v := ⟨m, hm_eq⟩
      let b := Nat.find hex
      have hb_eq : g b = v := Nat.find_spec hex
      have hb_ge : M_0 ≤ b := Nat.not_lt.mp (fun hlt => h_pre b hlt hb_eq)
      exact ⟨b + 1, ⟨by { omega }, (isVanEckFrom_zero_iff_first_occ g M_0 b h_rec hb_ge).mpr
        (fun i hi => hb_eq.symm ▸ Nat.find_min hex hi)⟩, hb_eq⟩
  }
  have hv := h_gen vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0)
  refine ⟨h_gen, fun z _ => ⟨z - 1, rfl⟩, hv.1, fun v ⟨m, hm⟩ => hv.2 ▸ ?_⟩
  exact ⟨⟨m, Nat.zero_le m, hm⟩, fun _ hi => by { omega }⟩
}

-- Trie evaluation up to index 50 requires elevated kernel recursion depth.
set_option maxRecDepth 20000 in
/-- **Pairwise Zero-Gap Collision Law & `vanEckNthTerm` Non-Injectivity Witness at `(44, 47)`**. -/
theorem zero_gap_map_pairwise_collision_and_vanEck_noninj :
    (∀ (g : ℕ → ℕ) (M_0 z1p z_1 z2p z_2 : ℕ), IsVanEckFrom g M_0 → M_0 ≤ z_1 → z_1 < z_2 →
      z1p < z_1 → z2p < z_2 → g z1p = 0 → g z_1 = 0 → g z2p = 0 → g z_2 = 0 →
      (∀ k, z1p < k → k < z_1 → g k ≠ 0) → (∀ k, z2p < k → k < z_2 → g k ≠ 0) →
      (z_1 - z1p = z_2 - z2p ↔ g (z_1 + 1) = g (z_2 + 1)) ∧
        (z_1 - z1p = z_2 - z2p → z_1 + 2 ≤ z_2 ∧ 2 ≤ g (z_2 + 2) ∧ g (z_2 + 2) ≤ z_2 - z_1) ∧
        (z2p = z_1 ∧ z_1 - z1p = z_2 - z_1 ∧ (∀ k, z_1 + 1 < k → k < z_2 + 1 → g k ≠ z_2 - z_1) →
          g (z_2 + 2) = z_2 - z_1 ∧ g (z_2 + 3) = 1)) ∧
      ¬ Set.InjOn (fun z => z - lastZero (z - 1)) {z : ℕ | 21 ≤ z ∧ vanEckNthTerm z = 0} ∧
      (vanEckNthTerm 44 = 0 ∧ vanEckNthTerm 47 = 0 ∧ 44 - lastZero 43 = 3 ∧
        47 - lastZero 46 = 3 ∧ vanEckNthTerm 49 = 3 ∧ vanEckNthTerm 50 = 1) := by {
  have h44 := Road09.vanEck_eval_via_trie 44 0 (by { omega }) rfl
  have h45 := Road09.vanEck_eval_via_trie 45 3 (by { omega }) rfl
  have h47 := Road09.vanEck_eval_via_trie 47 0 (by { omega }) rfl
  have h48 := Road09.vanEck_eval_via_trie 48 3 (by { omega }) rfl
  have h49 := Road09.vanEck_eval_via_trie 49 3 (by { omega }) rfl
  have h50 := Road09.vanEck_eval_via_trie 50 1 (by { omega }) rfl
  have h_u := vanEck_zero_birth_eq_gap_witnesses_and_cutoff.1
  have e44 := h45.symm.trans (h_u 44 (by { omega }) h44).1
  have e47 := h48.symm.trans (h_u 47 (by { omega }) h47).1
  refine ⟨fun g M_0 z1p z_1 z2p z_2 h_rec hz1M h12 h1lt h2lt h1p0 h10 h2p0 h20 hg1 hg2 => ?_,
    fun hinj => absurd (hinj ⟨by { omega }, h44⟩ ⟨by { omega }, h47⟩ (e44.symm.trans e47))
      (by { decide }), ⟨h44, h47, e44.symm, e47.symm, h49, h50⟩⟩
  have c1 := consec_zero_birth_eq_gap_iff_step_two_eq_two g M_0 z1p z_1 h_rec hz1M h1lt h1p0 h10 hg1
  have c2 := consec_zero_birth_eq_gap_iff_step_two_eq_two g M_0 z2p z_2 h_rec (by { omega })
    h2lt h2p0 h20 hg2
  have hiff : z_1 - z1p = z_2 - z2p ↔ g (z_1 + 1) = g (z_2 + 1) := by { rw [c1.1, c2.1] }
  have hz12 : z_1 + 2 ≤ z_2 := Nat.not_lt.mp (fun hlt2 => by {
    rw [(by { omega } : z_1 + 1 = z_2), h20] at c1
    omega
  })
  have ha2 : z_2 + 1 + 1 = z_2 + 2 := by { omega }
  refine ⟨hiff, fun heq => ?_, fun ⟨hz2p_eq, heq, hno⟩ => ?_⟩
  · have hpos2 : 0 < g (z_2 + 1 + 1) := (isVanEckFrom_pos_iff_seen g M_0 (z_2 + 1) h_rec
      (by { omega })).mpr ⟨z_1 + 1, by { omega }, hiff.mp heq⟩
    have hl2 := isVanEckFrom_pos_link g M_0 (z_2 + 1) h_rec (by { omega }) hpos2
    rw [ha2] at hpos2 hl2
    have hne1 := c2.2.1
    exact ⟨hz12, by { omega }, Nat.not_lt.mp (fun hgt =>
      hl2.2.2 (z_1 + 1) (by { omega }) (by { omega }) (hiff.mp heq))⟩
  · have hgap2 := isVanEckFrom_eq_gap_of_consec g M_0 (z_1 + 1) (z_2 + 1) h_rec (by { omega })
      (by { omega }) (hiff.mp (hz2p_eq ▸ heq)) (fun k hk1 hk2 => (hz2p_eq ▸ c2.1) ▸ hno k hk1 hk2)
    rw [ha2] at hgap2
    have hz22 : g (z_2 + 2) = z_2 - z_1 := by { omega }
    have hstut := isVanEckFrom_eq_gap_of_consec g M_0 (z_2 + 1) (z_2 + 2) h_rec (by { omega })
      (by { omega }) ((hz2p_eq ▸ c2.1).trans hz22.symm) (fun _ hk1 hk2 => by { omega })
    rw [(by { omega } : z_2 + 2 + 1 = z_2 + 3)] at hstut
    exact ⟨hz22, by { omega }⟩
}

/-- Arithmetic-progression sum floor for a finite set under an injective map bounded by `≥ c`. -/
lemma finset_injOn_sum_ge_arith_prog (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (h_inj : Set.InjOn f (S : Set ℕ)) (h_ge : ∀ x ∈ S, c ≤ f x) :
    S.card * (2 * c + S.card) ≤ 2 * (∑ x ∈ S, f x) + S.card := by {
  have h_set : ∀ (n : ℕ) (T : Finset ℕ), T.card = n → (∀ v ∈ T, c ≤ v) →
      n * (2 * c + n) ≤ 2 * (∑ v ∈ T, v) + n := by {
    intro n
    induction n with
    | zero =>
      intro _ _ _
      simp
    | succ k ih =>
      intro T hcard hcT
      have hne : T.Nonempty := Finset.card_pos.mp (by { omega })
      let m := T.max' hne
      have hm_in : m ∈ T := Finset.max'_mem T hne
      have hcm : c ≤ m := hcT m hm_in
      have hcard_icc : T.card ≤ (Finset.Icc c m).card := Finset.card_le_card
        (fun v hv => Finset.mem_Icc.mpr ⟨hcT v hv, Finset.le_max' T v hv⟩)
      rw [Nat.card_Icc] at hcard_icc
      have h_ih := ih (T.erase m) (by {
        rw [Finset.card_erase_of_mem hm_in, hcard]
        omega
      }) (fun v hv => hcT v (Finset.mem_of_mem_erase hv))
      have hsum_er := Finset.sum_erase_add T (fun v => v) hm_in
      dsimp only at hsum_er
      rw [(by { ring } : (k + 1) * (2 * c + (k + 1)) = k * (2 * c + k) + 2 * (c + k) + 1)]
      omega
  }
  have himg := h_set (S.image f).card (S.image f) rfl
    (fun _ hv => Exists.elim (Finset.mem_image.mp hv) (fun x hx => hx.2 ▸ h_ge x hx.1))
  rw [Finset.card_image_of_injOn h_inj, Finset.sum_image h_inj] at himg
  exact himg
}

/-- Disjoint-interval telescoping of post-zero return gaps `g (z + 1)` across `(z_0, z_0 + L]`. -/
lemma post_zero_window_gap_sum_le (g : ℕ → ℕ) (M_0 z_0 L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz0_M : M_0 ≤ z_0) (hz0 : g z_0 = 0) :
    (∀ z ∈ (Finset.Ioc z_0 (z_0 + L)).filter (fun z => g z = 0), 1 ≤ g (z + 1)) ∧
      ∑ z ∈ (Finset.Ioc z_0 (z_0 + L)).filter (fun z => g z = 0), g (z + 1) ≤ L := by {
  set Z := (Finset.Ioc z_0 (z_0 + L)).filter (fun z => g z = 0)
  have hlink : ∀ z ∈ Z, 0 < g (z + 1) ∧ g (z + 1) ≤ z ∧ z_0 ≤ z - g (z + 1) ∧
      ∀ k, z - g (z + 1) < k → k < z → g k ≠ 0 := fun z hz => by {
    have zf := Finset.mem_filter.mp hz
    have zi := Finset.mem_Ioc.mp zf.1
    have hp : 0 < g (z + 1) := (isVanEckFrom_pos_iff_seen g M_0 z h_rec (by { omega })).mpr
      ⟨z_0, zi.1, hz0.trans zf.2.symm⟩
    have hl := isVanEckFrom_pos_link g M_0 z h_rec (by { omega }) hp
    exact ⟨hp, hl.1, Nat.not_lt.mp (fun hlt => hl.2.2 z_0 hlt zi.1 (hz0.trans zf.2.symm)),
      fun k hk1 hk2 => zf.2 ▸ hl.2.2 k hk1 hk2⟩
  }
  let I : ℕ → Finset ℕ := fun z => Finset.Ioc (z - g (z + 1)) z
  have hdisj : (Z : Set ℕ).PairwiseDisjoint I := fun z_1 hz1 z_2 hz2 hne =>
    Finset.disjoint_left.mpr (fun x hx1 hx2 => by {
      have i1 := Finset.mem_Ioc.mp hx1
      have i2 := Finset.mem_Ioc.mp hx2
      rcases lt_trichotomy z_1 z_2 with hlt | rfl | hgt
      · have hle : z_1 ≤ z_2 - g (z_2 + 1) := Nat.not_lt.mp (fun h =>
          (hlink z_2 hz2).2.2.2 z_1 h hlt (Finset.mem_filter.mp hz1).2)
        omega
      · exact hne rfl
      · have hle : z_2 ≤ z_1 - g (z_1 + 1) := Nat.not_lt.mp (fun h =>
          (hlink z_1 hz1).2.2.2 z_2 h hgt (Finset.mem_filter.mp hz2).2)
        omega
    })
  have hcard := Finset.card_le_card (s := Z.biUnion I) (t := Finset.Ioc z_0 (z_0 + L))
    (fun x hx => by {
      rcases Finset.mem_biUnion.mp hx with ⟨z, hz, hxi⟩
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (hlink z hz).2.2.1 (Finset.mem_Ioc.mp hxi).1,
        le_trans (Finset.mem_Ioc.mp hxi).2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).2⟩
    })
  rw [Finset.card_biUnion hdisj, Nat.card_Ioc, Nat.add_sub_cancel_left] at hcard
  have hsum_eq : ∑ z ∈ Z, (I z).card = ∑ z ∈ Z, g (z + 1) := Finset.sum_congr rfl (fun z hz => by {
    have hl := (hlink z hz).2.1
    rw [Nat.card_Ioc]
    omega
  })
  exact ⟨fun z hz => (hlink z hz).1, hsum_eq ▸ hcard⟩
}

/-- **Quantitative Non-Injectivity Criteria & Tail Sparsity Dichotomy for `z ↦ g (z + 1)`**. -/
theorem zero_gap_noninjectivity_criteria_and_tail_dichotomy (g : ℕ → ℕ) (M_0 z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz0_M : M_0 ≤ z_0) (hz0 : g z_0 = 0) :
    (∀ (S : Finset ℕ) (B : ℕ), (∀ z ∈ S, 1 ≤ g (z + 1) ∧ g (z + 1) ≤ B) → B < S.card →
      ¬ Set.InjOn (fun z => g (z + 1)) (S : Set ℕ)) ∧
      (∀ L : ℕ, let Z := (Finset.Ioc z_0 (z_0 + L)).filter (fun z => g z = 0)
        (2 * L < Z.card * (Z.card + 1) → ¬ Set.InjOn (fun z => g (z + 1)) (Z : Set ℕ)) ∧
          ((∀ z ∈ Z, 3 ≤ g (z + 1)) → 2 * L < Z.card * (Z.card + 5) →
            ¬ Set.InjOn (fun z => g (z + 1)) (Z : Set ℕ))) ∧
      (Set.InjOn (fun z => g (z + 1)) {z : ℕ | z_0 < z ∧ g z = 0} →
        ∀ M W, ∃ a ≥ M, ∀ n, a < n → n ≤ a + W → g n ≠ 0) := by {
  refine ⟨fun S B hbnd hB hinj => ?_, fun L => ?_, fun hinj M W => ?_⟩
  · have hc := Finset.card_le_card (s := S.image (fun z => g (z + 1))) (t := Finset.Icc 1 B)
      (fun _ hv => Exists.elim (Finset.mem_image.mp hv) (fun z hz =>
        hz.2 ▸ Finset.mem_Icc.mpr (hbnd z hz.1)))
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc
    omega
  · rcases post_zero_window_gap_sum_le g M_0 z_0 L h_rec hz0_M hz0 with ⟨hZ1, hZ2⟩
    set Z := (Finset.Ioc z_0 (z_0 + L)).filter (fun z => g z = 0)
    refine ⟨fun hlt hinj => ?_, fun hge3 hlt hinj => ?_⟩
    · have hap : Z.card * (2 + Z.card) ≤ 2 * (∑ z ∈ Z, g (z + 1)) + Z.card :=
        finset_injOn_sum_ge_arith_prog Z (fun z => g (z + 1)) 1 hinj hZ1
      nlinarith
    · have hap : Z.card * (6 + Z.card) ≤ 2 * (∑ z ∈ Z, g (z + 1)) + Z.card :=
        finset_injOn_sum_ge_arith_prog Z (fun z => g (z + 1)) 3 hinj hge3
      nlinarith
  · refine sublinear_zeros_implies_unbounded_zero_free_windows g (fun W hW M => ?_) M W
    let A := W * (z_0 + 1)
    let K := 4 * A + M + 3
    refine ⟨K, Nat.not_le.mp (fun hge => ?_)⟩
    rcases post_zero_window_gap_sum_le g M_0 z_0 (M + K * W) h_rec hz0_M hz0 with ⟨hZ01, hZ02⟩
    set Z_0 := (Finset.Ioc z_0 (z_0 + (M + K * W))).filter (fun z => g z = 0)
    have hcard_u : K ≤ z_0 + 1 + Z_0.card := Finset.card_range (z_0 + 1) ▸ le_trans hge
      (le_trans (Finset.card_le_card (t := Finset.range (z_0 + 1) ∪ Z_0) (fun n hn =>
        (le_or_gt n z_0).elim (fun h => Finset.mem_union_left _ (Finset.mem_range.mpr
          (by { omega }))) (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h, Nat.le_add_left_of_le (Finset.mem_Ioc.mp
            (Finset.mem_filter.mp hn).1).2⟩, (Finset.mem_filter.mp hn).2⟩))))
        (Finset.card_union_le _ _))
    have hinj0 : Set.InjOn (fun z => g (z + 1)) (Z_0 : Set ℕ) := fun x hx y hy =>
      hinj ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
        ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1, (Finset.mem_filter.mp hy).2⟩
    have hap : Z_0.card * (2 + Z_0.card) ≤ 2 * (∑ z ∈ Z_0, g (z + 1)) + Z_0.card :=
      finset_injOn_sum_ge_arith_prog Z_0 (fun z => g (z + 1)) 1 hinj0 hZ01
    have hKW : K * W ≤ K * A := Nat.mul_le_mul_left K (Nat.le_mul_of_pos_right W (by { omega }))
    have hzA : z_0 + 1 ≤ A := Nat.le_mul_of_pos_left (z_0 + 1) hW
    dsimp only [K] at hcard_u hZ02 hKW
    have hu0 : 3 * A + M + 3 ≤ Z_0.card := by { omega }
    nlinarith [Nat.mul_le_mul hu0 hu0]
}

end R10Sub09
