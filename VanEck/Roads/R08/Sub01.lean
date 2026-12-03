/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 08.01: First-Return vs Repeat-Generator Anatomy of Strict Records (`g(p + 1) = 0`).
-/
import Roads.Road08_DormancyAndGrowthJump

namespace R08Sub01

/-! ## Section 1: Global First-Occurrence Operator & Universal Record Ceiling -/
/-- Global first-occurrence index of `v` in `g` (or `0` if `v` never occurs in `g`). -/
noncomputable def firstOcc (g : ℕ → ℕ) (v : ℕ) : ℕ :=
  @dite _ (∃ i, g i = v) (Classical.propDecidable _)
    (fun h => @Nat.find _ (Classical.decPred (fun i => g i = v)) h) (fun _ => 0)

/-- Specification of `firstOcc`: minimality and exact earliest-occurrence characterization. -/
lemma firstOcc_spec (g : ℕ → ℕ) (v : ℕ) :
    ((∃ i, g i = v) → g (firstOcc g v) = v ∧ ∀ i < firstOcc g v, g i ≠ v) ∧
      (∀ p, g p = v → firstOcc g v ≤ p) ∧
      (∀ p, g p = v → (firstOcc g v = p ↔ ∀ i < p, g i ≠ v)) := by {
  letI : DecidablePred (fun i => g i = v) := Classical.decPred (fun i => g i = v)
  have h1 : (∃ i, g i = v) → g (firstOcc g v) = v ∧ ∀ i < firstOcc g v, g i ≠ v := fun hex => by {
    simp only [firstOcc, dif_pos hex]
    exact ⟨Nat.find_spec (p := fun i => g i = v) hex, fun i hi => Nat.find_min hex hi⟩ }
  have h2 : ∀ p, g p = v → firstOcc g v ≤ p := fun p hp => by {
    simp only [firstOcc, dif_pos (⟨p, hp⟩ : ∃ i, g i = v)]
    exact Nat.find_min' (p := fun i => g i = v) ⟨p, hp⟩ hp }
  exact ⟨h1, h2, fun p hp => ⟨fun heq i hi => (h1 ⟨p, hp⟩).2 i (heq.symm ▸ hi), fun hm =>
    le_antisymm (h2 p hp) (le_of_not_gt (fun hlt => hm (firstOcc g v) hlt (h1 ⟨p, hp⟩).1))⟩⟩
}

/-- Universal `firstOcc` ceiling and `prefixMaxFn` attainment at any strict record `r ≥ M_0 + 1`. -/
lemma isVanEckFrom_strictRecord_le_sub_firstOcc (g : ℕ → ℕ) (M_0 r : ℕ) (hrec : IsVanEckFrom g M_0)
    (hr : M_0 + 1 ≤ r) (hst : IsStrictRecordAt g r) :
    let v := g (r - 1)
    let p := r - 1 - g r
    prefixMaxFn g r = g r ∧ prefixMaxFn g (r + 1) = g r ∧ g r ≤ r - 1 ∧ v < g r ∧ g p = v ∧
      firstOcc g v ≤ p ∧ g r + firstOcc g v ≤ r - 1 ∧ g r ≤ r - 1 - firstOcc g v ∧
      (g r = r - 1 - firstOcc g v ↔ p = firstOcc g v) := by {
  dsimp only
  have hpm := le_prefixMaxFn_and_mono g
  rcases isVanEckFrom_strictRecord_generator_decomp g M_0 r hrec hr hst with ⟨_, hz1, _, hpv, _⟩
  have hle : g r ≤ r - 1 := (by { omega } : r - 1 + 1 = r) ▸
    isVanEckFrom_succ_le g M_0 (r - 1) hrec (by { omega })
  have hpm_r : prefixMaxFn g r = g r := Nat.le_antisymm ((prefixMaxFn_le_iff g r (g r)).mpr
    (fun k hk => (lt_or_eq_of_le hk).elim (fun h => (hst k h).le) (fun h => h ▸ le_rfl))) (hpm.1 r)
  have hpm_r1 : prefixMaxFn g (r + 1) = g r := by {
    change max (prefixMaxFn g r) (g (r + 1)) = g r
    rw [hpm_r, hz1]
    exact max_eq_left (Nat.zero_le (g r)) }
  have hfo := (firstOcc_spec g (g (r - 1))).2.1 (r - 1 - g r) hpv
  exact ⟨hpm_r, hpm_r1, hle, hst (r - 1) (by { omega }), hpv, hfo,
    by { omega }, by { omega }, by { omega }⟩
}

/-! ## Section 2: First-Return vs Repeat-Generator Anatomy & Dichotomy -/
/-- Exact 5-way characterization of **first-return** strict records (`g (p + 1) = 0`). -/
theorem isVanEckFrom_strictRecord_firstReturn_iff (g : ℕ → ℕ) (M_0 r : ℕ)
    (hrec : IsVanEckFrom g M_0) (hr : M_0 + 1 ≤ r) (hst : IsStrictRecordAt g r)
    (hpM : M_0 ≤ r - 1 - g r) :
    let v := g (r - 1)
    let p := r - 1 - g r
    (g (p + 1) = 0 ↔ ∀ i < p, g i ≠ v) ∧ (g (p + 1) = 0 ↔ p = firstOcc g v) ∧
      (g (p + 1) = 0 ↔ g r = r - 1 - firstOcc g v) ∧
      (g (p + 1) = 0 ↔ (Finset.range (r + 1)).filter (fun j => g j = v) = {p, r - 1}) ∧
      (g (p + 1) = 0 → ((Finset.range (r + 1)).filter (fun j => g j = v)).card = 2) := by {
  dsimp only
  rcases isVanEckFrom_strictRecord_generator_decomp g M_0 r hrec hr hst with ⟨hpos, _, _, hpv, hno⟩
  rcases isVanEckFrom_strictRecord_le_sub_firstOcc g M_0 r hrec hr hst with
    ⟨_, _, hle_r1, hv_lt, _, _, _, _, heq_iff⟩
  have hz : g (r - 1 - g r + 1) = 0 ↔ ∀ i < r - 1 - g r, g i ≠ g (r - 1) :=
    (isVanEckFrom_zero_iff_first_occ g M_0 (r - 1 - g r) hrec hpM).trans (hpv ▸ Iff.rfl)
  have hfo : g (r - 1 - g r + 1) = 0 ↔ r - 1 - g r = firstOcc g (g (r - 1)) :=
    hz.trans (((firstOcc_spec g (g (r - 1))).2.2 (r - 1 - g r) hpv).symm.trans eq_comm)
  have hset : g (r - 1 - g r + 1) = 0 ↔
      (Finset.range (r + 1)).filter (fun j => g j = g (r - 1)) = {r - 1 - g r, r - 1} := by {
    rw [hz]
    refine ⟨fun hfirst => Finset.ext (fun j => ?_), fun hs i hi heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hj_lt, hj_eq⟩ => by_contra (fun hne => ?_), fun hj =>
        hj.elim (fun h => h ▸ ⟨by { omega }, hpv⟩) (fun h => h ▸ ⟨by { omega }, rfl⟩)⟩
      push Not at hne
      exact (lt_or_gt_of_ne hne.1).elim (fun h1 => hfirst j h1 hj_eq) (fun h2 =>
        (lt_or_gt_of_ne hne.2).elim (fun h3 => hno j h2 h3 hj_eq)
          (fun _ => (ne_of_gt hv_lt) ((by { omega } : j = r) ▸ hj_eq)))
    · have hm := hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega } : i < r + 1), heq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega }
  exact ⟨hz, hfo, hfo.trans heq_iff.symm, hset,
    fun h0 => (hset.mp h0).symm ▸ Finset.card_pair (by { omega })⟩
}

/-- Deep anatomy of **repeat-generator** strict records (`0 < g (p + 1)`). -/
theorem isVanEckFrom_strictRecord_repeatGen_anatomy (g : ℕ → ℕ) (M_0 r : ℕ)
    (hrec : IsVanEckFrom g M_0) (hr : M_0 + 1 ≤ r) (hst : IsStrictRecordAt g r)
    (hpM : M_0 ≤ r - 1 - g r) (hrep : 0 < g (r - 1 - g r + 1)) :
    let v := g (r - 1)
    let p := r - 1 - g r
    g r + g (p + 1) ≤ r - 1 ∧ p - g (p + 1) < p ∧ g (p - g (p + 1)) = v ∧
      (∀ k, p - g (p + 1) < k → k < p → g k ≠ v) ∧ g (p + 1) < g r ∧ 2 ≤ g r ∧ 4 ≤ r ∧
      2 * g (p + 1) + 2 ≤ r ∧ g r + g (p + 1) + firstOcc g v ≤ r - 1 ∧ g r < r - 1 - firstOcc g v ∧
      3 ≤ ((Finset.range (r + 1)).filter (fun j => g j = v)).card := by {
  dsimp only
  rcases isVanEckFrom_strictRecord_generator_decomp g M_0 r hrec hr hst with ⟨hpos, _, _, hpv, _⟩
  have hle_r1 := (isVanEckFrom_strictRecord_le_sub_firstOcc g M_0 r hrec hr hst).2.2.1
  rcases isVanEckFrom_pos_link g M_0 (r - 1 - g r) hrec hpM hrep with ⟨hl_le, hl_val, hl_no⟩
  have hgp2 : g (r - 1 - g r - g (r - 1 - g r + 1)) = g (r - 1) := hl_val.trans hpv
  have hgp1_lt : g (r - 1 - g r + 1) < g r := hst (r - 1 - g r + 1) (by { omega })
  have hfo_le2 := (firstOcc_spec g (g (r - 1))).2.1 _ hgp2
  have hsub3 : ({r - 1 - g r - g (r - 1 - g r + 1), r - 1 - g r, r - 1} : Finset ℕ) ⊆
      (Finset.range (r + 1)).filter (fun j => g j = g (r - 1)) := fun j hj => by {
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact hj.elim (fun h => h ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega }), hgp2⟩)
      (fun h => h.elim (fun h1 => h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega }),
        hpv⟩) (fun h2 => h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega }), rfl⟩)) }
  have hq_not : r - 1 - g r - g (r - 1 - g r + 1) ∉ ({r - 1 - g r, r - 1} : Finset ℕ) := by {
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega }
  have hc3 : 3 ≤ ((Finset.range (r + 1)).filter (fun j => g j = g (r - 1))).card := by {
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hq_not, Finset.card_pair (by { omega })] at hc
    exact hc }
  exact ⟨by { omega }, by { omega }, hgp2, fun k h1 h2 heq => hl_no k h1 h2 (heq.trans hpv.symm),
    hgp1_lt, by { omega }, by { omega }, by { omega }, by { omega }, by { omega }, hc3⟩
}

/-- **Exact Generator Dichotomy & Post-Stabilization Horizon** for `IsVanEckFrom g M_0`. -/
theorem isVanEckFrom_strictRecord_generator_dichotomy (g : ℕ → ℕ) (M_0 : ℕ)
    (hrec : IsVanEckFrom g M_0) :
    (∀ r ≥ M_0 + 1, IsStrictRecordAt g r → M_0 ≤ r - 1 - g r →
      let v := g (r - 1)
      let p := r - 1 - g r
      (g (p + 1) = 0 ∧ p = firstOcc g v ∧ (∀ i < p, g i ≠ v) ∧ g r = r - 1 - firstOcc g v ∧
        ((Finset.range (r + 1)).filter (fun j => g j = v)).card = 2) ∨
      (0 < g (p + 1) ∧ g r + g (p + 1) ≤ r - 1 ∧ g (p - g (p + 1)) = v ∧ g (p + 1) < g r ∧
        2 * g (p + 1) + 2 ≤ r ∧ g r < r - 1 - firstOcc g v ∧
        3 ≤ ((Finset.range (r + 1)).filter (fun j => g j = v)).card)) ∧
    (∃ N_stab ≥ M_0, ∀ r ≥ N_stab + 1, IsStrictRecordAt g r → M_0 ≤ r - 1 - g r) := by {
  rcases exists_preAnchor_stabilization_horizon g M_0 with ⟨N_stab, hstab_ge, hstab, _⟩
  refine ⟨fun r hr hst hpM => ?_, N_stab, hstab_ge, fun r hr hst => ?_⟩
  · dsimp only
    by_cases hz : g (r - 1 - g r + 1) = 0
    · have hf := isVanEckFrom_strictRecord_firstReturn_iff g M_0 r hrec hr hst hpM
      exact Or.inl ⟨hz, hf.2.1.mp hz, hf.1.mp hz, hf.2.2.1.mp hz, hf.2.2.2.2 hz⟩
    · have hrp := isVanEckFrom_strictRecord_repeatGen_anatomy g M_0 r hrec hr hst hpM (by { omega })
      exact Or.inr ⟨by { omega }, hrp.1, hrp.2.2.1, hrp.2.2.2.2.1, hrp.2.2.2.2.2.2.2.1,
        hrp.2.2.2.2.2.2.2.2.2.1, hrp.2.2.2.2.2.2.2.2.2.2⟩
  · have hp := (isVanEckFrom_strictRecord_generator_decomp g M_0 r hrec (by { omega }) hst).1
    have hcut := isVanEckFrom_no_cross_cut_after_stab g M_0 M_0 N_stab (r - 1)
      hrec le_rfl hstab_ge hstab (by { omega })
    exact (by { omega } : r - 1 + 1 = r) ▸ hcut.1 ((by { omega } : r - 1 + 1 = r).symm ▸ hp)
}

/-! ## Section 3: Post-Record Consequences at `r + 1` and `r + 2` -/
/-- **Post-Record `r + 1` and `r + 2` Anchor-Zero Conservation Law**. -/
theorem isVanEckFrom_strictRecord_post_zero_and_add_two (g : ℕ → ℕ) (M_0 r zp : ℕ)
    (hrec : IsVanEckFrom g M_0) (hr : M_0 + 1 ≤ r) (hst : IsStrictRecordAt g r) (hzp_lt : zp < r)
    (hzp : g zp = 0) (hnz : ∀ k, zp < k → k < r → g k ≠ 0) :
    let p := r - 1 - g r
    0 < g r ∧ g (r + 1) = 0 ∧ ¬ IsStrictRecordAt g (r + 1) ∧ (g (r + 2) = 2 ↔ g (r - 1) = 0) ∧
      g (r + 2) = r + 1 - zp ∧ 2 ≤ g (r + 2) ∧ g (r + 2) ≤ r + 1 ∧
      g (r + 2) + zp = g r + p + 2 ∧ (g (r + 2) < g r ↔ p + 3 ≤ zp) ∧
      (g (p + 1) = 0 → p + 1 ≤ zp ∧ g (r + 2) ≤ g r + 1) := by {
  dsimp only
  rcases isVanEckFrom_strictRecord_generator_decomp g M_0 r hrec hr hst with ⟨hpos, hz1, _, _, _⟩
  have hle_r1 := (isVanEckFrom_strictRecord_le_sub_firstOcc g M_0 r hrec hr hst).2.2.1
  have hnot1 : ¬ IsStrictRecordAt g (r + 1) := fun h => absurd (h 0 (by { omega })) (by { omega })
  have h_eq2 : g (r + 2) = 2 ↔ g (r - 1) = 0 := ⟨fun h2 => by {
      have hl := isVanEckFrom_pos_link g M_0 (r + 1) hrec (by { omega }) (h2.symm ▸ by { omega })
      rw [(h2 ▸ (by { omega } : r + 1 - 2 = r - 1) : r + 1 - g ((r + 1) + 1) = r - 1), hz1] at hl
      exact hl.2.1
    }, fun hr1_0 => by {
      have hg := isVanEckFrom_eq_gap_of_consec g M_0 (r - 1) (r + 1) hrec (by { omega })
        (by { omega }) (hr1_0.trans hz1.symm) (fun k _ _ heq =>
          absurd ((congrArg g (by { omega } : k = r)).symm.trans heq) (by { omega }))
      change g (r + 2) = r + 1 - (r - 1) at hg
      omega }⟩
  have hr2_eq : g (r + 2) = r + 1 - zp := isVanEckFrom_eq_gap_of_consec g M_0 zp (r + 1) hrec
    (by { omega }) (by { omega }) (hzp.trans hz1.symm) (fun k hk1 _ heq =>
      (lt_or_eq_of_le (by { omega } : k ≤ r)).elim (fun hlt => hnz k hk1 hlt (heq.trans hz1))
        (fun hkr => absurd ((congrArg g hkr).symm.trans heq) (by { omega })))
  refine ⟨hpos, hz1, hnot1, h_eq2, hr2_eq, by { omega }, by { omega }, by { omega }, by { omega },
    fun hp1_0 => ?_⟩
  have hp1_le := le_of_not_gt (fun hgt => hnz (r - 1 - g r + 1) hgt (by { omega }) hp1_0)
  exact ⟨hp1_le, by { omega }⟩
}

/-- **Post-Record `g (r + 2)` vs `g r` Trichotomy & Two-Point `2`-Avoidance Upgrade**. -/
theorem isVanEckFrom_strictRecord_add_two_vs_record_trichotomy (g : ℕ → ℕ) (M_0 r : ℕ)
    (hrec : IsVanEckFrom g M_0) (hr : M_0 + 1 ≤ r) (hst : IsStrictRecordAt g r) :
    (g (r + 2) = g r → g (r + 3) = 2) ∧
      (g r < g (r + 2) → IsStrictRecordAt g (r + 2) ∧ g (r + 3) = 0 ∧ g (r + 4) = 2) ∧
      (g (r + 3) ≠ 2 → g (r + 4) ≠ 2 → g (r + 2) < g r ∧ ¬ IsStrictRecordAt g (r + 2)) ∧
      ((∃ z_0 < r, g z_0 = 0) → g (r + 2) ≠ 2 → g (r + 3) ≠ 2 → g (r + 4) ≠ 2 →
        3 ≤ g (r + 2) ∧ g (r + 2) < g r ∧ 4 ≤ g r ∧ 0 < g (r - 1)) := by {
  rcases isVanEckFrom_strictRecord_generator_decomp g M_0 r hrec hr hst with ⟨hpos, hz1, _, _, _⟩
  have heq_c : g (r + 2) = g r → g (r + 3) = 2 := fun heq => by {
    have hc := isVanEckFrom_eq_gap_of_consec g M_0 r (r + 2) hrec (by { omega }) (by { omega })
      heq.symm (fun k _ _ hke => absurd ((congrArg g (by { omega } : k = r + 1)).symm.trans hke)
        (by { omega }))
    exact (by { omega } : r + 2 - r = 2) ▸ hc }
  have hgt_c : g r < g (r + 2) → IsStrictRecordAt g (r + 2) ∧ g (r + 3) = 0 ∧ g (r + 4) = 2 :=
    fun hgt => by {
      have hst2 : IsStrictRecordAt g (r + 2) := fun i hi => (lt_trichotomy i r).elim
        (fun h => lt_trans (hst i h) hgt) (fun h => h.elim (fun hr0 => hr0 ▸ hgt) (fun _ =>
          lt_of_eq_of_lt ((congrArg g (by { omega } : i = r + 1)).trans hz1) (lt_trans hpos hgt)))
      have hz3 : g (r + 3) = 0 :=
        isVanEckFrom_strictRecord_forces_next_zero g M_0 (r + 2) hrec (by { omega }) hst2
      have hc := isVanEckFrom_eq_gap_of_consec g M_0 (r + 1) (r + 3) hrec (by { omega })
        (by { omega }) (hz1.trans hz3.symm) (fun k _ _ hke =>
          absurd ((congrArg g (by { omega } : k = r + 2)).symm.trans hke) (by { omega }))
      exact ⟨hst2, hz3, (by { omega } : r + 3 - (r + 1) = 2) ▸ hc⟩ }
  have hno2 : g (r + 3) ≠ 2 → g (r + 4) ≠ 2 → g (r + 2) < g r ∧ ¬ IsStrictRecordAt g (r + 2) :=
    fun h3 h4 => (lt_trichotomy (g (r + 2)) (g r)).elim
      (fun hlt => ⟨hlt, fun hst2 => Nat.lt_asymm hlt (hst2 r (by { omega }))⟩) (fun h =>
        h.elim (fun heq => absurd (heq_c heq) h3) (fun hgt => absurd (hgt_c hgt).2.2 h4))
  refine ⟨heq_c, hgt_c, hno2, fun ⟨z_0, hz0_lt, hz0⟩ h2 h3 h4 => ?_⟩
  cases h_occ : lastOccBeforeFn g r 0 with
  | none => exact False.elim (((lastOccBeforeFn_eq_none_iff g r 0).mp h_occ) z_0 hz0_lt hz0)
  | some zp =>
    rcases lastOccBeforeFn_eq_some_spec g r 0 zp h_occ with ⟨hzp_lt, hzp0, hzp_no⟩
    rcases isVanEckFrom_strictRecord_post_zero_and_add_two g M_0 r zp hrec hr hst hzp_lt hzp0 hzp_no
      with ⟨_, _, _, heq2, _, hge2, _, _, _, _⟩
    have hlt := (hno2 h3 h4).1
    have hnz1 : g (r - 1) ≠ 0 := fun hr1_0 => h2 (heq2.mpr hr1_0)
    exact ⟨by { omega }, hlt, by { omega }, by { omega }⟩
}

/-! ## Section 4: Unconditional `vanEckNthTerm` Master Dichotomy & Archetype Witnesses -/
/-- **Unconditional `vanEckNthTerm` Strict-Record Anatomy & Generator Dichotomy**. -/
theorem vanEck_strictRecord_dichotomy_and_post_anatomy (r : ℕ) (hr : 1 ≤ r)
    (hst : IsStrictRecordAt vanEckNthTerm r) :
    let v := vanEckNthTerm (r - 1)
    let p := r - 1 - vanEckNthTerm r
    2 ≤ r ∧ 0 < vanEckNthTerm r ∧ vanEckNthTerm (r + 1) = 0 ∧
      vanEckNthTerm (r + 2) = r + 1 - lastZero (r - 1) ∧ 2 ≤ vanEckNthTerm (r + 2) ∧
      vanEckNthTerm (r + 2) ≤ r ∧ (vanEckNthTerm (r + 2) = 2 ↔ v = 0) ∧
      vanEckNthTerm (r + 2) + lastZero (r - 1) = vanEckNthTerm r + p + 2 ∧
      ((vanEckNthTerm (p + 1) = 0 ∧ p = firstOccIn r v ∧ (∀ i < p, vanEckNthTerm i ≠ v) ∧
        vanEckNthTerm r = r - 1 - firstOccIn r v ∧ vanEckNthTerm (r + 2) ≤ vanEckNthTerm r + 1) ∨
       (0 < vanEckNthTerm (p + 1) ∧ 4 ≤ r ∧ vanEckNthTerm r + vanEckNthTerm (p + 1) ≤ r - 1 ∧
        vanEckNthTerm (p - vanEckNthTerm (p + 1)) = v ∧ vanEckNthTerm (p + 1) < vanEckNthTerm r ∧
        2 * vanEckNthTerm (p + 1) + 2 ≤ r ∧ vanEckNthTerm r < r - 1 - firstOccIn r v)) := by {
  dsimp only
  have hr2 : 2 ≤ r := by_contra (fun _ =>
    absurd (((by { omega } : r = 1) ▸ hst) 0 (by { omega })) (by { decide }))
  have hfo := firstOccIn_spec (N := r) (v := vanEckNthTerm (r - 1))
    (Finset.mem_image_of_mem vanEckNthTerm (Finset.mem_range.mpr (by { omega })))
  have hfo_eq := ((firstOcc_spec vanEckNthTerm (vanEckNthTerm (r - 1))).2.2 _ hfo.2.1).mpr hfo.2.2
  have hzp_le := lastZero_le (r - 1)
  have hzp_pos := lastZero_pos_of_ge_one (r - 1) (by { omega })
  rcases isVanEckFrom_strictRecord_post_zero_and_add_two vanEckNthTerm 0 r (lastZero (r - 1))
    (vanEckNthTerm_isVanEckFrom 0) hr hst (by { omega }) (vanEck_lastZero_is_zero (r - 1))
    (fun k hk1 hk2 => no_zero_after_lastZero (r - 1) k hk1 (by { omega })) with
    ⟨hpos, hz1, _, heq2, hr2_eq, hge2, _, hcons, _, hfr_le⟩
  refine ⟨hr2, hpos, hz1, hr2_eq, hge2, by { omega }, heq2, hcons, ?_⟩
  rcases (isVanEckFrom_strictRecord_generator_dichotomy _ 0 (vanEckNthTerm_isVanEckFrom 0)).1 r hr
    hst (Nat.zero_le _) with h1 | h2
  · rw [hfo_eq] at h1
    exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, (hfr_le h1.1).2⟩
  · rw [hfo_eq] at h2
    exact Or.inr ⟨h2.1, by { omega }, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩
}

/-- **Kernel-Certified Strict-Record Archetypes of `vanEckNthTerm`** (`r = 2, 4, 9, 23`). -/
theorem vanEck_strictRecord_archetype_witnesses :
    (IsStrictRecordAt vanEckNthTerm 2 ∧ (vanEckNthTerm 1 = 0 ∧ vanEckNthTerm 2 < vanEckNthTerm 4 ∧
      vanEckNthTerm 6 = 2)) ∧
    (IsStrictRecordAt vanEckNthTerm 4 ∧ (0 < vanEckNthTerm 2 ∧ 2 * vanEckNthTerm 2 + 2 = 4 ∧
      vanEckNthTerm 6 = vanEckNthTerm 4 ∧ vanEckNthTerm 7 = 2)) ∧
    (IsStrictRecordAt vanEckNthTerm 9 ∧ (vanEckNthTerm 3 = 0 ∧
      vanEckNthTerm 9 = 8 - firstOccIn 9 (vanEckNthTerm 8) ∧ vanEckNthTerm 11 < vanEckNthTerm 9)) ∧
    (IsStrictRecordAt vanEckNthTerm 23 ∧ (0 < vanEckNthTerm 14 ∧
      vanEckNthTerm (13 - vanEckNthTerm 14) = vanEckNthTerm 22 ∧
      vanEckNthTerm 14 < vanEckNthTerm 23 ∧ vanEckNthTerm 25 < vanEckNthTerm 23)) := by {
  have h := fun m (hm : 1 ≤ m) => (isStrictRecordAt_iff_prefixMaxFn_lt vanEckNthTerm hm).mpr
  exact ⟨⟨h 2 (by { omega }) (by { decide }), by { decide }⟩, ⟨h 4 (by { omega }) (by { decide }),
    by { decide }⟩, ⟨h 9 (by { omega }) (by { decide }), by { decide }⟩,
    ⟨h 23 (by { omega }) (by { decide +kernel }), by { decide +kernel }⟩⟩ }

end R08Sub01
