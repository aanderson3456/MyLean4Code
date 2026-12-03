/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 08: Prefix-Max Jumps, Dormancy Anatomy, Pre-Cut Anchor Depletion, and `limsup a(n)/n` (`[D5]`).
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom
import LimSup

/-!
## Section 1: Strict Global Record Anatomy & Unboundedness Equivalence
-/

/-- `IsStrictRecordAt g m` holds when `g m` strictly exceeds every earlier value `g i` (`i < m`). -/
def IsStrictRecordAt (g : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i < m, g i < g m

/-- `prefixMaxFn g n` is attained at some index `m ≤ n`. -/
lemma exists_mem_eq_prefixMaxFn (g : ℕ → ℕ) (n : ℕ) :
    ∃ m ≤ n, g m = prefixMaxFn g n := by {
  induction n with
  | zero =>
    exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨m, hm_le, hm_eq⟩
    simp only [prefixMaxFn]
    rcases le_total (prefixMaxFn g k) (g (k + 1)) with hle | hge
    · exact ⟨k + 1, le_rfl, (max_eq_right hle).symm⟩
    · exact ⟨m, Nat.le_succ_of_le hm_le, hm_eq.trans (max_eq_left hge).symm⟩
}

/-- `prefixMaxFn vanEckNthTerm` agrees everywhere with `vanEckPrefixMax`. -/
lemma prefixMaxFn_vanEckNthTerm_eq (n : ℕ) :
    prefixMaxFn vanEckNthTerm n = vanEckPrefixMax n := by {
  apply Nat.le_antisymm
  · exact (prefixMaxFn_le_iff vanEckNthTerm n (vanEckPrefixMax n)).mpr
      (fun k hk => vanEckNthTerm_le_prefixMax n k hk)
  · rcases vanEckPrefixMax_mem n with ⟨m, hm_le, hm_eq⟩
    have hpm := le_prefixMaxFn_and_mono vanEckNthTerm
    rw [← hm_eq]
    exact le_trans (hpm.1 m) (hpm.2 m n hm_le)
}

/-- For `1 ≤ m`, `IsStrictRecordAt g m` is equivalent to `prefixMaxFn g (m - 1) < g m`. -/
lemma isStrictRecordAt_iff_prefixMaxFn_lt (g : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsStrictRecordAt g m ↔ prefixMaxFn g (m - 1) < g m := by {
  have hpm := le_prefixMaxFn_and_mono g
  constructor
  · intro hrec
    rcases exists_mem_eq_prefixMaxFn g (m - 1) with ⟨i, hi_le, hi_eq⟩
    rw [← hi_eq]
    exact hrec i (by { omega })
  · intro hlt i hi
    exact lt_of_le_of_lt (le_trans (hpm.1 i) (hpm.2 i (m - 1) (by { omega }))) hlt
}

/-- Unconditional Record-Forces-Next-Zero Lemma: in *any* `IsVanEckFrom g M_0` sequence (with or
without `2`s), every strict record at `m ≥ M_0` is immediately followed by `g (m + 1) = 0`. -/
theorem isVanEckFrom_strictRecord_forces_next_zero (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 ≤ m) (h_strict : IsStrictRecordAt g m) :
    g (m + 1) = 0 := by {
  exact (isVanEckFrom_zero_iff_first_occ g M_0 m h_rec hm).mpr
    (fun i hi => ne_of_lt (h_strict i hi))
}

/-- Unconditional corollary for `vanEckNthTerm`: every strict record index `m` is immediately
followed by `vanEckNthTerm (m + 1) = 0`. -/
theorem vanEck_strictRecord_forces_next_zero (m : ℕ)
    (h_strict : IsStrictRecordAt vanEckNthTerm m) :
    vanEckNthTerm (m + 1) = 0 := by {
  exact isVanEckFrom_strictRecord_forces_next_zero vanEckNthTerm 0 m
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le m) h_strict
}

/-- Generator decomposition of any positive strict record `m ≥ M_0 + 1`: `g (m + 1) = 0` and
`g m` is the dormancy gap of `g (m - 1)` from its prior anchor `m - 1 - g m`. -/
theorem isVanEckFrom_strictRecord_generator_decomp (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 1 ≤ m) (h_strict : IsStrictRecordAt g m) :
    0 < g m ∧ g (m + 1) = 0 ∧ m - 1 - g m < m - 1 ∧
      g (m - 1 - g m) = g (m - 1) ∧
      ∀ k, m - 1 - g m < k → k < m - 1 → g k ≠ g (m - 1) := by {
  have hpos : 0 < g m := Nat.lt_of_le_of_lt (Nat.zero_le (g 0)) (h_strict 0 (by { omega }))
  have hz : g (m + 1) = 0 :=
    isVanEckFrom_strictRecord_forces_next_zero g M_0 m h_rec (by { omega }) h_strict
  have hsub : m - 1 + 1 = m := by { omega }
  have hpos' : 0 < g (m - 1 + 1) := by {
    rw [hsub]
    exact hpos
  }
  have hl := isVanEckFrom_pos_link g M_0 (m - 1) h_rec (by { omega }) hpos'
  rw [hsub] at hl
  exact ⟨hpos, hz, by { omega }, hl.2.1, hl.2.2⟩
}

/-- Unboundedness of `IsVanEckFrom g M_0` is equivalent to infinitely many strict global record
jumps (each immediately followed by `0`). -/
theorem isVanEckFrom_unbounded_iff_infinite_strictRecords (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    (∀ B, ∃ j, B < g j) ↔ ∀ K, ∃ m > K, IsStrictRecordAt g m ∧ g (m + 1) = 0 := by {
  have hpm := le_prefixMaxFn_and_mono g
  constructor
  · intro hunb K
    classical
    let L := max K M_0
    have hex : ∃ j, prefixMaxFn g L < g j := hunb (prefixMaxFn g L)
    let m := Nat.find hex
    have hm_gt_val : prefixMaxFn g L < g m := Nat.find_spec hex
    have hm_gt_L : L < m := by {
      by_contra hle
      have h1 := le_trans (hpm.1 m) (hpm.2 m L (Nat.le_of_not_lt hle))
      omega
    }
    have hstrict : IsStrictRecordAt g m := by {
      intro i hi
      have hi_le : g i ≤ prefixMaxFn g L := le_of_not_gt (Nat.find_min hex hi)
      exact lt_of_le_of_lt hi_le hm_gt_val
    }
    exact ⟨m, by { omega }, hstrict,
      isVanEckFrom_strictRecord_forces_next_zero g M_0 m h_rec (by { omega }) hstrict⟩
  · intro hrec_inf B
    have hex_rec : ∀ t, ∃ r > B, t ≤ g r := by {
      intro t
      induction t with
      | zero =>
        rcases hrec_inf B with ⟨m, hm_gt, _, _⟩
        exact ⟨m, hm_gt, Nat.zero_le _⟩
      | succ t ih =>
        rcases ih with ⟨r, hr_gt, htr⟩
        rcases hrec_inf r with ⟨m', hm'_gt, hst', _⟩
        exact ⟨m', Nat.lt_trans hr_gt hm'_gt,
          Nat.succ_le_of_lt (lt_of_le_of_lt htr (hst' r hm'_gt))⟩
    }
    rcases hex_rec (B + 1) with ⟨r, _, hgt⟩
    exact ⟨r, by { omega }⟩
}

/-- Any unbounded `IsVanEckFrom g M_0` sequence unconditionally contains infinitely many zeros. -/
theorem isVanEckFrom_infinite_zeros_of_unbounded (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_unb : ∀ B, ∃ j, B < g j) :
    ∀ K, ∃ z > K, g z = 0 := by {
  intro K
  rcases (isVanEckFrom_unbounded_iff_infinite_strictRecords g M_0 h_rec).mp h_unb K with
    ⟨m, hm_gt, _, hz⟩
  exact ⟨m + 1, by { omega }, hz⟩
}

/-- Specialized to `vanEckNthTerm`: every `2`-free prefix-max jump `(z_prev, z)` satisfies the
sharpened anchor inequality `(z - 2 - vanEckNthTerm (z - 1)) + 3 ≤ z_prev` (strengthening
`no_twos_prefixMax_jump_requires_dormant_generator`'s `+ 1 < z_prev`) and dormancy across
`[z_prev - 2, z - 2)`. -/
theorem vanEck_no_twos_jump_anchor_le_zprev_sub_three (N_0 z_prev z : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2)
    (hzp_pos : 0 < z_prev) (hzp_gt : N_0 < z_prev)
    (hzp : vanEckNthTerm z_prev = 0) (hz : vanEckNthTerm z = 0) (hlt : z_prev < z)
    (h_nz : ∀ k, z_prev < k → k < z → vanEckNthTerm k ≠ 0)
    (h_jump : vanEckPrefixMax z_prev < vanEckPrefixMax z) :
    (z - 2 - vanEckNthTerm (z - 1)) + 3 ≤ z_prev ∧
      ∀ j, z_prev - 2 ≤ j → j < z - 2 → vanEckNthTerm j ≠ vanEckNthTerm (z - 2) := by {
  have hj' : prefixMaxFn vanEckNthTerm z_prev < prefixMaxFn vanEckNthTerm z := by {
    rw [prefixMaxFn_vanEckNthTerm_eq, prefixMaxFn_vanEckNthTerm_eq]
    exact h_jump
  }
  have hd := isVanEckFrom_record_jump_anchor_identity vanEckNthTerm N_0 z_prev z
    rfl (vanEckNthTerm_isVanEckFrom N_0) h_no_twos hzp_pos (by { omega }) hlt hzp hz h_nz hj'
  refine ⟨hd.2.2.1, ?_⟩
  intro j hj1 hj2
  exact hd.2.2.2.2.1 j (by { omega }) hj2
}

/-- Previous-Record Crossing Lemma: whenever `(z - 1) - r_prev ≤ g (z - 1)` (e.g., when
`z - 1 - r_prev ≤ prefixMaxFn g z_prev + 1`), the dormant anchor `p = z - 2 - g (z - 1)` lies
strictly before the previous record index `r_prev`. -/
lemma isVanEckFrom_jump_crosses_prev_record (g : ℕ → ℕ) (M_0 r_prev z : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : M_0 + 2 ≤ z) (hr_pos : 1 ≤ r_prev)
    (hpos : 0 < g (z - 1)) (h_span : z - 1 - r_prev ≤ g (z - 1)) :
    z - 2 - g (z - 1) < r_prev := by {
  have hsub : z - 2 + 1 = z - 1 := by { omega }
  have hpos' : 0 < g (z - 2 + 1) := by {
    rw [hsub]
    exact hpos
  }
  have hl := (isVanEckFrom_pos_link g M_0 (z - 2) h_rec (by { omega }) hpos').1
  rw [hsub] at hl
  omega
}

/-!
## Section 2: Pre-Cut Anchor Depletion & Stabilization Horizon Theory
-/

/-- Monotonicity of `fromPreAnchorIdx g A N` in the right endpoint `N`. -/
lemma fromPreAnchorIdx_mono (g : ℕ → ℕ) (A : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    fromPreAnchorIdx g A N₁ ⊆ fromPreAnchorIdx g A N₂ := by {
  intro p hp
  have hf := Finset.mem_filter.mp hp
  rcases hf.2.2 with ⟨q, hq, hq_eq⟩
  have hqi := Finset.mem_Ico.mp hq
  exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1, ⟨q, Finset.mem_Ico.mpr ⟨hqi.1, by { omega }⟩, hq_eq⟩⟩
}

/-- Every pre-cut anchor in `fromPreAnchorIdx g A N` is a frontier element of `[0, A)`. -/
lemma fromPreAnchorIdx_subset_lastIdx_zero (g : ℕ → ℕ) (A N : ℕ) :
    fromPreAnchorIdx g A N ⊆ fromLastIdx g 0 A := by {
  intro p hp
  have hf := Finset.mem_filter.mp hp
  have hp_lt := Finset.mem_range.mp hf.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le p, hp_lt⟩, hf.2.1⟩
}

/-- Uniform cardinality ceiling: `#(fromPreAnchorIdx g A N) ≤ #((range A).image g) ≤ A`. -/
lemma fromPreAnchorIdx_card_le_seen_and_cut (g : ℕ → ℕ) (A N : ℕ) :
    (fromPreAnchorIdx g A N).card ≤ ((Finset.range A).image g).card ∧
      (fromPreAnchorIdx g A N).card ≤ A := by {
  have hsub := Finset.card_le_card (fromPreAnchorIdx_subset_lastIdx_zero g A N)
  rw [fromLastIdx_card_eq_image_card g 0 A, Nat.Ico_zero_eq_range] at hsub
  have himg : ((Finset.range A).image g).card ≤ A := by {
    exact le_trans Finset.card_image_le (by { rw [Finset.card_range] })
  }
  exact ⟨hsub, le_trans hsub himg⟩
}

/-- Universal Pre-Cut Anchor Stabilization & Extinction Theorem: for *any* sequence `g` and cut
`A`, `fromPreAnchorIdx g A N` stabilizes at a finite horizon `N_stab ≥ A`, and every `[0, A)`
frontier index outside `fromPreAnchorIdx g A N_stab` is permanently extinct on `[A, ∞)`. -/
theorem exists_preAnchor_stabilization_horizon (g : ℕ → ℕ) (A : ℕ) :
    ∃ N_stab ≥ A,
      (∀ N ≥ N_stab, fromPreAnchorIdx g A N = fromPreAnchorIdx g A N_stab) ∧
      (∀ p ∈ fromLastIdx g 0 A \ fromPreAnchorIdx g A N_stab, ∀ m ≥ A, g m ≠ g p) := by {
  classical
  let S := (fromLastIdx g 0 A).filter (fun p => ∃ q, A ≤ q ∧ g q = g p)
  let f : ℕ → ℕ := fun p => if hp : ∃ q, A ≤ q ∧ g q = g p then Nat.find hp + 1 else A
  let N_stab := max A (S.sup f)
  have hA_le : A ≤ N_stab := le_max_left A (S.sup f)
  have hmem_stab : ∀ p ∈ fromLastIdx g 0 A, (∃ q, A ≤ q ∧ g q = g p) →
      p ∈ fromPreAnchorIdx g A N_stab := by {
    intro p hpL hex
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpL, hex⟩
    have hf_le : f p ≤ N_stab :=
      le_trans (Finset.le_sup (f := f) hpS) (le_max_right A (S.sup f))
    have hfeq : f p = Nat.find hex + 1 := dif_pos hex
    have hsp := Nat.find_spec hex
    have hL := Finset.mem_filter.mp hpL
    have hp_lt : p < A := (Finset.mem_Ico.mp hL.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hL.2, ?_⟩
    exact ⟨Nat.find hex, Finset.mem_Ico.mpr ⟨hsp.1, by { omega }⟩, hsp.2⟩
  }
  refine ⟨N_stab, hA_le, ?_, ?_⟩
  · intro N hN
    apply Finset.Subset.antisymm
    · intro p hpN
      have hpL := fromPreAnchorIdx_subset_lastIdx_zero g A N hpN
      rcases (Finset.mem_filter.mp hpN).2.2 with ⟨q, hq, hq_eq⟩
      exact hmem_stab p hpL ⟨q, (Finset.mem_Ico.mp hq).1, hq_eq⟩
    · exact fromPreAnchorIdx_mono g A hN
  · intro p hp_diff m hm h_eq
    have hsd := Finset.mem_sdiff.mp hp_diff
    exact hsd.2 (hmem_stab p hsd.1 ⟨m, hm, h_eq⟩)
}

/-- Post-Stabilization Cut Barrier: once `fromPreAnchorIdx g A ·` stabilizes at `N_stab ≥ A`
(`M_0 ≤ A`), no link at `m ≥ N_stab` crosses back before `A`, forcing `g (m + 1) ≤ m - A`. -/
theorem isVanEckFrom_no_cross_cut_after_stab (g : ℕ → ℕ) (M_0 A N_stab m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hstab_ge : A ≤ N_stab)
    (h_stab : ∀ N ≥ N_stab, fromPreAnchorIdx g A N = fromPreAnchorIdx g A N_stab)
    (hm : N_stab ≤ m) :
    (0 < g (m + 1) → A ≤ m - g (m + 1)) ∧ g (m + 1) ≤ m - A := by {
  have hptr : 0 < g (m + 1) → A ≤ m - g (m + 1) := by {
    intro hpos
    have hl := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) hpos
    by_contra hltA
    let p := m - g (m + 1)
    have hp_mem : p ∈ fromPreAnchorIdx g A (m + 1) := by {
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega }), ?_, ?_⟩
      · intro q hq
        have hqi := Finset.mem_Ioo.mp hq
        rw [hl.2.1]
        exact hl.2.2 q hqi.1 (by { omega })
      · exact ⟨m, Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hl.2.1.symm⟩
    }
    rw [h_stab (m + 1) (by { omega })] at hp_mem
    rcases (Finset.mem_filter.mp hp_mem).2.2 with ⟨q, hq, hq_eq⟩
    have hqi := Finset.mem_Ico.mp hq
    exact hl.2.2 q (by { omega }) (by { omega }) (hq_eq.trans hl.2.1)
  }
  refine ⟨hptr, ?_⟩
  by_cases hpos : 0 < g (m + 1)
  · have ha := hptr hpos
    have hle := (isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) hpos).1
    omega
  · omega
}

/-- Stabilized Windowed Distinct-Value Formula: for all `N ≥ N_stab`, the distinct-value count on
`[A, N)` equals zeros in `(A, N]` plus the fixed integer `#(fromPreAnchorIdx g A N_stab)`. -/
theorem isVanEckFrom_seen_card_stabilized (g : ℕ → ℕ) (M_0 A N_stab N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hN : N_stab ≤ N)
    (h_stab : ∀ M ≥ N_stab, fromPreAnchorIdx g A M = fromPreAnchorIdx g A N_stab) :
    ((Finset.Ico A N).image g).card =
      ((Finset.Ioc A N).filter (fun n => g n = 0)).card +
        (fromPreAnchorIdx g A N_stab).card := by {
  rw [← h_stab N hN]
  exact isVanEckFrom_seen_card_eq_zeros_add_anchors g M_0 A N h_rec hA
}

/-- Post-Depletion Dormant-Generator Record Cascade: in *any* unbounded `2`-free `IsVanEckFrom`
tail (`g 0 = 0`), for every anchor floor `B`, index floor `K`, and height floor `V`, there is a
consecutive-zero record jump `(z_prev, z)` whose dormant anchor `p = z - 2 - g (z - 1)` is
simultaneously pushed above `B` (by pre-cut depletion) and below `z_prev - 3` (by `2`-freeness). -/
theorem isVanEckFrom_two_free_infinite_depletion_jumps (g : ℕ → ℕ) (M_0 B K V : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2)
    (h_unb : ∀ C, ∃ j, C < g j) :
    ∃ z_prev z, K < z_prev ∧ M_0 ≤ z_prev ∧ z_prev < z ∧
      g z_prev = 0 ∧ g z = 0 ∧ (∀ k, z_prev < k → k < z → g k ≠ 0) ∧
      V < prefixMaxFn g z_prev ∧ prefixMaxFn g z_prev < prefixMaxFn g z ∧
      prefixMaxFn g z = g (z - 1) ∧
      B ≤ z - 2 - g (z - 1) ∧ (z - 2 - g (z - 1)) + 3 ≤ z_prev ∧
      g (z - 2 - g (z - 1)) = g (z - 2) := by {
  have hzeros := isVanEckFrom_infinite_zeros_of_unbounded g M_0 h_rec h_unb
  rcases exists_preAnchor_stabilization_horizon g (max M_0 B) with ⟨N_stab, hstab_ge, hstab, _⟩
  rcases infinite_record_jumps_of_zeros_and_unbounded g hzeros h_unb
    (max K (max M_0 N_stab)) V with
    ⟨z_prev, z, hgt, hlt, hzp0, hz0, hgap, hV, hjump⟩
  have hid := isVanEckFrom_record_jump_anchor_identity g M_0 z_prev z
    hg0 h_rec h_no2 (by { omega }) (by { omega }) hlt hzp0 hz0 hgap hjump
  have hzgap := isVanEckFrom_zero_gap_eq_and_ge_three g M_0 z_prev z
    hg0 h_rec h_no2 (by { omega }) (by { omega }) hlt hzp0 hz0 hgap
  have hcut := isVanEckFrom_no_cross_cut_after_stab g M_0 (max M_0 B) N_stab (z - 2)
    h_rec (le_max_left M_0 B) hstab_ge hstab (by { omega })
  have hsub : z - 2 + 1 = z - 1 := by { omega }
  have hpos : 0 < g (z - 2 + 1) := by {
    rw [hsub]
    omega
  }
  have hB_le : B ≤ z - 2 - g (z - 1) := by {
    have ha := hcut.1 hpos
    rw [hsub] at ha
    exact le_trans (le_max_right M_0 B) ha
  }
  exact ⟨z_prev, z, by { omega }, by { omega }, hlt, hzp0, hz0, hgap, hV, hjump,
    hid.1, hB_le, hid.2.2.1, hid.2.2.2.1⟩
}

/-!
## Section 3: `[D5]` (`limsup a(n)/n = 1`), Anchor-Wakeup Equivalence & Forever-Death
-/

/-- Predicate `limsup_{m → ∞} g(m) / m = 1` in subtraction-safe integer form (`[D5]`). -/
def HasLimSupRatioOne (g : ℕ → ℕ) : Prop :=
  ∀ N k, 1 ≤ k → ∃ m > N, (k - 1) * m ≤ k * g m

/-- Late Pre-Cut Wakeup Lemma: if some pre-cut anchor `p < A` wakes up in `[k * A, M)` (`M_0 ≤ A`,
`1 ≤ k`), its earliest return `m ∈ [k * A, M)` emits `g (m + 1) > m - A`, achieving
`(k - 1) * (m + 1) ≤ k * g (m + 1)`. -/
theorem late_preAnchor_wakeup_gives_high_ratio (g : ℕ → ℕ) (M_0 A k M : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hk : 1 ≤ k) (hM : k * A < M)
    (h_ne : fromPreAnchorIdx g A (k * A) ≠ fromPreAnchorIdx g A M) :
    ∃ m, k * A ≤ m ∧ m < M ∧ m - A < g (m + 1) ∧ (k - 1) * (m + 1) ≤ k * g (m + 1) := by {
  classical
  have hsub := fromPreAnchorIdx_mono g A (Nat.le_of_lt hM)
  have hex_p : ∃ p ∈ fromPreAnchorIdx g A M, p ∉ fromPreAnchorIdx g A (k * A) := by {
    by_contra hall
    push Not at hall
    exact h_ne (Finset.Subset.antisymm hsub hall)
  }
  rcases hex_p with ⟨p, hpM, hp_not⟩
  have hpf := Finset.mem_filter.mp hpM
  have hp_lt : p < A := Finset.mem_range.mp hpf.1
  rcases hpf.2.2 with ⟨q0, hq0, hq0_eq⟩
  have hq0i := Finset.mem_Ico.mp hq0
  rcases exists_next_occ_from g p A M ⟨q0, by { omega }, hq0i.1, hq0i.2, hq0_eq⟩ with
    ⟨m, hpm, hAm, hmM, hm_eq, hm_min⟩
  have hkm : k * A ≤ m := by {
    by_contra hlt
    exact hp_not (Finset.mem_filter.mpr
      ⟨hpf.1, hpf.2.1, ⟨m, Finset.mem_Ico.mpr ⟨hAm, by { omega }⟩, hm_eq⟩⟩)
  }
  have hno : ∀ j, p < j → j < m → g j ≠ g m := by {
    intro j hpj hjm
    rw [hm_eq]
    by_cases hjA : A ≤ j
    · exact hm_min j hpj hjA hjm
    · exact hpf.2.1 j (Finset.mem_Ioo.mpr ⟨hpj, by { omega }⟩)
  }
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p m h_rec (by { omega }) hpm hm_eq.symm hno
  have hadd : g (m + 1) + p = m := by { omega }
  have hrat : (k - 1) * (m + 1) ≤ k * g (m + 1) := by {
    cases k with
    | zero => omega
    | succ k' =>
      change k' * (m + 1) ≤ (k' + 1) * g (m + 1)
      nlinarith
  }
  exact ⟨m, hkm, hmM, by { omega }, hrat⟩
}

/-- Helper extracting the cut `A`, witness `m`, and anchor `p < A` from `(k + 1) * g n ≥ k * n`. -/
lemma high_ratio_step_cut_spec (g : ℕ → ℕ) (M_0 B k n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k) (hBM : M_0 ≤ B)
    (hn_gt : (k + 1) * (B + 1) < n)
    (h_ineq : ((k + 1) - 1) * n ≤ (k + 1) * g n) :
    ∃ A m p, B ≤ A ∧ p < A ∧ A ≤ m ∧ k * A ≤ m ∧
      g p = g m ∧ ∀ j, p < j → j < m → g j ≠ g m := by {
  have hg_pos : 0 < g n := by {
    by_contra h0
    have hz : g n = 0 := by { omega }
    rw [hz, mul_zero] at h_ineq
    have hpos : 0 < ((k + 1) - 1) * n := Nat.mul_pos (by { omega }) (by { omega })
    omega
  }
  have hBn : B < n := lt_of_le_of_lt (by { nlinarith }) hn_gt
  have hm_pos : 0 < g (n - 1 + 1) := by {
    rw [show n - 1 + 1 = n by { omega }]
    exact hg_pos
  }
  have hl := isVanEckFrom_pos_link g M_0 (n - 1) h_rec (by { omega }) hm_pos
  have hkm : k * max B ((n - 1) - g (n - 1 + 1) + 1) ≤ n - 1 := by {
    by_cases hpB : B ≤ (n - 1) - g (n - 1 + 1) + 1
    · rw [max_eq_right hpB]
      have hadd : g (n - 1 + 1) + ((n - 1) - g (n - 1 + 1)) = n - 1 := Nat.add_sub_of_le hl.1
      have hineq' : k * n ≤ (k + 1) * g (n - 1 + 1) := by {
        rw [← show (k + 1) - 1 = k by { omega }, show n - 1 + 1 = n by { omega }]
        exact h_ineq
      }
      have hn1 : (n - 1) + 1 = n := by { omega }
      nlinarith
    · rw [max_eq_left (by { omega })]
      have hltB : k * B + 1 ≤ (k + 1) * (B + 1) := by { nlinarith }
      omega
  }
  have hp1 := le_max_right B ((n - 1) - g (n - 1 + 1) + 1)
  refine ⟨max B ((n - 1) - g (n - 1 + 1) + 1), n - 1, (n - 1) - g (n - 1 + 1),
    le_max_left _ _, by { omega }, le_trans (Nat.le_mul_of_pos_left _ hk) hkm, hkm,
    hl.2.1, hl.2.2⟩
}

/-- Converse Wakeup Construction: `HasLimSupRatioOne g` produces cuts `A > N` (`M_0 ≤ A`) whose
pre-cut anchor set strictly grows after `k * A`. -/
lemma high_ratio_gives_late_preAnchor_wakeup (g : ℕ → ℕ) (M_0 N k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_lim : HasLimSupRatioOne g) (hk : 1 ≤ k) :
    ∃ A > N, M_0 ≤ A ∧ ∃ M > k * A,
      fromPreAnchorIdx g A (k * A) ⊂ fromPreAnchorIdx g A M := by {
  rcases h_lim ((k + 1) * (max M_0 (N + 1) + 1)) (k + 1) (by { omega }) with ⟨n, hn_gt, h_ineq⟩
  rcases high_ratio_step_cut_spec g M_0 (max M_0 (N + 1)) k n h_rec hk
    (le_max_left M_0 (N + 1)) hn_gt h_ineq with
    ⟨A, m, p, hBA, hpA, hAm, hkm, hgp, hno⟩
  have hBM : M_0 ≤ max M_0 (N + 1) := le_max_left M_0 (N + 1)
  have hBN : N + 1 ≤ max M_0 (N + 1) := le_max_right M_0 (N + 1)
  have hp_in : p ∈ fromPreAnchorIdx g A (m + 1) := by {
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpA, ?_, ?_⟩
    · intro q hq
      have hqi := Finset.mem_Ioo.mp hq
      rw [hgp]
      exact hno q hqi.1 (by { omega })
    · exact ⟨m, Finset.mem_Ico.mpr ⟨hAm, by { omega }⟩, hgp.symm⟩
  }
  have hp_out : p ∉ fromPreAnchorIdx g A (k * A) := by {
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2.2 with ⟨q, hq, hq_eq⟩
    have hqi := Finset.mem_Ico.mp hq
    exact hno q (by { omega }) (lt_of_lt_of_le hqi.2 hkm) (hq_eq.trans hgp)
  }
  refine ⟨A, by { omega }, by { omega }, m + 1, lt_of_le_of_lt hkm (Nat.lt_succ_self m), ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨fromPreAnchorIdx_mono g A (Nat.le_succ_of_le hkm), fun heq => hp_out (heq ▸ hp_in)⟩
}

/-- Exact Pre-Cut Wakeup Characterization of `limsup g(n)/n = 1` for `IsVanEckFrom g M_0`. -/
theorem isVanEckFrom_limsup_ratio_one_iff_unbounded_wakeup (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    HasLimSupRatioOne g ↔
      ∀ N k, 1 ≤ k → ∃ A > N, M_0 ≤ A ∧ ∃ M > k * A,
        fromPreAnchorIdx g A (k * A) ⊂ fromPreAnchorIdx g A M := by {
  constructor
  · exact fun h_lim N k hk => high_ratio_gives_late_preAnchor_wakeup g M_0 N k h_rec h_lim hk
  · intro hwake N k hk
    rcases hwake N k hk with ⟨A, hAN, hAM0, M, hMkA, hssub⟩
    rcases late_preAnchor_wakeup_gives_high_ratio g M_0 A k M h_rec hAM0 hk hMkA
      (ne_of_ssubset hssub) with ⟨m, hkm, _, _, hrat⟩
    have hAN_lt : N < m + 1 := by { nlinarith }
    exact ⟨m + 1, hAN_lt, hrat⟩
}

/-- Exact Pre-Cut Wakeup Characterization of `[D5]` (`round2_limsup_ratio_one`) for
`vanEckNthTerm`. -/
theorem vanEck_limsup_ratio_one_iff_unbounded_wakeup :
    (∀ N k, 1 ≤ k → ∃ m > N, (k - 1) * m ≤ k * vanEckNthTerm m) ↔
      ∀ N k, 1 ≤ k → ∃ A > N, ∃ M > k * A,
        fromPreAnchorIdx vanEckNthTerm A (k * A) ⊂ fromPreAnchorIdx vanEckNthTerm A M := by {
  have hiff := isVanEckFrom_limsup_ratio_one_iff_unbounded_wakeup vanEckNthTerm 0
    (vanEckNthTerm_isVanEckFrom 0)
  unfold HasLimSupRatioOne at hiff
  rw [hiff]
  constructor
  · intro h N k hk
    rcases h N k hk with ⟨A, hAN, _, M, hM, hss⟩
    exact ⟨A, hAN, M, hM, hss⟩
  · intro h N k hk
    rcases h N k hk with ⟨A, hAN, M, hM, hss⟩
    exact ⟨A, hAN, Nat.zero_le A, M, hM, hss⟩
}

/-- Exact Dormancy-Horizon Forever-Death Theorem: under `∀ n > N, k * g n < (k - 1) * n`
(`1 ≤ k`), any occurrence `g p` (`max M_0 N ≤ k * p + k - 1`) that fails to reappear inside the
finite horizon `(p, k * p + k - 1)` is permanently extinct (`∀ m > p, g m ≠ g p`). -/
theorem sublinear_limsup_forever_death (g : ℕ → ℕ) (M_0 N k p : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k)
    (h_sub : ∀ n > N, k * g n < (k - 1) * n)
    (hp_hor : max M_0 N ≤ k * p + k - 1)
    (h_dorm : ∀ j, p < j → j < k * p + k - 1 → g j ≠ g p) :
    ∀ m > p, g m ≠ g p := by {
  intro m0 hm0 h_eq0
  classical
  have hex : ∃ m, p < m ∧ g m = g p := ⟨m0, hm0, h_eq0⟩
  let m := Nat.find hex
  have hsp := Nat.find_spec hex
  have hmin : ∀ j, p < j → j < m → g j ≠ g m := by {
    intro j hpj hjm hjeq
    exact Nat.find_min hex hjm ⟨hpj, hjeq.trans hsp.2⟩
  }
  have hm_ge : k * p + k - 1 ≤ m := by {
    by_contra hlt
    exact h_dorm m hsp.1 (by { omega }) hsp.2
  }
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p m h_rec
    (le_trans (le_max_left M_0 N) (le_trans hp_hor hm_ge)) hsp.1 hsp.2.symm hmin
  have hlt_sub := h_sub (m + 1) (by {
    have hN : N ≤ k * p + k - 1 := le_trans (le_max_right M_0 N) hp_hor
    omega
  })
  rw [hgap] at hlt_sub
  have hadd : (m - p) + p = m := by { omega }
  cases k with
  | zero => omega
  | succ k' =>
    change (k' + 1) * (m - p) < k' * (m + 1) at hlt_sub
    have hkp : (k' + 1) * p + (k' + 1) - 1 = (k' + 1) * p + k' := by { omega }
    rw [hkp] at hm_ge
    nlinarith
}

/-- Window-Absence Forever-Death Theorem: under `∀ n > N, k * g n < (k - 1) * n` (`1 ≤ k`), for
*every* cut `A` with `max M_0 N ≤ k * A`, any value `v` seen in `[0, A)` (even `g 0`!) that is
absent from `[A, k * A)` never appears at or after `A` in the entire infinite sequence. -/
theorem sublinear_limsup_window_absence_forever_death (g : ℕ → ℕ) (M_0 N k A v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k)
    (h_sub : ∀ n > N, k * g n < (k - 1) * n)
    (hA_hor : max M_0 N ≤ k * A)
    (h_seen : ∃ i < A, g i = v)
    (h_abs : ∀ j, A ≤ j → j < k * A → g j ≠ v) :
    ∀ m ≥ A, g m ≠ v := by {
  intro m0 hm0 h_eq0
  classical
  let S := (Finset.range A).filter (fun i => g i = v)
  rcases h_seen with ⟨i0, hi0, hi0_eq⟩
  have hSne : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hi0_eq⟩⟩
  let p := S.max' hSne
  have hp_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hp_lt : p < A := Finset.mem_range.mp hp_mem.1
  have hex : ∃ m, A ≤ m ∧ g m = v := ⟨m0, hm0, h_eq0⟩
  let m := Nat.find hex
  have hsp := Nat.find_spec hex
  have hkm : k * A ≤ m := by {
    by_contra hlt
    exact h_abs m hsp.1 (by { omega }) hsp.2
  }
  have hno : ∀ j, p < j → j < m → g j ≠ g m := by {
    intro j hpj hjm hjeq
    have hjv : g j = v := hjeq.trans hsp.2
    by_cases hjA : j < A
    · have hj_le := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjA, hjv⟩)
      omega
    · exact Nat.find_min hex hjm ⟨by { omega }, hjv⟩
  }
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p m h_rec
    (le_trans (le_max_left M_0 N) (le_trans hA_hor hkm)) (by { omega })
    (hp_mem.2.trans hsp.2.symm) hno
  have hlt_sub := h_sub (m + 1) (by {
    have hN : N ≤ k * A := le_trans (le_max_right M_0 N) hA_hor
    omega
  })
  rw [hgap] at hlt_sub
  have hadd : (m - p) + p = m := by { omega }
  cases k with
  | zero => omega
  | succ k' =>
    change (k' + 1) * (m - p) < k' * (m + 1) at hlt_sub
    nlinarith
}

/-- Uniform `k * A` Anchor Stabilization under Sublinear `LimSup`: if `k * g n < (k - 1) * n` for
all `n > N` (`1 ≤ k`), then for every cut `A` with `max M_0 N ≤ k * A` and every `M ≥ k * A`,
`fromPreAnchorIdx g A M = fromPreAnchorIdx g A (k * A)`. -/
theorem sublinear_limsup_uniform_preAnchor_cutoff (g : ℕ → ℕ) (M_0 N k A M : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k)
    (h_sub : ∀ n > N, k * g n < (k - 1) * n)
    (hA_hor : max M_0 N ≤ k * A) (hM : k * A ≤ M) :
    fromPreAnchorIdx g A M = fromPreAnchorIdx g A (k * A) := by {
  apply Finset.Subset.antisymm
  · intro p hpM
    by_contra hp_out
    have hpf := Finset.mem_filter.mp hpM
    have hp_lt : p < A := Finset.mem_range.mp hpf.1
    have habs : ∀ j, A ≤ j → j < k * A → g j ≠ g p := by {
      intro j hj1 hj2 hjeq
      exact hp_out (Finset.mem_filter.mpr
        ⟨hpf.1, hpf.2.1, ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hjeq⟩⟩)
    }
    have hdead := sublinear_limsup_window_absence_forever_death g M_0 N k A (g p)
      h_rec hk h_sub hA_hor ⟨p, hp_lt, rfl⟩ habs
    rcases hpf.2.2 with ⟨q, hq, hq_eq⟩
    exact hdead q (Finset.mem_Ico.mp hq).1 hq_eq
  · exact fromPreAnchorIdx_mono g A hM
}

/-- Helper: if every occurrence index has a strictly later occurrence, every seen value recurs past
any horizon `B`. -/
lemma recurrent_after_any_horizon (g : ℕ → ℕ) (h_inf : ∀ i, ∃ m > i, g m = g i)
    (i B : ℕ) : ∃ m ≥ B, g m = g i := by {
  induction B with
  | zero =>
    exact ⟨i, Nat.zero_le i, rfl⟩
  | succ b ih =>
    rcases ih with ⟨m, hm_ge, hm_eq⟩
    rcases h_inf m with ⟨m', hm'_gt, hm'_eq⟩
    exact ⟨m', by { omega }, hm'_eq.trans hm_eq⟩
}

/-- Recurrence + Sublinear `LimSup` Forces Complete Window Compression: if no seen value ever dies
(`∀ i, ∃ m > i, g m = g i`) and `k * g n < (k - 1) * n` for all `n > N` (`1 ≤ k`), then *every*
value seen in `[0, k * A)` must appear in `[A, k * A)`, capping `#Seen(k * A) ≤ (k - 1) * A`. -/
theorem sublinear_limsup_seen_compressed_if_recurrent (g : ℕ → ℕ) (M_0 N k A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk : 1 ≤ k)
    (h_sub : ∀ n > N, k * g n < (k - 1) * n)
    (hA_hor : max M_0 N ≤ k * A)
    (h_inf : ∀ i, ∃ m > i, g m = g i) :
    (Finset.range (k * A)).image g = (Finset.Ico A (k * A)).image g ∧
      ((Finset.range (k * A)).image g).card ≤ (k - 1) * A := by {
  have heq_img : (Finset.range (k * A)).image g = (Finset.Ico A (k * A)).image g := by {
    apply Finset.Subset.antisymm
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have hi_lt : i < k * A := Finset.mem_range.mp hi
      by_cases hiA : A ≤ i
      · exact Finset.mem_image_of_mem g (Finset.mem_Ico.mpr ⟨hiA, hi_lt⟩)
      · by_contra hnot
        have habs : ∀ j, A ≤ j → j < k * A → g j ≠ g i := by {
          intro j hj1 hj2 hjeq
          exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hjeq⟩)
        }
        have hdead := sublinear_limsup_window_absence_forever_death g M_0 N k A (g i)
          h_rec hk h_sub hA_hor ⟨i, by { omega }, rfl⟩ habs
        rcases recurrent_after_any_horizon g h_inf i A with ⟨m, hmA, hmeq⟩
        exact hdead m hmA hmeq
    · exact Finset.image_subset_image (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
  }
  refine ⟨heq_img, ?_⟩
  rw [heq_img]
  have hcard : ((Finset.Ico A (k * A)).image g).card ≤ (Finset.Ico A (k * A)).card :=
    Finset.card_image_le
  rw [Nat.card_Ico] at hcard
  have hsub_mul : k * A - A = (k - 1) * A := by {
    cases k with
    | zero => omega
    | succ k' =>
      rw [Nat.succ_mul]
      exact Nat.add_sub_cancel (k' * A) A
  }
  rw [hsub_mul] at hcard
  exact hcard
}

/-- Record-Anchor Ratio Bridge to `[D5]`: if arbitrarily late strict records `m` (`M_0 + 1 ≤ m`)
have relative anchor `k * (m - 1 - g m) + k ≤ m` (`p / m → 0`, empirically `0.0101` at `m ≈ 2e6`),
then `HasLimSupRatioOne g` (`limsup g(n)/n = 1`) holds unconditionally. -/
theorem limsup_ratio_one_of_small_record_anchors (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_small : ∀ N k, 1 ≤ k → ∃ m > max N M_0,
      IsStrictRecordAt g m ∧ k * (m - 1 - g m) + k ≤ m) :
    HasLimSupRatioOne g := by {
  intro N k hk
  rcases h_small N k hk with ⟨m, hm_gt, _hstrict, hkp⟩
  have hNM : N ≤ max N M_0 := le_max_left N M_0
  have hMM : M_0 ≤ max N M_0 := le_max_right N M_0
  have hle : g m ≤ m - 1 := by {
    have hs := isVanEckFrom_succ_le g M_0 (m - 1) h_rec (by { omega })
    have h1 : m - 1 + 1 = m := by { omega }
    rw [h1] at hs
    exact hs
  }
  have hadd : g m + (m - 1 - g m) = m - 1 := Nat.add_sub_of_le hle
  have hm1 : (m - 1) + 1 = m := by { omega }
  refine ⟨m, by { omega }, ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    change k' * m ≤ (k' + 1) * g m
    nlinarith
}

/-!
## Section 4: Disjoint Dormancy-Interval Cooldown Packing for `IsVanEckFrom`
-/

/-- Disjoint Dormancy Intervals for `IsVanEckFrom g M_0`: any two post-cut emissions
`M_0 + 2 ≤ z < z'` with `0 < g (z' - 1)` sharing generator `g (z - 2) = g (z' - 2)` have disjoint
dormancy intervals `[z - 2 - g (z - 1), z - 2)` and `[z' - 2 - g (z' - 1), z' - 2)`. -/
lemma isVanEckFrom_dormancy_intervals_disjoint (g : ℕ → ℕ) (M_0 z z' : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : M_0 + 2 ≤ z) (hlt : z < z')
    (hpos' : 0 < g (z' - 1)) (hsame : g (z - 2) = g (z' - 2)) :
    z - 2 ≤ z' - 2 - g (z' - 1) ∧
      Disjoint (Finset.Ico (z - 2 - g (z - 1)) (z - 2))
        (Finset.Ico (z' - 2 - g (z' - 1)) (z' - 2)) := by {
  have hsub' : z' - 2 + 1 = z' - 1 := by { omega }
  have hpos'' : 0 < g (z' - 2 + 1) := by {
    rw [hsub']
    exact hpos'
  }
  have hl' := isVanEckFrom_pos_link g M_0 (z' - 2) h_rec (by { omega }) hpos''
  rw [hsub'] at hl'
  have hle : z - 2 ≤ z' - 2 - g (z' - 1) := by {
    by_contra hgt
    exact hl'.2.2 (z - 2) (by { omega }) (by { omega }) hsame
  }
  refine ⟨hle, Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)⟩
  have h1 := Finset.mem_Ico.mp hx1
  have h2 := Finset.mem_Ico.mp hx2
  omega
}

/-- Single-Generator Dormancy Sum Packing for `IsVanEckFrom g M_0`: across any finite set `S` of
indices `z ∈ [M_0 + 2, B]` with `0 < g (z - 1)`, `g (z - 2) = v`, and `A_0 ≤ z - 2 - g (z - 1)`,
the total emitted value sum satisfies `∑_{z ∈ S} g (z - 1) ≤ (B - 2) - A_0`. -/
theorem isVanEckFrom_single_gen_dormancy_sum_le (g : ℕ → ℕ) (M_0 v A_0 B : ℕ) (S : Finset ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (hS : ∀ z ∈ S, M_0 + 2 ≤ z ∧ z ≤ B ∧ 0 < g (z - 1) ∧ g (z - 2) = v ∧
      A_0 ≤ z - 2 - g (z - 1)) :
    (∑ z ∈ S, g (z - 1)) ≤ (B - 2) - A_0 := by {
  let I : ℕ → Finset ℕ := fun z => Finset.Ico (z - 2 - g (z - 1)) (z - 2)
  have hpw : (S : Set ℕ).PairwiseDisjoint I := by {
    intro z hz z' hz' hne
    rcases lt_trichotomy z z' with hlt | heq | hgt
    · exact (isVanEckFrom_dormancy_intervals_disjoint g M_0 z z' h_rec (hS z hz).1 hlt
        (hS z' hz').2.2.1 ((hS z hz).2.2.2.1.trans (hS z' hz').2.2.2.1.symm)).2
    · exact False.elim (hne heq)
    · exact (isVanEckFrom_dormancy_intervals_disjoint g M_0 z' z h_rec (hS z' hz').1 hgt
        (hS z hz).2.2.1 ((hS z' hz').2.2.2.1.trans (hS z hz).2.2.2.1.symm)).2.symm
  }
  have hsub : S.biUnion I ⊆ Finset.Ico A_0 (B - 2) := by {
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨z, hz, hxI⟩
    have hxi := Finset.mem_Ico.mp hxI
    have hp := hS z hz
    exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
  }
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hpw, Nat.card_Ico] at hcard
  have hsum : (∑ z ∈ S, (I z).card) = ∑ z ∈ S, g (z - 1) := by {
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hp := hS z hz
    have h1 : z - 2 + 1 = z - 1 := by { omega }
    have hpos1 : 0 < g (z - 2 + 1) := by {
      rw [h1]
      exact hp.2.2.1
    }
    have hle := (isVanEckFrom_pos_link g M_0 (z - 2) h_rec (by { omega }) hpos1).1
    rw [h1] at hle
    change (Finset.Ico (z - 2 - g (z - 1)) (z - 2)).card = g (z - 1)
    rw [Nat.card_Ico]
    omega
  }
  rw [hsum] at hcard
  exact hcard
}

/-- Single-Generator Window Cooldown Bound for `IsVanEckFrom g M_0`: if every `z ∈ S` lies in
`[max (M_0 + 2) A, B]` with `g (z - 2) = v` and `H < g (z - 1)`, then
`(S.card - 1) * (H + 1) ≤ B - A` and `S.card * (H + 1) ≤ (B - A) + (H + 1)`. -/
theorem isVanEckFrom_single_gen_window_cooldown_bound (g : ℕ → ℕ) (M_0 v H A B : ℕ)
    (S : Finset ℕ) (h_rec : IsVanEckFrom g M_0)
    (hS : ∀ z ∈ S, M_0 + 2 ≤ z ∧ A ≤ z ∧ z ≤ B ∧ g (z - 2) = v ∧ H < g (z - 1)) :
    (S.card - 1) * (H + 1) ≤ B - A ∧ S.card * (H + 1) ≤ (B - A) + (H + 1) := by {
  by_cases hne : S.Nonempty
  · let z_0 := S.min' hne
    have hz0_mem : z_0 ∈ S := Finset.min'_mem S hne
    have hz0_p := hS z_0 hz0_mem
    have her : ∀ z ∈ S.erase z_0, M_0 + 2 ≤ z ∧ z ≤ B ∧ 0 < g (z - 1) ∧ g (z - 2) = v ∧
        z_0 - 2 ≤ z - 2 - g (z - 1) := by {
      intro z hz
      have hzm := Finset.mem_of_mem_erase hz
      have hp := hS z hzm
      have hlt : z_0 < z :=
        lt_of_le_of_ne (Finset.min'_le S z hzm) (Finset.ne_of_mem_erase hz).symm
      have hdisj := isVanEckFrom_dormancy_intervals_disjoint g M_0 z_0 z h_rec hz0_p.1 hlt
        (by { omega }) (hz0_p.2.2.2.1.trans hp.2.2.2.1.symm)
      exact ⟨hp.1, hp.2.2.1, by { omega }, hp.2.2.2.1, hdisj.1⟩
    }
    have hsum := isVanEckFrom_single_gen_dormancy_sum_le g M_0 v (z_0 - 2) B (S.erase z_0)
      h_rec her
    have hlow : (S.erase z_0).card * (H + 1) ≤ ∑ z ∈ S.erase z_0, g (z - 1) := by {
      have hle : (∑ _z ∈ S.erase z_0, (H + 1)) ≤ ∑ z ∈ S.erase z_0, g (z - 1) :=
        Finset.sum_le_sum (fun z hz => (hS z (Finset.mem_of_mem_erase hz)).2.2.2.2)
      rw [Finset.sum_const, smul_eq_mul] at hle
      exact hle
    }
    rw [Finset.card_erase_of_mem hz0_mem] at hlow
    have hcpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    have hmul : S.card * (H + 1) = (S.card - 1) * (H + 1) + (H + 1) := by {
      calc S.card * (H + 1) = ((S.card - 1) + 1) * (H + 1) := by {
            rw [Nat.sub_add_cancel hcpos]
          }
        _ = (S.card - 1) * (H + 1) + (H + 1) := Nat.succ_mul (S.card - 1) (H + 1)
    }
    exact ⟨by { omega }, by { omega }⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    simp
}

/-- Palette Window Cooldown Bound for `IsVanEckFrom g M_0`: if every `z ∈ J` lies in
`[max (M_0 + 2) A, B]` with generator `g (z - 2) ∈ P` and `H < g (z - 1)`, then
`J.card * (H + 1) ≤ P.card * ((B - A) + (H + 1))`. -/
theorem isVanEckFrom_palette_window_cooldown_bound (g : ℕ → ℕ) (M_0 H A B : ℕ)
    (P J : Finset ℕ) (h_rec : IsVanEckFrom g M_0)
    (hJ : ∀ z ∈ J, M_0 + 2 ≤ z ∧ A ≤ z ∧ z ≤ B ∧ g (z - 2) ∈ P ∧ H < g (z - 1)) :
    J.card * (H + 1) ≤ P.card * ((B - A) + (H + 1)) := by {
  have hmaps : ∀ z ∈ J, g (z - 2) ∈ P := fun z hz => (hJ z hz).2.2.2.1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := J) (t := P)
    (g := fun z => g (z - 2)) hmaps (fun _ => H + 1)
  rw [Finset.sum_const, smul_eq_mul] at hfib
  have hup : (∑ v ∈ P, ∑ _z ∈ J.filter (fun z => g (z - 2) = v), (H + 1)) ≤
      ∑ _v ∈ P, ((B - A) + (H + 1)) := by {
    refine Finset.sum_le_sum (fun v _ => ?_)
    rw [Finset.sum_const, smul_eq_mul]
    refine (isVanEckFrom_single_gen_window_cooldown_bound g M_0 v H A B _ h_rec ?_).2
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzJ, hzv⟩
    have hp := hJ z hzJ
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hzv, hp.2.2.2.2⟩
  }
  rw [hfib, Finset.sum_const, smul_eq_mul] at hup
  exact hup
}

/-- Sharpened `(W - 1)` Generator-Palette Cooldown Bound for `2`-free `IsVanEckFrom g M_0` tails:
since `g (z - 2) ≠ 2` for `z ≥ M_0 + 2`, any set `J` of emissions in `[A, B]` (`M_0 + 2 ≤ z`) with
`1 ≤ g (z - 2) ≤ W` (`2 ≤ W`) and `H < g (z - 1)` satisfies
`J.card * (H + 1) ≤ (W - 1) * ((B - A) + (H + 1))`. -/
theorem isVanEckFrom_two_free_palette_cooldown_bound (g : ℕ → ℕ) (M_0 W H A B : ℕ)
    (J : Finset ℕ) (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j ≥ M_0, g j ≠ 2) (hW : 2 ≤ W)
    (hJ : ∀ z ∈ J, M_0 + 2 ≤ z ∧ A ≤ z ∧ z ≤ B ∧ 1 ≤ g (z - 2) ∧ g (z - 2) ≤ W ∧
      H < g (z - 1)) :
    J.card * (H + 1) ≤ (W - 1) * ((B - A) + (H + 1)) := by {
  let P := (Finset.Icc 1 W).erase 2
  have hbnd := isVanEckFrom_palette_window_cooldown_bound g M_0 H A B P J h_rec
    (fun z hz => by {
      have hp := hJ z hz
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.2⟩
      exact Finset.mem_erase.mpr
        ⟨h_no2 (z - 2) (by { omega }), Finset.mem_Icc.mpr ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩⟩
    })
  rw [(twoFreePalette_card W hW).1] at hbnd
  exact hbnd
}

/-- Sharpened `(W - 1)` `2`-Free Jump Cooldown Bound for `vanEckNthTerm` (improving the `W` factor
in `no_twos_finite_palette_jump_window_bound` to `W - 1` for `2 ≤ W`). -/
theorem vanEck_no_twos_sharpened_palette_jump_bound (N_0 z_0 W H A B : ℕ) (J : Finset ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (hW : 2 ≤ W)
    (hz0_gt : N_0 + 2 ≤ z_0) (hz0 : vanEckNthTerm z_0 = 0)
    (hH : H ≤ vanEckPrefixMax z_0)
    (hJ : ∀ z ∈ J, z_0 < z ∧ A ≤ z ∧ z ≤ B ∧ vanEckNthTerm z = 0 ∧
      vanEckNthTerm (z - 2) ≤ W ∧ vanEckPrefixMax (lastZero (z - 1)) < vanEckPrefixMax z) :
    J.card * (H + 1) ≤ (W - 1) * ((B - A) + (H + 1)) := by {
  refine isVanEckFrom_two_free_palette_cooldown_bound vanEckNthTerm (N_0 + 1) W H A B J
    (vanEckNthTerm_isVanEckFrom (N_0 + 1)) (fun j hj => h_no_twos j (by { omega })) hW ?_
  intro z hz
  have hp := hJ z hz
  let zp := lastZero (z - 1)
  have hzp_le : zp ≤ z - 1 := lastZero_le (z - 1)
  have hzp0 : vanEckNthTerm zp = 0 := vanEck_lastZero_is_zero (z - 1)
  have hz0_le : z_0 ≤ zp := by {
    by_contra hc
    exact no_zero_after_lastZero (z - 1) z_0 (by { omega }) (by { omega }) hz0
  }
  have hgap : ∀ k, zp < k → k < z → vanEckNthTerm k ≠ 0 :=
    fun k hk1 hk2 => no_zero_after_lastZero (z - 1) k hk1 (by { omega })
  have hdorm := no_twos_prefixMax_jump_requires_dormant_generator N_0 z zp
    h_no_twos (by { omega }) hp.2.2.2.1 (by { omega }) hzp0 (by { omega }) hgap hp.2.2.2.2.2
  have hmono := vanEckPrefixMax_mono z_0 zp hz0_le
  have hH_lt : H < vanEckNthTerm (z - 1) :=
    lt_of_le_of_lt (le_trans hH hmono) (hp.2.2.2.2.2.trans_eq hdorm.1)
  exact ⟨by { omega }, hp.2.1, hp.2.2.1, hdorm.2.1, hp.2.2.2.2.1, hH_lt⟩
}

/-!
## Section 5: Generalized & Sharpened Quadratic `LimSup √n` Growth Bounds
-/

/-- Post-cut birth count bound: for `g 0 = 0` and `IsVanEckFrom g M_0`, `m ↦ g m` maps
`fromZeroIdx g (max M_0 1) z` injectively into `Finset.Icc 1 (prefixMaxFn g z)` (`0` is excluded
because `g 0 = 0`), yielding `#(fromZeroIdx g (max M_0 1) z) ≤ prefixMaxFn g z`. -/
lemma isVanEckFrom_fromZeroIdx_card_le_prefixMax (g : ℕ → ℕ) (M_0 z : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) :
    (fromZeroIdx g (max M_0 1) z).card ≤ prefixMaxFn g z := by {
  have hpm := le_prefixMaxFn_and_mono g
  have hinj : Set.InjOn g (fromZeroIdx g (max M_0 1) z : Set ℕ) := by {
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Finset.mem_filter.mp hm₁
    have h2 := Finset.mem_filter.mp hm₂
    have h1i := Finset.mem_Ico.mp h1.1
    have h2i := Finset.mem_Ico.mp h2.1
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hf2 := (isVanEckFrom_zero_iff_first_occ g M_0 m₂ h_rec (by { omega })).mp h2.2
      exact False.elim (hf2 m₁ hlt heq)
    · rfl
    · have hf1 := (isVanEckFrom_zero_iff_first_occ g M_0 m₁ h_rec (by { omega })).mp h1.2
      exact False.elim (hf1 m₂ hgt heq.symm)
  }
  have hsub : (fromZeroIdx g (max M_0 1) z).image g ⊆ Finset.Icc 1 (prefixMaxFn g z) := by {
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    have hf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hf.1
    have hfirst := (isVanEckFrom_zero_iff_first_occ g M_0 m h_rec (by { omega })).mp hf.2
    have hnz : g m ≠ 0 := fun hz0 => hfirst 0 (by { omega }) (hg0.trans hz0.symm)
    have hle : g m ≤ prefixMaxFn g z := le_trans (hpm.1 m) (hpm.2 m z (by { omega }))
    exact Finset.mem_Icc.mpr ⟨by { omega }, hle⟩
  }
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc
  omega
}

/-- `2`-Free Post-Cut Birth Count Bound: excluding `2` from `[1, prefixMaxFn g z]` (`2 ≤ prefixMax`)
sharpens `#(fromZeroIdx g (max M_0 1) z)` to `prefixMaxFn g z - 1`. -/
lemma isVanEckFrom_two_free_fromZeroIdx_card_le (g : ℕ → ℕ) (M_0 z : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j ≥ max M_0 1, g j ≠ 2)
    (hV2 : 2 ≤ prefixMaxFn g z) :
    (fromZeroIdx g (max M_0 1) z).card ≤ prefixMaxFn g z - 1 := by {
  have hpm := le_prefixMaxFn_and_mono g
  have hinj : Set.InjOn g (fromZeroIdx g (max M_0 1) z : Set ℕ) := by {
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Finset.mem_filter.mp hm₁
    have h2 := Finset.mem_filter.mp hm₂
    have h1i := Finset.mem_Ico.mp h1.1
    have h2i := Finset.mem_Ico.mp h2.1
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact False.elim (((isVanEckFrom_zero_iff_first_occ g M_0 m₂ h_rec
        (by { omega })).mp h2.2) m₁ hlt heq)
    · rfl
    · exact False.elim (((isVanEckFrom_zero_iff_first_occ g M_0 m₁ h_rec
        (by { omega })).mp h1.2) m₂ hgt heq.symm)
  }
  let P := (Finset.Icc 1 (prefixMaxFn g z)).erase 2
  have hsub : (fromZeroIdx g (max M_0 1) z).image g ⊆ P := by {
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    have hf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hf.1
    have hfirst := (isVanEckFrom_zero_iff_first_occ g M_0 m h_rec (by { omega })).mp hf.2
    have hnz : g m ≠ 0 := fun hz0 => hfirst 0 (by { omega }) (hg0.trans hz0.symm)
    have hle : g m ≤ prefixMaxFn g z := le_trans (hpm.1 m) (hpm.2 m z (by { omega }))
    exact Finset.mem_erase.mpr ⟨h_no2 m hmi.1, Finset.mem_Icc.mpr ⟨by { omega }, hle⟩⟩
  }
  have hc := Finset.card_le_card hsub
  have h2mem : 2 ∈ Finset.Icc 1 (prefixMaxFn g z) := Finset.mem_Icc.mpr ⟨by { omega }, hV2⟩
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem h2mem, Nat.card_Icc] at hc
  omega
}

/-- Helper incrementing the zero count on `(A, n]` past an earlier zero `A < zp < n`. -/
lemma ioc_zero_card_succ_le (g : ℕ → ℕ) (A zp n : ℕ)
    (hAn : A < n) (hlt : zp < n) (hzn : g n = 0) :
    ((Finset.Ioc A zp).filter (fun k => g k = 0)).card + 1 ≤
      ((Finset.Ioc A n).filter (fun k => g k = 0)).card := by {
  let Z0 := (Finset.Ioc A zp).filter (fun k => g k = 0)
  let Z1 := (Finset.Ioc A n).filter (fun k => g k = 0)
  have hins : insert n Z0 ⊆ Z1 := by {
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx0
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hAn, le_rfl⟩, hzn⟩
    · have hxf := Finset.mem_filter.mp hx0
      have hxi := Finset.mem_Ioc.mp hxf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxi.1, by { omega }⟩, hxf.2⟩
  }
  have hnot : n ∉ Z0 := by {
    intro hmem
    have hxi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1
    omega
  }
  rw [← Finset.card_insert_of_notMem hnot]
  exact Finset.card_le_card hins
}

/-- Telescoping Zero-Chain Span Bound for `IsVanEckFrom g M_0`: if `g 0 = 0`, `g n = 0`
(`max M_0 1 < n`), and `∀ i ≤ n + 1, g i ≤ V`, then `n - max M_0 1` is at most
`#zeros(Ioc (max M_0 1) n) * V`. -/
lemma isVanEckFrom_zero_span_le_card_mul (g : ℕ → ℕ) (M_0 V n : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) :
    max M_0 1 < n → g n = 0 → (∀ i ≤ n + 1, g i ≤ V) →
      n - max M_0 1 ≤ ((Finset.Ioc (max M_0 1) n).filter (fun k => g k = 0)).card * V := by {
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hAn hzn hbnd
    have hBM : M_0 ≤ max M_0 1 := le_max_left M_0 1
    have hB1 : 1 ≤ max M_0 1 := le_max_right M_0 1
    cases h_occ : lastOccBeforeFn g n 0 with
    | none =>
      exact False.elim (((lastOccBeforeFn_eq_none_iff g n 0).mp h_occ) 0 (by { omega }) hg0)
    | some zp =>
      have hsp := lastOccBeforeFn_eq_some_spec g n 0 zp h_occ
      have hgap := isVanEckFrom_eq_gap_of_consec g M_0 zp n h_rec (by { omega }) hsp.1
        (hsp.2.1.trans hzn.symm) (fun k hk1 hk2 hk0 => hsp.2.2 k hk1 hk2 (hk0.trans hzn))
      have hstep_le : n - zp ≤ V := hgap ▸ hbnd (n + 1) le_rfl
      by_cases hzp_le : zp ≤ max M_0 1
      · have hn_mem : n ∈ (Finset.Ioc (max M_0 1) n).filter (fun k => g k = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hAn, le_rfl⟩, hzn⟩
        have hcpos : 1 ≤ ((Finset.Ioc (max M_0 1) n).filter (fun k => g k = 0)).card :=
          Finset.card_pos.mpr ⟨n, hn_mem⟩
        have h1V := Nat.mul_le_mul_right V hcpos
        omega
      · have hih := ih zp hsp.1 (Nat.lt_of_not_ge hzp_le) hsp.2.1
          (fun i hi => hbnd i (by { omega }))
        have hcard_inc := ioc_zero_card_succ_le g (max M_0 1) zp n hAn hsp.1 hzn
        have hmul := Nat.mul_le_mul_right V hcard_inc
        rw [Nat.succ_mul] at hmul
        omega
}

/-- Quadratic Zero-Index Bound for `IsVanEckFrom g M_0`: at any zero `g z = 0` (`z ≥ 0`),
`z ≤ max M_0 1 + prefixMaxFn g z * prefixMaxFn g (z + 1)`. -/
theorem isVanEckFrom_zero_le_sq_prefixMax (g : ℕ → ℕ) (M_0 z : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (hz : g z = 0) :
    z ≤ max M_0 1 + prefixMaxFn g z * prefixMaxFn g (z + 1) := by {
  by_cases hgt : max M_0 1 < z
  · have hpm := le_prefixMaxFn_and_mono g
    have hspan := isVanEckFrom_zero_span_le_card_mul g M_0 (prefixMaxFn g (z + 1)) z hg0 h_rec
      hgt hz (fun i hi => le_trans (hpm.1 i) (hpm.2 i (z + 1) hi))
    rw [← fromZeroIdx_card_eq g (max M_0 1) z] at hspan
    have hcard := isVanEckFrom_fromZeroIdx_card_le_prefixMax g M_0 z hg0 h_rec
    have hmul := Nat.mul_le_mul_right (prefixMaxFn g (z + 1)) hcard
    omega
  · omega
}

/-- `2`-Free Quadratic Zero-Index Sharpening: in a `2`-free `IsVanEckFrom g M_0` tail with
`2 ≤ prefixMaxFn g z`, every zero `g z = 0` satisfies
`z ≤ max M_0 1 + (prefixMaxFn g z - 1) * prefixMaxFn g (z + 1)`. -/
theorem isVanEckFrom_two_free_zero_le_sq_sub_prefixMax (g : ℕ → ℕ) (M_0 z : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j ≥ max M_0 1, g j ≠ 2)
    (hz : g z = 0) (hV2 : 2 ≤ prefixMaxFn g z) :
    z ≤ max M_0 1 + (prefixMaxFn g z - 1) * prefixMaxFn g (z + 1) := by {
  by_cases hgt : max M_0 1 < z
  · have hpm := le_prefixMaxFn_and_mono g
    have hspan := isVanEckFrom_zero_span_le_card_mul g M_0 (prefixMaxFn g (z + 1)) z hg0 h_rec
      hgt hz (fun i hi => le_trans (hpm.1 i) (hpm.2 i (z + 1) hi))
    rw [← fromZeroIdx_card_eq g (max M_0 1) z] at hspan
    have hcard := isVanEckFrom_two_free_fromZeroIdx_card_le g M_0 z hg0 h_rec h_no2 hV2
    have hmul := Nat.mul_le_mul_right (prefixMaxFn g (z + 1)) hcard
    omega
  · omega
}

/-- Generalized & Sharpened `LimSup √n` Theorem for `IsVanEckFrom g M_0`: if `g 0 = 0` and `g` has
infinitely many zeros, then infinitely many `m` satisfy `m ≤ g m * g m + max M_0 1 + 1` (eliminating
the linear `2 * g m` slack from `LimSup.vanEck_limsup_ge_sqrt`). -/
theorem isVanEckFrom_limsup_ge_sqrt (g : ℕ → ℕ) (M_0 : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_zeros : ∀ K, ∃ z > K, g z = 0) :
    ∀ N, ∃ m ≥ N, m ≤ g m * g m + max M_0 1 + 1 := by {
  intro N
  have hpm := le_prefixMaxFn_and_mono g
  let B := max N (prefixMaxFn g M_0)
  rcases h_zeros (B * B + max M_0 1 + 1) with ⟨z, hz_gt, hz0⟩
  have hsq := isVanEckFrom_zero_le_sq_prefixMax g M_0 z hg0 h_rec hz0
  have hmono : prefixMaxFn g z ≤ prefixMaxFn g (z + 1) := hpm.2 z (z + 1) (Nat.le_succ z)
  have hmul : prefixMaxFn g z * prefixMaxFn g (z + 1) ≤
      prefixMaxFn g (z + 1) * prefixMaxFn g (z + 1) :=
    Nat.mul_le_mul_right (prefixMaxFn g (z + 1)) hmono
  rcases exists_mem_eq_prefixMaxFn g (z + 1) with ⟨m, hm_le, hm_eq⟩
  have hgm_sq : B * B < g m * g m := by {
    rw [hm_eq]
    omega
  }
  have hB_lt_gm : B < g m := by { nlinarith }
  have hm_gt_M0 : M_0 < m := by {
    by_contra hle
    have h1 := le_trans (hpm.1 m) (hpm.2 m M_0 (Nat.le_of_not_lt hle))
    have h2 : prefixMaxFn g M_0 ≤ B := le_max_right N (prefixMaxFn g M_0)
    omega
  }
  have hgm_le_m : g m ≤ m := by {
    have h1 : m - 1 + 1 = m := by { omega }
    have hs := isVanEckFrom_succ_le g M_0 (m - 1) h_rec (by { omega })
    rw [h1] at hs
    omega
  }
  have hNB : N ≤ B := le_max_left N (prefixMaxFn g M_0)
  refine ⟨m, by { omega }, ?_⟩
  rw [hm_eq]
  omega
}

/-- Sharpened `LimSup √n` Theorem for `vanEckNthTerm`: infinitely many `m` satisfy
`m ≤ vanEckNthTerm m * vanEckNthTerm m + 2` (removing `+ 2 * a(m)` from `vanEck_limsup_ge_sqrt`). -/
theorem vanEck_sharpened_limsup_ge_sqrt :
    ∀ N, ∃ m ≥ N, m ≤ vanEckNthTerm m * vanEckNthTerm m + 2 := by {
  intro N
  rcases isVanEckFrom_limsup_ge_sqrt vanEckNthTerm 0 rfl (vanEckNthTerm_isVanEckFrom 0)
    infinite_zeros_vanEck N with ⟨m, hm_ge, hm_le⟩
  exact ⟨m, hm_ge, by { omega }⟩
}

/-!
## Section 6: Strengthened Kőnig Reductions & Dormancy Bridges to `InfiniteTwos`
-/

/-- Strengthened Post-Cut Reduction of `InfiniteTwos`: drops the redundant `(∀ K, ∃ z > K, g z = 0)`
hypothesis from `infinite_twos_of_no_post_cut_two_free_tail` (since `IsVanEckFrom` + unboundedness
already forces infinitely many strict record jumps and zeros). -/
theorem infinite_twos_of_no_unbounded_two_free_tail
    (h_no_tail : ∀ (g : ℕ → ℕ) (M_0 : ℕ),
      g 0 = 0 →
      (∀ j ≥ 1, g j ≠ 2) →
      (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ B, ∃ j, B < g j) →
      IsVanEckFrom g M_0 →
      False) :
    (∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) ∧ InfiniteTwos := by {
  refine infinite_twos_of_no_post_cut_two_free_tail (fun g M_0 hg0 hno2 hno11 _ hunb hrec => ?_)
  exact h_no_tail g M_0 hg0 hno2 hno11 hunb hrec
}

/-- Post-Depletion Dormancy-Cascade Reduction of `InfiniteTwos`: to prove `InfiniteTwos`, it
suffices to refute a `2`-free, `(1, 1)`-free `IsVanEckFrom g M_0` tail (`g 0 = 0`) that undergoes
infinitely many strict dormant-generator record jumps `(z_prev, z)` whose anchors `p` satisfy
`B ≤ p` and `p + 3 ≤ z_prev` above arbitrary thresholds `(B, K, V)`. -/
theorem infinite_twos_of_no_post_depletion_jump_cascade
    (h_refute_cascade : ∀ (g : ℕ → ℕ) (M_0 : ℕ),
      g 0 = 0 →
      (∀ j ≥ 1, g j ≠ 2) →
      (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      IsVanEckFrom g M_0 →
      (∀ B K V, ∃ z_prev z, K < z_prev ∧ M_0 ≤ z_prev ∧ z_prev < z ∧
        g z_prev = 0 ∧ g z = 0 ∧ (∀ k, z_prev < k → k < z → g k ≠ 0) ∧
        V < prefixMaxFn g z_prev ∧ prefixMaxFn g z_prev < prefixMaxFn g z ∧
        prefixMaxFn g z = g (z - 1) ∧
        B ≤ z - 2 - g (z - 1) ∧ (z - 2 - g (z - 1)) + 3 ≤ z_prev ∧
        g (z - 2 - g (z - 1)) = g (z - 2)) →
      False) :
    (∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) ∧ InfiniteTwos := by {
  refine infinite_twos_of_no_unbounded_two_free_tail (fun g M_0 hg0 hno2 hno11 hunb hrec => ?_)
  refine h_refute_cascade g M_0 hg0 hno2 hno11 hrec (fun B K V => ?_)
  exact isVanEckFrom_two_free_infinite_depletion_jumps g M_0 B K V hg0 hrec
    (fun j hj => hno2 j (by { omega })) hunb
}
