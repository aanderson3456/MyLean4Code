/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Crystal B04 — Facet F1: Zero-Parity Locking & Bounded Zero-Parity Subtrack Under `OnlyEvenFrom`.
-/
import Roads.R05.Sub05
import Roads.Road08_DormancyAndGrowthJump

open R05Sub05

/-- **Parity-Flip Equivalences**: incrementing flips parity mod `2`, giving `(m + 1) % 2 = r % 2 ↔
m % 2 ≠ r % 2` and its contrapositive. -/
lemma b04_f1_mod_two_succ_iff (m r : ℕ) :
    (m + 1) % 2 ≠ m % 2 ∧
      ((m + 1) % 2 = r % 2 ↔ m % 2 ≠ r % 2) ∧ ((m + 1) % 2 ≠ r % 2 ↔ m % 2 = r % 2) := by {
  have hflip : (m + 1) % 2 ≠ m % 2 := by {
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [hm]
      exact Nat.one_ne_zero
    · rw [hm]
      exact Nat.zero_ne_one
  }
  have hiff : (m + 1) % 2 = r % 2 ↔ m % 2 ≠ r % 2 := by {
    refine ⟨fun h1 h2 => hflip (h1.trans h2.symm), fun hne => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rcases Nat.mod_two_eq_zero_or_one r with hr | hr
      · exact False.elim (hne (hm.trans hr.symm))
      · rw [Nat.add_mod, hm, hr]
    · rcases Nat.mod_two_eq_zero_or_one r with hr | hr
      · rw [Nat.add_mod, hm, hr]
      · exact False.elim (hne (hm.trans hr.symm))
  }
  exact ⟨hflip, hiff, (not_congr hiff).trans Decidable.not_not⟩
}

/-- **Zero-Parity Locking**: under `IsVanEckFrom g M_0` and `OnlyEvenFrom g A` (`M_0 ≤ A ≤ z_0`)
with `g z_0 = 0`, every subsequent zero `z ≥ z_0` satisfies `z % 2 = z_0 % 2`. -/
theorem b04_f1_zeros_locked_to_parity (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∀ z ≥ z_0, g z = 0 → z % 2 = z_0 % 2 := by {
  intro z hz_ge hz
  have hmax : max M_0 A ≤ z_0 := max_le (Nat.le_trans hMA hAz) hAz
  exact onlyEvenFrom_same_parity_of_eq g M_0 A z z_0 h_rec h_ev
    (Nat.le_trans hmax hz_ge) hmax (hz.trans hz0.symm)
}

/-- **Positive Next Term & Same-Parity Back-Pointer**: for `m ≥ z_0` with `m % 2 = z_0 % 2`,
`(m + 1) % 2 ≠ z_0 % 2`, `0 < g (m + 1) ≤ m`, `g (m - g (m + 1)) = g m`, and same-parity anchor. -/
theorem b04_f1_zero_parity_pos_next_and_same_parity_anchor (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∀ m ≥ z_0, m % 2 = z_0 % 2 →
      (m + 1) % 2 ≠ z_0 % 2 ∧ 0 < g (m + 1) ∧ g (m + 1) ≤ m ∧
        g (m - g (m + 1)) = g m ∧ (m - g (m + 1)) % 2 = z_0 % 2 := by {
  intro m hm_ge hm_par
  have hsucc_ne : (m + 1) % 2 ≠ z_0 % 2 := (b04_f1_mod_two_succ_iff m z_0).2.2.mpr hm_par
  have hpos : 0 < g (m + 1) := Nat.pos_of_ne_zero (fun hz1 =>
    hsucc_ne (b04_f1_zeros_locked_to_parity g M_0 A z_0 h_rec h_ev hMA hAz hz0
      (m + 1) (Nat.le_succ_of_le hm_ge) hz1))
  have hmA : A ≤ m := Nat.le_trans hAz hm_ge
  rcases (onlyEvenFrom_backPtr_parity_eq g M_0 A m h_rec h_ev (Nat.le_trans hMA hmA)
      (Nat.le_succ_of_le hmA)).2 hpos with ⟨hle, hg_eq, hpar_eq, _⟩
  exact ⟨hsucc_ne, hpos, hle, hg_eq, hpar_eq.trans hm_par⟩
}

/-- **Prefix Origin of the Zero-Parity Subtrack**: by strong induction on `m`, every `g m` with
`m % 2 = z_0 % 2` already occurred at some `p ≤ z_0` with `p % 2 = z_0 % 2`. -/
theorem b04_f1_zero_parity_subtrack_origin (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∀ m, m % 2 = z_0 % 2 → ∃ p ≤ z_0, p % 2 = z_0 % 2 ∧ g p = g m := by {
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_par
    rcases le_or_gt m z_0 with hm_le | hm_gt
    · exact ⟨m, hm_le, hm_par, rfl⟩
    · rcases b04_f1_zero_parity_pos_next_and_same_parity_anchor g M_0 A z_0 h_rec h_ev
        hMA hAz hz0 m (Nat.le_of_lt hm_gt) hm_par with ⟨_, hpos, hle, hval, hpar⟩
      rcases ih (m - g (m + 1)) (Nat.sub_lt (Nat.lt_of_lt_of_le hpos hle) hpos) hpar with
        ⟨p, hp_le, hp_par, hp_eq⟩
      exact ⟨p, hp_le, hp_par, hp_eq.trans hval⟩
}

/-- **Global Bound on the Zero-Parity Subtrack**: for every `m : ℕ` with `m % 2 = z_0 % 2`,
`g m ≤ prefixMaxFn g z_0`. -/
theorem b04_f1_zero_parity_subtrack_bounded (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∀ m, m % 2 = z_0 % 2 → g m ≤ prefixMaxFn g z_0 := by {
  intro m hm_par
  rcases b04_f1_zero_parity_subtrack_origin g M_0 A z_0 h_rec h_ev hMA hAz hz0 m hm_par with
    ⟨p, hp_le, _, hp_eq⟩
  rw [← hp_eq]
  exact Nat.le_trans ((le_prefixMaxFn_and_mono g).1 p) ((le_prefixMaxFn_and_mono g).2 p z_0 hp_le)
}

/-- **Strict-Record Opposite-Parity & Bounded-Generator Lock**: every strict record `m ≥ z_0` has
`z_0 < m`, `g (m + 1) = 0`, `m % 2 ≠ z_0 % 2`, `(m - 1) % 2 = z_0 % 2`, and bounded `g (m - 1)`. -/
theorem b04_f1_strictRecord_opposite_parity_and_bounded_gen (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∀ m ≥ z_0, IsStrictRecordAt g m →
      z_0 < m ∧ g (m + 1) = 0 ∧ m % 2 ≠ z_0 % 2 ∧
        (m - 1) % 2 = z_0 % 2 ∧ g (m - 1) ≤ prefixMaxFn g z_0 := by {
  intro m hm_ge h_strict
  have hz_next : g (m + 1) = 0 := isVanEckFrom_strictRecord_forces_next_zero g M_0 m h_rec
    (Nat.le_trans hMA (Nat.le_trans hAz hm_ge)) h_strict
  have hsucc_par : (m + 1) % 2 = z_0 % 2 := b04_f1_zeros_locked_to_parity g M_0 A z_0 h_rec h_ev
    hMA hAz hz0 (m + 1) (Nat.le_succ_of_le hm_ge) hz_next
  have hm_ne : m % 2 ≠ z_0 % 2 := (b04_f1_mod_two_succ_iff m z_0).2.1.mp hsucc_par
  have hm_gt : z_0 < m := lt_of_le_of_ne hm_ge (fun heq => hm_ne (congrArg (· % 2) heq.symm))
  have hm1_par : (m - 1) % 2 = z_0 % 2 := (b04_f1_mod_two_succ_iff (m - 1) z_0).2.2.mp (by {
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le z_0) hm_gt))]
    exact hm_ne
  })
  exact ⟨hm_gt, hz_next, hm_ne, hm1_par,
    b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev hMA hAz hz0 (m - 1) hm1_par⟩
}

/-- **Unbounded `OnlyEvenFrom` Locked-Subtrack Hub**: any unbounded `IsVanEckFrom g M_0` with
`OnlyEvenFrom g A` (`M_0 ≤ A`) has a zero `z_0 ≥ A` locking zeros, subtrack, and strict records. -/
theorem b04_f1_onlyEvenFrom_unbounded_locked_subtrack (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (h_unb : ∀ B, ∃ j, B < g j) :
    ∃ z_0 ≥ A, g z_0 = 0 ∧ (∀ z ≥ z_0, g z = 0 → z % 2 = z_0 % 2) ∧
      (∀ m, m % 2 = z_0 % 2 → g m ≤ prefixMaxFn g z_0) ∧
      (∀ m ≥ z_0, IsStrictRecordAt g m →
        g (m + 1) = 0 ∧ m % 2 ≠ z_0 % 2 ∧ g (m - 1) ≤ prefixMaxFn g z_0) := by {
  rcases isVanEckFrom_infinite_zeros_of_unbounded g M_0 h_rec h_unb A with ⟨z_0, hz0_gt, hz0⟩
  have hAz : A ≤ z_0 := Nat.le_of_lt hz0_gt
  refine ⟨z_0, hAz, hz0, b04_f1_zeros_locked_to_parity g M_0 A z_0 h_rec h_ev hMA hAz hz0,
    b04_f1_zero_parity_subtrack_bounded g M_0 A z_0 h_rec h_ev hMA hAz hz0, fun m hm hst => ?_⟩
  rcases b04_f1_strictRecord_opposite_parity_and_bounded_gen g M_0 A z_0 h_rec h_ev
    hMA hAz hz0 m hm hst with ⟨_, hz1, hne, _, hgen⟩
  exact ⟨hz1, hne, hgen⟩
}
