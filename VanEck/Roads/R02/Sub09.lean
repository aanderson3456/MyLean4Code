import Roads.Road02_SwapEchoDynamics

/-!
# Sub-Road 02.09: Twin-`2` (`(2, 2)`) & `(2, X, 2)` Cascade Anatomy in `vanEckNthTerm`
Refutes `(2, 2, 1, 2)` (`0` hits in `[0, 5 × 10^6)`), proves the shift bijection between
`(2, X, 2)`, `(2, _, _, 2)`, and twin-`2`s (`480` hits in `[0, 10^6)`, first `j = 4, i = 6`) plus
`(2, Y, Z, Y, 2, 4)`, and characterizes `a(i) = 2 ∧ a(i + 1) = 2` via `(X, Y, X, 2, X, 2, 2, 1)`.
-/

namespace R02Sub09

/-- Close `2`-repeat equivalence & shift bijection (`M_0 ≤ j + 1`): step-2 repeats `(2, X, 2)`,
step-3 repeats `(2, _, _, 2)`, and shifted twin-`2`s at `j + 2` are mutually equivalent. -/
theorem isVanEckFrom_close_two_repeat_iff (g : ℕ → ℕ) (M_0 j : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hj : M_0 ≤ j + 1) :
    ((g j = 2 ∧ g (j + 2) = 2) ↔ (g j = 2 ∧ g (j + 3) = 2)) ∧
      ((g j = 2 ∧ g (j + 2) = 2) ↔ (g (j + 2) = 2 ∧ g (j + 3) = 2)) := by {
  have h23 : (g j = 2 ∧ g (j + 2) = 2) ↔ (g j = 2 ∧ g (j + 3) = 2) := by {
    constructor
    · rintro ⟨h0, h2⟩
      have hno11 : ¬ (g j = 1 ∧ g (j + 1) = 1) := by { omega }
      exact ⟨h0, (isVanEckFrom_add_three_eq_two_iff g M_0 j h_rec hno11 hj).mpr (h0.trans h2.symm)⟩
    · rintro ⟨h0, h3⟩
      have hno11 : ¬ (g j = 1 ∧ g (j + 1) = 1) := by { omega }
      have heq := (isVanEckFrom_add_three_eq_two_iff g M_0 j h_rec hno11 hj).mp h3
      exact ⟨h0, heq.symm.trans h0⟩
  }
  refine ⟨h23, ?_⟩
  constructor
  · exact fun h => ⟨h.2, (h23.mp h).2⟩
  · rintro ⟨h2, h3⟩
    have hl := isVanEckFrom_pos_link g M_0 (j + 2) h_rec (by { omega }) (by {
      rw [show j + 2 + 1 = j + 3 by { omega }]
      omega
    })
    rw [show j + 2 + 1 = j + 3 by { omega }, show j + 2 - g (j + 3) = j by { omega }] at hl
    exact ⟨hl.2.1.trans h2, h2⟩
}

/-- Unconditional refutation of `(2, 2, 1, 2)`: any post-cut twin-`2` (`M_0 ≤ i + 1`) emits
`g (i + 2) = 1` and strictly forbids `g (i + 3) = 2`. -/
theorem isVanEckFrom_twin_two_emits_one_ne_two (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1) (h0 : g i = 2) (h1 : g (i + 1) = 2) :
    g (i + 2) = 1 ∧ g (i + 3) ≠ 2 := by {
  have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec hi (h0.trans h1.symm)
  refine ⟨hz1, fun h3 => ?_⟩
  have h2 := (isVanEckFrom_close_two_repeat_iff g M_0 i h_rec hi).1.mpr ⟨h0, h3⟩
  omega
}

/-- Distance-`4` repeat anatomy of `2`: under `M_0 ≤ j + 1` and `¬ (g (j + 1) = 1 ∧ g (j + 2) = 1)`,
`g j = 2` and `g (j + 4) = 2` force `(2, Y, Z, Y, 2, 4)` with `Y ≠ 2` and `Z ≠ 2`. -/
theorem isVanEckFrom_step_four_two_anatomy (g : ℕ → ℕ) (M_0 j : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hj : M_0 ≤ j + 1)
    (h_no11 : ¬ (g (j + 1) = 1 ∧ g (j + 2) = 1)) (h0 : g j = 2) (h4 : g (j + 4) = 2) :
    g (j + 1) = g (j + 3) ∧ g (j + 1) ≠ 2 ∧ g (j + 2) ≠ 2 ∧ g (j + 5) = 4 := by {
  have h13 : g (j + 1) = g (j + 3) :=
    (isVanEckFrom_add_three_eq_two_iff g M_0 (j + 1) h_rec h_no11 (by { omega })).mp h4
  have hne1 : g (j + 1) ≠ 2 := fun e1 =>
    (isVanEckFrom_twin_two_emits_one_ne_two g M_0 j h_rec hj h0 e1).2 (h13.symm.trans e1)
  have hne2 : g (j + 2) ≠ 2 := fun e2 => by {
    have htw := (isVanEckFrom_close_two_repeat_iff g M_0 j h_rec hj).2.mp ⟨h0, e2⟩
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 (j + 2) h_rec (by { omega })
      (htw.1.trans htw.2.symm)
    rw [show j + 2 + 2 = j + 4 by { omega }] at hz1
    omega
  }
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 j (j + 4) h_rec (by { omega }) (by { omega })
    (h0.trans h4.symm) (fun k hk1 hk2 => by {
      rcases (by { omega } : k = j + 1 ∨ k = j + 2 ∨ k = j + 3) with rfl | rfl | rfl
      · omega
      · omega
      · omega
    })
  rw [show j + 4 + 1 = j + 5 by { omega }] at hgap
  exact ⟨h13, hne1, hne2, by { omega }⟩
}

/-- Offset bidirectional twin-`2` criterion: for `M_0 ≤ m + 1` and `¬ (g m = 1 ∧ g (m + 1) = 1)`,
`g (m + 5) = 2 ∧ g (m + 6) = 2` holds iff `g m = g (m + 2) = g (m + 4)` with `g (m + 4) ≠ 2`. -/
theorem isVanEckFrom_twin_two_iff_offset (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 ≤ m + 1)
    (h_no11 : ¬ (g m = 1 ∧ g (m + 1) = 1)) :
    (g (m + 5) = 2 ∧ g (m + 6) = 2) ↔
      (g m = g (m + 2) ∧ g (m + 2) = g (m + 4) ∧ g (m + 4) ≠ 2) := by {
  constructor
  · rintro ⟨h5, h6⟩
    have h3 : g (m + 3) = 2 :=
      ((isVanEckFrom_close_two_repeat_iff g M_0 (m + 3) h_rec (by { omega })).2.mpr ⟨h5, h6⟩).1
    have hne4 : g (m + 4) ≠ 2 := fun e4 => by {
      have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 (m + 3) h_rec (by { omega })
        (h3.trans e4.symm)
      rw [show m + 3 + 2 = m + 5 by { omega }] at hz1
      omega
    }
    have hno11_2 : ¬ (g (m + 2) = 1 ∧ g (m + 2 + 1) = 1) := by {
      rw [show m + 2 + 1 = m + 3 by { omega }]
      omega
    }
    have he24 := (isVanEckFrom_add_three_eq_two_iff g M_0 (m + 2) h_rec hno11_2
      (by { omega })).mp h5
    have he02 := (isVanEckFrom_add_three_eq_two_iff g M_0 m h_rec h_no11 hm).mp h3
    exact ⟨he02, he24, hne4⟩
  · rintro ⟨he02, he24, hne4⟩
    have h3 := (isVanEckFrom_add_three_eq_two_iff g M_0 m h_rec h_no11 hm).mpr he02
    have hno11_2 : ¬ (g (m + 2) = 1 ∧ g (m + 2 + 1) = 1) := by {
      rw [show m + 2 + 1 = m + 3 by { omega }]
      omega
    }
    have h5 : g (m + 5) = 2 := (isVanEckFrom_add_three_eq_two_iff g M_0 (m + 2) h_rec hno11_2
      (by { omega })).mpr he24
    have h6 := isVanEckFrom_eq_two_of_step_two_ne g M_0 (m + 3) h_rec (by { omega })
      (h3.trans h5.symm) (by {
        rw [show m + 3 + 1 = m + 4 by { omega }]
        omega
      })
    exact ⟨h5, h6⟩
}

/-- 8-term `(X, Y, X, 2, X, 2, 2, 1)` twin-`2` cascade, pivot exclusion `X ∉ {1, 2, 3}`, and
exit exclusion `W ∉ {1, 2, 3, 4, 5, 7}` for `IsVanEckFrom` (`M_0 < m`). -/
theorem isVanEckFrom_twin_two_eight_term_cascade (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 < m)
    (h_no11 : ¬ (g m = 1 ∧ g (m + 1) = 1)) (h5 : g (m + 5) = 2) (h6 : g (m + 6) = 2) :
    g m = g (m + 4) ∧ g (m + 1) ≠ g (m + 4) ∧ g (m + 2) = g (m + 4) ∧ g (m + 3) = 2 ∧
      g (m + 7) = 1 ∧ (g (m + 4) = 0 ∨ 4 ≤ g (m + 4)) ∧
      (g (m + 8) = 0 ∨ (6 ≤ g (m + 8) ∧ g (m + 8) ≠ 7)) := by {
  rcases (isVanEckFrom_twin_two_iff_offset g M_0 m h_rec (by { omega }) h_no11).mp ⟨h5, h6⟩ with
    ⟨he02, he24, hne2⟩
  have h3 : g (m + 3) = 2 :=
    ((isVanEckFrom_close_two_repeat_iff g M_0 (m + 3) h_rec (by { omega })).2.mpr ⟨h5, h6⟩).1
  have hneY : g (m + 1) ≠ g (m + 4) := fun eY => by {
    have he01 : g m = g (m + 1) := (he02.trans he24).trans eY.symm
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 m h_rec (by { omega }) he01
    exact h_no11 ⟨he02.trans hz1, he01.symm.trans (he02.trans hz1)⟩
  }
  have hne1 : g (m + 4) ≠ 1 := fun e1 => by {
    have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m + 2) h_rec (by { omega })).mp e1
    rw [show m + 2 + 1 = m + 3 by { omega }] at hcon
    omega
  }
  have hne3 : g (m + 4) ≠ 3 := fun e3 =>
    isVanEckFrom_no_succ_pair g M_0 (m + 3) h_rec (by { omega }) (by { omega })
      (e3.trans (congrArg (· + 1) h3.symm))
  have hst := isVanEckFrom_stutter_next_forbidden_master g M_0 (m + 5) h_rec
    (by { omega }) (by { omega }) (h5.trans h6.symm)
  rw [show m + 5 + 2 = m + 7 by { omega }, show m + 5 + 3 = m + 8 by { omega }] at hst
  exact ⟨he02.trans he24, hneY, he24, h3, hst.1, by { omega }, by { omega }⟩
}

/-- Sharp index threshold: no twin-`2` occurs before index `6` in `vanEckNthTerm`. -/
lemma vanEck_twin_two_ge_six (i : ℕ) (h0 : vanEckNthTerm i = 2)
    (h1 : vanEckNthTerm (i + 1) = 2) : 6 ≤ i := by {
  by_contra hlt
  interval_cases i
  · exact absurd h0 (by { decide })
  · exact absurd h0 (by { decide })
  · exact absurd h0 (by { decide })
  · exact absurd h0 (by { decide })
  · exact absurd h1 (by { decide })
  · exact absurd h0 (by { decide })
}

/-- Global bidirectional characterization of twin-`2`s in `vanEckNthTerm`:
`a(i) = 2 ∧ a(i + 1) = 2` iff `6 ≤ i`, `a(i - 5) = a(i - 3) = a(i - 1)`, and `a(i - 1) ≠ 2`. -/
theorem vanEck_twin_two_iff (i : ℕ) :
    (vanEckNthTerm i = 2 ∧ vanEckNthTerm (i + 1) = 2) ↔
      (6 ≤ i ∧ vanEckNthTerm (i - 5) = vanEckNthTerm (i - 3) ∧
        vanEckNthTerm (i - 3) = vanEckNthTerm (i - 1) ∧ vanEckNthTerm (i - 1) ≠ 2) := by {
  constructor
  · rintro ⟨h0, h1⟩
    have hi6 := vanEck_twin_two_ge_six i h0 h1
    have h5 : vanEckNthTerm (i - 5 + 5) = 2 :=
      (congrArg vanEckNthTerm (by { omega } : i - 5 + 5 = i)).trans h0
    have h6 : vanEckNthTerm (i - 5 + 6) = 2 :=
      (congrArg vanEckNthTerm (by { omega } : i - 5 + 6 = i + 1)).trans h1
    have hm := (isVanEckFrom_twin_two_iff_offset vanEckNthTerm 0 (i - 5)
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _) (vanEck_no_consecutive_ones (i - 5))).mp
      ⟨h5, h6⟩
    rw [show i - 5 + 2 = i - 3 by { omega }, show i - 5 + 4 = i - 1 by { omega }] at hm
    exact ⟨hi6, hm.1, hm.2.1, hm.2.2⟩
  · rintro ⟨hi6, he53, he31, hne⟩
    have he02 : vanEckNthTerm (i - 5) = vanEckNthTerm (i - 5 + 2) :=
      he53.trans (congrArg vanEckNthTerm (by { omega } : i - 3 = i - 5 + 2))
    have he24 : vanEckNthTerm (i - 5 + 2) = vanEckNthTerm (i - 5 + 4) :=
      (congrArg vanEckNthTerm (by { omega } : i - 5 + 2 = i - 3)).trans
        (he31.trans (congrArg vanEckNthTerm (by { omega } : i - 1 = i - 5 + 4)))
    have hne4 : vanEckNthTerm (i - 5 + 4) ≠ 2 := fun e =>
      hne ((congrArg vanEckNthTerm (by { omega } : i - 1 = i - 5 + 4)).trans e)
    have hm := (isVanEckFrom_twin_two_iff_offset vanEckNthTerm 0 (i - 5)
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _) (vanEck_no_consecutive_ones (i - 5))).mpr
      ⟨he02, he24, hne4⟩
    rw [show i - 5 + 5 = i by { omega }, show i - 5 + 6 = i + 1 by { omega }] at hm
    exact hm
}

/-- Global 8-term `(X, Y, X, 2, X, 2, 2, 1)` cascade, sharp exit bound (`6 ≤ a(i+3) ∧ a(i+3) ≠ 7`),
and sharp pivot dichotomy (`(i = 6 ∧ X = 0) ∨ (7 ≤ i ∧ 4 ≤ X)`) in `vanEckNthTerm`. -/
theorem vanEck_twin_two_cascade_anatomy (i : ℕ) (h0 : vanEckNthTerm i = 2)
    (h1 : vanEckNthTerm (i + 1) = 2) :
    6 ≤ i ∧ vanEckNthTerm (i - 5) = vanEckNthTerm (i - 1) ∧
      vanEckNthTerm (i - 4) ≠ vanEckNthTerm (i - 1) ∧
      vanEckNthTerm (i - 3) = vanEckNthTerm (i - 1) ∧
      vanEckNthTerm (i - 2) = 2 ∧ vanEckNthTerm (i + 2) = 1 ∧
      6 ≤ vanEckNthTerm (i + 3) ∧ vanEckNthTerm (i + 3) ≠ 7 ∧
      ((i = 6 ∧ vanEckNthTerm (i - 1) = 0) ∨ (7 ≤ i ∧ 4 ≤ vanEckNthTerm (i - 1))) := by {
  have hi6 := vanEck_twin_two_ge_six i h0 h1
  have h5 : vanEckNthTerm (i - 5 + 5) = 2 :=
    (congrArg vanEckNthTerm (by { omega } : i - 5 + 5 = i)).trans h0
  have h6 : vanEckNthTerm (i - 5 + 6) = 2 :=
    (congrArg vanEckNthTerm (by { omega } : i - 5 + 6 = i + 1)).trans h1
  have hc := isVanEckFrom_twin_two_eight_term_cascade vanEckNthTerm 0 (i - 5)
    (vanEckNthTerm_isVanEckFrom 0) (by { omega }) (vanEck_no_consecutive_ones (i - 5)) h5 h6
  rw [show i - 5 + 1 = i - 4 by { omega }, show i - 5 + 2 = i - 3 by { omega },
    show i - 5 + 3 = i - 2 by { omega }, show i - 5 + 4 = i - 1 by { omega },
    show i - 5 + 7 = i + 2 by { omega }, show i - 5 + 8 = i + 3 by { omega }] at hc
  have ha2 : vanEckNthTerm 2 = 1 := rfl
  have hposW : 0 < vanEckNthTerm (i + 3) := (isVanEckFrom_pos_iff_seen vanEckNthTerm 0 (i + 2)
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)).mpr
    ⟨2, by { omega }, ha2.trans hc.2.2.2.2.1.symm⟩
  have hpiv : (i = 6 ∧ vanEckNthTerm (i - 1) = 0) ∨ (7 ≤ i ∧ 4 ≤ vanEckNthTerm (i - 1)) := by {
    by_cases hi7 : i = 6
    · subst hi7
      exact Or.inl ⟨rfl, rfl⟩
    · have ha4 : vanEckNthTerm 4 = 2 := rfl
      have hpX : 0 < vanEckNthTerm (i - 2 + 1) := (isVanEckFrom_pos_iff_seen vanEckNthTerm 0
        (i - 2) (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)).mpr
        ⟨4, by { omega }, ha4.trans hc.2.2.2.1.symm⟩
      rw [show i - 2 + 1 = i - 1 by { omega }] at hpX
      exact Or.inr ⟨by { omega }, by { omega }⟩
  }
  exact ⟨hi6, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, by { omega }, by { omega }, hpiv⟩
}

/-- Zero-preceded pivot upgrade: for every later twin-`2` (`7 ≤ i`) in `vanEckNthTerm` preceded by
`vanEckNthTerm (i - 6) = 0`, the cascade pivot satisfies `6 ≤ vanEckNthTerm (i - 1)`. -/
theorem vanEck_twin_two_zero_preceded_ge_six (i : ℕ) (hi7 : 7 ≤ i)
    (h0 : vanEckNthTerm i = 2) (h1 : vanEckNthTerm (i + 1) = 2)
    (hz : vanEckNthTerm (i - 6) = 0) :
    6 ≤ vanEckNthTerm (i - 1) := by {
  have hc := vanEck_twin_two_cascade_anatomy i h0 h1
  have hge4 : 4 ≤ vanEckNthTerm (i - 1) := by { omega }
  have hl := isVanEckFrom_pos_link vanEckNthTerm 0 (i - 2) (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le _) (by {
      rw [show i - 2 + 1 = i - 1 by { omega }]
      omega
    })
  rw [show i - 2 + 1 = i - 1 by { omega }] at hl
  have hne4 : vanEckNthTerm (i - 1) ≠ 4 := fun e4 => by {
    rw [show i - 2 - vanEckNthTerm (i - 1) = i - 6 by { omega }, hz] at hl
    omega
  }
  have hne5 : vanEckNthTerm (i - 1) ≠ 5 := fun e5 => by {
    rw [show i - 2 - vanEckNthTerm (i - 1) = i - 7 by { omega }] at hl
    have hz7 : vanEckNthTerm (i - 7 + 1) = 0 :=
      (congrArg vanEckNthTerm (by { omega } : i - 7 + 1 = i - 6)).trans hz
    have hfirst := (isVanEckFrom_zero_iff_first_occ vanEckNthTerm 0 (i - 7)
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)).mp hz7
    have hi11 : i ≤ 11 := by {
      by_contra hgt11
      have ha4 : vanEckNthTerm 4 = 2 := rfl
      exact hfirst 4 (by { omega }) (ha4.trans (hl.2.1.trans hc.2.2.2.2.1).symm)
    }
    interval_cases i
    · exact absurd h1 (by { decide })
    · exact absurd h0 (by { decide })
    · exact absurd h0 (by { decide })
    · exact absurd h0 (by { decide })
    · exact absurd h0 (by { decide })
  }
  omega
}

/-- Global `(2, X, 2) ↔` twin-`2` shift bijection and concrete kernel witnesses in `vanEckNthTerm`:
certifies the minimal `(2, X, 2)` at `j = 4`, the minimal twin-`2` at `i = 6` achieving
`(0, 1, 0, 2, 0, 2, 2, 1, 6)`, and the subsequent non-twin return `a(13) = 2, a(14) = 6`. -/
theorem vanEck_close_two_repeats_and_witnesses :
    (∀ j, (vanEckNthTerm j = 2 ∧ vanEckNthTerm (j + 2) = 2) ↔
      (vanEckNthTerm (j + 2) = 2 ∧ vanEckNthTerm (j + 3) = 2)) ∧
      (∀ j < 4, ¬ (vanEckNthTerm j = 2 ∧ vanEckNthTerm (j + 2) = 2)) ∧
      (∀ i < 6, ¬ (vanEckNthTerm i = 2 ∧ vanEckNthTerm (i + 1) = 2)) ∧
      vanEckNthTerm 1 = 0 ∧ vanEckNthTerm 2 = 1 ∧ vanEckNthTerm 3 = 0 ∧
      vanEckNthTerm 4 = 2 ∧ vanEckNthTerm 5 = 0 ∧ vanEckNthTerm 6 = 2 ∧
      vanEckNthTerm 7 = 2 ∧ vanEckNthTerm 8 = 1 ∧ vanEckNthTerm 9 = 6 ∧
      vanEckNthTerm 10 = 0 ∧ vanEckNthTerm 13 = 2 ∧ vanEckNthTerm 14 = 6 := by {
  have hbij : ∀ j, (vanEckNthTerm j = 2 ∧ vanEckNthTerm (j + 2) = 2) ↔
      (vanEckNthTerm (j + 2) = 2 ∧ vanEckNthTerm (j + 3) = 2) := fun j =>
    (isVanEckFrom_close_two_repeat_iff vanEckNthTerm 0 j
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)).2
  have hmin6 : ∀ i < 6, ¬ (vanEckNthTerm i = 2 ∧ vanEckNthTerm (i + 1) = 2) := fun i hi htw => by {
    have hge := vanEck_twin_two_ge_six i htw.1 htw.2
    omega
  }
  have hmin4 : ∀ j < 4, ¬ (vanEckNthTerm j = 2 ∧ vanEckNthTerm (j + 2) = 2) := fun j hj hst =>
    hmin6 (j + 2) (by { omega }) ((hbij j).mp hst)
  exact ⟨hbij, hmin4, hmin6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
}

end R02Sub09
