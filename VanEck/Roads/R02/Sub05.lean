/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 02.05: Dynamic Horizon Caps for `{3, 5}`, `{4, 5}` & `{3, 4, 5}` (`L_max = 2, 3, 3`). -/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub05

/-- Membership in `{3, 5}`. -/
def InThreeFive (x : ℕ) : Prop := x = 3 ∨ x = 5

/-- Membership in `{4, 5}`. -/
def InFourFive (x : ℕ) : Prop := x = 4 ∨ x = 5

/-- Membership in `{3, 4, 5}`. -/
def InThreeFourFive (x : ℕ) : Prop := x = 3 ∨ x = 4 ∨ x = 5

/-- Unconditional `(X, X - 1, X)` Impossibility (`M_0 ≤ i`, `0 < g (i + 1)`). -/
lemma isVanEckFrom_no_pred_mid_repeat (g : ℕ → ℕ) (M_0 i : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hi : M_0 ≤ i) (hY : 0 < g (i + 1)) (hpred : g i = g (i + 1) + 1) :
    g (i + 2) ≠ g i := by {
  intro hZ
  have hl0 := isVanEckFrom_pos_link g M_0 i h_rec hi hY
  have hs2 : i + 1 + 1 = i + 2 := by { omega }
  have hl1 := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (hs2.symm ▸ by { omega })
  rw [hs2, show i + 1 - g (i + 2) = i - g (i + 1) by { omega }] at hl1
  have heq : g i = g (i + 1) := hl0.2.1.symm.trans hl1.2.1
  omega
}

/-- Sharp `{3, 5}` `2`-Free Horizon Cap (`Max Length = 2`, sharp at `M_0 + 3 ≤ i`). -/
theorem isVanEckFrom_no_three_in_three_five (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 3 ≤ i) (h_no2 : g (i + 3) ≠ 2)
    (h0 : InThreeFive (g i)) (h1 : InThreeFive (g (i + 1)))
    (h2 : InThreeFive (g (i + 2))) : False := by {
  unfold InThreeFive at h0 h1 h2
  have hne01 : g i ≠ g (i + 1) := fun he => by {
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) he
    omega
  }
  have hrep := no_step_two_repeat_from g M_0 i h_rec h_no2 (by { omega }) (by { omega })
  have hskip := isVanEckFrom_no_skip_add_two g M_0 i h_rec (by { omega }) (by { omega })
  rcases h2 with h23 | h25
  · have hsum := isVanEckFrom_no_sum_eq_first_add_one_triple g M_0 i h_rec
      (by { omega }) (by { omega }) (by { omega })
    omega
  · omega
}

/-- Unconditional Unique `{4, 5}` Triple (`M_0 < i`): forces `(5, 4, 4)` and `g (i + 3) = 1`. -/
theorem isVanEckFrom_four_five_triple_unique (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 < i)
    (h0 : InFourFive (g i)) (h1 : InFourFive (g (i + 1))) (h2 : InFourFive (g (i + 2))) :
    g i = 5 ∧ g (i + 1) = 4 ∧ g (i + 2) = 4 ∧ g (i + 3) = 1 := by {
  unfold InFourFive at h0 h1 h2
  have hsucc := isVanEckFrom_no_succ_pair g M_0 i h_rec hi (by { omega })
  have hne01 : g i ≠ g (i + 1) := fun he => by {
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) he
    omega
  }
  have hv01 : g i = 5 ∧ g (i + 1) = 4 := by { omega }
  have hno545 := isVanEckFrom_no_pred_mid_repeat g M_0 i h_rec (by { omega })
    (by { omega }) (by { omega })
  have hv2 : g (i + 2) = 4 := by { omega }
  have hz3 := isVanEckFrom_consec_eq_emits_one g M_0 (i + 1) h_rec (by { omega })
    (hv01.2.trans hv2.symm)
  rw [show i + 1 + 2 = i + 3 by { omega }] at hz3
  exact ⟨hv01.1, hv01.2, hv2, hz3⟩
}

/-- Unconditional `{4, 5}` Horizon Cap (`Max Length = 3`, `M_0 ≤ i`). -/
theorem isVanEckFrom_no_four_in_four_five (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i)
    (h0 : InFourFive (g i)) (h1 : InFourFive (g (i + 1)))
    (h2 : InFourFive (g (i + 2))) (h3 : InFourFive (g (i + 3))) : False := by {
  have hs2 : i + 1 + 1 = i + 2 := by { omega }
  have hs3 : i + 1 + 2 = i + 3 := by { omega }
  have hu := isVanEckFrom_four_five_triple_unique g M_0 (i + 1) h_rec (by { omega }) h1
    (hs2.symm ▸ h2) (hs3.symm ▸ h3)
  rw [hs2, hs3] at hu
  unfold InFourFive at h0
  have hne01 : g i ≠ g (i + 1) := fun he => by {
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) he
    omega
  }
  have hg0 : g i = 4 := by { omega }
  have hl0 := isVanEckFrom_pos_link g M_0 i h_rec hi (by { omega })
  have hs3' : i + 2 + 1 = i + 3 := by { omega }
  have hl2 := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (hs3'.symm ▸ by { omega })
  rw [hs3', hu.2.2.1, hu.2.1] at hl2
  rw [hu.1, hg0] at hl0
  exact hl0.2.2 (i - 2) (by { omega }) (by { omega }) hl2.2.1
}

/-- Unconditional `(5, 4, 3)` Six-Value Clearance (`M_0 + 6 ≤ i` forces `g (i + 3) ∉ 1..6`). -/
lemma isVanEckFrom_five_four_three_next_gap (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 6 ≤ i)
    (h0 : g i = 5) (h1 : g (i + 1) = 4) (h2 : g (i + 2) = 3) :
    g (i + 3) = 0 ∨ 7 ≤ g (i + 3) := by {
  by_contra hbad
  have hs2 : i + 1 + 1 = i + 2 := by { omega }
  have hs3 : i + 2 + 1 = i + 3 := by { omega }
  have hl0 := isVanEckFrom_pos_link g M_0 i h_rec (by { omega }) (by { omega })
  have hl1 := isVanEckFrom_pos_link g M_0 (i + 1) h_rec (by { omega }) (hs2.symm ▸ by { omega })
  have hl2 := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) (hs3.symm ▸ by { omega })
  rw [h1, h0] at hl0
  rw [hs2, h2, h1, show i + 1 - 3 = i - 2 by { omega }] at hl1
  rw [hs3, h2] at hl2
  have hno5 := isVanEckFrom_no_crossed_add_one_triple g M_0 (i + 1) h_rec
    (by { omega }) (hs2.symm ▸ by { omega }) (hs2.symm ▸ by { omega }) (by { omega })
  rw [show i + 1 + 2 = i + 3 by { omega }, h1] at hno5
  have hcases : g (i + 3) = 1 ∨ g (i + 3) = 2 ∨ g (i + 3) = 3 ∨
      g (i + 3) = 4 ∨ g (i + 3) = 6 := by { omega }
  rcases hcases with hw | hw | hw | hw | hw
  · rw [show i + 2 - g (i + 3) = i + 1 by { omega }, h1] at hl2
    omega
  · rw [show i + 2 - g (i + 3) = i by { omega }, h0] at hl2
    omega
  · rw [show i + 2 - g (i + 3) = i - 1 by { omega }] at hl2
    have hm_s : i - 2 + 1 = i - 1 := by { omega }
    have hlB := isVanEckFrom_pos_link g M_0 (i - 2) h_rec (by { omega })
      (hm_s.symm ▸ hl2.2.1.symm ▸ by { decide })
    rw [hm_s, hl2.2.1, hl1.2.1, show i - 2 - 3 = i - 5 by { omega }] at hlB
    have h6s : i - 6 + 1 = i - 5 := by { omega }
    have h5s : i - 5 + 1 = i - 4 := by { omega }
    have hinj := isVanEckFrom_backPtr_inj g M_0 (i - 6) (i - 5) h_rec (by { omega }) (by { omega })
      (h6s.symm ▸ hlB.2.1.symm ▸ by { decide }) (h5s.symm ▸ hl0.2.1.symm ▸ by { decide })
      (by {
        rw [h6s, h5s, hlB.2.1, hl0.2.1]
        omega
      })
    omega
  · rw [show i + 2 - g (i + 3) = i - 2 by { omega }, hl1.2.1] at hl2
    omega
  · rw [show i + 2 - g (i + 3) = i - 4 by { omega }, hl0.2.1] at hl2
    omega
}

/-- Complete `2`-Free `{3, 4, 5}` Triple Classification (`M_0 + 6 ≤ i`, `g (i + 3) ≠ 2`). -/
theorem isVanEckFrom_three_four_five_triple_survivors (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 6 ≤ i) (h_no2 : g (i + 3) ≠ 2)
    (h0 : InThreeFourFive (g i)) (h1 : InThreeFourFive (g (i + 1)))
    (h2 : InThreeFourFive (g (i + 2))) :
    (g i = 4 ∧ g (i + 1) = 3 ∧ g (i + 2) = 3 ∧ g (i + 3) = 1) ∨
      (g i = 5 ∧ g (i + 1) = 4 ∧ g (i + 2) = 4 ∧ g (i + 3) = 1) ∨
      (g i = 5 ∧ g (i + 1) = 4 ∧ g (i + 2) = 3 ∧ (g (i + 3) = 0 ∨ 7 ≤ g (i + 3))) := by {
  unfold InThreeFourFive at h0 h1 h2
  have hne01 : g i ≠ g (i + 1) := fun he => by {
    have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) he
    omega
  }
  have hm := isVanEckFrom_positive_triple_obstruction_master g M_0 i h_rec
    (by { omega }) (by { omega }) (by { omega }) (by { omega }) (by { omega }) h_no2 (by { omega })
  have htri : (g i = 4 ∧ g (i + 1) = 3 ∧ g (i + 2) = 3) ∨
      (g i = 5 ∧ g (i + 1) = 4 ∧ g (i + 2) = 4) ∨
      (g i = 5 ∧ g (i + 1) = 4 ∧ g (i + 2) = 3) := by {
    have hsum := hm.2.2.2.2.2.2.2 (by { omega })
    omega
  }
  have hs3 : i + 1 + 2 = i + 3 := by { omega }
  rcases htri with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · have hz := isVanEckFrom_consec_eq_emits_one g M_0 (i + 1) h_rec (by { omega })
      (e1.trans e2.symm)
    rw [hs3] at hz
    exact Or.inl ⟨e0, e1, e2, hz⟩
  · have hz := isVanEckFrom_consec_eq_emits_one g M_0 (i + 1) h_rec (by { omega })
      (e1.trans e2.symm)
    rw [hs3] at hz
    exact Or.inr (Or.inl ⟨e0, e1, e2, hz⟩)
  · exact Or.inr (Or.inr ⟨e0, e1, e2,
      isVanEckFrom_five_four_three_next_gap g M_0 i h_rec hi e0 e1 e2⟩)
}

/-- Unconditional `{3, 4, 5}` Horizon Cap (`Max Length = 3`, sharp at `M_0 + 6 ≤ i`). -/
theorem isVanEckFrom_no_four_in_three_four_five (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 6 ≤ i)
    (h0 : InThreeFourFive (g i)) (h1 : InThreeFourFive (g (i + 1)))
    (h2 : InThreeFourFive (g (i + 2))) (h3 : InThreeFourFive (g (i + 3))) : False := by {
  have hno2 : g (i + 3) ≠ 2 := by {
    unfold InThreeFourFive at h3
    omega
  }
  have hsurv := isVanEckFrom_three_four_five_triple_survivors g M_0 i h_rec hi hno2 h0 h1 h2
  unfold InThreeFourFive at h3
  omega
}

/-- Global `{3, 4, 5}` Horizon Cap on `vanEckNthTerm` across ALL `i : ℕ`. -/
theorem vanEck_no_four_in_three_four_five (i : ℕ)
    (h0 : InThreeFourFive (vanEckNthTerm i)) (h1 : InThreeFourFive (vanEckNthTerm (i + 1)))
    (h2 : InThreeFourFive (vanEckNthTerm (i + 2)))
    (h3 : InThreeFourFive (vanEckNthTerm (i + 3))) : False := by {
  by_cases hi6 : 6 ≤ i
  · exact isVanEckFrom_no_four_in_three_four_five vanEckNthTerm 0 i
      (vanEckNthTerm_isVanEckFrom 0) (by { omega }) h0 h1 h2 h3
  · unfold InThreeFourFive at h0 h1 h2 h3
    have hv0 : vanEckNthTerm 0 = 0 := by { decide }
    have hv3 : vanEckNthTerm 3 = 0 := by { decide }
    have hv5 : vanEckNthTerm 5 = 0 := by { decide }
    interval_cases i
    · omega
    · change vanEckNthTerm 3 = 3 ∨ vanEckNthTerm 3 = 4 ∨ vanEckNthTerm 3 = 5 at h2
      omega
    · change vanEckNthTerm 3 = 3 ∨ vanEckNthTerm 3 = 4 ∨ vanEckNthTerm 3 = 5 at h1
      omega
    · omega
    · change vanEckNthTerm 5 = 3 ∨ vanEckNthTerm 5 = 4 ∨ vanEckNthTerm 5 = 5 at h1
      omega
    · omega
}

/-- Iteratively extends a finite prefix `seed` by `k` steps of the Van Eck recurrence. -/
def seedStep (seed : List ℕ) : ℕ → List ℕ
  | 0 => seed
  | k + 1 =>
    let xs := seedStep seed k
    let m := xs.length - 1
    let f := fun j => xs.getD j 0
    xs ++ [match lastOccBeforeFn f m (f m) with | none => 0 | some p => m - p]

/-- Infinite sequence extending `seed` via `seedStep`. -/
def seedExt (seed : List ℕ) (n : ℕ) : ℕ := (seedStep seed (n + 1 - seed.length)).getD n 0

/-- Soundness of `seedExt`: `seedExt seed` obeys `IsVanEckFrom` from `seed.length - 1` onward. -/
lemma isVanEckFrom_seedExt (seed : List ℕ) (hne : seed ≠ []) :
    IsVanEckFrom (seedExt seed) (seed.length - 1) := by {
  have hpos : 0 < seed.length := List.length_pos_iff.mpr hne
  have hlen : ∀ k, (seedStep seed k).length = seed.length + k := fun k => by {
    induction k with
    | zero => simp [seedStep]
    | succ k ih => simp [seedStep, ih, Nat.add_assoc]
  }
  have hget : ∀ k d j, j < seed.length + k →
      (seedStep seed (k + d)).getD j 0 = (seedStep seed k).getD j 0 := by {
    intro k d
    induction d with
    | zero => exact fun _ _ => rfl
    | succ d ih =>
      intro j hj
      change (seedStep seed (k + d + 1)).getD j 0 = (seedStep seed k).getD j 0
      rw [seedStep, List.getD_append _ _ _ j ((hlen (k + d)).symm ▸ by { omega })]
      exact ih j hj
  }
  have hcongr : ∀ (f₁ f₂ : ℕ → ℕ) r v, (∀ j < r, f₁ j = f₂ j) →
      lastOccBeforeFn f₁ r v = lastOccBeforeFn f₂ r v := by {
    intro f₁ f₂ r v
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih =>
      intro hall
      simp only [lastOccBeforeFn, hall r (Nat.lt_succ_self r),
        ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))]
  }
  intro m hm
  let k := m + 1 - seed.length
  have hmk : seed.length + k = m + 1 := by { omega }
  have hagree : ∀ j ≤ m, seedExt seed j = (seedStep seed k).getD j 0 := fun j hj => by {
    unfold seedExt
    rw [show k = (j + 1 - seed.length) + (k - (j + 1 - seed.length)) by { omega },
      hget (j + 1 - seed.length) _ j (by { omega })]
  }
  have hlhs : seedExt seed (m + 1) = (seedStep seed (k + 1)).getD (m + 1) 0 := by {
    unfold seedExt
    rw [show m + 1 + 1 - seed.length = k + 1 by { omega }]
  }
  rw [hlhs, seedStep, List.getD_append_right _ _ _ (m + 1) ((hlen k).symm ▸ by { omega })]
  rw [hlen, hmk, Nat.sub_self, List.getD_cons_zero]
  simp only [Nat.add_sub_cancel]
  rw [← hagree m (le_rfl), hcongr _ _ m _ (fun j hj => (hagree j (Nat.le_of_lt hj)).symm)]
  rfl
}

/-- Sharpness & Complete Survivor Witnesses across `{3, 5}`, `{4, 5}`, and `{3, 4, 5}`. -/
theorem small_positive_alphabet_survivor_witnesses :
    (∀ u ∈ ({(3, 3), (3, 5), (5, 3), (5, 5)} : Finset (ℕ × ℕ)),
      ∃ g M_0 i, IsVanEckFrom g M_0 ∧ M_0 + 6 ≤ i ∧ (∀ j ≤ i + 4, g j ≠ 2) ∧
        (g i, g (i + 1)) = u) ∧
    (∀ t ∈ ({(4, 3, 3), (5, 4, 3), (5, 4, 4)} : Finset (ℕ × ℕ × ℕ)),
      ∃ g M_0 i, IsVanEckFrom g M_0 ∧ M_0 + 6 ≤ i ∧ (∀ j ≤ i + 4, g j ≠ 2) ∧
        (g i, g (i + 1), g (i + 2)) = t) := by {
  have hA := isVanEckFrom_seedExt [0, 5, 6, 6] (by { decide })
  have hB := isVanEckFrom_seedExt [0, 5, 3, 3] (by { decide })
  have hC := isVanEckFrom_seedExt [1, 4, 5] (by { decide })
  have hD := isVanEckFrom_seedExt [1, 5, 6] (by { decide })
  constructor
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨seedExt [0, 5, 6, 6], 3, 16, hA, by { decide }, by { decide }, by { decide }⟩
    · exact ⟨seedExt [1, 5, 6], 2, 14, hD, by { decide }, by { decide }, by { decide }⟩
    · exact ⟨seedExt [0, 5, 3, 3], 3, 20, hB, by { decide }, by { decide }, by { decide }⟩
    · exact ⟨seedExt [0, 5, 3, 3], 3, 16, hB, by { decide }, by { decide }, by { decide }⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨seedExt [0, 5, 6, 6], 3, 15, hA, by { decide }, by { decide }, by { decide }⟩
    · exact ⟨seedExt [0, 5, 6, 6], 3, 11, hA, by { decide }, by { decide }, by { decide }⟩
    · exact ⟨seedExt [1, 4, 5], 2, 10, hC, by { decide }, by { decide }, by { decide }⟩
}

end R02Sub05
