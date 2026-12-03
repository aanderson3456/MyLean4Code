/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 6: The `{0, 1, 2}` Triad, Self-Referential Fixed-Point Gaps (`gap(X) = X`),
and `1`-Dynamics in `2`-Free Tails.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

/-!
# Road 6: The `{0, 1, 2}` Triad & Self-Gap Resonance Dynamics

This file develops the complete structural theory of `0`, `1`, and `2` in general
`IsVanEckFrom` tails and in `vanEckNthTerm`:
1. **Self-Referential Fixed-Point Characterization of `1`**: `g (m + 1) = 1` iff `g m` stutters
   (`g (m - 1) = g m = X`) and, whenever `X > 0`, `X` is its own previous return gap
   (`g (m - 1 - X) = X` with no intermediate `X`).
2. **Distance-1 & Distance-2 Triad Clearance**: in any post-cut `2`-free tail, every `0` clears
   two steps (`3 ≤ g (n + 1) ∧ 3 ≤ g (n + 2)`), `[0, X, 1]` and `[1, X, 1]` are forbidden,
   and `(1, X, 0)` is the unique distance-2 `{0, 1}` pattern (requiring `X` to be a brand-new
   `1`-return gap).
3. **Parallel-Gap Collision & Sharp Window Density Hierarchy**:
   - `1`-density `≤ 2/7`: `7 * #1s ≤ 2 * L + 6` (triple step-3 `1`s force a `2`).
   - `0`-density `≤ 3/10`: `10 * #0s ≤ 3 * L + 9` (triple step-3 `0`s force `(3, 3, 1)`).
   - Combined `{0, 1}` uniform linear bound `≤ 3/8`: `8 * #{0, 1} ≤ 3 * L + 7` (sharp at `L = 11`).
   - Combined `{0, 1}` asymptotic bound `≤ 1/3 + O(1/√L)`: `(3 * #{0, 1} - L - 3)^2 ≤ 2 * L`.
4. **`{1, 2}`-Free Tails, `InfiniteOnes`, and `InfiniteTwos` Bridges**.
-/

/-!
## Section 1: Exact `1`-Stutter & Fixed-Point Self-Resonance
-/

/-- `InfiniteOnes` asserts that `1` occurs infinitely often in the Van Eck sequence. -/
def InfiniteOnes : Prop :=
  ∀ N, ∃ m > N, vanEckNthTerm m = 1

/-- `IsSelfResonantAt g m` holds when `X = g m > 0` repeats immediately (`g (m - 1) = X`)
and its prior occurrence before `m - 1` lies at exact self-referential distance `X`
(`g (m - 1 - X) = X` with no `X` strictly between `m - 1 - X` and `m - 1`). -/
def IsSelfResonantAt (g : ℕ → ℕ) (m : ℕ) : Prop :=
  0 < g m ∧ g m + 1 ≤ m ∧ g (m - 1) = g m ∧ g (m - 1 - g m) = g m ∧
    ∀ k, m - 1 - g m < k → k < m - 1 → g k ≠ g m

/-- Exact `1`-stutter criterion for `IsVanEckFrom`: for `m ≥ max M_0 1`,
`g (m + 1) = 1 ↔ g (m - 1) = g m`. -/
theorem isVanEckFrom_succ_eq_one_iff (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ m) (hm1 : 1 ≤ m) :
    g (m + 1) = 1 ↔ g (m - 1) = g m := by {
  constructor
  · intro h1
    have hl := isVanEckFrom_pos_link g M_0 m h_rec hm (by { omega })
    rw [h1] at hl
    exact hl.2.1
  · intro heq
    have h_gap := isVanEckFrom_eq_gap_of_consec g M_0 (m - 1) m h_rec hm (by { omega }) heq
      (fun k hk1 hk2 => by { omega })
    omega
}

/-- Exact `1`-stutter criterion for `vanEckNthTerm`: for `m ≥ 1`,
`a(m + 1) = 1 ↔ a(m - 1) = a(m)`. -/
theorem vanEck_succ_eq_one_iff (m : ℕ) (hm1 : 1 ≤ m) :
    vanEckNthTerm (m + 1) = 1 ↔ vanEckNthTerm (m - 1) = vanEckNthTerm m := by {
  exact isVanEckFrom_succ_eq_one_iff vanEckNthTerm 0 m
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le m) hm1
}

/-- Step-2 repeat with distinct middle term emits `2` in any `IsVanEckFrom` tail. -/
lemma isVanEckFrom_add_three_eq_two_of_ne (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 2)
    (h_eq : g i = g (i + 2)) (h_mid : g (i + 1) ≠ g i) :
    g (i + 3) = 2 := by {
  have h_no : ∀ k, i < k → k < i + 2 → g k ≠ g (i + 2) := by {
    intro k hk1 hk2
    have hk_eq : k = i + 1 := by { omega }
    rw [hk_eq, ← h_eq]
    exact h_mid
  }
  have h_gap := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 2) h_rec hi (by { omega }) h_eq h_no
  have h_idx : i + 2 + 1 = i + 3 := by { omega }
  rw [h_idx] at h_gap
  omega
}

/-- Exact `2`-collision criterion for `(1, 1)`-free `IsVanEckFrom` tails:
`g (i + 3) = 2 ↔ g i = g (i + 2)`. -/
theorem triad_add_three_eq_two_iff (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 1)
    (h_no11 : ¬ (g (i + 1) = 1 ∧ g (i + 2) = 1)) :
    g (i + 3) = 2 ↔ g i = g (i + 2) := by {
  constructor
  · intro h2
    have h_add : i + 2 + 1 = i + 3 := by { omega }
    have hpos : 0 < g (i + 2 + 1) := by {
      rw [h_add]
      omega
    }
    have hl := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) hpos
    have h_idx : i + 2 - g (i + 2 + 1) = i := by {
      rw [h_add, h2]
      omega
    }
    rw [h_idx] at hl
    exact hl.2.1
  · intro h_eq
    by_cases h_mid : g (i + 1) = g i
    · have h1_2 : g (i + 2) = 1 :=
        (isVanEckFrom_succ_eq_one_iff g M_0 (i + 1) h_rec hi (by { omega })).mpr h_mid.symm
      have h1_1 : g (i + 1) = 1 := by { omega }
      exact False.elim (h_no11 ⟨h1_1, h1_2⟩)
    · exact isVanEckFrom_add_three_eq_two_of_ne g M_0 i h_rec (by { omega }) h_eq h_mid
}

/-- Fixed-point self-resonance: when `g (m + 1) = 1` and `g m > 0` (`m ≥ M_0 + 1`),
`g m` is self-resonant at `m`. -/
lemma isVanEckFrom_selfResonant_of_succ_eq_one (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 1 ≤ m)
    (h1 : g (m + 1) = 1) (hpos : 0 < g m) :
    IsSelfResonantAt g m := by {
  have h_stut : g (m - 1) = g m :=
    (isVanEckFrom_succ_eq_one_iff g M_0 m h_rec (by { omega }) (by { omega })).mp h1
  have h_sub : m - 1 + 1 = m := by { omega }
  have hpos' : 0 < g (m - 1 + 1) := by {
    rw [h_sub]
    exact hpos
  }
  have hl := isVanEckFrom_pos_link g M_0 (m - 1) h_rec (by { omega }) hpos'
  rw [h_sub, h_stut] at hl
  refine ⟨hpos, by { omega }, h_stut, hl.2.1, ?_⟩
  exact hl.2.2
}

/-- Equivalence between `g (m + 1) = 1 ∧ 0 < g m` and `IsSelfResonantAt g m` (`m ≥ M_0 + 1`). -/
theorem isVanEckFrom_succ_eq_one_iff_selfResonant (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 1 ≤ m) :
    (g (m + 1) = 1 ∧ 0 < g m) ↔ IsSelfResonantAt g m := by {
  constructor
  · intro h
    exact isVanEckFrom_selfResonant_of_succ_eq_one g M_0 m h_rec hm h.1 h.2
  · intro hsr
    refine ⟨?_, hsr.1⟩
    exact (isVanEckFrom_succ_eq_one_iff g M_0 m h_rec (by { omega }) (by { omega })).mpr hsr.2.2.1
}

/-- In any `IsVanEckFrom` sequence with `g 0 = 0`, no post-cut zero can follow index `≥ 1`
immediately after another zero. -/
lemma isVanEckFrom_zero_next_pos (g : ℕ → ℕ) (M_0 k : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hg0 : g 0 = 0) (hk : max M_0 1 ≤ k) (hz : g k = 0) :
    0 < g (k + 1) := by {
  exact (isVanEckFrom_pos_iff_seen g M_0 k h_rec (by { omega })).mpr
    ⟨0, by { omega }, hg0.trans hz.symm⟩
}

/-- Unconditional self-resonance characterization of `1` in `vanEckNthTerm` for all `m ≥ 2`:
`a(m + 1) = 1` iff `2 ≤ a(m) ∧ IsSelfResonantAt vanEckNthTerm m`. -/
theorem vanEck_succ_eq_one_iff_selfResonant (m : ℕ) (hm : 2 ≤ m) :
    vanEckNthTerm (m + 1) = 1 ↔ 2 ≤ vanEckNthTerm m ∧ IsSelfResonantAt vanEckNthTerm m := by {
  have h_rec := vanEckNthTerm_isVanEckFrom 0
  constructor
  · intro h1
    have h_stut := (vanEck_succ_eq_one_iff m (by { omega })).mp h1
    have h_ne0 : vanEckNthTerm m ≠ 0 := by {
      intro hz
      have hz_prev : vanEckNthTerm (m - 1) = 0 := h_stut.trans hz
      have hpos := isVanEckFrom_zero_next_pos vanEckNthTerm 0 (m - 1) h_rec rfl
        (by { omega }) hz_prev
      have h_sub : m - 1 + 1 = m := by { omega }
      rw [h_sub] at hpos
      omega
    }
    have h_ne1 : vanEckNthTerm m ≠ 1 := fun hm1 => vanEck_no_consecutive_ones m ⟨hm1, h1⟩
    have hge2 : 2 ≤ vanEckNthTerm m := by { omega }
    exact ⟨hge2, isVanEckFrom_selfResonant_of_succ_eq_one vanEckNthTerm 0 m h_rec
      (by { omega }) h1 (by { omega })⟩
  · intro h
    exact ((isVanEckFrom_succ_eq_one_iff_selfResonant vanEckNthTerm 0 m h_rec
      (by { omega })).mpr h.2).1
}

/-- In a `2`-free tail of `vanEckNthTerm`, `a(m + 1) = 1` (`m > max N_0 1`) iff
`3 ≤ a(m) ∧ IsSelfResonantAt vanEckNthTerm m`. -/
theorem no_twos_vanEck_succ_eq_one_iff_selfResonant (N_0 m : ℕ)
    (h_no_twos : ∀ k > N_0, vanEckNthTerm k ≠ 2) (hm : max N_0 1 < m) :
    vanEckNthTerm (m + 1) = 1 ↔ 3 ≤ vanEckNthTerm m ∧ IsSelfResonantAt vanEckNthTerm m := by {
  have h_iff := vanEck_succ_eq_one_iff_selfResonant m (by { omega })
  have h_ne2 : vanEckNthTerm m ≠ 2 := h_no_twos m (by { omega })
  constructor
  · intro h1
    have hr := h_iff.mp h1
    exact ⟨by { omega }, hr.2⟩
  · intro h
    exact h_iff.mpr ⟨by { omega }, h.2⟩
}

/-!
## Section 2: Unified `PostCutTwoFree` Structure & Triad Clearance
-/

/-- Unified post-cut `2`-free tail invariants on `[A, ∞)` for `IsVanEckFrom g M_0`. -/
structure PostCutTwoFree (g : ℕ → ℕ) (M_0 A : ℕ) : Prop where
  rec_from : IsVanEckFrom g M_0
  cut_le : M_0 + 2 ≤ A
  zero_seen : ∃ z_0 < A - 1, g z_0 = 0
  no_two : ∀ n ≥ A, g n ≠ 2
  no_one_stutter : ∀ n ≥ A - 1, ¬ (g n = 1 ∧ g (n + 1) = 1)
  small_next_ge_three : ∀ n ≥ A, g n ≤ 1 → 3 ≤ g (n + 1)

/-- `vanEckNthTerm` with `∀ m > N_0, a(m) ≠ 2` satisfies `PostCutTwoFree` from `max N_0 3 + 1`. -/
lemma vanEck_postCutTwoFree (N_0 : ℕ) (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) :
    PostCutTwoFree vanEckNthTerm 0 (max N_0 3 + 1) := by {
  refine ⟨vanEckNthTerm_isVanEckFrom 0, by { omega }, ⟨0, by { omega }, rfl⟩, ?_, ?_, ?_⟩
  · exact fun n hn => h_no_twos n (by { omega })
  · exact fun n _ => vanEck_no_consecutive_ones n
  · exact fun n hn hle =>
      no_twos_zero_or_one_next_ge_three N_0 n h_no_twos (by { omega }) hle
}

/-- Helper: in any `2`-free `IsVanEckFrom` tail with `g 0 = 0`, every `0` at `n ≥ max M_0 N_0 + 2`
is immediately followed by a value `≥ 3`. -/
lemma isVanEckFrom_zero_next_ge_three (g : ℕ → ℕ) (M_0 N_0 n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0) (h_no2 : ∀ k > N_0, g k ≠ 2)
    (hn : max M_0 N_0 + 2 ≤ n) (hz : g n = 0) :
    3 ≤ g (n + 1) := by {
  have hpos := isVanEckFrom_zero_next_pos g M_0 n h_rec hg0 (by { omega }) hz
  have hne1 : g (n + 1) ≠ 1 := by {
    intro h1
    have hprev : g (n - 1) = 0 :=
      ((isVanEckFrom_succ_eq_one_iff g M_0 n h_rec (by { omega }) (by { omega })).mp h1).trans hz
    have hp := isVanEckFrom_zero_next_pos g M_0 (n - 1) h_rec hg0 (by { omega }) hprev
    have hsub : n - 1 + 1 = n := by { omega }
    rw [hsub] at hp
    omega
  }
  have hne2 : g (n + 1) ≠ 2 := h_no2 (n + 1) (by { omega })
  omega
}

/-- Every `2`-free `(1, 1)`-free `IsVanEckFrom` tail with `g 0 = 0` admits a threshold `A`
satisfying `PostCutTwoFree g M_0 A` (handling both finite-`1` and positive-`1` regimes). -/
theorem exists_postCutTwoFree_of_ray (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hg0 : g 0 = 0)
    (h_no2 : ∀ k > N_0, g k ≠ 2) (h_no11 : ∀ k, ¬ (g k = 1 ∧ g (k + 1) = 1)) :
    ∃ A, PostCutTwoFree g M_0 A := by {
  by_cases h1 : ∃ q_0, g q_0 = 1
  · rcases h1 with ⟨q_0, hq0⟩
    refine ⟨max (max M_0 N_0 + 2) (q_0 + 1), h_rec, by { omega },
      ⟨0, by { omega }, hg0⟩, fun n hn => h_no2 n (by { omega }),
      fun n _ => h_no11 n, fun n hn hle => ?_⟩
    rcases (by { omega } : g n = 0 ∨ g n = 1) with hz | hone
    · exact isVanEckFrom_zero_next_ge_three g M_0 N_0 n h_rec hg0 h_no2 (by { omega }) hz
    · have hpos : 0 < g (n + 1) :=
        (isVanEckFrom_pos_iff_seen g M_0 n h_rec (by { omega })).mpr
          ⟨q_0, by { omega }, hq0.trans hone.symm⟩
      have hne1 : g (n + 1) ≠ 1 := fun hnext => h_no11 n ⟨hone, hnext⟩
      have hne2 : g (n + 1) ≠ 2 := h_no2 (n + 1) (by { omega })
      omega
  · refine ⟨max M_0 N_0 + 2, h_rec, by { omega }, ⟨0, by { omega }, hg0⟩,
      fun n hn => h_no2 n (by { omega }), fun n _ => h_no11 n, fun n hn hle => ?_⟩
    have hne1 : g n ≠ 1 := fun hone => h1 ⟨n, hone⟩
    exact isVanEckFrom_zero_next_ge_three g M_0 N_0 n h_rec hg0 h_no2 hn (by { omega })
}

/-- Unconditional exclusion of `[0, X, 1]` in `vanEckNthTerm` for every `m ≥ 1`
(needs no `2`-freeness hypothesis). -/
theorem vanEck_no_zero_step_two_one (m : ℕ) (hm : 1 ≤ m) (hz : vanEckNthTerm m = 0) :
    vanEckNthTerm (m + 2) ≠ 1 := by {
  intro h1
  have h_add : m + 1 + 1 = m + 2 := by { omega }
  rw [← h_add] at h1
  have h_stut := (vanEck_succ_eq_one_iff (m + 1) (by { omega })).mp h1
  have h_sub : m + 1 - 1 = m := by { omega }
  rw [h_sub, hz] at h_stut
  have hpos := isVanEckFrom_zero_next_pos vanEckNthTerm 0 m
    (vanEckNthTerm_isVanEckFrom 0) rfl (by { omega }) hz
  omega
}

/-- Unconditional exclusion of `[1, X, 1]` in `vanEckNthTerm` for every `m`. -/
theorem vanEck_no_one_step_two_one (m : ℕ) (hone : vanEckNthTerm m = 1) :
    vanEckNthTerm (m + 2) ≠ 1 := by {
  intro h1
  have h_gap := vanEck_one_gap_ge_three (by { omega } : m < m + 2) hone h1
  omega
}

/-- Self-resonance characterization inside any `PostCutTwoFree` tail (`A + 1 ≤ m`):
`g (m + 1) = 1 ↔ 3 ≤ g m ∧ IsSelfResonantAt g m`. -/
theorem postCut_succ_eq_one_iff_selfResonant {g : ℕ → ℕ} {M_0 A m : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hm : A + 1 ≤ m) :
    g (m + 1) = 1 ↔ 3 ≤ g m ∧ IsSelfResonantAt g m := by {
  have h_cut := hT.cut_le
  constructor
  · intro h1
    have h_stut :=
      (isVanEckFrom_succ_eq_one_iff g M_0 m hT.rec_from (by { omega }) (by { omega })).mp h1
    have h_gt1 : ¬ (g m ≤ 1) := by {
      intro hle
      have h_prev_le : g (m - 1) ≤ 1 := by { omega }
      have h3 := hT.small_next_ge_three (m - 1) (by { omega }) h_prev_le
      have h_sub : m - 1 + 1 = m := by { omega }
      rw [h_sub] at h3
      omega
    }
    have h_ne2 : g m ≠ 2 := hT.no_two m (by { omega })
    have hge3 : 3 ≤ g m := by { omega }
    exact ⟨hge3, isVanEckFrom_selfResonant_of_succ_eq_one g M_0 m hT.rec_from
      (by { omega }) h1 (by { omega })⟩
  · intro h
    exact ((isVanEckFrom_succ_eq_one_iff_selfResonant g M_0 m hT.rec_from
      (by { omega })).mpr h.2).1
}

/-- No step-2 repeat `g i = g (i + 2)` can occur from `A - 2` onward in a `PostCutTwoFree` tail. -/
lemma postCut_no_step_two_repeat {g : ℕ → ℕ} {M_0 A i : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hi : A ≤ i + 2) :
    g i ≠ g (i + 2) := by {
  intro h_eq
  have h_cut := hT.cut_le
  have h2 := (triad_add_three_eq_two_iff g M_0 i hT.rec_from (by { omega })
    (hT.no_one_stutter (i + 1) (by { omega }))).mpr h_eq
  exact hT.no_two (i + 3) (by { omega }) h2
}

/-- Forbidden `[0, X, 0]` in a `PostCutTwoFree` tail (`A ≤ n`). -/
lemma postCut_no_zero_step_two_zero {g : ℕ → ℕ} {M_0 A n : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hn : A ≤ n) (hz : g n = 0) :
    g (n + 2) ≠ 0 := by {
  intro hz2
  exact postCut_no_step_two_repeat hT (by { omega } : A ≤ n + 2) (hz.trans hz2.symm)
}

/-- Unified exclusion of `[0, X, 1]` and `[1, X, 1]` in a `PostCutTwoFree` tail (`A ≤ n`). -/
theorem postCut_no_small_step_two_one {g : ℕ → ℕ} {M_0 A n : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hn : A ≤ n) (hle : g n ≤ 1) :
    g (n + 2) ≠ 1 := by {
  intro h1
  have h_cut := hT.cut_le
  have h_add : n + 1 + 1 = n + 2 := by { omega }
  rw [← h_add] at h1
  have h_stut := (isVanEckFrom_succ_eq_one_iff g M_0 (n + 1) hT.rec_from
    (by { omega }) (by { omega })).mp h1
  have h_sub : n + 1 - 1 = n := by { omega }
  rw [h_sub] at h_stut
  have h3 := hT.small_next_ge_three n hn hle
  omega
}

/-- Every `0` at `n ≥ A` clears TWO consecutive steps: `3 ≤ g (n + 1) ∧ 3 ≤ g (n + 2)`. -/
theorem postCut_zero_two_step_clearance {g : ℕ → ℕ} {M_0 A n : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hn : A ≤ n) (hz : g n = 0) :
    3 ≤ g (n + 1) ∧ 3 ≤ g (n + 2) := by {
  have h1 := hT.small_next_ge_three n hn (by { omega })
  have hne0 := postCut_no_zero_step_two_zero hT hn hz
  have hne1 := postCut_no_small_step_two_one hT hn (by { omega })
  have hne2 := hT.no_two (n + 2) (by { omega })
  exact ⟨h1, by { omega }⟩
}

/-- Exact classification of distance-2 pairs in `{0, 1}`: for `A ≤ n`,
`(g n ≤ 1 ∧ g (n + 2) ≤ 1) ↔ (g n = 1 ∧ g (n + 2) = 0)`. -/
theorem postCut_small_step_two_small_iff {g : ℕ → ℕ} {M_0 A n : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hn : A ≤ n) :
    (g n ≤ 1 ∧ g (n + 2) ≤ 1) ↔ (g n = 1 ∧ g (n + 2) = 0) := by {
  constructor
  · rintro ⟨hle1, hle2⟩
    have hne1 := postCut_no_small_step_two_one hT hn hle1
    have hz2 : g (n + 2) = 0 := by { omega }
    have hne0 : g n ≠ 0 := fun hz => postCut_no_zero_step_two_zero hT hn hz hz2
    exact ⟨by { omega }, hz2⟩
  · rintro ⟨hone, hz2⟩
    exact ⟨by { omega }, by { omega }⟩
}

/-- Whenever `(1, X, 0)` occurs at `(q, q + 1, q + 2)` (`A ≤ q`), the middle term `X = g (q + 1)`
satisfies `3 ≤ X` and is a brand-new first occurrence (`∀ j < q + 1, g j ≠ X`). -/
theorem postCut_one_zero_mid_new_and_ge_three {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq : A ≤ q) (hone : g q = 1) (hz : g (q + 2) = 0) :
    3 ≤ g (q + 1) ∧ ∀ j < q + 1, g j ≠ g (q + 1) := by {
  have h_cut := hT.cut_le
  have h3 := hT.small_next_ge_three q hq (by { omega })
  have h_add : q + 1 + 1 = q + 2 := by { omega }
  have hz' : g (q + 1 + 1) = 0 := by {
    rw [h_add]
    exact hz
  }
  have h_new := (isVanEckFrom_zero_iff_first_occ g M_0 (q + 1) hT.rec_from (by { omega })).mp hz'
  exact ⟨h3, h_new⟩
}

/-!
## Section 3: `1`-Chain, `0`-Chain & Parallel-Gap Collision Spacing
-/

/-- Helper: apply `isVanEckFrom_eq_gap_of_consec` when the next index is named explicitly. -/
lemma isVanEckFrom_consec_gap_at (g : ℕ → ℕ) (M_0 p q next : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hq : M_0 ≤ q) (hpq : p < q) (hnext : q + 1 = next)
    (h_eq : g p = g q) (h_no : ∀ k, p < k → k < q → g k ≠ g q) :
    g next = q - p := by {
  rw [← hnext]
  exact isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec hq hpq h_eq h_no
}

/-- Any two occurrences of `1` from `A` onward satisfy `3 ≤ q_2 - q_1`. -/
theorem postCut_one_gap_ge_three {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A ≤ q_1) (hlt : q_1 < q_2)
    (h1 : g q_1 = 1) (h2 : g q_2 = 1) :
    3 ≤ q_2 - q_1 := by {
  have h_step1 : q_2 ≠ q_1 + 1 := by {
    intro heq
    rw [heq] at h2
    have h3 := hT.small_next_ge_three q_1 hq1 (by { omega })
    omega
  }
  have h_step2 : q_2 ≠ q_1 + 2 := by {
    intro heq
    rw [heq] at h2
    exact postCut_no_small_step_two_one hT hq1 (by { omega }) h2
  }
  omega
}

/-- Two `1`s at step `3` (`A ≤ p`) are automatically consecutive and emit `g (p + 4) = 3`. -/
lemma postCut_step_three_one_emits_three {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hp : A ≤ p) (h0 : g p = 1) (h3 : g (p + 3) = 1) :
    g (p + 4) = 3 := by {
  have h_cut := hT.cut_le
  have h_no : ∀ k, p < k → k < p + 3 → g k ≠ g (p + 3) := by {
    intro k hk1 hk2 hk_eq
    rw [h3] at hk_eq
    have hd := postCut_one_gap_ge_three hT hp hk1 h0 hk_eq
    omega
  }
  have hc := isVanEckFrom_consec_gap_at g M_0 p (p + 3) (p + 4) hT.rec_from
    (by { omega }) (by { omega }) (by { omega }) (h0.trans h3.symm) h_no
  omega
}

/-- No three consecutive step-3 occurrences of `1` can exist in a `PostCutTwoFree` tail:
`g p = g (p + 3) = g (p + 6) = 1` deterministically forces a `2` at `p + 8` or `p + 11`. -/
theorem postCut_no_triple_step_three_ones {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hp : A ≤ p) :
    ¬ (g p = 1 ∧ g (p + 3) = 1 ∧ g (p + 6) = 1) := by {
  rintro ⟨h0, h3, h6⟩
  have h_cut := hT.cut_le
  have hg4 := postCut_step_three_one_emits_three hT hp h0 h3
  have hg7 : g (p + 7) = 3 := by {
    have h6' : g (p + 3 + 3) = 1 := (by { omega } : p + 3 + 3 = p + 6).symm ▸ h6
    have h := postCut_step_three_one_emits_three hT (by { omega } : A ≤ p + 3) h3 h6'
    exact (by { omega } : p + 3 + 4 = p + 7) ▸ h
  }
  by_cases hg5 : g (p + 5) = 3
  · exact postCut_no_step_two_repeat hT (by { omega } : A ≤ (p + 5) + 2) (hg5.trans hg7.symm)
  · have h_no_47 : ∀ k, p + 4 < k → k < p + 7 → g k ≠ g (p + 7) := by {
      intro k hk1 hk2
      rw [hg7]
      rcases (by { omega } : k = p + 5 ∨ k = p + 6) with rfl | rfl
      · exact hg5
      · omega
    }
    have hg8 : g (p + 8) = 3 := by {
      have hc := isVanEckFrom_consec_gap_at g M_0 (p + 4) (p + 7) (p + 8) hT.rec_from
        (by { omega }) (by { omega }) (by { omega }) (hg4.trans hg7.symm) h_no_47
      omega
    }
    have hg9 : g (p + 9) = 1 := by {
      have h_sub : p + 8 - 1 = p + 7 := by { omega }
      have h := (isVanEckFrom_succ_eq_one_iff g M_0 (p + 8) hT.rec_from
        (by { omega }) (by { omega })).mpr (by { rw [h_sub, hg7, hg8] })
      exact (by { omega } : p + 8 + 1 = p + 9) ▸ h
    }
    have hg10 : g (p + 10) = 3 := by {
      have h9' : g (p + 6 + 3) = 1 := (by { omega } : p + 6 + 3 = p + 9).symm ▸ hg9
      have h := postCut_step_three_one_emits_three hT (by { omega } : A ≤ p + 6) h6 h9'
      exact (by { omega } : p + 6 + 4 = p + 10) ▸ h
    }
    exact postCut_no_step_two_repeat hT (by { omega } : A ≤ (p + 8) + 2) (hg8.trans hg10.symm)
}

/-- Any three occurrences of `1` from `A` onward satisfy `7 ≤ q_3 - q_1`. -/
theorem postCut_three_ones_span_ge_seven {g : ℕ → ℕ} {M_0 A q_1 q_2 q_3 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A ≤ q_1) (h12 : q_1 < q_2) (h23 : q_2 < q_3)
    (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) (ho3 : g q_3 = 1) :
    7 ≤ q_3 - q_1 := by {
  have hd1 := postCut_one_gap_ge_three hT hq1 h12 ho1 ho2
  have hd2 := postCut_one_gap_ge_three hT (by { omega }) h23 ho2 ho3
  by_contra hlt
  have hq2 : q_2 = q_1 + 3 := by { omega }
  have hq3 : q_3 = q_1 + 6 := by { omega }
  rw [hq2] at ho2
  rw [hq3] at ho3
  exact postCut_no_triple_step_three_ones hT hq1 ⟨ho1, ho2, ho3⟩
}

/-- Any two occurrences of `0` from `A` onward satisfy `3 ≤ z_2 - z_1`. -/
theorem postCut_zero_gap_ge_three {g : ℕ → ℕ} {M_0 A z_1 z_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hz1 : A ≤ z_1) (hlt : z_1 < z_2)
    (h1 : g z_1 = 0) (h2 : g z_2 = 0) :
    3 ≤ z_2 - z_1 := by {
  have h_clr := postCut_zero_two_step_clearance hT hz1 h1
  by_contra hlt3
  rcases (by { omega } : z_2 = z_1 + 1 ∨ z_2 = z_1 + 2) with rfl | rfl
  · omega
  · omega
}

/-- Two `0`s at step `3` (`A ≤ p`) are automatically consecutive and emit `g (p + 4) = 3`. -/
lemma postCut_step_three_zero_emits_three {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hp : A ≤ p) (hz0 : g p = 0) (hz3 : g (p + 3) = 0) :
    g (p + 4) = 3 := by {
  have h_cut := hT.cut_le
  have h_no : ∀ k, p < k → k < p + 3 → g k ≠ g (p + 3) := by {
    intro k hk1 hk2 hk_eq
    rw [hz3] at hk_eq
    have hd := postCut_zero_gap_ge_three hT hp hk1 hz0 hk_eq
    omega
  }
  have hc := isVanEckFrom_consec_gap_at g M_0 p (p + 3) (p + 4) hT.rec_from
    (by { omega }) (by { omega }) (by { omega }) (hz0.trans hz3.symm) h_no
  omega
}

/-- Three step-3 zeros `g p = g (p + 3) = g (p + 6) = 0` (`A ≤ p`) deterministically force
`g (p + 7) = 3`, `g (p + 8) = 3`, and `g (p + 9) = 1`. -/
theorem postCut_triple_step_three_zeros_forces_one {g : ℕ → ℕ} {M_0 A p : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hp : A ≤ p)
    (hz0 : g p = 0) (hz3 : g (p + 3) = 0) (hz6 : g (p + 6) = 0) :
    g (p + 7) = 3 ∧ g (p + 8) = 3 ∧ g (p + 9) = 1 := by {
  have h_cut := hT.cut_le
  have hg4 := postCut_step_three_zero_emits_three hT hp hz0 hz3
  have hg7 : g (p + 7) = 3 := by {
    have h := postCut_step_three_zero_emits_three hT (by { omega } : A ≤ p + 3) hz3
      (by {
        have h_idx : p + 3 + 3 = p + 6 := by { omega }
        rw [h_idx]
        exact hz6
      })
    have h_idx : p + 3 + 4 = p + 7 := by { omega }
    rw [h_idx] at h
    exact h
  }
  have hg5_ne : g (p + 5) ≠ 3 := by {
    intro hg5
    have h_add : p + 5 + 1 = p + 6 := by { omega }
    have h_sub : p + 5 - 1 = p + 4 := by { omega }
    have h1 := (isVanEckFrom_succ_eq_one_iff g M_0 (p + 5) hT.rec_from
      (by { omega }) (by { omega })).mpr (by { rw [h_sub, hg4, hg5] })
    rw [h_add] at h1
    omega
  }
  have h_no_47 : ∀ k, p + 4 < k → k < p + 7 → g k ≠ g (p + 7) := by {
    intro k hk1 hk2
    rw [hg7]
    rcases (by { omega } : k = p + 5 ∨ k = p + 6) with rfl | rfl
    · exact hg5_ne
    · omega
  }
  have hg8 : g (p + 8) = 3 := by {
    have hc := isVanEckFrom_consec_gap_at g M_0 (p + 4) (p + 7) (p + 8) hT.rec_from
      (by { omega }) (by { omega }) (by { omega }) (hg4.trans hg7.symm) h_no_47
    omega
  }
  have hg9 : g (p + 9) = 1 := by {
    have h_add : p + 8 + 1 = p + 9 := by { omega }
    have h_sub : p + 8 - 1 = p + 7 := by { omega }
    rw [← h_add]
    exact (isVanEckFrom_succ_eq_one_iff g M_0 (p + 8) hT.rec_from
      (by { omega }) (by { omega })).mpr (by { rw [h_sub, hg7, hg8] })
  }
  exact ⟨hg7, hg8, hg9⟩
}

/-- Any four occurrences of `0` from `A` onward satisfy `10 ≤ z_4 - z_1`. -/
theorem postCut_four_zeros_span_ge_ten {g : ℕ → ℕ} {M_0 A z_1 z_2 z_3 z_4 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hz1 : A ≤ z_1)
    (h12 : z_1 < z_2) (h23 : z_2 < z_3) (h34 : z_3 < z_4)
    (gz1 : g z_1 = 0) (gz2 : g z_2 = 0) (gz3 : g z_3 = 0) (gz4 : g z_4 = 0) :
    10 ≤ z_4 - z_1 := by {
  have d1 := postCut_zero_gap_ge_three hT hz1 h12 gz1 gz2
  have d2 := postCut_zero_gap_ge_three hT (by { omega }) h23 gz2 gz3
  have d3 := postCut_zero_gap_ge_three hT (by { omega }) h34 gz3 gz4
  by_contra hlt
  have ez2 : z_2 = z_1 + 3 := by { omega }
  have ez3 : z_3 = z_1 + 6 := by { omega }
  have ez4 : z_4 = z_1 + 9 := by { omega }
  rw [ez2] at gz2
  rw [ez3] at gz3
  rw [ez4] at gz4
  have hf := postCut_triple_step_three_zeros_forces_one hT hz1 gz1 gz2 gz3
  have h1 := hf.2.2
  omega
}

/-- **Parallel-Gap Collision Lemma**: two `(1, *, 0)` events at `q_1 < q_2` (`A ≤ q_1`) MUST be
separated by an intermediate `{0, 1}` occurrence `u ∈ (q_1 + 2, q_2)`, because otherwise
`(q_1, q_2)` are consecutive `1`s and `(q_1 + 2, q_2 + 2)` are consecutive `0`s with the SAME
gap `q_2 - q_1`, forcing `g (q_2 + 1) = g (q_2 + 3)` and `g (q_2 + 4) = 2`. -/
theorem postCut_parallel_one_zero_needs_intermediate {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A ≤ q_1) (hlt : q_1 < q_2)
    (ho1 : g q_1 = 1) (hz1 : g (q_1 + 2) = 0)
    (ho2 : g q_2 = 1) (hz2 : g (q_2 + 2) = 0) :
    ∃ u, q_1 + 2 < u ∧ u < q_2 ∧ g u ≤ 1 := by {
  have h_cut := hT.cut_le
  have hd_ones := postCut_one_gap_ge_three hT hq1 hlt ho1 ho2
  by_contra h_none
  push Not at h_none
  have h_no_1 : ∀ k, q_1 < k → k < q_2 → g k ≠ g q_2 := by {
    intro k hk1 hk2
    rw [ho2]
    by_cases hk_sm : k ≤ q_1 + 2
    · rcases (by { omega } : k = q_1 + 1 ∨ k = q_1 + 2) with rfl | rfl
      · have h3 := hT.small_next_ge_three q_1 hq1 (by { omega })
        omega
      · omega
    · have hgt := h_none k (by { omega }) hk2
      omega
  }
  have hg_q2_1 : g (q_2 + 1) = q_2 - q_1 :=
    isVanEckFrom_consec_gap_at g M_0 q_1 q_2 (q_2 + 1) hT.rec_from
      (by { omega }) hlt rfl (ho1.trans ho2.symm) h_no_1
  have h_no_0 : ∀ k, q_1 + 2 < k → k < q_2 + 2 → g k ≠ g (q_2 + 2) := by {
    intro k hk1 hk2
    rw [hz2]
    by_cases hk_lt : k < q_2
    · have hgt := h_none k hk1 hk_lt
      omega
    · rcases (by { omega } : k = q_2 ∨ k = q_2 + 1) with rfl | rfl
      · omega
      · omega
  }
  have hg_q2_3 : g (q_2 + 3) = q_2 + 2 - (q_1 + 2) :=
    isVanEckFrom_consec_gap_at g M_0 (q_1 + 2) (q_2 + 2) (q_2 + 3) hT.rec_from
      (by { omega }) (by { omega }) (by { omega }) (hz1.trans hz2.symm) h_no_0
  have h_eq : g (q_2 + 1) = g (q_2 + 3) := by { omega }
  exact postCut_no_step_two_repeat hT (by { omega } : A ≤ (q_2 + 1) + 2) h_eq
}

/-- Any two `(1, *, 0)` events from `A` onward satisfy `8 ≤ q_2 - q_1`. -/
theorem postCut_one_zero_pair_dist_ge_eight {g : ℕ → ℕ} {M_0 A q_1 q_2 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A ≤ q_1) (hlt : q_1 < q_2)
    (ho1 : g q_1 = 1) (hz1 : g (q_1 + 2) = 0)
    (ho2 : g q_2 = 1) (hz2 : g (q_2 + 2) = 0) :
    8 ≤ q_2 - q_1 := by {
  rcases postCut_parallel_one_zero_needs_intermediate hT hq1 hlt ho1 hz1 ho2 hz2 with
    ⟨u, hu1, hu2, hu_le⟩
  have h_clr := postCut_zero_two_step_clearance hT (by { omega }) hz1
  have hu_ne3 : u ≠ q_1 + 3 := by {
    intro heq
    have h_idx : q_1 + 2 + 1 = q_1 + 3 := by { omega }
    rw [heq, ← h_idx] at hu_le
    exact absurd h_clr.1 (by { omega })
  }
  have hu_ne4 : u ≠ q_1 + 4 := by {
    intro heq
    have h_idx : q_1 + 2 + 2 = q_1 + 4 := by { omega }
    rw [heq, ← h_idx] at hu_le
    exact absurd h_clr.2 (by { omega })
  }
  have hq2_ne1 : q_2 ≠ u + 1 := by {
    intro heq
    rw [heq] at ho2
    have h3 := hT.small_next_ge_three u (by { omega }) hu_le
    omega
  }
  have hq2_ne2 : q_2 ≠ u + 2 := by {
    intro heq
    rw [heq] at ho2
    exact postCut_no_small_step_two_one hT (by { omega }) hu_le ho2
  }
  omega
}

/-- Any two `{0, 1}` occurrences from `A` onward have distance `≥ 2`. -/
lemma postCut_small_gap_ge_two {g : ℕ → ℕ} {M_0 A i j : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hi : A ≤ i) (hij : i < j)
    (si : g i ≤ 1) (sj : g j ≤ 1) :
    2 ≤ j - i := by {
  by_contra hlt
  have heq : j = i + 1 := by { omega }
  rw [heq] at sj
  have h3 := hT.small_next_ge_three i hi si
  omega
}

/-- Any three occurrences of `{0, 1}` from `A` onward satisfy `5 ≤ i_3 - i_1`. -/
theorem postCut_three_small_span_ge_five {g : ℕ → ℕ} {M_0 A i_1 i_2 i_3 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hi1 : A ≤ i_1) (h12 : i_1 < i_2) (h23 : i_2 < i_3)
    (s1 : g i_1 ≤ 1) (s2 : g i_2 ≤ 1) (s3 : g i_3 ≤ 1) :
    5 ≤ i_3 - i_1 := by {
  have g12 := postCut_small_gap_ge_two hT hi1 h12 s1 s2
  have g23 := postCut_small_gap_ge_two hT (by { omega }) h23 s2 s3
  by_cases e12 : i_2 = i_1 + 2
  · have h_oz := (postCut_small_step_two_small_iff hT hi1).mp ⟨s1, e12 ▸ s2⟩
    have hz2 : g i_2 = 0 := e12 ▸ h_oz.2
    have d23 := postCut_zero_two_step_clearance hT (by { omega }) hz2
    have ne23 : i_3 ≠ i_2 + 2 := fun heq => absurd d23.2 (by {
      rw [← heq]
      omega
    })
    omega
  · omega
}

/-- Any four occurrences of `{0, 1}` (`g i_r ≤ 1`) from `A` onward satisfy `8 ≤ i_4 - i_1`. -/
theorem postCut_four_small_span_ge_eight {g : ℕ → ℕ} {M_0 A i_1 i_2 i_3 i_4 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hi1 : A ≤ i_1)
    (h12 : i_1 < i_2) (h23 : i_2 < i_3) (h34 : i_3 < i_4)
    (s1 : g i_1 ≤ 1) (s2 : g i_2 ≤ 1) (s3 : g i_3 ≤ 1) (s4 : g i_4 ≤ 1) :
    8 ≤ i_4 - i_1 := by {
  have s13 := postCut_three_small_span_ge_five hT hi1 h12 h23 s1 s2 s3
  have s24 := postCut_three_small_span_ge_five hT (by { omega }) h23 h34 s2 s3 s4
  have g12 := postCut_small_gap_ge_two hT hi1 h12 s1 s2
  have g34 := postCut_small_gap_ge_two hT (by { omega }) h34 s3 s4
  by_cases e12 : i_2 = i_1 + 2
  · by_cases e34 : i_4 = i_3 + 2
    · have h_oz1 := (postCut_small_step_two_small_iff hT hi1).mp ⟨s1, e12 ▸ s2⟩
      have h_oz3 := (postCut_small_step_two_small_iff hT (by { omega })).mp ⟨s3, e34 ▸ s4⟩
      have hd8 := postCut_one_zero_pair_dist_ge_eight hT hi1 (by { omega })
        h_oz1.1 h_oz1.2 h_oz3.1 h_oz3.2
      omega
    · omega
  · omega
}

/-- Any four occurrences of `1` from `A` onward satisfy `11 ≤ q_4 - q_1`
(`(3, d, 3)` consecutive `1`-gaps are impossible: `d_3 = 3` forces `d_1 = d_2 ≥ 4`). -/
theorem postCut_four_ones_span_ge_eleven {g : ℕ → ℕ} {M_0 A q_1 q_2 q_3 q_4 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq1 : A ≤ q_1)
    (h12 : q_1 < q_2) (h23 : q_2 < q_3) (h34 : q_3 < q_4)
    (o1 : g q_1 = 1) (o2 : g q_2 = 1) (o3 : g q_3 = 1) (o4 : g q_4 = 1) :
    11 ≤ q_4 - q_1 := by {
  have h_cut := hT.cut_le
  have d12 := postCut_one_gap_ge_three hT hq1 h12 o1 o2
  have d23 := postCut_one_gap_ge_three hT (by { omega }) h23 o2 o3
  have d34 := postCut_one_gap_ge_three hT (by { omega }) h34 o3 o4
  have s13 := postCut_three_ones_span_ge_seven hT hq1 h12 h23 o1 o2 o3
  have s24 := postCut_three_ones_span_ge_seven hT (by { omega }) h23 h34 o2 o3 o4
  by_contra hlt
  have eq2 : q_2 = q_1 + 3 := by { omega }
  have eq3 : q_3 = q_1 + 7 := by { omega }
  have eq4 : q_4 = q_1 + 10 := by { omega }
  have hg4 := postCut_step_three_one_emits_three hT hq1 o1 (eq2 ▸ o2)
  have hg8 : g (q_1 + 8) = 4 := by {
    have hc := isVanEckFrom_consec_gap_at g M_0 q_2 q_3 (q_1 + 8) hT.rec_from
      (by { omega }) h23 (by { omega }) (o2.trans o3.symm) (fun k hk1 hk2 hk_eq => by {
        rw [o3] at hk_eq
        have hd1 := postCut_one_gap_ge_three hT (by { omega }) hk1 o2 hk_eq
        have hd2 := postCut_one_gap_ge_three hT (by { omega }) hk2 hk_eq o3
        omega
      })
    omega
  }
  have hg9 : g (q_1 + 9) = 4 := by {
    have ho4' : g (q_1 + 9 + 1) = 1 := (by { omega } : q_1 + 9 + 1 = q_4).symm ▸ o4
    have hst := (isVanEckFrom_succ_eq_one_iff g M_0 (q_1 + 9) hT.rec_from
      (by { omega }) (by { omega })).mp ho4'
    have h_sub : q_1 + 9 - 1 = q_1 + 8 := by { omega }
    rw [h_sub, hg8] at hst
    exact hst.symm
  }
  have h_add8 : q_1 + 8 + 1 = q_1 + 9 := by { omega }
  have hl := isVanEckFrom_pos_link g M_0 (q_1 + 8) hT.rec_from (by { omega })
    (by {
      rw [h_add8, hg9]
      omega
    } : 0 < g (q_1 + 8 + 1))
  have h_back : q_1 + 8 - g (q_1 + 8 + 1) = q_1 + 4 := by {
    rw [h_add8, hg9]
    omega
  }
  rw [h_back, hg8] at hl
  have h_eq : g (q_1 + 4) = 4 := hl.2.1
  omega
}

/-!
## Section 4: Combinatorial Window Engine & Sharp Density Hierarchy
-/

/-- Extract an ordered pair `x < y` from any `Finset ℕ` of cardinality `> 1`. -/
lemma finset_exists_two_of_one_lt_card (T : Finset ℕ) (h : 1 < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x < y := by {
  rcases Finset.one_lt_card.mp h with ⟨a, ha, b, hb, hab⟩
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact ⟨a, ha, b, hb, hlt⟩
  · exact absurd heq hab
  · exact ⟨b, hb, a, ha, hgt⟩
}

/-- Extract an ordered triple `x < y < z` from any `Finset ℕ` of cardinality `> 2`. -/
lemma finset_exists_three_of_two_lt_card (T : Finset ℕ) (h : 2 < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x < y ∧ y < z := by {
  have hne : T.Nonempty := Finset.card_pos.mp (by { omega })
  let m := T.min' hne
  have hm : m ∈ T := Finset.min'_mem T hne
  have hcard : 1 < (T.erase m).card := by {
    have he := Finset.card_erase_of_mem hm
    omega
  }
  rcases finset_exists_two_of_one_lt_card (T.erase m) hcard with ⟨y, hy, z, hz, hyz⟩
  have hyT : y ∈ T := Finset.mem_of_mem_erase hy
  have hzT : z ∈ T := Finset.mem_of_mem_erase hz
  have hy_ne : y ≠ m := Finset.ne_of_mem_erase hy
  have hle : m ≤ y := Finset.min'_le T y hyT
  exact ⟨m, hm, y, hyT, z, hzT, by { omega }, hyz⟩
}

/-- Extract an ordered quadruple `w < x < y < z` from any `Finset ℕ` of cardinality `> 3`. -/
lemma finset_exists_four_of_three_lt_card (T : Finset ℕ) (h : 3 < T.card) :
    ∃ w ∈ T, ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, w < x ∧ x < y ∧ y < z := by {
  have hne : T.Nonempty := Finset.card_pos.mp (by { omega })
  let m := T.min' hne
  have hm : m ∈ T := Finset.min'_mem T hne
  have hcard : 2 < (T.erase m).card := by {
    have he := Finset.card_erase_of_mem hm
    omega
  }
  rcases finset_exists_three_of_two_lt_card (T.erase m) hcard with
    ⟨x, hx, y, hy, z, hz, hxy, hyz⟩
  have hxT : x ∈ T := Finset.mem_of_mem_erase hx
  have hyT : y ∈ T := Finset.mem_of_mem_erase hy
  have hzT : z ∈ T := Finset.mem_of_mem_erase hz
  have hx_ne : x ≠ m := Finset.ne_of_mem_erase hx
  have hle : m ≤ x := Finset.min'_le T x hxT
  exact ⟨m, hm, x, hxT, y, hyT, z, hzT, by { omega }, hxy, hyz⟩
}

/-- Pairwise span `≥ B` implies at most `1` filtered element in `[m, m + d]` for `d < B`. -/
lemma icc_card_le_one_of_pair_span (P : ℕ → Prop) [DecidablePred P] (m d B : ℕ)
    (hd : d < B) (h_span : ∀ x y, m ≤ x → x < y → P x → P y → B ≤ y - x) :
    ((Finset.Icc m (m + d)).filter P).card ≤ 1 := by {
  by_contra hgt
  rcases finset_exists_two_of_one_lt_card ((Finset.Icc m (m + d)).filter P)
    (by { omega }) with ⟨x, hx, y, hy, hxy⟩
  have hxf := Finset.mem_filter.mp hx
  have hyf := Finset.mem_filter.mp hy
  have hxi := Finset.mem_Icc.mp hxf.1
  have hyi := Finset.mem_Icc.mp hyf.1
  have hsp := h_span x y hxi.1 hxy hxf.2 hyf.2
  omega
}

/-- Triple span `≥ B` implies at most `2` filtered elements in `[m, m + d]` for `d < B`. -/
lemma icc_card_le_two_of_triple_span (P : ℕ → Prop) [DecidablePred P] (m d B : ℕ)
    (hd : d < B)
    (h_span : ∀ x y z, m ≤ x → x < y → y < z → P x → P y → P z → B ≤ z - x) :
    ((Finset.Icc m (m + d)).filter P).card ≤ 2 := by {
  by_contra hgt
  rcases finset_exists_three_of_two_lt_card ((Finset.Icc m (m + d)).filter P)
    (by { omega }) with ⟨x, hx, y, hy, z, hz, hxy, hyz⟩
  have hxf := Finset.mem_filter.mp hx
  have hyf := Finset.mem_filter.mp hy
  have hzf := Finset.mem_filter.mp hz
  have hxi := Finset.mem_Icc.mp hxf.1
  have hzi := Finset.mem_Icc.mp hzf.1
  have hsp := h_span x y z hxi.1 hxy hyz hxf.2 hyf.2 hzf.2
  omega
}

/-- Quadruple span `≥ B` implies at most `3` filtered elements in `[m, m + d]` for `d < B`. -/
lemma icc_card_le_three_of_quad_span (P : ℕ → Prop) [DecidablePred P] (m d B : ℕ)
    (hd : d < B)
    (h_span : ∀ w x y z, m ≤ w → w < x → x < y → y < z →
      P w → P x → P y → P z → B ≤ z - w) :
    ((Finset.Icc m (m + d)).filter P).card ≤ 3 := by {
  by_contra hgt
  rcases finset_exists_four_of_three_lt_card ((Finset.Icc m (m + d)).filter P)
    (by { omega }) with ⟨w, hw, x, hx, y, hy, z, hz, hwx, hxy, hyz⟩
  have hwf := Finset.mem_filter.mp hw
  have hxf := Finset.mem_filter.mp hx
  have hyf := Finset.mem_filter.mp hy
  have hzf := Finset.mem_filter.mp hz
  have hwi := Finset.mem_Icc.mp hwf.1
  have hzi := Finset.mem_Icc.mp hzf.1
  have hsp := h_span w x y z hwi.1 hwx hxy hyz hwf.2 hxf.2 hyf.2 hzf.2
  omega
}

/-- General block-to-window linear density induction on `[a + 1, a + L]`. -/
lemma window_linear_bound_of_block (P : ℕ → Prop) [DecidablePred P]
    (a B K C : ℕ) (hB : 1 ≤ B)
    (h_base : ∀ r < B, B * ((Finset.Icc (a + 1) (a + r)).filter P).card ≤ K * r + C)
    (h_blk : ∀ m ≥ a + 1, ((Finset.Icc m (m + (B - 1))).filter P).card ≤ K)
    (L : ℕ) :
    B * ((Finset.Icc (a + 1) (a + L)).filter P).card ≤ K * L + C := by {
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hlt : L < B
    · exact h_base L hlt
    · let L' := L - B
      let S := (Finset.Icc (a + 1) (a + L)).filter P
      let S0 := (Finset.Icc (a + 1) (a + L')).filter P
      let Tail := (Finset.Icc (a + L' + 1) (a + L' + 1 + (B - 1))).filter P
      have h_sub : S ⊆ S0 ∪ Tail := by {
        intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxi := Finset.mem_Icc.mp hxf.1
        by_cases hxL : x ≤ a + L'
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxi.1, hxL⟩, hxf.2⟩)
        · refine Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxf.2⟩)
      }
      have h_card : S.card ≤ S0.card + Tail.card :=
        le_trans (Finset.card_le_card h_sub) (Finset.card_union_le S0 Tail)
      have h_ih : B * S0.card ≤ K * L' + C := ih L' (by { omega })
      have h_tail : Tail.card ≤ K := h_blk (a + L' + 1) (by { omega })
      have hL_eq : L' + B = L := by { omega }
      change B * S.card ≤ K * L + C
      nlinarith
}

/-- **Sharp `3/11` Window Bound on `1`s**: in any `PostCutTwoFree` window `[a + 1, a + L]`
(`A ≤ a`), `11 * #1s ≤ 3 * L + 10` (upgrading `1/3` and `2/7` to `3/11`, sharp at `L = 4`). -/
theorem postCut_ones_eleven_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ 3 * L + 10 := by {
  refine window_linear_bound_of_block (fun n => g n = 1) a 11 3 10 (by { omega }) ?_ ?_ L
  · intro r hr
    by_cases hr0 : r = 0
    · rw [hr0]
      simp
    · have h_eq : a + r = (a + 1) + (r - 1) := by { omega }
      rw [h_eq]
      by_cases hr3 : r ≤ 3
      · have hc := icc_card_le_one_of_pair_span (fun n => g n = 1) (a + 1) (r - 1) 3
          (by { omega }) (fun x y hx hxy ox oy =>
            postCut_one_gap_ge_three hT (by { omega }) hxy ox oy)
        omega
      · by_cases hr7 : r ≤ 7
        · have hc := icc_card_le_two_of_triple_span (fun n => g n = 1) (a + 1) (r - 1) 7
            (by { omega }) (fun x y z hx hxy hyz ox oy oz =>
              postCut_three_ones_span_ge_seven hT (by { omega }) hxy hyz ox oy oz)
          omega
        · have hc := icc_card_le_three_of_quad_span (fun n => g n = 1) (a + 1) (r - 1) 11
            (by { omega }) (fun w x y z hw hwx hxy hyz ow ox oy oz =>
              postCut_four_ones_span_ge_eleven hT (by { omega }) hwx hxy hyz ow ox oy oz)
          omega
  · intro m hm
    exact icc_card_le_three_of_quad_span (fun n => g n = 1) m 10 11 (by { omega })
      (fun w x y z hw hwx hxy hyz ow ox oy oz =>
        postCut_four_ones_span_ge_eleven hT (by { omega }) hwx hxy hyz ow ox oy oz)
}

/-- **Sharp `3/10` Window Bound on `0`s**: in any `PostCutTwoFree` window `[a + 1, a + L]`
(`A ≤ a`), `10 * #0s ≤ 3 * L + 9` (sharp at `L = 7`). -/
theorem postCut_zeros_ten_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    10 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ 3 * L + 9 := by {
  refine window_linear_bound_of_block (fun n => g n = 0) a 10 3 9 (by { omega }) ?_ ?_ L
  · intro r hr
    by_cases hr0 : r = 0
    · rw [hr0]
      simp
    · have h_eq : a + r = (a + 1) + (r - 1) := by { omega }
      rw [h_eq]
      by_cases hr3 : r ≤ 3
      · have hc := icc_card_le_one_of_pair_span (fun n => g n = 0) (a + 1) (r - 1) 3
          (by { omega }) (fun x y hx hxy zx zy =>
            postCut_zero_gap_ge_three hT (by { omega }) hxy zx zy)
        omega
      · by_cases hr6 : r ≤ 6
        · have hc := icc_card_le_two_of_triple_span (fun n => g n = 0) (a + 1) (r - 1) 6
            (by { omega }) (fun x y z hx hxy hyz zx zy zz => by {
              have d1 := postCut_zero_gap_ge_three hT (by { omega }) hxy zx zy
              have d2 := postCut_zero_gap_ge_three hT (by { omega }) hyz zy zz
              omega
            })
          omega
        · have hc := icc_card_le_three_of_quad_span (fun n => g n = 0) (a + 1) (r - 1) 10
            (by { omega }) (fun w x y z hw hwx hxy hyz zw zx zy zz =>
              postCut_four_zeros_span_ge_ten hT (by { omega }) hwx hxy hyz zw zx zy zz)
          omega
  · intro m hm
    exact icc_card_le_three_of_quad_span (fun n => g n = 0) m 9 10 (by { omega })
      (fun w x y z hw hwx hxy hyz zw zx zy zz =>
        postCut_four_zeros_span_ge_ten hT (by { omega }) hwx hxy hyz zw zx zy zz)
}

/-- **Sharp `3/8` Uniform Linear Window Bound on `{0, 1}`**: in any `PostCutTwoFree` window
`[a + 1, a + L]` (`A ≤ a`), `8 * #{0, 1} ≤ 3 * L + 7` (upgrading `1/2` and `2/5` to `3/8`,
with exact equality at `L = 3` and `L = 11`). -/
theorem postCut_small_eight_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    8 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤ 3 * L + 7 := by {
  refine window_linear_bound_of_block (fun n => g n ≤ 1) a 8 3 7 (by { omega }) ?_ ?_ L
  · intro r hr
    by_cases hr0 : r = 0
    · rw [hr0]
      simp
    · have h_eq : a + r = (a + 1) + (r - 1) := by { omega }
      rw [h_eq]
      by_cases hr2 : r ≤ 2
      · have hc := icc_card_le_one_of_pair_span (fun n => g n ≤ 1) (a + 1) (r - 1) 2
          (by { omega }) (fun x y hx hxy sx sy => by {
            by_contra hlt2
            have heq : y = x + 1 := by { omega }
            rw [heq] at sy
            have h3 := hT.small_next_ge_three x (by { omega }) sx
            omega
          })
        omega
      · by_cases hr5 : r ≤ 5
        · have hc := icc_card_le_two_of_triple_span (fun n => g n ≤ 1) (a + 1) (r - 1) 5
            (by { omega }) (fun x y z hx hxy hyz sx sy sz =>
              postCut_three_small_span_ge_five hT (by { omega }) hxy hyz sx sy sz)
          omega
        · have hc := icc_card_le_three_of_quad_span (fun n => g n ≤ 1) (a + 1) (r - 1) 8
            (by { omega }) (fun w x y z hw hwx hxy hyz sw sx sy sz =>
              postCut_four_small_span_ge_eight hT (by { omega }) hwx hxy hyz sw sx sy sz)
          omega
  · intro m hm
    exact icc_card_le_three_of_quad_span (fun n => g n ≤ 1) m 7 8 (by { omega })
      (fun w x y z hw hwx hxy hyz sw sx sy sz =>
        postCut_four_small_span_ge_eight hT (by { omega }) hwx hxy hyz sw sx sy sz)
}

/-- Index set of in-window `(1, *, 0)` distance-2 pairs in `[a + 1, a + L]`. -/
def oneZeroPairs (g : ℕ → ℕ) (a L : ℕ) : Finset ℕ :=
  (Finset.Icc (a + 1) (a + L)).filter (fun q => q + 2 ≤ a + L ∧ g q = 1 ∧ g (q + 2) = 0)

/-- Helper: monotonic inclusion of `oneZeroPairs` when advancing the left endpoint. -/
lemma oneZeroPairs_shift_subset (g : ℕ → ℕ) (a d L : ℕ) (hd : d ≤ L) :
    oneZeroPairs g (a + d) (L - d) ⊆ oneZeroPairs g a L := by {
  intro q hq
  have hqf := Finset.mem_filter.mp hq
  have hqi := Finset.mem_Icc.mp hqf.1
  have h_end : a + d + (L - d) = a + L := by { omega }
  rw [h_end] at hqi hqf
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, hqi.2⟩, hqf.2⟩
}

/-- Helper: peeling `[a + 1, a + d]` from `[a + 1, a + L]` when only `a + 1` satisfies `P`. -/
lemma small_window_peel_head (P : ℕ → Prop) [DecidablePred P] (a d L : ℕ)
    (hd1 : 1 ≤ d) (hdL : d ≤ L) (h_head : P (a + 1))
    (h_rest : ∀ k, a + 1 < k → k ≤ a + d → ¬ P k) :
    ((Finset.Icc (a + 1) (a + L)).filter P).card =
      1 + ((Finset.Icc (a + d + 1) (a + d + (L - d))).filter P).card := by {
  let S := (Finset.Icc (a + 1) (a + L)).filter P
  let S' := (Finset.Icc (a + d + 1) (a + d + (L - d))).filter P
  have ha1_mem : a + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by { omega }⟩, h_head⟩
  have h_eq : S = insert (a + 1) S' := by {
    ext x
    simp only [S, S', Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hPx⟩
      by_cases hle : x ≤ a + d
      · by_cases heq : x = a + 1
        · exact Or.inl heq
        · exact False.elim (h_rest x (by { omega }) hle hPx)
      · exact Or.inr ⟨⟨by { omega }, by { omega }⟩, hPx⟩
    · rintro (rfl | ⟨⟨hx1, hx2⟩, hPx⟩)
      · exact ⟨⟨le_rfl, by { omega }⟩, h_head⟩
      · exact ⟨⟨by { omega }, by { omega }⟩, hPx⟩
  }
  have h_not : a + 1 ∉ S' := by {
    intro hm
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    omega
  }
  change S.card = 1 + S'.card
  rw [h_eq, Finset.card_insert_of_notMem h_not]
  omega
}

/-- Helper: inductive step of `postCut_small_three_mul_le_add_oneZeroPairs` when `g (a + 1) ≤ 1`
and `3 ≤ L`. -/
lemma postCut_small_three_mul_step_hit {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hL3 : 3 ≤ L) (hs1 : g (a + 1) ≤ 1)
    (ih : ∀ m < L, ∀ b, A ≤ b →
      3 * ((Finset.Icc (b + 1) (b + m)).filter (fun n => g n ≤ 1)).card ≤
        m + 2 + (oneZeroPairs g b m).card) :
    3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤
      L + 2 + (oneZeroPairs g a L).card := by {
  have hnot2 : ¬ (g (a + 2) ≤ 1) := fun hle2 =>
    absurd (hT.small_next_ge_three (a + 1) (by { omega }) hs1)
      (by {
        have h_idx : a + 1 + 1 = a + 2 := by { omega }
        rw [h_idx]
        omega
      })
  by_cases hs3 : g (a + 3) ≤ 1
  · have hs3' : g (a + 1 + 2) ≤ 1 := (by { omega } : a + 1 + 2 = a + 3).symm ▸ hs3
    have hoz := (postCut_small_step_two_small_iff hT (by { omega } : A ≤ a + 1)).mp ⟨hs1, hs3'⟩
    have hpeel := small_window_peel_head (fun n => g n ≤ 1) a 2 L (by { omega }) (by { omega }) hs1
      (fun k hk1 hk2 => (by { omega } : k = a + 2) ▸ hnot2)
    have hq_mem : a + 1 ∈ oneZeroPairs g a L :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by { omega }⟩,
        by { omega }, hoz.1, hoz.2⟩
    have hq_sub : oneZeroPairs g (a + 2) (L - 2) ⊆ (oneZeroPairs g a L).erase (a + 1) :=
      fun q hq => Finset.mem_erase.mpr
        ⟨by {
          have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
          omega
        }, oneZeroPairs_shift_subset g a 2 L (by { omega }) hq⟩
    have hq_card : (oneZeroPairs g (a + 2) (L - 2)).card + 1 ≤ (oneZeroPairs g a L).card := by {
      have hc := Finset.card_le_card hq_sub
      have he := Finset.card_erase_of_mem hq_mem
      have hpos : 1 ≤ (oneZeroPairs g a L).card := Finset.card_pos.mpr ⟨a + 1, hq_mem⟩
      omega
    }
    have h_ih := ih (L - 2) (by { omega }) (a + 2) (by { omega })
    rw [hpeel]
    omega
  · have hpeel := small_window_peel_head (fun n => g n ≤ 1) a 3 L (by { omega }) hL3 hs1
      (fun k hk1 hk2 => by {
        rcases (by { omega } : k = a + 2 ∨ k = a + 3) with rfl | rfl
        · exact hnot2
        · exact hs3
      })
    have hq_card := Finset.card_le_card (oneZeroPairs_shift_subset g a 3 L hL3)
    have h_ih := ih (L - 3) (by { omega }) (a + 3) (by { omega })
    rw [hpeel]
    omega
}

/-- **Exact `1/3` Window Decomposition**: in any `PostCutTwoFree` window `[a + 1, a + L]`
(`A ≤ a`), `3 * #{0, 1} ≤ L + 2 + |oneZeroPairs g a L|`. -/
theorem postCut_small_three_mul_le_add_oneZeroPairs {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) :
    ∀ L a, A ≤ a →
      3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤
        L + 2 + (oneZeroPairs g a L).card := by {
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro a ha
    by_cases hL2 : L ≤ 2
    · by_cases hL0 : L = 0
      · rw [hL0]
        simp
      · have h_end : a + L = (a + 1) + (L - 1) := by { omega }
        rw [h_end]
        have hc := icc_card_le_one_of_pair_span (fun n => g n ≤ 1) (a + 1) (L - 1) 2
          (by { omega }) (fun x y hx hxy sx sy =>
            postCut_small_gap_ge_two hT (by { omega }) hxy sx sy)
        omega
    · by_cases hs1 : g (a + 1) ≤ 1
      · exact postCut_small_three_mul_step_hit hT ha (by { omega }) hs1 ih
      · have h_eq : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1) =
            (Finset.Icc (a + 1 + 1) (a + 1 + (L - 1))).filter (fun n => g n ≤ 1) := by {
          ext x
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, hPx⟩
            have hne : x ≠ a + 1 := fun heq => hs1 (heq ▸ hPx)
            exact ⟨⟨by { omega }, by { omega }⟩, hPx⟩
          · rintro ⟨⟨hx1, hx2⟩, hPx⟩
            exact ⟨⟨by { omega }, by { omega }⟩, hPx⟩
        }
        have hq_card := Finset.card_le_card (oneZeroPairs_shift_subset g a 1 L (by { omega }))
        have h_ih := ih (L - 1) (by { omega }) (a + 1) (by { omega })
        rw [h_eq]
        omega
}

/-- Sum of `k` distinct natural numbers each `≥ 3` satisfies `k * (k + 5) ≤ 2 * ∑_{v ∈ V} v`. -/
lemma finset_sum_ge_three_quad_lower (V : Finset ℕ) (hV : ∀ v ∈ V, 3 ≤ v) :
    V.card * (V.card + 5) ≤ 2 * ∑ v ∈ V, v := by {
  induction h_card : V.card using Nat.strong_induction_on generalizing V with
  | h k ih =>
    cases k with
    | zero =>
      omega
    | succ m =>
      have hne : V.Nonempty := Finset.card_pos.mp (by { omega })
      let x := V.max' hne
      have hx : x ∈ V := Finset.max'_mem V hne
      have h_sub : V ⊆ Finset.Icc 3 x :=
        fun v hv => Finset.mem_Icc.mpr ⟨hV v hv, Finset.le_max' V v hv⟩
      have hc_le : V.card ≤ (Finset.Icc 3 x).card := Finset.card_le_card h_sub
      simp only [Nat.card_Icc] at hc_le
      have hx_ge : m + 3 ≤ x := by { omega }
      let V' := V.erase x
      have hc' : V'.card = m := by {
        change (V.erase x).card = m
        have he := Finset.card_erase_of_mem hx
        omega
      }
      have h_ih := ih m (by { omega }) V' (fun v hv => hV v (Finset.mem_of_mem_erase hv)) hc'
      have h_sum : ∑ v ∈ V, v = x + ∑ v ∈ V', v := (Finset.add_sum_erase V id hx).symm
      rw [h_sum]
      nlinarith
}

/-- Helper: each `q ∈ Q \ {min Q}` has a `1`-return link `[q - g (q + 1), q) ⊆ [min Q, a + L)`
containing no intermediate `1`. -/
lemma postCut_oneZeroPairs_prev_spec {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hne : (oneZeroPairs g a L).Nonempty)
    {q : ℕ} (hq : q ∈ (oneZeroPairs g a L).erase ((oneZeroPairs g a L).min' hne)) :
    g (q + 1) ≤ q ∧ (oneZeroPairs g a L).min' hne ≤ q - g (q + 1) ∧
      ∀ k, q - g (q + 1) < k → k < q → g k ≠ 1 := by {
  have h_cut := hT.cut_le
  let Q := oneZeroPairs g a L
  let q0 := Q.min' hne
  have hq0_f := Finset.mem_filter.mp (Finset.min'_mem Q hne)
  have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq
  have hqf := Finset.mem_filter.mp hqQ
  have hqi := Finset.mem_Icc.mp hqf.1
  have hq_gt : q0 < q := lt_of_le_of_ne (Finset.min'_le Q q hqQ) (Finset.ne_of_mem_erase hq).symm
  have h3 := hT.small_next_ge_three q (by { omega }) (by { omega })
  have hl := isVanEckFrom_pos_link g M_0 q hT.rec_from (by { omega }) (by { omega })
  have h_ge_q0 : q0 ≤ q - g (q + 1) := by {
    by_contra hlt
    exact hl.2.2 q0 (by { omega }) hq_gt (hq0_f.2.2.1.trans hqf.2.2.1.symm)
  }
  refine ⟨hl.1, h_ge_q0, fun k hk1 hk2 hk1_eq => ?_⟩
  exact hl.2.2 k hk1 hk2 (hk1_eq.trans hqf.2.2.1.symm)
}

/-- Helper: disjointness & span bound of `1`-return intervals ending at `Q \ {min Q}`. -/
lemma postCut_oneZeroPairs_erase_sum_le {g : ℕ → ℕ} {M_0 A a L : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hne : (oneZeroPairs g a L).Nonempty) :
    ∑ q ∈ (oneZeroPairs g a L).erase ((oneZeroPairs g a L).min' hne), g (q + 1) ≤ L := by {
  have hq0_i := Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.min'_mem (oneZeroPairs g a L) hne)).1
  have h_disj :
      (((oneZeroPairs g a L).erase ((oneZeroPairs g a L).min' hne) : Finset ℕ) :
        Set ℕ).PairwiseDisjoint (fun q => Finset.Ico (q - g (q + 1)) q) := by {
    intro q_1 hq1 q_2 hq2 hne12
    refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
    have hi1 := Finset.mem_Ico.mp hk1
    have hi2 := Finset.mem_Ico.mp hk2
    rcases lt_trichotomy q_1 q_2 with hlt | heq | hgt
    · have hl2 := postCut_oneZeroPairs_prev_spec hT ha hne hq2
      have ho1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1)).2.2.1
      exact hl2.2.2 q_1 (by { omega }) hlt ho1
    · exact hne12 heq
    · have hl1 := postCut_oneZeroPairs_prev_spec hT ha hne hq1
      have ho2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq2)).2.2.1
      exact hl1.2.2 q_2 (by { omega }) hgt ho2
  }
  have h_sub : ((oneZeroPairs g a L).erase ((oneZeroPairs g a L).min' hne)).biUnion
      (fun q => Finset.Ico (q - g (q + 1)) q) ⊆
      Finset.Ico ((oneZeroPairs g a L).min' hne) (a + L) := by {
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨q, hq, hkq⟩
    have hi := Finset.mem_Ico.mp hkq
    have hl := postCut_oneZeroPairs_prev_spec hT ha hne hq
    have hq_i := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1
    exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
  }
  have hc_le := Finset.card_le_card h_sub
  rw [Finset.card_biUnion h_disj] at hc_le
  simp only [Nat.card_Ico] at hc_le
  have h_sum_eq : ∑ q ∈ (oneZeroPairs g a L).erase ((oneZeroPairs g a L).min' hne),
      (q - (q - g (q + 1))) =
      ∑ q ∈ (oneZeroPairs g a L).erase ((oneZeroPairs g a L).min' hne), g (q + 1) :=
    Finset.sum_congr rfl (fun q hq => by {
      have hl := (postCut_oneZeroPairs_prev_spec hT ha hne hq).1
      omega
    })
  rw [h_sum_eq] at hc_le
  omega
}

/-- **Quadratic `Q`-Depletion Bound**: every `(1, *, 0)` pair after the first in `[a + 1, a + L]`
consumes a distinct brand-new `1`-return gap `≥ 3`, forcing
`(|Q| - 1) * (|Q| + 4) ≤ 2 * L`. -/
theorem postCut_oneZeroPairs_quad_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    ((oneZeroPairs g a L).card - 1) * ((oneZeroPairs g a L).card + 4) ≤ 2 * L := by {
  let Q := oneZeroPairs g a L
  by_cases hne : Q.Nonempty
  · let q0 := Q.min' hne
    let Q' := Q.erase q0
    have h_inj : Set.InjOn (fun q => g (q + 1)) (Q' : Set ℕ) := by {
      intro q_1 hq1 q_2 hq2 heq
      have f1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1)
      have f2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq2)
      have i1 := Finset.mem_Icc.mp f1.1
      have i2 := Finset.mem_Icc.mp f2.1
      rcases lt_trichotomy q_1 q_2 with hlt | rfl | hgt
      · have hnew2 := postCut_one_zero_mid_new_and_ge_three hT (by { omega }) f2.2.2.1 f2.2.2.2
        exact absurd heq (hnew2.2 (q_1 + 1) (by { omega }))
      · rfl
      · have hnew1 := postCut_one_zero_mid_new_and_ge_three hT (by { omega }) f1.2.2.1 f1.2.2.2
        exact absurd heq.symm (hnew1.2 (q_2 + 1) (by { omega }))
    }
    let V := Q'.image (fun q => g (q + 1))
    have hV3 : ∀ v ∈ V, 3 ≤ v := by {
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have i := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1
      have f := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
      exact hT.small_next_ge_three q (by { omega }) (by { omega })
    }
    have h_quad := finset_sum_ge_three_quad_lower V hV3
    rw [Finset.card_image_of_injOn h_inj, Finset.sum_image h_inj] at h_quad
    have hc_er : Q'.card = Q.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem Q hne)
    have h_up := postCut_oneZeroPairs_erase_sum_le hT ha hne
    change ∑ q ∈ Q', g (q + 1) ≤ L at h_up
    change Q'.card * (Q'.card + 5) ≤ 2 * ∑ q ∈ Q', g (q + 1) at h_quad
    change (Q.card - 1) * (Q.card + 4) ≤ 2 * L
    rw [hc_er] at h_quad
    have h_pos : 1 ≤ Q.card := Finset.card_pos.mpr hne
    have h_add : Q.card - 1 + 5 = Q.card + 4 := by { omega }
    rw [h_add] at h_quad
    omega
  · have hc0 : Q.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.card_empty
    change (Q.card - 1) * (Q.card + 4) ≤ 2 * L
    rw [hc0]
    simp
}

/-- **Sharp Asymptotic `1/3` Window Density Bound on `{0, 1}`**:
for EVERY `PostCutTwoFree` window `[a + 1, a + L]` (`A ≤ a`) and EVERY `L : ℕ`,
`(3 * #{0, 1} - L - 3) ^ 2 ≤ 2 * L` (hence `limsup_{L → ∞} #{0, 1} / L ≤ 1 / 3`). -/
theorem postCut_small_asymptotic_one_third_sq_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    (3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card - L - 3) ^ 2 ≤ 2 * L := by {
  let S := (Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)
  let Q := oneZeroPairs g a L
  have h_dec := postCut_small_three_mul_le_add_oneZeroPairs hT L a ha
  have h_quad := postCut_oneZeroPairs_quad_bound hT a L ha
  change 3 * S.card ≤ L + 2 + Q.card at h_dec
  change (Q.card - 1) * (Q.card + 4) ≤ 2 * L at h_quad
  change (3 * S.card - L - 3) ^ 2 ≤ 2 * L
  by_cases hle : 3 * S.card ≤ L + 3
  · have hz : 3 * S.card - L - 3 = 0 := by { omega }
    rw [hz]
    simp
  · have hd_le1 : 3 * S.card - L - 3 ≤ Q.card - 1 := by { omega }
    have hd_le2 : 3 * S.card - L - 3 ≤ Q.card + 4 := by { omega }
    have hmul : (3 * S.card - L - 3) ^ 2 ≤ (Q.card - 1) * (Q.card + 4) := by {
      rw [sq]
      exact Nat.mul_le_mul hd_le1 hd_le2
    }
    exact le_trans hmul h_quad
}

/-!
## Section 5: Concrete `vanEckNthTerm` Triad Window Specializations
-/

/-- Concrete `3/11` `1`-density bound for `vanEckNthTerm` in any `2`-free tail
(`a ≥ max N_0 3 + 1`). -/
theorem no_twos_vanEck_ones_eleven_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 + 1 ≤ a) :
    11 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 1)).card ≤
      3 * L + 10 := by {
  exact postCut_ones_eleven_window_bound (vanEck_postCutTwoFree N_0 h_no_twos) a L ha
}

/-- Concrete `3/10` `0`-density bound for `vanEckNthTerm` in any `2`-free tail
(`a ≥ max N_0 3 + 1`). -/
theorem no_twos_vanEck_zeros_ten_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 + 1 ≤ a) :
    10 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 0)).card ≤
      3 * L + 9 := by {
  exact postCut_zeros_ten_window_bound (vanEck_postCutTwoFree N_0 h_no_twos) a L ha
}

/-- Concrete `3/8` uniform linear `{0, 1}` bound for `vanEckNthTerm` in any `2`-free tail
(sharpening `no_twos_small_terms_half_window_bound` from `1/2` to `3/8`). -/
theorem no_twos_vanEck_small_eight_window_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 + 1 ≤ a) :
    8 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 1)).card ≤
      3 * L + 7 := by {
  exact postCut_small_eight_window_bound (vanEck_postCutTwoFree N_0 h_no_twos) a L ha
}

/-- Concrete asymptotic `1/3` `{0, 1}` window bound for `vanEckNthTerm` in any `2`-free tail:
`(3 * #{0, 1} - L - 3) ^ 2 ≤ 2 * L` for all `L`. -/
theorem no_twos_vanEck_small_asymptotic_third_bound (N_0 a L : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 + 1 ≤ a) :
    (3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n ≤ 1)).card -
      L - 3) ^ 2 ≤ 2 * L := by {
  exact postCut_small_asymptotic_one_third_sq_bound
    (vanEck_postCutTwoFree N_0 h_no_twos) a L ha
}

/-!
## Section 6: `InfiniteOnes`, `{1, 2}`-Free Tail Rigidity & `InfiniteTwos` Bridges
-/

/-- If `1` never appears after `N_1` in an `IsVanEckFrom g M_0` sequence, then no consecutive
equal pair `g m = g (m + 1)` occurs from `max M_0 N_1` onward. -/
theorem isVanEckFrom_no_stutter_of_no_ones (g : ℕ → ℕ) (M_0 N_1 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no1 : ∀ k > N_1, g k ≠ 1) (hm : max M_0 N_1 ≤ m) :
    g m ≠ g (m + 1) := by {
  intro heq
  have h1 := (isVanEckFrom_succ_eq_one_iff g M_0 (m + 1) h_rec
    (by { omega }) (by { omega })).mpr (by {
      have h_sub : m + 1 - 1 = m := by { omega }
      rw [h_sub]
      exact heq
    })
  exact h_no1 (m + 1 + 1) (by { omega }) h1
}

/-- `InfiniteOnes` is equivalent to infinitely many adjacent stutters `a(m) = a(m + 1)`. -/
theorem infiniteOnes_iff_infinite_stutters :
    InfiniteOnes ↔ ∀ N, ∃ m > N, vanEckNthTerm m = vanEckNthTerm (m + 1) := by {
  constructor
  · intro h1 N
    rcases h1 (N + 2) with ⟨k, hk_gt, hk1⟩
    have h_add : k - 1 + 1 = k := by { omega }
    rw [← h_add] at hk1
    have hst := (vanEck_succ_eq_one_iff (k - 1) (by { omega })).mp hk1
    refine ⟨k - 2, by { omega }, ?_⟩
    have h1_idx : k - 1 - 1 = k - 2 := by { omega }
    have h2_idx : k - 2 + 1 = k - 1 := by { omega }
    rw [h1_idx] at hst
    rw [h2_idx]
    exact hst
  · intro hst N
    rcases hst N with ⟨m, hm_gt, heq⟩
    refine ⟨m + 2, by { omega }, ?_⟩
    have h_add : m + 1 + 1 = m + 2 := by { omega }
    rw [← h_add]
    refine (vanEck_succ_eq_one_iff (m + 1) (by { omega })).mpr ?_
    have h_sub : m + 1 - 1 = m := by { omega }
    rw [h_sub]
    exact heq
}

/-- `InfiniteOnes` is equivalent to infinitely many fixed-point self-resonances
`IsSelfResonantAt vanEckNthTerm m`. -/
theorem infiniteOnes_iff_infinite_selfResonances :
    InfiniteOnes ↔ ∀ N, ∃ m > N, IsSelfResonantAt vanEckNthTerm m := by {
  constructor
  · intro h1 N
    rcases h1 (max (N + 1) 2) with ⟨k, hk_gt, hk1⟩
    have h_add : k - 1 + 1 = k := by { omega }
    rw [← h_add] at hk1
    have hsr := (vanEck_succ_eq_one_iff_selfResonant (k - 1) (by { omega })).mp hk1
    exact ⟨k - 1, by { omega }, hsr.2⟩
  · intro hsr N
    rcases hsr (max N 1) with ⟨m, hm_gt, hm_sr⟩
    have h1 := (vanEck_succ_eq_one_iff_selfResonant m (by { omega })).mpr
      ⟨by {
        have h_ne1 : vanEckNthTerm m ≠ 1 := fun ho => by {
          have hn1 := (vanEck_succ_eq_one_iff m (by { omega })).mpr hm_sr.2.2.1
          exact vanEck_no_consecutive_ones m ⟨ho, hn1⟩
        }
        have hpos := hm_sr.1
        omega
      }, hm_sr⟩
    exact ⟨m + 1, by { omega }, h1⟩
}

/-- **Pairwise-Distinct Consecutive Triples in `{1, 2}`-Free Tails**: if `g` is `{1, 2}`-free
from `A` onward, every consecutive triple `(g m, g (m + 1), g (m + 2))` (`m ≥ A`) consists of
three pairwise distinct values (`card = 3`). -/
theorem postCut_one_two_free_triple_distinct {g : ℕ → ℕ} {M_0 A m : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (hm : A ≤ m) :
    g m ≠ g (m + 1) ∧ g (m + 1) ≠ g (m + 2) ∧ g m ≠ g (m + 2) ∧
      ({g m, g (m + 1), g (m + 2)} : Finset ℕ).card = 3 := by {
  have h_cut := hT.cut_le
  have h01 : g m ≠ g (m + 1) := by {
    intro heq
    have h1 := (isVanEckFrom_succ_eq_one_iff g M_0 (m + 1) hT.rec_from
      (by { omega }) (by { omega })).mpr (by {
        have h_sub : m + 1 - 1 = m := by { omega }
        rw [h_sub]
        exact heq
      })
    have h_idx : m + 1 + 1 = m + 2 := by { omega }
    rw [h_idx] at h1
    exact h_no1 (m + 2) (by { omega }) h1
  }
  have h12 : g (m + 1) ≠ g (m + 2) := by {
    intro heq
    have h1 := (isVanEckFrom_succ_eq_one_iff g M_0 (m + 2) hT.rec_from
      (by { omega }) (by { omega })).mpr (by {
        have h_sub : m + 2 - 1 = m + 1 := by { omega }
        rw [h_sub]
        exact heq
      })
    have h_idx : m + 2 + 1 = m + 3 := by { omega }
    rw [h_idx] at h1
    exact h_no1 (m + 3) (by { omega }) h1
  }
  have h02 : g m ≠ g (m + 2) := postCut_no_step_two_repeat hT (by { omega })
  have hc3 : ({g m, g (m + 1), g (m + 2)} : Finset ℕ).card = 3 := by {
    rw [Finset.card_insert_of_notMem (by { simp [h01, h02] })]
    rw [Finset.card_insert_of_notMem (by { simp [h12] })]
    simp
  }
  exact ⟨h01, h12, h02, hc3⟩
}

/-- In a `{1, 2}`-free tail, even THREE step-3 zeros are impossible (`7 ≤ z_3 - z_1`),
because `g p = g (p + 3) = g (p + 6) = 0` forces `g (p + 9) = 1`. -/
theorem postCut_one_two_free_three_zeros_span_ge_seven {g : ℕ → ℕ} {M_0 A z_1 z_2 z_3 : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1)
    (hz1 : A ≤ z_1) (h12 : z_1 < z_2) (h23 : z_2 < z_3)
    (gz1 : g z_1 = 0) (gz2 : g z_2 = 0) (gz3 : g z_3 = 0) :
    7 ≤ z_3 - z_1 := by {
  have d1 := postCut_zero_gap_ge_three hT hz1 h12 gz1 gz2
  have d2 := postCut_zero_gap_ge_three hT (by { omega }) h23 gz2 gz3
  by_contra hlt
  have ez2 : z_2 = z_1 + 3 := by { omega }
  have ez3 : z_3 = z_1 + 6 := by { omega }
  rw [ez2] at gz2
  rw [ez3] at gz3
  have hf := postCut_triple_step_three_zeros_forces_one hT hz1 gz1 gz2 gz3
  exact h_no1 (z_1 + 9) (by { omega }) hf.2.2
}

/-- **Sharp `2/7` Small-Value Window Bound in `{1, 2}`-Free Tails**: if `g` avoids `{1, 2}`
from `A` onward, `7 * #{0, 1} ≤ 2 * L + 6` on every window `[a + 1, a + L]` (`A ≤ a`). -/
theorem postCut_one_two_free_small_seven_window_bound {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (a L : ℕ) (ha : A ≤ a) :
    7 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ≤ 2 * L + 6 := by {
  have h_eq_zero : ∀ n ≥ A, g n ≤ 1 → g n = 0 := by {
    intro n hn hle
    have hn1 := h_no1 n hn
    omega
  }
  refine window_linear_bound_of_block (fun n => g n ≤ 1) a 7 2 6 (by { omega }) ?_ ?_ L
  · intro r hr
    by_cases hr0 : r = 0
    · rw [hr0]
      simp
    · have h_end : a + r = (a + 1) + (r - 1) := by { omega }
      rw [h_end]
      by_cases hr3 : r ≤ 3
      · have hc := icc_card_le_one_of_pair_span (fun n => g n ≤ 1) (a + 1) (r - 1) 3
          (by { omega }) (fun x y hx hxy sx sy =>
            postCut_zero_gap_ge_three hT (by { omega }) hxy
              (h_eq_zero x (by { omega }) sx) (h_eq_zero y (by { omega }) sy))
        omega
      · have hc := icc_card_le_two_of_triple_span (fun n => g n ≤ 1) (a + 1) (r - 1) 7
          (by { omega }) (fun x y z hx hxy hyz sx sy sz =>
            postCut_one_two_free_three_zeros_span_ge_seven hT h_no1 (by { omega }) hxy hyz
              (h_eq_zero x (by { omega }) sx) (h_eq_zero y (by { omega }) sy)
              (h_eq_zero z (by { omega }) sz))
        omega
  · intro m hm
    exact icc_card_le_two_of_triple_span (fun n => g n ≤ 1) m 6 7 (by { omega })
      (fun x y z hx hxy hyz sx sy sz =>
        postCut_one_two_free_three_zeros_span_ge_seven hT h_no1 (by { omega }) hxy hyz
          (h_eq_zero x (by { omega }) sx) (h_eq_zero y (by { omega }) sy)
          (h_eq_zero z (by { omega }) sz))
}

/-- Windowed Return-Forest Sum Squeeze for `{1, 2}`-Free Tails: every positive window step
in `[a, N)` (`A ≤ a ≤ N`) emits a gap `≥ 3`, forcing
`3 * (N - a - |fromZeroIdx g a N|) ≤ ∑_{p ∈ fromLastIdx g a N} p - ∑_{m ∈ fromZeroIdx g a N} m`. -/
theorem postCut_one_two_free_forest_sum_squeeze {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoFree g M_0 A) (h_no1 : ∀ n ≥ A, g n ≠ 1) (ha : A ≤ a) (hN : a ≤ N) :
    3 * (N - a - (fromZeroIdx g a N).card) + ∑ m ∈ fromZeroIdx g a N, m +
      ∑ p ∈ fromPreAnchorIdx g a N, p ≤ ∑ p ∈ fromLastIdx g a N, p := by {
  have h_cut := hT.cut_le
  have h_cons := isVanEckFrom_sum_succ_eq g M_0 a N hT.rec_from (by { omega })
  have h_part := sum_fromPosIdx_add_fromZeroIdx g a N (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at h_part
  have h_ge3 : 3 * (fromPosIdx g a N).card ≤ ∑ m ∈ Finset.Ico a N, g (m + 1) := by {
    have hc : 3 * (fromPosIdx g a N).card = ∑ _m ∈ fromPosIdx g a N, 3 := by {
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    }
    rw [hc]
    calc ∑ _m ∈ fromPosIdx g a N, 3
      _ ≤ ∑ m ∈ fromPosIdx g a N, g (m + 1) := by {
        refine Finset.sum_le_sum (fun m hm => ?_)
        have mf := Finset.mem_filter.mp hm
        have mi := Finset.mem_Ico.mp mf.1
        have hn1 := h_no1 (m + 1) (by { omega })
        have hn2 := hT.no_two (m + 1) (by { omega })
        have hpos := mf.2
        omega
      }
      _ ≤ ∑ m ∈ Finset.Ico a N, g (m + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
  }
  omega
}

/-- **Bridge 1 (`{0, 1}` Density Trap → `InfiniteTwos`)**: if for every threshold `N_0` some
post-cut window `[a + 1, a + L]` (`a ≥ max N_0 3 + 1`) violates `(3 * #{0, 1} - L - 3)^2 ≤ 2 * L`
(in particular if `liminf #{0, 1} / L > 1/3`), then `InfiniteTwos` holds unconditionally. -/
theorem infinite_twos_of_small_density_exceeds_third
    (h_exceed : ∀ N_0, ∃ a ≥ max N_0 3 + 1, ∃ L,
      2 * L < (3 * ((Finset.Icc (a + 1) (a + L)).filter
        (fun n => vanEckNthTerm n ≤ 1)).card - L - 3) ^ 2) :
    InfiniteTwos := by {
  intro N_0
  by_contra h_none
  push Not at h_none
  rcases h_exceed N_0 with ⟨a, ha, L, hgt⟩
  have hle := no_twos_vanEck_small_asymptotic_third_bound N_0 a L h_none ha
  omega
}

/-- **Bridge 2 (Two-Regime Dichotomy Reduction of `InfiniteTwos`)**:
by `infinite_twos_of_no_post_cut_two_free_tail` and `exists_postCutTwoFree_of_ray`, proving
`InfiniteTwos` reduces to refuting two clean `PostCutTwoFree` regimes on an unbounded sequence
`g` with infinitely many zeros:
1. the `{1, 2}`-free stutterless regime (`∀ n ≥ A, g n ≠ 1`), and
2. the infinite self-resonance regime (`∀ K, ∃ m > K, 3 ≤ g m ∧ IsSelfResonantAt g m`). -/
theorem infinite_twos_of_stutterless_and_selfResonant_refuted
    (h_no_12_free : ∀ (g : ℕ → ℕ) (M_0 A : ℕ),
      PostCutTwoFree g M_0 A →
      (∀ n ≥ A, g n ≠ 1) →
      (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) →
      False)
    (h_no_inf_sr : ∀ (g : ℕ → ℕ) (M_0 A : ℕ),
      PostCutTwoFree g M_0 A →
      (∀ K, ∃ m > K, 3 ≤ g m ∧ IsSelfResonantAt g m ∧ g (m + 1) = 1) →
      (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) →
      False) :
    InfiniteTwos := by {
  refine (infinite_twos_of_no_post_cut_two_free_tail ?_).2
  intro g M_0 hg0 h_no2 h_no11 h_inf0 h_unb h_rec
  rcases exists_postCutTwoFree_of_ray g M_0 0 h_rec hg0
    (fun k hk => h_no2 k (by { omega })) h_no11 with ⟨A, hT⟩
  by_cases h_inf1 : ∀ K, ∃ q > K, g q = 1
  · refine h_no_inf_sr g M_0 A hT (fun K => ?_) h_inf0 h_unb
    rcases h_inf1 (max (K + 1) (A + 1)) with ⟨q, hq_gt, hq1⟩
    have h_add : q - 1 + 1 = q := by { omega }
    rw [← h_add] at hq1
    have hsr := (postCut_succ_eq_one_iff_selfResonant hT (by { omega } : A + 1 ≤ q - 1)).mp hq1
    exact ⟨q - 1, by { omega }, hsr.1, hsr.2, hq1⟩
  · push Not at h_inf1
    rcases h_inf1 with ⟨K_1, hK1⟩
    let A' := max A (K_1 + 1)
    have hT' : PostCutTwoFree g M_0 A' :=
      ⟨hT.rec_from,
        by {
          have hc := hT.cut_le
          omega
        },
        by {
          rcases hT.zero_seen with ⟨z_0, hz0_lt, hz0⟩
          exact ⟨z_0, by { omega }, hz0⟩
        },
        fun n hn => hT.no_two n (by { omega }),
        fun n hn => hT.no_one_stutter n (by { omega }),
        fun n hn => hT.small_next_ge_three n (by { omega })⟩
    exact h_no_12_free g M_0 A' hT' (fun n hn => hK1 n (by { omega })) h_inf0 h_unb
}

/-- Helper: reindexing `{m ∈ Ico a N | P (m + 1)}` onto `{n ∈ Icc (a + 1) (a + (N - a)) | P n}`. -/
lemma ico_succ_filter_card_eq_icc_card (P : ℕ → Prop) [DecidablePred P] (a N : ℕ)
    (hN : a ≤ N) :
    ((Finset.Ico a N).filter (fun m => P (m + 1))).card =
      ((Finset.Icc (a + 1) (a + (N - a))).filter P).card := by {
  refine Finset.card_nbij (fun m => m + 1) ?_ ?_ ?_
  · intro m hm
    have mf := Finset.mem_filter.mp hm
    have mi := Finset.mem_Ico.mp mf.1
    change m + 1 ∈ (Finset.Icc (a + 1) (a + (N - a))).filter P
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, mf.2⟩
  · intro m_1 _ m_2 _ heq
    change m_1 + 1 = m_2 + 1 at heq
    omega
  · intro n hn
    have nf := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    have ni := Finset.mem_Icc.mp nf.1
    have h_add : n - 1 + 1 = n := by { omega }
    refine ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, ?_⟩), h_add⟩
    rw [h_add]
    exact nf.2
}

/-- **Windowed `2`-Free Gap-Sum Lower Bound (`39/20 = 1.95` Uniform Mean Gap)**:
combining `8 * #{0, 1} ≤ 3 * W + 7` and `10 * #0s ≤ 3 * W + 9` on any `PostCutTwoFree` window
`[a, N)` (`A ≤ a ≤ N`) yields `39 * (N - a) ≤ 20 * ∑_{m ∈ Ico a N} g (m + 1) + 53`. -/
theorem postCut_window_gap_sum_thirty_nine_bound {g : ℕ → ℕ} {M_0 A a N : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (hN : a ≤ N) :
    39 * (N - a) ≤ 20 * ∑ m ∈ Finset.Ico a N, g (m + 1) + 53 := by {
  have h_pt : ∀ m ∈ Finset.Ico a N,
      3 ≤ g (m + 1) + (if g (m + 1) ≤ 1 then 2 else 0) +
        (if g (m + 1) = 0 then 1 else 0) := by {
    intro m hm
    have mi := Finset.mem_Ico.mp hm
    have hne2 := hT.no_two (m + 1) (by { omega })
    split_ifs with h1 h0
    · omega
    · omega
    · omega
    · omega
  }
  have h_sum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Finset.sum_add_distrib,
    Finset.sum_ite] at h_sum
  rw [ico_succ_filter_card_eq_icc_card (fun n => g n ≤ 1) a N hN,
    ico_succ_filter_card_eq_icc_card (fun n => g n = 0) a N hN] at h_sum
  have hb01 := postCut_small_eight_window_bound hT a (N - a) ha
  have hb0 := postCut_zeros_ten_window_bound hT a (N - a) ha
  omega
}
