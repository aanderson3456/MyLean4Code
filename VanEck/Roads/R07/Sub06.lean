/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 07.06: Parity Anatomy of Self-Resonant Stutters `(X, X, 1)` Under Small-Even Exclusions.
-/
import Roads.Road07_ParityCascadeAndEvens
import Roads.Road06_OnesZerosTwosTriad

namespace R07Sub06

/-! ## 1. Self-Resonant Stutter `(X, X, 1)` Lookback Parity Anatomy in `IsVanEckFrom` -/

/-- In any `IsVanEckFrom g M_0` sequence with `g 0 = 0`, every `1` at `q ≥ max (M_0 + 2) 3`
is preceded by a positive stutter `g (q - 2) = g (q - 1) > 0`. -/
lemma isVanEckFrom_one_pred_pos (g : ℕ → ℕ) (M_0 q : ℕ) (hg0 : g 0 = 0)
    (h_rec : IsVanEckFrom g M_0) (hq : max (M_0 + 2) 3 ≤ q) (hq1 : g q = 1) :
    0 < g (q - 1) ∧ g (q - 2) = g (q - 1) := by {
  have h_one : g (q - 1 + 1) = 1 := (by { omega } : q - 1 + 1 = q).symm ▸ hq1
  have h_stut : g (q - 2) = g (q - 1) := (by { omega } : q - 1 - 1 = q - 2) ▸
    (isVanEckFrom_succ_eq_one_iff g M_0 (q - 1) h_rec (by { omega }) (by { omega })).mp h_one
  have h_pos : 0 < g (q - 1) := by {
    by_contra h_le
    have hz2 : g (q - 2) = 0 := h_stut.trans (by { omega })
    have hp : 0 < g (q - 1) := (by { omega } : q - 2 + 1 = q - 1) ▸
      isVanEckFrom_zero_next_pos g M_0 (q - 2) h_rec hg0 (by { omega }) hz2
    omega
  }
  exact ⟨h_pos, h_stut⟩
}

/-- **Self-Resonant Stutter Lookback Parity Equivalence**: when `g q = 1` (`q ≥ M_0 + 2`) with
`X = g (q - 1) > 0`, `g (q - 2) = X`, `g (q - 2 - X) = X` with no intermediate `X`, and the
lookback `q - 2 - X` flips index parity relative to `q - 2` iff `X` is odd. -/
theorem isVanEckFrom_stutter_lookback_parity_iff (g : ℕ → ℕ) (M_0 q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hq : M_0 + 2 ≤ q) (hq1 : g q = 1) (hpos : 0 < g (q - 1)) :
    g (q - 2) = g (q - 1) ∧ g (q - 1) ≤ q - 2 ∧ g (q - 2 - g (q - 1)) = g (q - 1) ∧
      (∀ k, q - 2 - g (q - 1) < k → k < q - 2 → g k ≠ g (q - 1)) ∧
      ((q - 2 - g (q - 1)) % 2 ≠ (q - 2) % 2 ↔ g (q - 1) % 2 = 1) ∧
      ((q - 2 - g (q - 1)) % 2 = (q - 2) % 2 ↔ g (q - 1) % 2 = 0) ∧
      ((q - 2 - g (q - 1)) % 2 = (q - 1) % 2 ↔ g (q - 1) % 2 = 1) := by {
  have hsr := isVanEckFrom_selfResonant_of_succ_eq_one g M_0 (q - 1) h_rec
    (by { omega }) ((by { omega } : q - 1 + 1 = q).symm ▸ hq1) hpos
  have h_sub : q - 1 - 1 = q - 2 := by { omega }
  have h_le : g (q - 1) ≤ q - 2 := by {
    have h1 := hsr.2.1
    omega
  }
  have h_clear : ∀ k, q - 2 - g (q - 1) < k → k < q - 2 → g k ≠ g (q - 1) := fun k hk1 hk2 =>
    hsr.2.2.2.2 k (by { omega }) (by { omega })
  exact ⟨h_sub ▸ hsr.2.2.1, h_le, h_sub ▸ hsr.2.2.2.1, h_clear,
    by { omega }, by { omega }, by { omega }⟩
}

/-! ## 2. Stutters `(X, X, 1)` Under Small-Even Exclusions & `OnlyOddsAndZerosFrom` -/

/-- **Small-Even Exclusion Stutter Dichotomy**: if `{2, 4, ..., 2K}` are excluded after `N_0`,
every `(1, 1)`-free stutter `(X, X, 1)` at `q ≥ max (M_0 + 2) (max (N_0 + 2) 3)` either has odd
`X ≥ 3` (flipping parity) or even `X ≥ 2 * K + 2` (same-parity jump `≥ 2 * K + 2`). -/
theorem isVanEckFrom_stutter_small_even_dichotomy (g : ℕ → ℕ) (M_0 N_0 K q : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no_ev : ∀ m > N_0, ∀ j, 1 ≤ j → j ≤ K → g m ≠ 2 * j)
    (hq : max (M_0 + 2) (max (N_0 + 2) 3) ≤ q) (hq1 : g q = 1) :
    g (q - 2) = g (q - 1) ∧ g (q - 1) ≤ q - 2 ∧ g (q - 2 - g (q - 1)) = g (q - 1) ∧
      ((3 ≤ g (q - 1) ∧ g (q - 1) % 2 = 1 ∧ (q - 2 - g (q - 1)) % 2 ≠ (q - 2) % 2) ∨
        (2 * K + 2 ≤ g (q - 1) ∧ g (q - 1) % 2 = 0 ∧
          (q - 2 - g (q - 1)) % 2 = (q - 2) % 2)) := by {
  have hp := isVanEckFrom_one_pred_pos g M_0 q hg0 h_rec (by { omega }) hq1
  have han := isVanEckFrom_stutter_lookback_parity_iff g M_0 q h_rec (by { omega }) hq1 hp.1
  have hne1 : g (q - 1) ≠ 1 := fun h1 =>
    h_no11 (q - 1) ⟨h1, (by { omega } : q - 1 + 1 = q).symm ▸ hq1⟩
  refine ⟨han.1, han.2.1, han.2.2.1, ?_⟩
  by_cases hodd : g (q - 1) % 2 = 1
  · exact Or.inl ⟨by { omega }, hodd, han.2.2.2.2.1.mpr hodd⟩
  · have hev : g (q - 1) % 2 = 0 := by { omega }
    have hge : 2 * K + 2 ≤ g (q - 1) := by {
      by_contra hlt
      exact h_no_ev (q - 1) (by { omega }) (g (q - 1) / 2)
        (by { omega }) (by { omega }) (by { omega })
    }
    exact Or.inr ⟨hge, hev, han.2.2.2.2.2.1.mpr hev⟩
}

/-- **Self-Resonant Stutters Under `OnlyOddsAndZerosFrom`**: every `1` at
`q ≥ max (M_0 + 2) (max (N_0 + 2) 3)` forces an odd stutter value `X = g (q - 1)` (`X % 2 = 1`)
and places `g (q - 2 - X) = X` at opposite parity to `q - 2` (with `X ≥ 3` if `(1, 1)`-free). -/
theorem onlyOddsFrom_stutter_odd_and_parity_flip (g : ℕ → ℕ) (M_0 N_0 q : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hq : max (M_0 + 2) (max (N_0 + 2) 3) ≤ q) (hq1 : g q = 1) :
    g (q - 2) = g (q - 1) ∧ g (q - 1) % 2 = 1 ∧ g (q - 1) ≤ q - 2 ∧
      g (q - 2 - g (q - 1)) = g (q - 1) ∧
      (∀ k, q - 2 - g (q - 1) < k → k < q - 2 → g k ≠ g (q - 1)) ∧
      (q - 2 - g (q - 1)) % 2 ≠ (q - 2) % 2 ∧ (q - 2 - g (q - 1)) % 2 = (q - 1) % 2 ∧
      ((∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) → 3 ≤ g (q - 1)) := by {
  have hp := isVanEckFrom_one_pred_pos g M_0 q hg0 h_rec (by { omega }) hq1
  have han := isVanEckFrom_stutter_lookback_parity_iff g M_0 q h_rec (by { omega }) hq1 hp.1
  have hodd : g (q - 1) % 2 = 1 := by {
    rcases h_odds (q - 1) (by { omega }) with hz | ho
    · omega
    · exact ho
  }
  refine ⟨han.1, hodd, han.2.1, han.2.2.1, han.2.2.2.1, han.2.2.2.2.1.mpr hodd,
    han.2.2.2.2.2.2.mpr hodd, fun h_no11 => ?_⟩
  have hne1 : g (q - 1) ≠ 1 := fun h1 =>
    h_no11 (q - 1) ⟨h1, (by { omega } : q - 1 + 1 = q).symm ▸ hq1⟩
  omega
}

/-! ## 3. Consecutive `1`s Classification & Strict Even/Odd Alternation -/

/-- **Consecutive `1`s Opposite-Parity Theorem**: under `OnlyOddsAndZerosFrom g N_0`, every pair
of consecutive `1`s `q_1 < q_2` (`max M_0 N_0 ≤ q_2`) has `g (q_2 + 1) = q_2 - q_1` odd, forcing
`q_1` and `q_2` to have opposite index parity (and `3 ≤ q_2 - q_1` when `q_2 ≠ q_1 + 1`). -/
theorem onlyOddsFrom_consec_ones_odd_gap_and_alt_parity (g : ℕ → ℕ) (M_0 N_0 q_1 q_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hq2 : max M_0 N_0 ≤ q_2) (hlt : q_1 < q_2) (ho1 : g q_1 = 1) (ho2 : g q_2 = 1)
    (h_no : ∀ k, q_1 < k → k < q_2 → g k ≠ 1) :
    g (q_2 + 1) = q_2 - q_1 ∧ (q_2 - q_1) % 2 = 1 ∧ q_2 % 2 ≠ q_1 % 2 ∧
      (¬ (g q_1 = 1 ∧ g (q_1 + 1) = 1) → 3 ≤ q_2 - q_1) := by {
  have h_gap := isVanEckFrom_eq_gap_of_consec g M_0 q_1 q_2 h_rec
    (by { omega }) hlt (ho1.trans ho2.symm) (fun k hk1 hk2 => ho2.symm ▸ h_no k hk1 hk2)
  have h_odd : (q_2 - q_1) % 2 = 1 := by {
    rcases h_odds (q_2 + 1) (by { omega }) with hz | ho
    · omega
    · omega
  }
  refine ⟨h_gap, h_odd, by { omega }, fun h_not11 => ?_⟩
  have hne1 : q_2 ≠ q_1 + 1 := fun heq => h_not11 ⟨ho1, heq ▸ ho2⟩
  omega
}

/-- **Strict Even/Odd Chain Alternation of Consecutive `1`s**: along any chain `q 0 < ... < q K`
of consecutive `1`s past `max M_0 N_0`, `q r % 2 = (q 0 + r) % 2` strictly alternates parity, and
in `(1, 1)`-free tails every two-step span `q (r + 2) - q r` is an even integer `≥ 8`. -/
theorem onlyOddsFrom_ones_chain_strict_parity_alt (g : ℕ → ℕ) (M_0 N_0 K : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hq0 : max M_0 N_0 ≤ q 0) (hones : ∀ r ≤ K, g (q r) = 1)
    (hconsec : ∀ r < K, q r < q (r + 1) ∧ ∀ k, q r < k → k < q (r + 1) → g k ≠ 1) :
    (∀ r ≤ K, q r % 2 = (q 0 + r) % 2) ∧
      ((∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
        ∀ r, r + 2 ≤ K → 8 ≤ q (r + 2) - q r ∧ (q (r + 2) - q r) % 2 = 0) := by {
  have hmono_ge : ∀ r ≤ K, q 0 ≤ q r := fun r hr => by {
    induction r with
    | zero => exact le_rfl
    | succ m ih => exact le_trans (ih (by { omega })) (Nat.le_of_lt (hconsec m (by { omega })).1)
  }
  have halt : ∀ r ≤ K, q r % 2 = (q 0 + r) % 2 := fun r hr => by {
    induction r with
    | zero => simp
    | succ m ih =>
      have hm_par := ih (by { omega })
      have hc := hconsec m (by { omega })
      have hflip := (onlyOddsFrom_consec_ones_odd_gap_and_alt_parity g M_0 N_0 (q m) (q (m + 1))
        h_rec h_odds (le_trans hq0 (hmono_ge (m + 1) hr)) hc.1
        (hones m (by { omega })) (hones (m + 1) hr) hc.2).2.2.1
      omega
  }
  refine ⟨halt, fun h_no11 r hr2 => ?_⟩
  have h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4 := fun j hj => by {
    rcases h_odds j hj with hz | ho
    · omega
    · omega
  }
  have hge8 := isVanEckFrom_no_two_four_three_ones_span_ge_eight g M_0 N_0
    (q r) (q (r + 1)) (q (r + 2)) h_rec h_no11 h_no24
    (le_trans hq0 (hmono_ge r (by { omega }))) (hconsec r (by { omega })).1
    (hconsec (r + 1) (by { omega })).1
    (hones r (by { omega })) (hones (r + 1) (by { omega })) (hones (r + 2) hr2)
  have hp0 := halt r (by { omega })
  have hp2 := halt (r + 2) hr2
  exact ⟨hge8, by { omega }⟩
}

/-- Windowed `1`-position Finset: indices `q ∈ [A, N)` with `g q = 1`. -/
def fromOneIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun q => g q = 1)

/-- **Windowed `1`-Position Parity Balance**: under `OnlyOddsAndZerosFrom`, `fromOneIdx g A N`
(`max M_0 N_0 ≤ A`) strictly alternates in parity, keeping `∑ (-1)^q ∈ {-1, 0, +1}` (and `= 0`
whenever `#1s` is even). -/
theorem onlyOddsFrom_one_parity_balance (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0) (hA : max M_0 N_0 ≤ A) :
    ConsecParityAlt (fromOneIdx g A N) ∧
      (-1 ≤ ∑ q ∈ fromOneIdx g A N, (-1 : ℤ) ^ q ∧
        ∑ q ∈ fromOneIdx g A N, (-1 : ℤ) ^ q ≤ 1) ∧
      ((fromOneIdx g A N).card % 2 = 0 → ∑ q ∈ fromOneIdx g A N, (-1 : ℤ) ^ q = 0) := by {
  have h_alt : ConsecParityAlt (fromOneIdx g A N) := fun q_1 hq1 q_2 hq2 hlt hno => by {
    have hf1 := Finset.mem_filter.mp hq1
    have hf2 := Finset.mem_filter.mp hq2
    have hi1 := Finset.mem_Ico.mp hf1.1
    have hi2 := Finset.mem_Ico.mp hf2.1
    have h_clear : ∀ k, q_1 < k → k < q_2 → g k ≠ 1 := fun k hk1 hk2 hk_one =>
      hno k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hk_one⟩)
        ⟨hk1, hk2⟩
    exact (onlyOddsFrom_consec_ones_odd_gap_and_alt_parity g M_0 N_0 q_1 q_2
      h_rec h_odds (by { omega }) hlt hf1.2 hf2.2 h_clear).2.2.1
  }
  exact ⟨h_alt, sum_neg_one_pow_of_consecParityAlt (fromOneIdx g A N) h_alt⟩
}

/-! ## 4. Specializations to `vanEckNthTerm` & Parity-Defect Bridges to `InfinitePosEvens` -/

/-- **Unconditional Self-Resonant Stutter Parity Law for `vanEckNthTerm`**: for every `q ≥ 3`
with `a(q) = 1`, `X = a(q - 1) ≥ 2` satisfies `a(q - 2) = X`, `a(q - 2 - X) = X`, and `q - 2 - X`
flips index parity relative to `q - 2` iff `X` is odd. -/
theorem vanEck_stutter_lookback_parity_iff (q : ℕ) (hq : 3 ≤ q) (hq1 : vanEckNthTerm q = 1) :
    2 ≤ vanEckNthTerm (q - 1) ∧ vanEckNthTerm (q - 2) = vanEckNthTerm (q - 1) ∧
      vanEckNthTerm (q - 1) ≤ q - 2 ∧
      vanEckNthTerm (q - 2 - vanEckNthTerm (q - 1)) = vanEckNthTerm (q - 1) ∧
      (∀ k, q - 2 - vanEckNthTerm (q - 1) < k → k < q - 2 →
        vanEckNthTerm k ≠ vanEckNthTerm (q - 1)) ∧
      ((q - 2 - vanEckNthTerm (q - 1)) % 2 ≠ (q - 2) % 2 ↔ vanEckNthTerm (q - 1) % 2 = 1) := by {
  have h_rec := vanEckNthTerm_isVanEckFrom 0
  have hp := isVanEckFrom_one_pred_pos vanEckNthTerm 0 q rfl h_rec (by { omega }) hq1
  have han := isVanEckFrom_stutter_lookback_parity_iff vanEckNthTerm 0 q h_rec
    (by { omega }) hq1 hp.1
  have hne1 : vanEckNthTerm (q - 1) ≠ 1 := fun h1 =>
    vanEck_no_consecutive_ones (q - 1) ⟨h1, (by { omega } : q - 1 + 1 = q).symm ▸ hq1⟩
  have hpos := hp.1
  exact ⟨by { omega }, han.1, han.2.1, han.2.2.1, han.2.2.2.1, han.2.2.2.2.1⟩
}

/-- **Specialization of Stutter & `1`-Alternation Laws to `vanEckNthTerm`** under
`OnlyOddsAndZerosAfter N_0`. -/
theorem onlyOddsAfter_vanEck_stutter_and_consec_ones (N_0 : ℕ)
    (h_odds : OnlyOddsAndZerosAfter N_0) :
    (∀ q ≥ max (N_0 + 2) 3, vanEckNthTerm q = 1 →
      3 ≤ vanEckNthTerm (q - 1) ∧ vanEckNthTerm (q - 1) % 2 = 1 ∧
        vanEckNthTerm (q - 2) = vanEckNthTerm (q - 1) ∧ vanEckNthTerm (q - 1) ≤ q - 2 ∧
        vanEckNthTerm (q - 2 - vanEckNthTerm (q - 1)) = vanEckNthTerm (q - 1) ∧
        (q - 2 - vanEckNthTerm (q - 1)) % 2 ≠ (q - 2) % 2) ∧
      (∀ q_1 q_2, N_0 ≤ q_2 → q_1 < q_2 → vanEckNthTerm q_1 = 1 → vanEckNthTerm q_2 = 1 →
        (∀ k, q_1 < k → k < q_2 → vanEckNthTerm k ≠ 1) →
        vanEckNthTerm (q_2 + 1) = q_2 - q_1 ∧ 3 ≤ q_2 - q_1 ∧
          (q_2 - q_1) % 2 = 1 ∧ q_2 % 2 ≠ q_1 % 2) ∧
      (∀ A N, N_0 ≤ A →
        -1 ≤ ∑ q ∈ fromOneIdx vanEckNthTerm A N, (-1 : ℤ) ^ q ∧
          ∑ q ∈ fromOneIdx vanEckNthTerm A N, (-1 : ℤ) ^ q ≤ 1) := by {
  have h_rec := vanEckNthTerm_isVanEckFrom 0
  refine ⟨fun q hq hq1 => ?_, fun q_1 q_2 hq2 hlt ho1 ho2 hno => ?_, fun A N hA => ?_⟩
  · have hs := onlyOddsFrom_stutter_odd_and_parity_flip vanEckNthTerm 0 N_0 q
      rfl h_rec h_odds (by { omega }) hq1
    exact ⟨hs.2.2.2.2.2.2.2 vanEck_no_consecutive_ones, hs.2.1, hs.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.2.1⟩
  · have hc := onlyOddsFrom_consec_ones_odd_gap_and_alt_parity vanEckNthTerm 0 N_0 q_1 q_2
      h_rec h_odds (by { omega }) hlt ho1 ho2 hno
    exact ⟨hc.1, hc.2.2.2 (vanEck_no_consecutive_ones q_1), hc.2.1, hc.2.2.1⟩
  · exact (onlyOddsFrom_one_parity_balance vanEckNthTerm 0 N_0 A N
      h_rec h_odds (by { omega })).2.1
}

/-- **Parity-Defect Bridge to `InfinitePosEvens`**: infinitely many same-parity self-resonant
stutters, infinitely many same-parity consecutive `1`s, or arbitrarily late windows with `1`-parity
imbalance `≥ 2` unconditionally imply `InfinitePosEvens`. -/
theorem infinitePosEvens_of_stutter_or_one_parity_defect
    (h_defect :
      (∀ N, ∃ q > N, 3 ≤ q ∧ vanEckNthTerm q = 1 ∧
        (q - 2 - vanEckNthTerm (q - 1)) % 2 = (q - 2) % 2) ∨
      (∀ N, ∃ q_1 q_2, N < q_2 ∧ q_1 < q_2 ∧ vanEckNthTerm q_1 = 1 ∧ vanEckNthTerm q_2 = 1 ∧
        (∀ k, q_1 < k → k < q_2 → vanEckNthTerm k ≠ 1) ∧ q_1 % 2 = q_2 % 2) ∨
      (∀ N, ∃ A ≥ N, ∃ B, 2 ≤ |∑ q ∈ fromOneIdx vanEckNthTerm A B, (-1 : ℤ) ^ q|)) :
    InfinitePosEvens := by {
  rw [infinitePosEvens_iff_no_onlyOddsAndZerosAfter]
  intro N_0 h_odds
  have hsp := onlyOddsAfter_vanEck_stutter_and_consec_ones N_0 h_odds
  rcases h_defect with h_stut | h_con | h_win
  · rcases h_stut (max (N_0 + 2) 3) with ⟨q, hq_gt, hq3, hq1, hpar_eq⟩
    exact (hsp.1 q (by { omega }) hq1).2.2.2.2.2 hpar_eq
  · rcases h_con N_0 with ⟨q_1, q_2, hq2_gt, hlt, ho1, ho2, hno, hpar_eq⟩
    exact (hsp.2.1 q_1 q_2 (by { omega }) hlt ho1 ho2 hno).2.2.2 hpar_eq.symm
  · rcases h_win N_0 with ⟨A, hA_ge, B, habs⟩
    have hb := hsp.2.2 A B hA_ge
    have hle1 : |∑ q ∈ fromOneIdx vanEckNthTerm A B, (-1 : ℤ) ^ q| ≤ 1 :=
      abs_le.mpr ⟨hb.1, hb.2⟩
    omega
}

end R07Sub06
