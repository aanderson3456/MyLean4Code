/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 7 — Parity Alternation, Even-Gap Scarcity, `[C1]` (`OnlyOddsAndZerosAfter`),
and Small-Even Cascades.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

/-!
## 1. Windowed Odd/Even Return-Gap Partition & Signed Parity Balance
-/

/-- Post-cut window indices `m ∈ [A, N)` whose return gap `g (m + 1)` is odd. -/
def fromOddGapIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => g (m + 1) % 2 = 1)

/-- Post-cut window indices `m ∈ [A, N)` whose return gap `g (m + 1)` is positive and even. -/
def fromPosEvenGapIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => 0 < g (m + 1) ∧ g (m + 1) % 2 = 0)

/-- Positive window indices split disjointly into odd gaps and positive even gaps. -/
lemma sum_fromOddGapIdx_add_fromPosEvenGapIdx {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ) (A N : ℕ) (h : ℕ → M) :
    ∑ m ∈ fromOddGapIdx g A N, h m + ∑ m ∈ fromPosEvenGapIdx g A N, h m =
      ∑ m ∈ fromPosIdx g A N, h m := by {
  have h_odd : fromOddGapIdx g A N = (fromPosIdx g A N).filter (fun m => g (m + 1) % 2 = 1) := by {
    rw [fromPosIdx, Finset.filter_filter, fromOddGapIdx]
    exact Finset.filter_congr (fun m _ => ⟨fun h1 => ⟨by { omega }, h1⟩, fun h1 => h1.2⟩)
  }
  have h_ev : fromPosEvenGapIdx g A N =
      (fromPosIdx g A N).filter (fun m => ¬ g (m + 1) % 2 = 1) := by {
    rw [fromPosIdx, Finset.filter_filter, fromPosEvenGapIdx]
    exact Finset.filter_congr (fun m _ =>
      ⟨fun h0 => ⟨h0.1, by { omega }⟩, fun h0 => ⟨h0.1, by { omega }⟩⟩)
  }
  rw [h_odd, h_ev]
  exact Finset.sum_filter_add_sum_filter_not _ _ _
}

/-- Three-way partition of `[A, N)` into zero births, odd gaps, and positive even gaps. -/
lemma sum_Ico_eq_zero_add_odd_add_posEven {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ) (A N : ℕ) (h : ℕ → M) :
    ∑ m ∈ Finset.Ico A N, h m =
      ∑ m ∈ fromZeroIdx g A N, h m + ∑ m ∈ fromOddGapIdx g A N, h m +
        ∑ m ∈ fromPosEvenGapIdx g A N, h m := by {
  rw [← sum_fromPosIdx_add_fromZeroIdx g A N h, ← sum_fromOddGapIdx_add_fromPosEvenGapIdx g A N h]
  abel
}

lemma neg_one_pow_eq_of_even_sub {m d : ℕ} (hd : d ≤ m) (hev : d % 2 = 0) :
    (-1 : ℤ) ^ (m - d) = (-1 : ℤ) ^ m := by {
  have hsp : m = (m - d) + 2 * (d / 2) := by { omega }
  conv_rhs => rw [hsp]
  rw [pow_add, pow_mul]
  norm_num
}

lemma neg_one_pow_eq_neg_of_odd_sub {m d : ℕ} (hd : d ≤ m) (hodd : d % 2 = 1) :
    (-1 : ℤ) ^ (m - d) = -(-1 : ℤ) ^ m := by {
  have hsp : m = (m - d) + (2 * (d / 2) + 1) := by { omega }
  have hp : (-1 : ℤ) ^ m = -(-1 : ℤ) ^ (m - d) := by {
    conv_lhs => rw [hsp]
    rw [pow_add, pow_add, pow_mul]
    norm_num
  }
  omega
}

/-- **Windowed Signed Odd-Gap Parity Balance** for `IsVanEckFrom g M_0` (`M_0 ≤ A`):
even return gaps annihilate in `h(k) = (-1)^k`, while odd return gaps double `(-1)^m`. -/
theorem isVanEckFrom_odd_gap_parity_balance (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    2 * ∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m =
      ∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p -
        ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => (-1 : ℤ) ^ k),
    sum_chain_diff_eq_sum_fromPosIdx,
    ← sum_fromOddGapIdx_add_fromPosEvenGapIdx g A N
      (fun m => (-1 : ℤ) ^ m - (-1 : ℤ) ^ (m - g (m + 1))),
    Finset.mul_sum]
  have h_ev0 : ∑ m ∈ fromPosEvenGapIdx g A N,
      ((-1 : ℤ) ^ m - (-1 : ℤ) ^ (m - g (m + 1))) = 0 := by {
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    rw [neg_one_pow_eq_of_even_sub hle hmf.2.2, sub_self]
  }
  rw [h_ev0, add_zero]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp hmf.1
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  rw [neg_one_pow_eq_neg_of_odd_sub hle hmf.2]
  ring
}

/-- **Dual Even-Gap Parity Deficit Identity**: isolates positive even return gaps against
the combined alternating parity sum of frontier, births, and pre-cut anchors. -/
theorem isVanEckFrom_even_gap_parity_deficit (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p +
        ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p =
      2 * ∑ m ∈ Finset.Ico A N, (-1 : ℤ) ^ m -
        2 * ∑ m ∈ fromPosEvenGapIdx g A N, (-1 : ℤ) ^ m := by {
  have h_bal := isVanEckFrom_odd_gap_parity_balance g M_0 A N h_rec hA
  have h_part := sum_Ico_eq_zero_add_odd_add_posEven g A N (fun m => (-1 : ℤ) ^ m)
  linarith
}

/-- On any even-length window `[A, A + 2 * L)`, `∑ (-1)^m = 0` identically. -/
lemma sum_neg_one_pow_Ico_even (A L : ℕ) :
    ∑ m ∈ Finset.Ico A (A + 2 * L), (-1 : ℤ) ^ m = 0 := by {
  induction L with
  | zero => simp
  | succ k ih =>
    have h1 : A + 2 * (k + 1) = A + 2 * k + 1 + 1 := by { omega }
    rw [h1, Finset.sum_Ico_succ_top (by { omega }), Finset.sum_Ico_succ_top (by { omega }), ih]
    have hpow : (-1 : ℤ) ^ (A + 2 * k + 1) = -(-1 : ℤ) ^ (A + 2 * k) := by {
      rw [pow_add, pow_one]
      ring
    }
    omega
}

lemma neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by {
  by_cases hev : n % 2 = 0
  · left
    have hn : n = 2 * (n / 2) := by { omega }
    rw [hn, pow_mul]
    norm_num
  · right
    have hn : n = 2 * (n / 2) + 1 := by { omega }
    rw [hn, pow_add, pow_mul]
    norm_num
}

/-- On any window `[A, N)`, `∑_{m ∈ Ico A N} (-1)^m ∈ [-1, 1]`. -/
lemma sum_neg_one_pow_Ico_bounds (A N : ℕ) :
    -1 ≤ ∑ m ∈ Finset.Ico A N, (-1 : ℤ) ^ m ∧
      ∑ m ∈ Finset.Ico A N, (-1 : ℤ) ^ m ≤ 1 := by {
  by_cases hAN : A ≤ N
  · by_cases hev : (N - A) % 2 = 0
    · have hN : N = A + 2 * ((N - A) / 2) := by { omega }
      rw [hN, sum_neg_one_pow_Ico_even]
      omega
    · have hN : N = (A + 2 * ((N - A) / 2)) + 1 := by { omega }
      rw [hN, Finset.sum_Ico_succ_top (by { omega }), sum_neg_one_pow_Ico_even, zero_add]
      rcases neg_one_pow_eq_one_or_neg_one (A + 2 * ((N - A) / 2)) with h1 | hm1
      · omega
      · omega
  · have hemp : Finset.Ico A N = ∅ := Finset.Ico_eq_empty (by { omega })
    rw [hemp, Finset.sum_empty]
    omega
}

/-- **Sharp Even-Window Parity Deficit Law**: on `[A, A + 2 * L)` (`M_0 ≤ A`), the window sum
cancels completely, leaving `Frontier + ZeroBirths - PreAnchors = -2 * PosEvenGaps`. -/
theorem isVanEckFrom_even_window_parity_deficit (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p +
        ∑ m ∈ fromZeroIdx g A (A + 2 * L), (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p =
      -2 * ∑ m ∈ fromPosEvenGapIdx g A (A + 2 * L), (-1 : ℤ) ^ m := by {
  have hd := isVanEckFrom_even_gap_parity_deficit g M_0 A (A + 2 * L) h_rec hA
  rw [sum_neg_one_pow_Ico_even] at hd
  linarith
}

lemma abs_sum_neg_one_pow_le_card (S : Finset ℕ) :
    -(S.card : ℤ) ≤ ∑ m ∈ S, (-1 : ℤ) ^ m ∧
      ∑ m ∈ S, (-1 : ℤ) ^ m ≤ (S.card : ℤ) := by {
  have h_lo : ∑ _m ∈ S, (-1 : ℤ) ≤ ∑ m ∈ S, (-1 : ℤ) ^ m := by {
    refine Finset.sum_le_sum (fun m _ => ?_)
    rcases neg_one_pow_eq_one_or_neg_one m with h1 | hm1
    · omega
    · omega
  }
  have h_hi : ∑ m ∈ S, (-1 : ℤ) ^ m ≤ ∑ _m ∈ S, (1 : ℤ) := by {
    refine Finset.sum_le_sum (fun m _ => ?_)
    rcases neg_one_pow_eq_one_or_neg_one m with h1 | hm1
    · omega
    · omega
  }
  simp only [Finset.sum_const, nsmul_eq_mul] at h_lo h_hi
  omega
}

/-- **Positive Even-Gap Forcing Inequality**: any boundary parity imbalance exceeding `2`
in absolute value forces positive even return gaps inside `(A, N]`. -/
theorem isVanEckFrom_posEvenGap_card_lower_bound (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p) +
        (∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m) -
        (∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p)| - 2 ≤
      2 * ((fromPosEvenGapIdx g A N).card : ℤ) := by {
  have hd := isVanEckFrom_even_gap_parity_deficit g M_0 A N h_rec hA
  have h_ico := sum_neg_one_pow_Ico_bounds A N
  have h_ev := abs_sum_neg_one_pow_le_card (fromPosEvenGapIdx g A N)
  rw [hd]
  exact sub_le_iff_le_add.mpr (abs_le.mpr ⟨by { linarith }, by { linarith }⟩)
}

/-!
## 2. Weighted Alternating Parity Conservation (`h(k) = k * (-1)^k`)
-/

lemma weighted_neg_one_pow_sub_even {m d : ℕ} (hd : d ≤ m) (hev : d % 2 = 0) :
    (m : ℤ) * (-1 : ℤ) ^ m - ((m - d : ℕ) : ℤ) * (-1 : ℤ) ^ (m - d) =
      (d : ℤ) * (-1 : ℤ) ^ m := by {
  rw [neg_one_pow_eq_of_even_sub hd hev, Nat.cast_sub hd]
  ring
}

lemma weighted_neg_one_pow_sub_odd {m d : ℕ} (hd : d ≤ m) (hodd : d % 2 = 1) :
    (m : ℤ) * (-1 : ℤ) ^ m - ((m - d : ℕ) : ℤ) * (-1 : ℤ) ^ (m - d) =
      (2 * (m : ℤ) - (d : ℤ)) * (-1 : ℤ) ^ m := by {
  rw [neg_one_pow_eq_neg_of_odd_sub hd hodd, Nat.cast_sub hd]
  ring
}

/-- **Windowed Weighted Parity Conservation Law** (`h(k) = k * (-1)^k`): couples signed
position-weighted odd gaps and signed positive even gaps to the weighted boundary. -/
theorem isVanEckFrom_weighted_parity_balance (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ fromOddGapIdx g A N, (2 * (m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m +
        ∑ m ∈ fromPosEvenGapIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m =
      ∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA
      (fun k => (k : ℤ) * (-1 : ℤ) ^ k),
    sum_chain_diff_eq_sum_fromPosIdx,
    ← sum_fromOddGapIdx_add_fromPosEvenGapIdx g A N]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun m hm => ?_))
    (Finset.sum_congr rfl (fun m hm => ?_))
  · have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    exact (weighted_neg_one_pow_sub_odd
      (isVanEckFrom_succ_le g M_0 m h_rec (by { omega })) hmf.2).symm
  · have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp hmf.1
    exact (weighted_neg_one_pow_sub_even
      (isVanEckFrom_succ_le g M_0 m h_rec (by { omega })) hmf.2.2).symm
}

/-- Generic post-cut odd-or-zero tail predicate (`[C1]` generalized to arbitrary `g : ℕ → ℕ`). -/
def OnlyOddsAndZerosFrom (g : ℕ → ℕ) (N_0 : ℕ) : Prop :=
  ∀ n > N_0, g n = 0 ∨ g n % 2 = 1

lemma fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom (g : ℕ → ℕ) (N_0 A N : ℕ)
    (h_odds : OnlyOddsAndZerosFrom g N_0) (hA : N_0 ≤ A) :
    fromPosEvenGapIdx g A N = ∅ := by {
  refine Finset.filter_false_of_mem (fun m hm hcond => ?_)
  have hmi := Finset.mem_Ico.mp hm
  rcases h_odds (m + 1) (by { omega }) with h0 | h1
  · omega
  · omega
}

lemma fromOddGapIdx_eq_fromPosIdx_of_onlyOddsFrom (g : ℕ → ℕ) (N_0 A N : ℕ)
    (h_odds : OnlyOddsAndZerosFrom g N_0) (hA : N_0 ≤ A) :
    fromOddGapIdx g A N = fromPosIdx g A N := by {
  rw [fromOddGapIdx, fromPosIdx]
  refine Finset.filter_congr (fun m hm => ?_)
  have hmi := Finset.mem_Ico.mp hm
  rcases h_odds (m + 1) (by { omega }) with h0 | h1
  · omega
  · omega
}

/-- Under `OnlyOddsAndZerosFrom`, the alternating gap sum `∑ g(m+1) * (-1)^m` is determined
explicitly by the weighted window, birth, frontier, and pre-cut anchor sums. -/
theorem onlyOddsFrom_weighted_gap_sum_eq (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 N_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p +
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p := by {
  have hw := isVanEckFrom_weighted_parity_balance g M_0 A N h_rec (by { omega })
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A N h_odds (by { omega }),
    Finset.sum_empty, add_zero,
    fromOddGapIdx_eq_fromPosIdx_of_onlyOddsFrom g N_0 A N h_odds (by { omega })] at hw
  have h_split : ∑ m ∈ fromPosIdx g A N,
      (2 * (m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ fromPosIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ m ∈ fromPosIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m := by {
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun m _ => by { ring })
  }
  have h_m := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (m : ℤ) * (-1 : ℤ) ^ m)
  have h_g := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (g (m + 1) : ℤ) * (-1 : ℤ) ^ m)
  have h_g0 : ∑ m ∈ fromZeroIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m = 0 := by {
    refine Finset.sum_eq_zero (fun m hm => ?_)
    rw [(Finset.mem_filter.mp hm).2]
    simp
  }
  rw [h_g0, add_zero] at h_g
  rw [h_split, h_g] at hw
  linarith
}

/-!
## 3. Exact Zero-Parity Alternation & Locked Frontier Theorems under `OnlyOddsAndZeros`
-/

/-- A finite set `S ⊆ ℕ` strictly alternates in parity if every consecutive pair `a < b` in `S`
(with no element of `S` strictly between `a` and `b`) has `b % 2 ≠ a % 2`. -/
def ConsecParityAlt (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ c ∈ S, ¬ (a < c ∧ c < b)) → b % 2 ≠ a % 2

lemma consecParityAlt_erase_max {S : Finset ℕ} (h_alt : ConsecParityAlt S) (hne : S.Nonempty) :
    ConsecParityAlt (S.erase (S.max' hne)) := by {
  intro x hx y hy hxy hno
  have hy_lt : y < S.max' hne :=
    lt_of_le_of_ne (Finset.le_max' S y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
  refine h_alt x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    (fun c hc hcb => ?_)
  exact hno c (Finset.mem_erase.mpr ⟨by { omega }, hc⟩) hcb
}

lemma consecParityAlt_peel_two {S : Finset ℕ} (h_alt : ConsecParityAlt S) (h2 : 2 ≤ S.card) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a < b ∧
      ((S.erase b).erase a).card + 2 = S.card ∧
      ConsecParityAlt ((S.erase b).erase a) ∧
      ∑ m ∈ S, (-1 : ℤ) ^ m = ∑ m ∈ (S.erase b).erase a, (-1 : ℤ) ^ m := by {
  have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
  obtain ⟨b, hb_def⟩ : ∃ b, b = S.max' hne := ⟨_, rfl⟩
  have hb_mem : b ∈ S := hb_def ▸ Finset.max'_mem S hne
  have hc1 : (S.erase b).card + 1 = S.card := Finset.card_erase_add_one hb_mem
  have hne1 : (S.erase b).Nonempty := Finset.card_pos.mp (by { omega })
  obtain ⟨a, ha_def⟩ : ∃ a, a = (S.erase b).max' hne1 := ⟨_, rfl⟩
  have ha1_mem : a ∈ S.erase b := ha_def ▸ Finset.max'_mem (S.erase b) hne1
  have ha_mem : a ∈ S := Finset.mem_of_mem_erase ha1_mem
  have hab : a < b := lt_of_le_of_ne (hb_def ▸ Finset.le_max' S a ha_mem)
    (Finset.ne_of_mem_erase ha1_mem)
  have h_consec : ∀ c ∈ S, ¬ (a < c ∧ c < b) := by {
    intro c hc hbet
    have hc1 : c ∈ S.erase b := Finset.mem_erase.mpr ⟨ne_of_lt hbet.2, hc⟩
    have hle := ha_def ▸ Finset.le_max' (S.erase b) c hc1
    omega
  }
  have hpar := h_alt a ha_mem b hb_mem hab h_consec
  have hneg := neg_one_pow_eq_neg_of_odd_sub (m := b) (d := b - a) (Nat.sub_le b a) (by { omega })
  have hsub : b - (b - a) = a := by { omega }
  rw [hsub] at hneg
  have hS2_alt : ConsecParityAlt ((S.erase b).erase a) := by {
    have h1 : ConsecParityAlt (S.erase b) := hb_def ▸ consecParityAlt_erase_max h_alt hne
    exact ha_def ▸ consecParityAlt_erase_max h1 hne1
  }
  have hsum1 := (Finset.sum_erase_add S (fun m => (-1 : ℤ) ^ m) hb_mem).symm
  have hsum2 := (Finset.sum_erase_add (S.erase b) (fun m => (-1 : ℤ) ^ m) ha1_mem).symm
  have hc2 : ((S.erase b).erase a).card + 1 = (S.erase b).card := Finset.card_erase_add_one ha1_mem
  exact ⟨a, b, ha_mem, hb_mem, hab, by { omega }, hS2_alt, by { linarith }⟩
}

/-- Any parity-alternating finite set `S` has `∑ (-1)^m ∈ [-1, 1]`, and `= 0` when `|S|` is even. -/
theorem sum_neg_one_pow_of_consecParityAlt (S : Finset ℕ) (h_alt : ConsecParityAlt S) :
    (-1 ≤ ∑ m ∈ S, (-1 : ℤ) ^ m ∧ ∑ m ∈ S, (-1 : ℤ) ^ m ≤ 1) ∧
      (S.card % 2 = 0 → ∑ m ∈ S, (-1 : ℤ) ^ m = 0) := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    match k with
    | 0 =>
      rw [Finset.card_eq_zero.mp h_card, Finset.sum_empty]
      exact ⟨⟨by { omega }, by { omega }⟩, fun _ => rfl⟩
    | 1 =>
      rcases Finset.card_eq_one.mp h_card with ⟨x, rfl⟩
      rw [Finset.sum_singleton]
      rcases neg_one_pow_eq_one_or_neg_one x with h1 | hm1
      · exact ⟨⟨by { omega }, by { omega }⟩, fun hev => by { simp at hev }⟩
      · exact ⟨⟨by { omega }, by { omega }⟩, fun hev => by { simp at hev }⟩
    | k' + 2 =>
      rcases consecParityAlt_peel_two h_alt (by { omega }) with
        ⟨a, b, _, _, _, h_c2, hS2_alt, h_sum⟩
      have hS2_card : ((S.erase b).erase a).card = k' := by { omega }
      have h_ih := ih k' (by { omega }) ((S.erase b).erase a) hS2_alt hS2_card
      rw [h_sum]
      exact ⟨h_ih.1, fun hev => h_ih.2 (by { omega })⟩
}

/-- Under `OnlyOddsAndZerosFrom g N_0` (`g 0 = 0`, `IsVanEckFrom g M_0`, `max M_0 (max N_0 1) ≤ A`),
every consecutive pair in `fromZeroIdx g A N` has odd distance `≥ 3`. -/
lemma onlyOddsFrom_fromZeroIdx_consec_gap (g : ℕ → ℕ) (M_0 N_0 A N m_1 m_2 : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A)
    (hm1 : m_1 ∈ fromZeroIdx g A N) (hm2 : m_2 ∈ fromZeroIdx g A N)
    (hlt : m_1 < m_2) (h_no : ∀ c ∈ fromZeroIdx g A N, ¬ (m_1 < c ∧ c < m_2)) :
    3 ≤ m_2 - m_1 ∧ (m_2 - m_1) % 2 = 1 := by {
  have hf1 := Finset.mem_filter.mp hm1
  have hf2 := Finset.mem_filter.mp hm2
  have hi1 := Finset.mem_Ico.mp hf1.1
  have hi2 := Finset.mem_Ico.mp hf2.1
  have h_no0 : ∀ k, m_1 + 1 < k → k < m_2 + 1 → g k ≠ g (m_2 + 1) := by {
    intro k hk1 hk2 heq0
    rw [hf2.2] at heq0
    have hk_mem : k - 1 ∈ fromZeroIdx g A N := by {
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, ?_⟩
      have hidx : k - 1 + 1 = k := by { omega }
      rw [hidx]
      exact heq0
    }
    exact h_no (k - 1) hk_mem ⟨by { omega }, by { omega }⟩
  }
  have h_gap := isVanEckFrom_eq_gap_of_consec g M_0 (m_1 + 1) (m_2 + 1) h_rec
    (by { omega }) (by { omega }) (hf1.2.trans hf2.2.symm) h_no0
  change g (m_2 + 2) = (m_2 + 1) - (m_1 + 1) at h_gap
  have h_odd : (m_2 - m_1) % 2 = 1 := by {
    rcases h_odds (m_2 + 2) (by { omega }) with hz | ho
    · omega
    · omega
  }
  have h_ne1 : m_2 - m_1 ≠ 1 := by {
    intro h1
    have h_m2_eq : m_2 = m_1 + 1 := by { omega }
    have h_first := (isVanEckFrom_zero_iff_first_occ g M_0 m_2 h_rec (by { omega })).mp hf2.2
    have h0_ne := h_first 0 (by { omega })
    rw [hg0, h_m2_eq, hf1.2] at h0_ne
    exact h0_ne rfl
  }
  exact ⟨by { omega }, h_odd⟩
}

/-- `fromZeroIdx g A N` strictly alternates in parity under `OnlyOddsAndZerosFrom`. -/
lemma onlyOddsFrom_consecParityAlt_fromZeroIdx (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A) :
    ConsecParityAlt (fromZeroIdx g A N) := by {
  intro a ha b hb hab hno
  have hg := onlyOddsFrom_fromZeroIdx_consec_gap g M_0 N_0 A N a b
    hg0 h_rec h_odds hA ha hb hab hno
  omega
}

/-- **Exact Zero-Parity Balance Theorem**: under `OnlyOddsAndZerosFrom`, the alternating parity
sum of post-cut zero births lies in `{-1, 0, +1}`, and vanishes after every even zero count. -/
theorem onlyOddsFrom_zero_parity_balance (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A) :
    (-1 ≤ ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m ∧
        ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m ≤ 1) ∧
      ((fromZeroIdx g A N).card % 2 = 0 → ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m = 0) := by {
  exact sum_neg_one_pow_of_consecParityAlt (fromZeroIdx g A N)
    (onlyOddsFrom_consecParityAlt_fromZeroIdx g M_0 N_0 A N hg0 h_rec h_odds hA)
}

/-- **Positive-Link Parity Balance**: under `OnlyOddsAndZerosFrom`, `∑_{fromPosIdx} (-1)^m`
lies in `[-2, 2]`, and vanishes whenever both window length `2 * L` and zero count are even. -/
theorem onlyOddsFrom_posIdx_parity_balance (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A) :
    -2 ≤ ∑ m ∈ fromPosIdx g A N, (-1 : ℤ) ^ m ∧
      ∑ m ∈ fromPosIdx g A N, (-1 : ℤ) ^ m ≤ 2 := by {
  have h_part := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (-1 : ℤ) ^ m)
  have h_ico := sum_neg_one_pow_Ico_bounds A N
  have h_z := (onlyOddsFrom_zero_parity_balance g M_0 N_0 A N hg0 h_rec h_odds hA).1
  exact ⟨by { linarith }, by { linarith }⟩
}

/-- **Frontier Parity Lock Theorem**: under `OnlyOddsAndZerosFrom`, the live frontier parity sum
stays within `±3` of `fromPreAnchorIdx` for all `N`, within `±1` on `[A, A + 2 * L)`, and equals
`∑_{fromPreAnchorIdx} (-1)^p` whenever `N = A + 2 * L` and `#zeros` is even. -/
theorem onlyOddsFrom_frontier_parity_locked (g : ℕ → ℕ) (M_0 N_0 A N L : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A) :
    |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p) -
        (∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p)| ≤ 3 ∧
      |(∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p) -
        (∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p)| ≤ 1 ∧
      ((fromZeroIdx g A (A + 2 * L)).card % 2 = 0 →
        ∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p =
          ∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p) := by {
  have hd_N := isVanEckFrom_even_gap_parity_deficit g M_0 A N h_rec (by { omega })
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A N h_odds (by { omega }),
    Finset.sum_empty, mul_zero, sub_zero] at hd_N
  have hd_L := isVanEckFrom_even_window_parity_deficit g M_0 A L h_rec (by { omega })
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A (A + 2 * L) h_odds (by { omega }),
    Finset.sum_empty, mul_zero] at hd_L
  have h_ico := sum_neg_one_pow_Ico_bounds A N
  have hz_N := (onlyOddsFrom_zero_parity_balance g M_0 N_0 A N hg0 h_rec h_odds hA).1
  have hz_L := onlyOddsFrom_zero_parity_balance g M_0 N_0 A (A + 2 * L) hg0 h_rec h_odds hA
  refine ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
    abs_le.mpr ⟨by { linarith }, by { linarith }⟩, ?_⟩
  intro hev
  have hz0 := hz_L.2 hev
  linarith
}

lemma preAnchorIdx_mono_r07 (g : ℕ → ℕ) (A N_1 N_2 : ℕ) (hle : N_1 ≤ N_2) :
    fromPreAnchorIdx g A N_1 ⊆ fromPreAnchorIdx g A N_2 := by {
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpr, hno, ⟨q, hq_ico, hq_eq⟩⟩
  have hqi := Finset.mem_Ico.mp hq_ico
  exact Finset.mem_filter.mpr ⟨hpr, hno, ⟨q, Finset.mem_Ico.mpr ⟨hqi.1, by { omega }⟩, hq_eq⟩⟩
}

/-- For any sequence `g` and cut `A`, `fromPreAnchorIdx g A N` stabilizes permanently at some
finite horizon `N_stab ≥ A`. -/
theorem fromPreAnchorIdx_eventually_const (g : ℕ → ℕ) (A : ℕ) :
    ∃ N_stab ≥ A, ∀ N ≥ N_stab, fromPreAnchorIdx g A N = fromPreAnchorIdx g A N_stab := by {
  classical
  have h_le_A : ∀ N, (fromPreAnchorIdx g A N).card ≤ A := fun N =>
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range A)
  let S_cards := (Finset.range (A + 1)).filter
    (fun k => ∃ N ≥ A, (fromPreAnchorIdx g A N).card = k)
  have hne : S_cards.Nonempty := ⟨(fromPreAnchorIdx g A A).card, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h_le_A A)), ⟨A, le_rfl, rfl⟩⟩⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S_cards hne)).2 with ⟨N_stab, hNs_ge, hNs_card⟩
  refine ⟨N_stab, hNs_ge, fun N hN => ?_⟩
  have hN_mem : (fromPreAnchorIdx g A N).card ∈ S_cards := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h_le_A N)), ⟨N, by { omega }, rfl⟩⟩
  have h_card_le : (fromPreAnchorIdx g A N).card ≤ (fromPreAnchorIdx g A N_stab).card := by {
    rw [hNs_card]
    exact Finset.le_max' S_cards _ hN_mem
  }
  exact (Finset.eq_of_subset_of_card_le (preAnchorIdx_mono_r07 g A N_stab N hN) h_card_le).symm
}

/-- **Permanent Frontier-Parity Trapping Theorem**: under `OnlyOddsAndZerosFrom g N_0`, there is a
fixed integer `C_A` (`|C_A| ≤ A`) and `N_stab ≥ A` such that for ALL `N ≥ N_stab`, the growing
frontier `fromLastIdx g A N` has alternating parity sum permanently trapped in `[C_A - 3, C_A + 3]`
(and `[C_A - 1, C_A + 1]` at all even window lengths `A + 2 * L ≥ N_stab`). -/
theorem onlyOddsFrom_frontier_permanently_trapped (g : ℕ → ℕ) (M_0 N_0 A : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A) :
    ∃ (N_stab : ℕ) (C_A : ℤ), A ≤ N_stab ∧ |C_A| ≤ (A : ℤ) ∧
      (∀ N ≥ N_stab, |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p) - C_A| ≤ 3) ∧
      (∀ L, N_stab ≤ A + 2 * L →
        |(∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p) - C_A| ≤ 1 ∧
          ((fromZeroIdx g A (A + 2 * L)).card % 2 = 0 →
            ∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p = C_A)) := by {
  rcases fromPreAnchorIdx_eventually_const g A with ⟨N_stab, hNs_ge, hNs_eq⟩
  let C_A : ℤ := ∑ p ∈ fromPreAnchorIdx g A N_stab, (-1 : ℤ) ^ p
  have hC_abs : |C_A| ≤ (A : ℤ) := by {
    have hb := abs_sum_neg_one_pow_le_card (fromPreAnchorIdx g A N_stab)
    have hcard : (fromPreAnchorIdx g A N_stab).card ≤ A :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range A)
    exact abs_le.mpr ⟨by { omega }, by { omega }⟩
  }
  refine ⟨N_stab, C_A, hNs_ge, hC_abs, fun N hN => ?_, fun L hL => ?_⟩
  · have hl := (onlyOddsFrom_frontier_parity_locked g M_0 N_0 A N 0 hg0 h_rec h_odds hA).1
    rw [hNs_eq N hN] at hl
    exact hl
  · have hl := (onlyOddsFrom_frontier_parity_locked g M_0 N_0 A N_stab L hg0 h_rec h_odds hA).2
    rw [hNs_eq (A + 2 * L) hL] at hl
    exact hl
}

/-!
## 4. Subtrack Stutter-Freeness, Same-Parity Gap `≥ 4`, and the Step-4 Trichotomy
-/

/-- An adjacent stutter `g i = g (i + 1)` at `i ≥ M_0` forces `g (i + 2) = 1`. -/
lemma isVanEckFrom_stutter_forces_one (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i) (h_eq : g i = g (i + 1)) :
    g (i + 2) = 1 := by {
  have hg := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 1) h_rec
    (by { omega }) (by { omega }) h_eq (fun _ hk1 hk2 => by { omega })
  change g (i + 2) = (i + 1) - i at hg
  omega
}

/-- In a `(1, 1)`-free `IsVanEckFrom g M_0` sequence, no three consecutive terms past `M_0`
can be equal (`g i = g (i + 1) = g (i + 2)` would emit `(1, 1)` at `i + 2, i + 3`). -/
lemma isVanEckFrom_no_triple_equal (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hi : M_0 ≤ i) :
    ¬ (g i = g (i + 1) ∧ g (i + 1) = g (i + 2)) := by {
  rintro ⟨h01, h12⟩
  have h2 := isVanEckFrom_stutter_forces_one g M_0 i h_rec hi h01
  have h3 := isVanEckFrom_stutter_forces_one g M_0 (i + 1) h_rec (by { omega }) h12
  change g (i + 3) = 1 at h3
  exact h_no11 (i + 2) ⟨h2, h3⟩
}

/-- Exact post-cut `2`-emission criterion for `(1, 1)`-free `IsVanEckFrom g M_0` (`M_0 ≤ i`):
`g (i + 3) = 2 ↔ g i = g (i + 2)`. -/
theorem parity_add_three_eq_two_iff (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hi : M_0 ≤ i) :
    g (i + 3) = 2 ↔ g i = g (i + 2) := by {
  constructor
  · intro h2
    have hpos : 0 < g (i + 2 + 1) := by {
      change 0 < g (i + 3)
      omega
    }
    have hl := isVanEckFrom_pos_link g M_0 (i + 2) h_rec (by { omega }) hpos
    have hidx : i + 2 - g (i + 2 + 1) = i := by {
      change i + 2 - g (i + 3) = i
      omega
    }
    rw [hidx] at hl
    exact hl.2.1
  · intro heq
    by_cases h01 : g i = g (i + 1)
    · exact False.elim (isVanEckFrom_no_triple_equal g M_0 i h_rec h_no11 hi
        ⟨h01, h01.symm.trans heq⟩)
    · have hg := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 2) h_rec
        (by { omega }) (by { omega }) heq (fun k hk1 hk2 => by {
          have hk : k = i + 1 := by { omega }
          rw [hk, ← heq]
          exact Ne.symm h01
        })
      change g (i + 3) = (i + 2) - i at hg
      omega
}

/-- No step-2 repeat `g i = g (i + 2)` can occur in a `2`-free, `(1, 1)`-free `IsVanEckFrom`
tail. -/
lemma isVanEckFrom_no_step_two_repeat (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i) :
    g i ≠ g (i + 2) := by {
  intro heq
  have h2 := (parity_add_three_eq_two_iff g M_0 i h_rec h_no11 (by { omega })).mpr heq
  exact h_no2 (i + 3) (by { omega }) h2
}

/-- **Same-Parity Return Distance `≥ 4`**: in any `2`-free, `(1, 1)`-free `IsVanEckFrom` tail,
ANY two distinct same-parity indices `p < q` (`max M_0 N_0 ≤ p`) with `g p = g q` (even if not
consecutive occurrences!) satisfy `4 ≤ q - p`. -/
theorem isVanEckFrom_same_parity_eq_dist_ge_four (g : ℕ → ℕ) (M_0 N_0 p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hp : max M_0 N_0 ≤ p)
    (hlt : p < q) (hpar : p % 2 = q % 2) (heq : g p = g q) :
    4 ≤ q - p := by {
  by_contra hlt4
  have hq : q = p + 2 := by { omega }
  rw [hq] at heq
  exact isVanEckFrom_no_step_two_repeat g M_0 N_0 p h_rec h_no11 h_no2 hp heq
}

/-- Specialization of `isVanEckFrom_same_parity_eq_dist_ge_four` to `vanEckNthTerm`. -/
theorem no_twos_same_parity_eq_dist_ge_four (N_0 p q : ℕ)
    (h_no2 : ∀ j > N_0, vanEckNthTerm j ≠ 2) (hp : N_0 ≤ p)
    (hlt : p < q) (hpar : p % 2 = q % 2) (heq : vanEckNthTerm p = vanEckNthTerm q) :
    4 ≤ q - p := by {
  exact isVanEckFrom_same_parity_eq_dist_ge_four vanEckNthTerm 0 N_0 p q
    (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones h_no2 (by { omega }) hlt hpar heq
}

/-- **Subtrack Stutter-Freeness**: in a `2`-free, `(1, 1)`-free `IsVanEckFrom` tail, both the
even-index subtrack `k ↦ g (2 * k)` and odd-index subtrack `k ↦ g (2 * k + 1)` are stutter-free. -/
theorem isVanEckFrom_subtracks_stutter_free (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) :
    (∀ k, max M_0 N_0 ≤ 2 * k → g (2 * k) ≠ g (2 * (k + 1))) ∧
      (∀ k, max M_0 N_0 ≤ 2 * k + 1 → g (2 * k + 1) ≠ g (2 * (k + 1) + 1)) := by {
  refine ⟨fun k hk heq => ?_, fun k hk heq => ?_⟩
  · have h := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 N_0 (2 * k) (2 * (k + 1))
      h_rec h_no11 h_no2 hk (by { omega }) (by { omega }) heq
    omega
  · have h := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 N_0 (2 * k + 1) (2 * (k + 1) + 1)
      h_rec h_no11 h_no2 hk (by { omega }) (by { omega }) heq
    omega
}

/-- Automatic clearance inside a step-4 repeat `g i = g (i + 4)` in a `2`-free tail:
`g (i + 2) ≠ g i` always holds, `g (i + 1) ≠ g (i + 3)` always holds, and `g (i + 3) = g i` can
only happen when `g i = 3` (producing `[3, Y, Z, 3, 3, 1]`). -/
lemma isVanEckFrom_step_four_auto_clear (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i) (heq4 : g i = g (i + 4)) :
    g (i + 2) ≠ g i ∧ g (i + 1) ≠ g (i + 3) ∧
      (g (i + 3) = g i → g i = 3 ∧ g (i + 1) ≠ 3 ∧ g (i + 5) = 1) := by {
  have h2_ne : g (i + 2) ≠ g i :=
    Ne.symm (isVanEckFrom_no_step_two_repeat g M_0 N_0 i h_rec h_no11 h_no2 hi)
  have h13_ne : g (i + 1) ≠ g (i + 3) :=
    isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 1) h_rec h_no11 h_no2 (by { omega })
  refine ⟨h2_ne, h13_ne, fun h3 => ?_⟩
  have h1_ne : g (i + 1) ≠ g i := by {
    rw [← h3]
    exact h13_ne
  }
  have hg4 := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 3) h_rec
    (by { omega }) (by { omega }) h3.symm (fun k hk1 hk2 => by {
      rw [h3]
      rcases (show k = i + 1 ∨ k = i + 2 by { omega }) with rfl | rfl
      · exact h1_ne
      · exact h2_ne
    })
  change g (i + 4) = (i + 3) - i at hg4
  have hi3 : g i = 3 := by { omega }
  have h34 : g (i + 3) = g (i + 4) := h3.trans heq4
  have h5_one := isVanEckFrom_stutter_forces_one g M_0 (i + 3) h_rec (by { omega }) h34
  change g (i + 5) = 1 at h5_one
  exact ⟨hi3, hi3 ▸ h1_ne, h5_one⟩
}

/-- **Reduced `4`-Emission Criterion (`2`-Free Tail)**: `g (i + 5) = 4` needs NO check at `i + 2`,
and when `g i ≠ 3` it needs ONLY `g i = g (i + 4) ∧ g (i + 1) ≠ g i` (no `i + 3` check either!). -/
theorem isVanEckFrom_add_five_eq_four_iff (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i) :
    (g (i + 5) = 4 ↔ g i = g (i + 4) ∧ g (i + 1) ≠ g i ∧ g (i + 3) ≠ g i) ∧
      (g i ≠ 3 → (g (i + 5) = 4 ↔ g i = g (i + 4) ∧ g (i + 1) ≠ g i)) := by {
  have h_main : g (i + 5) = 4 ↔ g i = g (i + 4) ∧ g (i + 1) ≠ g i ∧ g (i + 3) ≠ g i := by {
    constructor
    · intro h4
      have hpos : 0 < g (i + 4 + 1) := by {
        change 0 < g (i + 5)
        omega
      }
      have hl := isVanEckFrom_pos_link g M_0 (i + 4) h_rec (by { omega }) hpos
      have hidx : i + 4 - g (i + 4 + 1) = i := by {
        change i + 4 - g (i + 5) = i
        omega
      }
      rw [hidx] at hl
      have heq : g i = g (i + 4) := hl.2.1
      exact ⟨heq, heq.symm ▸ hl.2.2 (i + 1) (by { omega }) (by { omega }),
        heq.symm ▸ hl.2.2 (i + 3) (by { omega }) (by { omega })⟩
    · rintro ⟨heq4, h1_ne, h3_ne⟩
      have h2_ne := (isVanEckFrom_step_four_auto_clear g M_0 N_0 i h_rec h_no11 h_no2 hi heq4).1
      have hg := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 4) h_rec
        (by { omega }) (by { omega }) heq4 (fun k hk1 hk2 => by {
          rw [← heq4]
          rcases (show k = i + 1 ∨ k = i + 2 ∨ k = i + 3 by { omega }) with rfl | rfl | rfl
          · exact h1_ne
          · exact h2_ne
          · exact h3_ne
        })
      change g (i + 5) = (i + 4) - i at hg
      omega
  }
  refine ⟨h_main, fun hne3 => ?_⟩
  rw [h_main]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h3 =>
    hne3 ((isVanEckFrom_step_four_auto_clear g M_0 N_0 i h_rec h_no11 h_no2 hi h.1).2.2 h3).1⟩⟩
}

/-- **Exact Step-4 Repeat Trichotomy (`2`-Free Tail)**: every `g i = g (i + 4)` (`max M_0 N_0 ≤ i`)
falls into `[X, Y, Z, W, X, 4]`, `[X, X, 1, Z, X, 3]`, or `[3, Y, Z, 3, 3, 1]`. -/
theorem isVanEckFrom_step_four_trichotomy (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i) (heq4 : g i = g (i + 4)) :
    (g (i + 1) ≠ g i ∧ g (i + 2) ≠ g i ∧ g (i + 3) ≠ g i ∧ g (i + 5) = 4) ∨
      (g (i + 1) = g i ∧ g (i + 2) = 1 ∧ g (i + 3) ≠ g i ∧ g (i + 5) = 3) ∨
      (g i = 3 ∧ g (i + 1) ≠ 3 ∧ g (i + 2) ≠ 3 ∧ g (i + 3) = 3 ∧ g (i + 5) = 1) := by {
  have hcl := isVanEckFrom_step_four_auto_clear g M_0 N_0 i h_rec h_no11 h_no2 hi heq4
  by_cases h1 : g (i + 1) = g i
  · right
    left
    have h2_one := isVanEckFrom_stutter_forces_one g M_0 i h_rec (by { omega }) h1.symm
    have h3_ne : g (i + 3) ≠ g i := h1 ▸ Ne.symm hcl.2.1
    have hg5 := isVanEckFrom_eq_gap_of_consec g M_0 (i + 1) (i + 4) h_rec
      (by { omega }) (by { omega }) (h1.trans heq4) (fun k hk1 hk2 => by {
        rw [← heq4]
        rcases (show k = i + 2 ∨ k = i + 3 by { omega }) with rfl | rfl
        · exact hcl.1
        · exact h3_ne
      })
    change g (i + 5) = (i + 4) - (i + 1) at hg5
    exact ⟨h1, h2_one, h3_ne, by { omega }⟩
  · by_cases h3 : g (i + 3) = g i
    · right
      right
      have h3_sp := hcl.2.2 h3
      exact ⟨h3_sp.1, h3_sp.2.1, h3_sp.1 ▸ hcl.1, h3_sp.1 ▸ h3, h3_sp.2.2⟩
    · left
      have h4 := (isVanEckFrom_add_five_eq_four_iff g M_0 N_0 i h_rec h_no11 h_no2 hi).1.mpr
        ⟨heq4, h1, h3⟩
      exact ⟨h1, hcl.1, h3, h4⟩
}

/-- A step-4 repeat of `0` (`g i = 0 ∧ g (i + 4) = 0`) in a `2`-free tail unconditionally
forces `g (i + 5) = 4`. -/
theorem isVanEckFrom_zero_step_four_forces_four (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 (max N_0 1) ≤ i)
    (hz0 : g i = 0) (hz4 : g (i + 4) = 0) :
    g (i + 5) = 4 := by {
  have h1_ne0 : g (i + 1) ≠ 0 := by {
    intro h1
    have h_first := (isVanEckFrom_zero_iff_first_occ g M_0 i h_rec (by { omega })).mp h1
    exact h_first 0 (by { omega }) (hg0.trans hz0.symm)
  }
  exact ((isVanEckFrom_add_five_eq_four_iff g M_0 N_0 i h_rec h_no11 h_no2 (by { omega })).2
    (by { omega })).mpr ⟨hz0.trans hz4.symm, hz0.symm ▸ h1_ne0⟩
}

/-- A step-4 repeat of `1` (`g i = 1 ∧ g (i + 4) = 1`) in a `2`-free, `(1, 1)`-free tail
unconditionally forces `g (i + 5) = 4`. -/
theorem isVanEckFrom_one_step_four_forces_four (g : ℕ → ℕ) (M_0 N_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i)
    (ho0 : g i = 1) (ho4 : g (i + 4) = 1) :
    g (i + 5) = 4 := by {
  have h1_ne1 : g (i + 1) ≠ 1 := fun h1 => h_no11 i ⟨ho0, h1⟩
  exact ((isVanEckFrom_add_five_eq_four_iff g M_0 N_0 i h_rec h_no11 h_no2 hi).2
    (by { omega })).mpr ⟨ho0.trans ho4.symm, ho0.symm ▸ h1_ne1⟩
}

/-!
## 5. Triple Step-3 `1`s Obstruction & `{2, 4}`-Free Small-Even Cascades
-/

/-- In any `2`-free, `(1, 1)`-free `IsVanEckFrom` tail, distinct `1`s satisfy `3 ≤ q - p`. -/
lemma isVanEckFrom_one_gap_ge_three (g : ℕ → ℕ) (M_0 N_0 p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hp : max M_0 N_0 ≤ p)
    (hlt : p < q) (hp1 : g p = 1) (hq1 : g q = 1) :
    3 ≤ q - p := by {
  by_contra hlt3
  rcases (show q = p + 1 ∨ q = p + 2 by { omega }) with rfl | rfl
  · exact h_no11 p ⟨hp1, hq1⟩
  · exact isVanEckFrom_no_step_two_repeat g M_0 N_0 p h_rec h_no11 h_no2 hp (hp1.trans hq1.symm)
}

/-- Two `1`s at distance `3` (`g p = 1 ∧ g (p + 3) = 1`) in a `(1, 1)`-free `IsVanEckFrom` tail
unconditionally force `g (p + 4) = 3`. -/
lemma isVanEckFrom_step_three_ones_forces_three (g : ℕ → ℕ) (M_0 p : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hp : M_0 ≤ p) (hp0 : g p = 1) (hp3 : g (p + 3) = 1) :
    g (p + 4) = 3 := by {
  have h1 : g (p + 1) ≠ 1 := fun h => h_no11 p ⟨hp0, h⟩
  have h2 : g (p + 2) ≠ 1 := fun h => h_no11 (p + 2) ⟨h, hp3⟩
  have hg := isVanEckFrom_eq_gap_of_consec g M_0 p (p + 3) h_rec
    (by { omega }) (by { omega }) (hp0.trans hp3.symm) (fun k hk1 hk2 => by {
      rw [hp3]
      rcases (show k = p + 1 ∨ k = p + 2 by { omega }) with rfl | rfl
      · exact h1
      · exact h2
    })
  change g (p + 4) = (p + 3) - p at hg
  omega
}

/-- **Triple Step-3 `1`s Obstruction**: no `2`-free, `(1, 1)`-free `IsVanEckFrom` tail can ever
have `g p = 1 ∧ g (p + 3) = 1 ∧ g (p + 6) = 1` (`p ≥ max M_0 N_0`) — it deterministically
forces a `2` at `p + 8` or `p + 11`! -/
theorem isVanEckFrom_no_triple_step_three_ones (g : ℕ → ℕ) (M_0 N_0 p : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hp : max M_0 N_0 ≤ p) :
    ¬ (g p = 1 ∧ g (p + 3) = 1 ∧ g (p + 6) = 1) := by {
  rintro ⟨ho0, ho3, ho6⟩
  have hg4 : g (p + 4) = 3 :=
    isVanEckFrom_step_three_ones_forces_three g M_0 p h_rec h_no11 (by { omega }) ho0 ho3
  have hg7 : g (p + 7) = 3 := by {
    have h := isVanEckFrom_step_three_ones_forces_three g M_0 (p + 3) h_rec h_no11
      (by { omega }) ho3 ho6
    change g (p + 7) = 3 at h
    exact h
  }
  have h5_ne3 : g (p + 5) ≠ 3 := fun h5 =>
    isVanEckFrom_no_step_two_repeat g M_0 N_0 (p + 5) h_rec h_no11 h_no2 (by { omega })
      (h5.trans hg7.symm)
  have hg8 : g (p + 8) = 3 := by {
    have h := isVanEckFrom_eq_gap_of_consec g M_0 (p + 4) (p + 7) h_rec
      (by { omega }) (by { omega }) (hg4.trans hg7.symm) (fun k hk1 hk2 => by {
        rw [hg7]
        rcases (show k = p + 5 ∨ k = p + 6 by { omega }) with rfl | rfl
        · exact h5_ne3
        · omega
      })
    change g (p + 8) = (p + 7) - (p + 4) at h
    omega
  }
  have hg9 : g (p + 9) = 1 := by {
    have h := isVanEckFrom_stutter_forces_one g M_0 (p + 7) h_rec (by { omega })
      (hg7.trans hg8.symm)
    change g (p + 9) = 1 at h
    exact h
  }
  have hg10 : g (p + 10) = 3 := by {
    have h := isVanEckFrom_step_three_ones_forces_three g M_0 (p + 6) h_rec h_no11
      (by { omega }) ho6 hg9
    change g (p + 10) = 3 at h
    exact h
  }
  exact isVanEckFrom_no_step_two_repeat g M_0 N_0 (p + 8) h_rec h_no11 h_no2 (by { omega })
    (hg8.trans hg10.symm)
}

/-- **Span `≥ 7` for Any Three `1`s**: in any `2`-free, `(1, 1)`-free `IsVanEckFrom` tail,
every triple `q_1 < q_2 < q_3` (`max M_0 N_0 ≤ q_1`) with `g q_i = 1` satisfies `7 ≤ q_3 - q_1`. -/
theorem parity_three_ones_span_ge_seven (g : ℕ → ℕ) (M_0 N_0 q_1 q_2 q_3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hq1 : max M_0 N_0 ≤ q_1)
    (h12 : q_1 < q_2) (h23 : q_2 < q_3)
    (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) (ho3 : g q_3 = 1) :
    7 ≤ q_3 - q_1 := by {
  have hd1 := isVanEckFrom_one_gap_ge_three g M_0 N_0 q_1 q_2 h_rec h_no11 h_no2 hq1 h12 ho1 ho2
  have hd2 := isVanEckFrom_one_gap_ge_three g M_0 N_0 q_2 q_3 h_rec h_no11 h_no2
    (by { omega }) h23 ho2 ho3
  by_contra hlt7
  have heq2 : q_2 = q_1 + 3 := by { omega }
  have heq3 : q_3 = q_1 + 6 := by { omega }
  rw [heq2] at ho2
  rw [heq3] at ho3
  exact isVanEckFrom_no_triple_step_three_ones g M_0 N_0 q_1 h_rec h_no11 h_no2 hq1 ⟨ho1, ho2, ho3⟩
}

/-- Specialization of `parity_three_ones_span_ge_seven` to `vanEckNthTerm`. -/
theorem no_twos_three_ones_span_ge_seven (N_0 q_1 q_2 q_3 : ℕ)
    (h_no2 : ∀ j > N_0, vanEckNthTerm j ≠ 2) (hq1 : N_0 ≤ q_1)
    (h12 : q_1 < q_2) (h23 : q_2 < q_3)
    (ho1 : vanEckNthTerm q_1 = 1) (ho2 : vanEckNthTerm q_2 = 1) (ho3 : vanEckNthTerm q_3 = 1) :
    7 ≤ q_3 - q_1 := by {
  exact parity_three_ones_span_ge_seven vanEckNthTerm 0 N_0 q_1 q_2 q_3
    (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones h_no2 (by { omega })
    h12 h23 ho1 ho2 ho3
}

/-- In a `{2, 4}`-free `IsVanEckFrom` tail, every same-parity consecutive return `(p, q)`
(`max M_0 N_0 ≤ q`) has distance `6 ≤ q - p`, and ANY two same-parity `0`s or `1`s (even
non-consecutive!) past `max M_0 (max N_0 1)` have distance `6 ≤ q - p`. -/
theorem isVanEckFrom_no_two_four_same_parity_ge_six (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) :
    (∀ p q, max M_0 N_0 ≤ q → p < q → p % 2 = q % 2 → g p = g q →
        (∀ k, p < k → k < q → g k ≠ g q) → 6 ≤ q - p) ∧
      (∀ p q, max M_0 (max N_0 1) ≤ p → p < q → p % 2 = q % 2 →
        g p = 0 → g q = 0 → 6 ≤ q - p) ∧
      (∀ p q, max M_0 N_0 ≤ p → p < q → p % 2 = q % 2 →
        g p = 1 → g q = 1 → 6 ≤ q - p) := by {
  have h_no2 : ∀ j > N_0, g j ≠ 2 := fun j hj => (h_no24 j hj).1
  refine ⟨fun p q hq hlt hpar heq hno => ?_, fun p q hp hlt hpar hz1 hz2 => ?_,
    fun p q hp hlt hpar ho1 ho2 => ?_⟩
  · have hg := isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec (by { omega }) hlt heq hno
    have hne2 : q - p ≠ 2 := hg ▸ (h_no24 (q + 1) (by { omega })).1
    have hne4 : q - p ≠ 4 := hg ▸ (h_no24 (q + 1) (by { omega })).2
    omega
  · have hge4 := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 N_0 p q
      h_rec h_no11 h_no2 (by { omega }) hlt hpar (hz1.trans hz2.symm)
    by_contra hlt6
    have hq : q = p + 4 := by { omega }
    rw [hq] at hz2
    exact (h_no24 (p + 5) (by { omega })).2
      (isVanEckFrom_zero_step_four_forces_four g M_0 N_0 p hg0 h_rec h_no11 h_no2 hp hz1 hz2)
  · have hge4 := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 N_0 p q
      h_rec h_no11 h_no2 hp hlt hpar (ho1.trans ho2.symm)
    by_contra hlt6
    have hq : q = p + 4 := by { omega }
    rw [hq] at ho2
    exact (h_no24 (p + 5) (by { omega })).2
      (isVanEckFrom_one_step_four_forces_four g M_0 N_0 p h_rec h_no11 h_no2 hp ho1 ho2)
}

/-- **Span `≥ 8` for Any Three `1`s in a `{2, 4}`-Free Tail** (including `OnlyOddsAndZeros`!):
since gap `4` is also excluded between `1`s and `(3, 3)` is forbidden, every triple
`q_1 < q_2 < q_3` (`max M_0 N_0 ≤ q_1`) with `g q_i = 1` satisfies `8 ≤ q_3 - q_1`. -/
theorem isVanEckFrom_no_two_four_three_ones_span_ge_eight (g : ℕ → ℕ) (M_0 N_0 q_1 q_2 q_3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no24 : ∀ j > N_0, g j ≠ 2 ∧ g j ≠ 4) (hq1 : max M_0 N_0 ≤ q_1)
    (h12 : q_1 < q_2) (h23 : q_2 < q_3)
    (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) (ho3 : g q_3 = 1) :
    8 ≤ q_3 - q_1 := by {
  have h_no2 : ∀ j > N_0, g j ≠ 2 := fun j hj => (h_no24 j hj).1
  have hge7 := parity_three_ones_span_ge_seven g M_0 N_0 q_1 q_2 q_3
    h_rec h_no11 h_no2 hq1 h12 h23 ho1 ho2 ho3
  have hd1 := isVanEckFrom_one_gap_ge_three g M_0 N_0 q_1 q_2 h_rec h_no11 h_no2 hq1 h12 ho1 ho2
  have hd2 := isVanEckFrom_one_gap_ge_three g M_0 N_0 q_2 q_3 h_rec h_no11 h_no2
    (by { omega }) h23 ho2 ho3
  by_contra hlt8
  rcases (show q_2 = q_1 + 4 ∨ q_3 = q_2 + 4 by { omega }) with hq2 | hq3
  · rw [hq2] at ho2
    exact (h_no24 (q_1 + 5) (by { omega })).2
      (isVanEckFrom_one_step_four_forces_four g M_0 N_0 q_1 h_rec h_no11 h_no2 hq1 ho1 ho2)
  · rw [hq3] at ho3
    exact (h_no24 (q_2 + 5) (by { omega })).2
      (isVanEckFrom_one_step_four_forces_four g M_0 N_0 q_2 h_rec h_no11 h_no2
        (by { omega }) ho2 ho3)
}

lemma two_color_alt_eq {α : Type*} {x y z u v : α}
    (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) (hz : z = u ∨ z = v)
    (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by {
  rcases hx with hxu | hxv
  · rcases hy with hyu | hyv
    · exact False.elim (hxy (hxu.trans hyu.symm))
    · rcases hz with hzu | hzv
      · exact hxu.trans hzu.symm
      · exact False.elim (hyz (hyv.trans hzv.symm))
  · rcases hy with hyu | hyv
    · rcases hz with hzu | hzv
      · exact False.elim (hyz (hyu.trans hzu.symm))
      · exact hxv.trans hzv.symm
    · exact False.elim (hxy (hxv.trans hyv.symm))
}

/-- Companion to `CollisionLemma.track_pigeonhole_no_go`: while a non-Van-Eck sequence in `{3, 4}`
can avoid step-2 repeats forever, NO `IsVanEckFrom g M_0` sequence can stay inside ANY two-value
set `{u, v}` disjoint from `{1, 2}` (in particular `{3, 4}`) for `4` consecutive indices! -/
theorem isVanEckFrom_no_four_in_pair_avoiding_one_two (g : ℕ → ℕ) (M_0 i u v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (hu2 : u ≠ 2) (hv2 : v ≠ 2) :
    ¬ (∀ t < 4, g (i + t) = u ∨ g (i + t) = v) := by {
  intro h4
  have h_ne01 : g i ≠ g (i + 1) := by {
    intro heq
    have h2 := isVanEckFrom_stutter_forces_one g M_0 i h_rec hi heq
    rcases h4 2 (by { omega }) with h | h
    · exact hu1 (h.symm.trans h2)
    · exact hv1 (h.symm.trans h2)
  }
  have h_ne12 : g (i + 1) ≠ g (i + 2) := by {
    intro heq
    have h3 := isVanEckFrom_stutter_forces_one g M_0 (i + 1) h_rec (by { omega }) heq
    rcases h4 3 (by { omega }) with h | h
    · exact hu1 (h.symm.trans h3)
    · exact hv1 (h.symm.trans h3)
  }
  have h0 : g i = u ∨ g i = v := Nat.add_zero i ▸ h4 0 (by { omega })
  have h_eq02 : g i = g (i + 2) :=
    two_color_alt_eq h0 (h4 1 (by { omega })) (h4 2 (by { omega })) h_ne01 h_ne12
  have hg3 := isVanEckFrom_eq_gap_of_consec g M_0 i (i + 2) h_rec
    (by { omega }) (by { omega }) h_eq02 (fun k hk1 hk2 => by {
      have hk : k = i + 1 := by { omega }
      rw [hk]
      exact h_ne12
    })
  change g (i + 3) = (i + 2) - i at hg3
  rcases h4 3 (by { omega }) with h3u | h3v
  · omega
  · omega
}

/-- **Subtrack 2-Value Occupancy Lemma (`2`-Free Tail)**: if `3` consecutive same-parity slots
`g i, g (i + 2), g (i + 4)` (`max M_0 N_0 ≤ i`) lie in ANY two-value set `{u, v}`, stutter-freeness
forces `g i = g (i + 4)` and `g (i + 5) ∈ {1, 3, 4}`. -/
theorem isVanEckFrom_subtrack_three_in_pair_forces_step_four (g : ℕ → ℕ) (M_0 N_0 i u v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_no2 : ∀ j > N_0, g j ≠ 2) (hi : max M_0 N_0 ≤ i)
    (h0 : g i = u ∨ g i = v) (h2 : g (i + 2) = u ∨ g (i + 2) = v)
    (h4 : g (i + 4) = u ∨ g (i + 4) = v) :
    g i = g (i + 4) ∧ (g (i + 5) = 1 ∨ g (i + 5) = 3 ∨ g (i + 5) = 4) := by {
  have hne02 := isVanEckFrom_no_step_two_repeat g M_0 N_0 i h_rec h_no11 h_no2 hi
  have hne24 := isVanEckFrom_no_step_two_repeat g M_0 N_0 (i + 2) h_rec h_no11 h_no2 (by { omega })
  have heq04 : g i = g (i + 4) := by {
    rcases h0 with h0u | h0v
    · rcases h2 with h2u | h2v
      · exact False.elim (hne02 (h0u.trans h2u.symm))
      · rcases h4 with h4u | h4v
        · exact h0u.trans h4u.symm
        · exact False.elim (hne24 (h2v.trans h4v.symm))
    · rcases h2 with h2u | h2v
      · rcases h4 with h4u | h4v
        · exact False.elim (hne24 (h2u.trans h4u.symm))
        · exact h0v.trans h4v.symm
      · exact False.elim (hne02 (h0v.trans h2v.symm))
  }
  refine ⟨heq04, ?_⟩
  rcases isVanEckFrom_step_four_trichotomy g M_0 N_0 i h_rec h_no11 h_no2 hi heq04 with
    hc4 | hc3 | hc1
  · exact Or.inr (Or.inr hc4.2.2.2)
  · exact Or.inr (Or.inl hc3.2.2.2)
  · exact Or.inl hc1.2.2.2.2
}

/-!
## 6. Weighted Zero-Parity Gap Sums, `[C1]` Equivalences & `InfiniteTwos` Bridges
-/

/-- Finite sets whose consecutive elements have odd spacing `≥ 3`. -/
def ConsecOddGapGeThree (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ c ∈ S, ¬ (a < c ∧ c < b)) → 3 ≤ b - a ∧ (b - a) % 2 = 1

lemma consecOddGapGeThree_erase_max {S : Finset ℕ} (hS : ConsecOddGapGeThree S)
    (hne : S.Nonempty) :
    ConsecOddGapGeThree (S.erase (S.max' hne)) := by {
  intro x hx y hy hxy hno
  have hy_lt : y < S.max' hne :=
    lt_of_le_of_ne (Finset.le_max' S y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
  refine hS x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy (fun c hc hcb => ?_)
  exact hno c (Finset.mem_erase.mpr ⟨by { omega }, hc⟩) hcb
}

lemma consecOddGapGeThree_erase2_top {S : Finset ℕ} (hS : ConsecOddGapGeThree S)
    {a b : ℕ} (ha_mem : a ∈ S) (hab : a < b)
    (ha_max : ∀ x ∈ S.erase b, x ≤ a) (h_ab_odd : (b - a) % 2 = 1)
    (hne : S.Nonempty) (hne2 : ((S.erase b).erase a).Nonempty) :
    (-1 : ℤ) ^ (((S.erase b).erase a).max' hne2) = (-1 : ℤ) ^ b ∧
      (((S.erase b).erase a).max' hne2) < a ∧
      S.min' hne ≤ ((S.erase b).erase a).min' hne2 := by {
  obtain ⟨b', hb'_def⟩ : ∃ b', b' = ((S.erase b).erase a).max' hne2 := ⟨_, rfl⟩
  have hb'_mem2 : b' ∈ (S.erase b).erase a := hb'_def ▸ Finset.max'_mem _ hne2
  have hb'_mem1 : b' ∈ S.erase b := Finset.mem_of_mem_erase hb'_mem2
  have hb'_lt_a : b' < a := lt_of_le_of_ne (ha_max b' hb'_mem1) (Finset.ne_of_mem_erase hb'_mem2)
  have h_b'a := hS b' (Finset.mem_of_mem_erase hb'_mem1) a ha_mem hb'_lt_a (fun c hc hbet => by {
    have hc2' : c ∈ (S.erase b).erase a := Finset.mem_erase.mpr ⟨by { omega },
      Finset.mem_erase.mpr ⟨by { omega }, hc⟩⟩
    have hle := hb'_def ▸ Finset.le_max' _ c hc2'
    omega
  })
  have hpow_eq := neg_one_pow_eq_of_even_sub (m := b) (d := b - b') (by { omega }) (by { omega })
  have hsub2 : b - (b - b') = b' := by { omega }
  rw [hsub2, hb'_def] at hpow_eq
  have hm_mem : ((S.erase b).erase a).min' hne2 ∈ S :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.min'_mem _ hne2))
  exact ⟨hpow_eq, hb'_def ▸ hb'_lt_a, Finset.min'_le S _ hm_mem⟩
}

lemma consecOddGapGeThree_peel_two_weighted {S : Finset ℕ} (hS : ConsecOddGapGeThree S)
    (h2 : 2 ≤ S.card) (hne : S.Nonempty) :
    ∃ a b, a ∈ S ∧ b = S.max' hne ∧ a < b ∧ 3 ≤ b - a ∧
      ((S.erase b).erase a).card + 2 = S.card ∧
      ConsecOddGapGeThree ((S.erase b).erase a) ∧
      (∀ hne2 : ((S.erase b).erase a).Nonempty,
        (-1 : ℤ) ^ (((S.erase b).erase a).max' hne2) = (-1 : ℤ) ^ b ∧
          (((S.erase b).erase a).max' hne2) < a ∧
          S.min' hne ≤ ((S.erase b).erase a).min' hne2) ∧
      (-1 : ℤ) ^ b * ∑ m ∈ S, (m : ℤ) * (-1 : ℤ) ^ m =
        (-1 : ℤ) ^ b * ∑ m ∈ (S.erase b).erase a, (m : ℤ) * (-1 : ℤ) ^ m +
          ((b : ℤ) - (a : ℤ)) := by {
  obtain ⟨b, hb_def⟩ : ∃ b, b = S.max' hne := ⟨_, rfl⟩
  have hb_mem : b ∈ S := hb_def ▸ Finset.max'_mem S hne
  have hc1 : (S.erase b).card + 1 = S.card := Finset.card_erase_add_one hb_mem
  have hne1 : (S.erase b).Nonempty := Finset.card_pos.mp (by { omega })
  obtain ⟨a, ha_def⟩ : ∃ a, a = (S.erase b).max' hne1 := ⟨_, rfl⟩
  have ha1_mem : a ∈ S.erase b := ha_def ▸ Finset.max'_mem (S.erase b) hne1
  have ha_mem : a ∈ S := Finset.mem_of_mem_erase ha1_mem
  have hab : a < b := lt_of_le_of_ne (hb_def ▸ Finset.le_max' S a ha_mem)
    (Finset.ne_of_mem_erase ha1_mem)
  have h_ab := hS a ha_mem b hb_mem hab (fun c hc hbet => by {
    have hc1' : c ∈ S.erase b := Finset.mem_erase.mpr ⟨ne_of_lt hbet.2, hc⟩
    have hle := ha_def ▸ Finset.le_max' (S.erase b) c hc1'
    omega
  })
  have hneg := neg_one_pow_eq_neg_of_odd_sub (m := b) (d := b - a) (Nat.sub_le b a) h_ab.2
  have hsub : b - (b - a) = a := by { omega }
  rw [hsub] at hneg
  have hsq : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by {
    rcases neg_one_pow_eq_one_or_neg_one b with h1 | hm1
    · rw [h1, mul_one]
    · rw [hm1]
      norm_num
  }
  have hS2 : ConsecOddGapGeThree ((S.erase b).erase a) :=
    ha_def ▸ consecOddGapGeThree_erase_max (hb_def ▸ consecOddGapGeThree_erase_max hS hne) hne1
  have hsum1 := (Finset.sum_erase_add S (fun m => (m : ℤ) * (-1 : ℤ) ^ m) hb_mem).symm
  have hsum2 := (Finset.sum_erase_add (S.erase b) (fun m => (m : ℤ) * (-1 : ℤ) ^ m) ha1_mem).symm
  have hc2 : ((S.erase b).erase a).card + 1 = (S.erase b).card := Finset.card_erase_add_one ha1_mem
  refine ⟨a, b, ha_mem, hb_def, hab, h_ab.1, by { omega }, hS2,
    consecOddGapGeThree_erase2_top hS ha_mem hab
      (fun x hx => ha_def ▸ Finset.le_max' _ x hx) h_ab.2 hne, ?_⟩
  rw [hsum1, hsum2, hneg]
  linear_combination ((b : ℤ) - (a : ℤ)) * hsq
}

/-- For any nonempty even-sized `S` with odd consecutive gaps `≥ 3`, `(-1)^(max S) * ∑ m * (-1)^m`
is sandwiched between `3 * (|S| / 2)` and `max S - min S`. -/
theorem weighted_alt_sum_sandwich_of_consecOddGapGeThree (S : Finset ℕ)
    (hS : ConsecOddGapGeThree S) (hne : S.Nonempty) (hev : S.card % 2 = 0) :
    3 * ((S.card / 2 : ℕ) : ℤ) ≤
        (-1 : ℤ) ^ (S.max' hne) * ∑ m ∈ S, (m : ℤ) * (-1 : ℤ) ^ m ∧
      (-1 : ℤ) ^ (S.max' hne) * ∑ m ∈ S, (m : ℤ) * (-1 : ℤ) ^ m ≤
        (S.max' hne : ℤ) - (S.min' hne : ℤ) := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    have hk2 : 2 ≤ k := by {
      have hpos : 0 < k := h_card ▸ Finset.card_pos.mpr hne
      omega
    }
    rcases consecOddGapGeThree_peel_two_weighted hS (by { omega }) hne with
      ⟨a, b, ha_mem, hb_eq, hab, hab3, hc2, hS2, h_top, h_wsum⟩
    rw [← hb_eq]
    by_cases hne2 : ((S.erase b).erase a).Nonempty
    · have hk' : ((S.erase b).erase a).card = k - 2 := by { omega }
      have h_ih := ih (k - 2) (by { omega }) ((S.erase b).erase a) hS2 hne2
        (by { omega }) hk'
      rcases h_top hne2 with ⟨hpow_b', hb'_lt_a, hmin_le⟩
      rw [hpow_b'] at h_ih
      have hdiv : ((k / 2 : ℕ) : ℤ) = (((k - 2) / 2 : ℕ) : ℤ) + 1 := by { omega }
      rw [hdiv, h_wsum]
      exact ⟨by { omega }, by { omega }⟩
    · have hemp : (S.erase b).erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne2
      have hk_eq2 : k = 2 := by {
        rw [hemp, Finset.card_empty] at hc2
        omega
      }
      have hmin_le_a : S.min' hne ≤ a := Finset.min'_le S a ha_mem
      rw [hemp, Finset.sum_empty, mul_zero, zero_add] at h_wsum
      rw [hk_eq2, h_wsum]
      exact ⟨by { omega }, by { omega }⟩
}

/-- **Weighted Zero-Birth Parity Sandwich**: under `OnlyOddsAndZerosFrom`, on every window `[A, N)`
with a positive even number of zero births, `|∑_{m ∈ fromZeroIdx} m * (-1)^m|` lies in
`[3 * (#zeros / 2), N - A]`. -/
theorem onlyOddsFrom_weighted_zero_sum_sandwich (g : ℕ → ℕ) (M_0 N_0 A N : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g N_0)
    (hA : max M_0 (max N_0 1) ≤ A) (hne : (fromZeroIdx g A N).Nonempty)
    (hev : (fromZeroIdx g A N).card % 2 = 0) :
    3 * (((fromZeroIdx g A N).card / 2 : ℕ) : ℤ) ≤
        |∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m| ∧
      |∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m| ≤ (N : ℤ) - (A : ℤ) := by {
  have hcg : ConsecOddGapGeThree (fromZeroIdx g A N) := fun a ha b hb hab hno =>
    onlyOddsFrom_fromZeroIdx_consec_gap g M_0 N_0 A N a b hg0 h_rec h_odds hA ha hb hab hno
  have hsw := weighted_alt_sum_sandwich_of_consecOddGapGeThree (fromZeroIdx g A N) hcg hne hev
  have habs_eq : |(-1 : ℤ) ^ ((fromZeroIdx g A N).max' hne) *
      ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m| =
      |∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m| := by {
    rw [abs_mul]
    rcases neg_one_pow_eq_one_or_neg_one ((fromZeroIdx g A N).max' hne) with h1 | hm1
    · rw [h1, abs_one, one_mul]
    · rw [hm1, abs_neg, abs_one, one_mul]
  }
  have hnonneg : 0 ≤ (-1 : ℤ) ^ ((fromZeroIdx g A N).max' hne) *
      ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m := by { linarith }
  rw [← habs_eq, abs_of_nonneg hnonneg]
  have hmax_i := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
  have hmin_i := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  exact ⟨hsw.1, by { linarith }⟩
}

/-- Infinitely many positive even terms occur in `vanEckNthTerm` (equivalent to `[C1]`). -/
def InfinitePosEvens : Prop :=
  ∀ N, ∃ m > N, 0 < vanEckNthTerm m ∧ vanEckNthTerm m % 2 = 0

/-- `InfinitePosEvens` is equivalent to `∀ N, ¬ OnlyOddsAndZerosAfter N`. -/
theorem infinitePosEvens_iff_no_onlyOddsAndZerosAfter :
    InfinitePosEvens ↔ ∀ N, ¬ OnlyOddsAndZerosAfter N := by {
  constructor
  · intro h_inf N h_odds
    rcases h_inf N with ⟨m, hm_gt, hm_pos, hm_ev⟩
    rcases h_odds m hm_gt with h0 | hodd
    · omega
    · omega
  · intro h_not N
    by_contra h_none
    refine h_not N (fun m hm => ?_)
    by_cases h0 : vanEckNthTerm m = 0
    · exact Or.inl h0
    · right
      by_contra h_not_odd
      exact h_none ⟨m, hm, by { omega }, by { omega }⟩
}

lemma exists_last_pos_even_before_zero (h_inf : InfinitePosEvens) (N_0 : ℕ) :
    ∃ n_last > N_0 + 1,
      fromPosEvenGapIdx vanEckNthTerm (n_last - 1) (n_last - 1 + 2 * 1) = {n_last - 1} := by {
  rcases h_inf (N_0 + 1) with ⟨m_ev, hmev_gt, hmev_pos, hmev_ev⟩
  rcases infinite_zeros_vanEck m_ev with ⟨z, hz_gt, hz_0⟩
  let E := (Finset.Icc m_ev z).filter (fun n => 0 < vanEckNthTerm n ∧ vanEckNthTerm n % 2 = 0)
  have hE_ne : E.Nonempty :=
    ⟨m_ev, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by { omega }⟩, hmev_pos, hmev_ev⟩⟩
  obtain ⟨n_last, hnl_def⟩ : ∃ n_last, n_last = E.max' hE_ne := ⟨_, rfl⟩
  have hnl_mem : n_last ∈ E := hnl_def ▸ Finset.max'_mem E hE_ne
  have hnl_f := Finset.mem_filter.mp hnl_mem
  have hnl_i := Finset.mem_Icc.mp hnl_f.1
  have hnl_lt_z : n_last < z := lt_of_le_of_ne hnl_i.2 (fun heq => by {
    rw [heq, hz_0] at hnl_f
    omega
  })
  refine ⟨n_last, by { omega }, ?_⟩
  ext k
  simp only [fromPosEvenGapIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨hki, hk_ev⟩
    rcases (show k = n_last - 1 ∨ k = n_last by { omega }) with h1 | hk_eq
    · exact h1
    · exfalso
      rw [hk_eq] at hk_ev
      have hmem_succ : n_last + 1 ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hk_ev⟩
      have hle := Finset.le_max' E (n_last + 1) hmem_succ
      rw [← hnl_def] at hle
      omega
  · rintro rfl
    have hidx : n_last - 1 + 1 = n_last := by { omega }
    rw [hidx]
    exact ⟨⟨le_rfl, by { omega }⟩, hnl_f.2⟩
}

/-- **Exact Parity-Forest Equivalence for `[C1]` (`InfinitePosEvens`)**:
infinitely many positive even Van Eck terms occur **if and only if** for every `N_0` there is an
even-length post-cut window `[A, A + 2 * L)` (`A ≥ N_0`) where `Frontier + ZeroBirths ≠ PreAnchors`
in alternating index parity. -/
theorem infinitePosEvens_iff_even_window_parity_nonzero :
    InfinitePosEvens ↔
      ∀ N_0, ∃ A ≥ N_0, ∃ L,
        ∑ p ∈ fromLastIdx vanEckNthTerm A (A + 2 * L), (-1 : ℤ) ^ p +
          ∑ m ∈ fromZeroIdx vanEckNthTerm A (A + 2 * L), (-1 : ℤ) ^ m ≠
        ∑ p ∈ fromPreAnchorIdx vanEckNthTerm A (A + 2 * L), (-1 : ℤ) ^ p := by {
  constructor
  · intro h_inf N_0
    rcases exists_last_pos_even_before_zero h_inf N_0 with ⟨n_last, hnl_gt, h_sing⟩
    refine ⟨n_last - 1, by { omega }, 1, ?_⟩
    have hd := isVanEckFrom_even_window_parity_deficit vanEckNthTerm 0 (n_last - 1) 1
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le _)
    rw [h_sing, Finset.sum_singleton] at hd
    intro heq_sum
    rcases neg_one_pow_eq_one_or_neg_one (n_last - 1) with h1 | hm1
    · linarith
    · linarith
  · intro h_ex
    rw [infinitePosEvens_iff_no_onlyOddsAndZerosAfter]
    intro N_0 h_odds
    rcases h_ex N_0 with ⟨A, hA_ge, L, hne_sum⟩
    have hd := isVanEckFrom_even_window_parity_deficit vanEckNthTerm 0 A L
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A)
    have hemp : fromPosEvenGapIdx vanEckNthTerm A (A + 2 * L) = ∅ :=
      fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom vanEckNthTerm N_0 A (A + 2 * L) h_odds hA_ge
    rw [hemp, Finset.sum_empty, mul_zero] at hd
    exact hne_sum (by { linarith })
}

/-- Refuting `refuteZ0Fast` for every zero cut `z_0 ≥ 3` implies `InfinitePosEvens` (`[C1]`). -/
theorem infinitePosEvens_of_zero_cut_refuted
    (h_cut : ∀ z_0 ≥ 3, ∃ fuel, refuteZ0Fast z_0 fuel = true) :
    InfinitePosEvens := by {
  intro N
  rcases infinite_zeros_vanEck (max N 3) with ⟨z_0, hz0_gt, hz0_zero⟩
  rcases h_cut z_0 (by { omega }) with ⟨fuel, h_cert⟩
  rcases refuteZ0Fast_sound vanEckNthTerm z_0 fuel (by { omega }) rfl rfl hz0_zero
    (vanEckNthTerm_isVanEckFrom z_0) h_cert with ⟨k, hk_gt, _, hk_nz, hk_ev⟩
  exact ⟨k, by { omega }, Nat.pos_of_ne_zero hk_nz, hk_ev⟩
}

lemma refuteZ0Fast_small_certs :
    refuteZ0Fast 3 2 = true ∧ refuteZ0Fast 4 4 = true ∧ refuteZ0Fast 5 4 = true ∧
      refuteZ0Fast 6 11 = true ∧ refuteZ0Fast 7 14 = true ∧ refuteZ0Fast 8 21 = true ∧
      refuteZ0Fast 9 23 = true ∧ refuteZ0Fast 10 33 = true ∧ refuteZ0Fast 11 34 = true := by {
  decide +kernel
}

/-- Kernel-certified base cases (`3 ≤ z_0 ≤ 12`): every `IsVanEckFrom f z_0` sequence (`f 0 = 0`,
`f 1 = 0`, `f z_0 = 0`) is forced to emit a positive even term within at most `45` steps. -/
theorem only_odds_zero_cut_refuted_le_twelve (z_0 : ℕ) (hge : 3 ≤ z_0) (hle : z_0 ≤ 12) :
    ∃ fuel ≤ 45, refuteZ0Fast z_0 fuel = true := by {
  have hc := refuteZ0Fast_small_certs
  interval_cases z_0
  · exact ⟨2, by { omega }, hc.1⟩
  · exact ⟨4, by { omega }, hc.2.1⟩
  · exact ⟨4, by { omega }, hc.2.2.1⟩
  · exact ⟨11, by { omega }, hc.2.2.2.1⟩
  · exact ⟨14, by { omega }, hc.2.2.2.2.1⟩
  · exact ⟨21, by { omega }, hc.2.2.2.2.2.1⟩
  · exact ⟨23, by { omega }, hc.2.2.2.2.2.2.1⟩
  · exact ⟨33, by { omega }, hc.2.2.2.2.2.2.2.1⟩
  · exact ⟨34, by { omega }, hc.2.2.2.2.2.2.2.2⟩
  · exact ⟨45, le_rfl, refuteZ0Fast_twelve_cert⟩
}

/-- Direct reduction of `InfinitePosEvens` to ruling out an unbounded `(1, 1)`-free
`OnlyOddsAndZerosFrom` sequence obeying `IsVanEckFrom g 0`. -/
theorem infinitePosEvens_of_no_only_odds_tail
    (h_no_tail : ∀ (g : ℕ → ℕ) (N_0 : ℕ),
      g 0 = 0 →
      (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) →
      OnlyOddsAndZerosFrom g N_0 →
      IsVanEckFrom g 0 →
      False) :
    InfinitePosEvens := by {
  rw [infinitePosEvens_iff_no_onlyOddsAndZerosAfter]
  intro N_0 h_odds
  have h_unb : ∀ B, ∃ j, B < vanEckNthTerm j := by {
    intro B
    rcases vanEck_limsup_ge_sqrt ((B + 1) * (B + 1) + 2 * (B + 1) + 2) with ⟨m, hm_ge, hm_sq⟩
    exact ⟨m, by { nlinarith }⟩
  }
  exact h_no_tail vanEckNthTerm N_0 rfl vanEck_no_consecutive_ones
    infinite_zeros_vanEck h_unb h_odds (vanEckNthTerm_isVanEckFrom 0)
}

/-- **Even-Cascade Dichotomy (`InfinitePosEvens → InfiniteTwos ∨ Evens ≥ 4`)**:
if infinitely many positive even terms occur, then either `InfiniteTwos` holds OR infinitely many
even terms `≥ 4` occur, forcing infinitely many same-parity consecutive returns at gap `≥ 4`. -/
theorem infinitePosEvens_implies_twos_or_same_parity_consec_ge_four
    (h_ev : InfinitePosEvens) :
    InfiniteTwos ∨
      ∀ N, ∃ p q, N < p ∧ p < q ∧ p % 2 = q % 2 ∧ IsConsecOcc p q ∧ 4 ≤ q - p := by {
  by_cases h2 : InfiniteTwos
  · exact Or.inl h2
  · right
    unfold InfiniteTwos at h2
    push Not at h2
    rcases h2 with ⟨N_0, h_no2⟩
    intro N
    rcases lookback_prefix_exhaustion N with ⟨N_ex, _, hNex⟩
    rcases h_ev (max N_0 N_ex) with ⟨m, hm_gt, hm_pos, hm_even⟩
    have hm_ne2 : vanEckNthTerm m ≠ 2 := h_no2 m (by { omega })
    have hm_ge4 : 4 ≤ vanEckNthTerm m := by { omega }
    have hc := isConsecOcc_of_pos_term m hm_pos
    have hp_gt : N < m - 1 - vanEckNthTerm m := by {
      rcases hNex m (by { omega }) with hz | hgt
      · omega
      · exact hgt
    }
    refine ⟨m - 1 - vanEckNthTerm m, m - 1, hp_gt, hc.2.2.1.1, ?_, hc.2.2.1, ?_⟩
    · have hle := hc.2.1
      omega
    · omega
}

/-- Corollary: `InfinitePosEvens` combined with finiteness of even terms `≥ 4` unconditionally
implies `InfiniteTwos`. -/
theorem infiniteTwos_of_infinitePosEvens_and_no_even_ge_four
    (h_ev : InfinitePosEvens)
    (h_no_ge4 : ∃ N_0, ∀ m > N_0, ¬ (4 ≤ vanEckNthTerm m ∧ vanEckNthTerm m % 2 = 0)) :
    InfiniteTwos := by {
  rcases h_no_ge4 with ⟨N_0, h_bnd⟩
  rcases infinitePosEvens_implies_twos_or_same_parity_consec_ge_four h_ev with h2 | h_ge4
  · exact h2
  · rcases h_ge4 N_0 with ⟨p, q, hp_gt, hpq, hpar, hcon, hd4⟩
    have hgap := strict_occurrence_gap_eq p q hcon.2.1.symm hpq hcon.2.2
    exact False.elim (h_bnd (q + 1) (by { omega }) ⟨by { omega }, by { omega }⟩)
}

/-- If `InfinitePosEvens` holds and positive even terms are eventually bounded by `4`, then either
`InfiniteTwos` holds or `4` appears infinitely often via clean step-4 repeats `a(i) = a(i + 4)`. -/
theorem infinitePosEvens_bounded_four_implies_twos_or_infinite_fours
    (h_ev : InfinitePosEvens)
    (h_le4 : ∃ N_0, ∀ m > N_0, vanEckNthTerm m % 2 = 0 → vanEckNthTerm m ≤ 4) :
    InfiniteTwos ∨
      ∀ N, ∃ i > N, vanEckNthTerm (i + 5) = 4 ∧
        vanEckNthTerm i = vanEckNthTerm (i + 4) ∧
        vanEckNthTerm (i + 1) ≠ vanEckNthTerm i ∧
        vanEckNthTerm (i + 2) ≠ vanEckNthTerm i ∧
        vanEckNthTerm (i + 3) ≠ vanEckNthTerm i := by {
  rcases h_le4 with ⟨N_1, h4_bnd⟩
  by_cases h2 : InfiniteTwos
  · exact Or.inl h2
  · right
    unfold InfiniteTwos at h2
    push Not at h2
    rcases h2 with ⟨N_0, h_no2⟩
    intro N
    rcases h_ev (max (max (N_0 + 5) N_1) (N + 5)) with ⟨m, hm_gt, hm_pos, hm_even⟩
    have hm_ne2 : vanEckNthTerm m ≠ 2 := h_no2 m (by { omega })
    have hm_le4 : vanEckNthTerm m ≤ 4 := h4_bnd m (by { omega }) hm_even
    have hm_eq4 : vanEckNthTerm m = 4 := by { omega }
    have hm_ge5 : 5 ≤ m := by { omega }
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 5 := ⟨m - 5, by { omega }⟩
    have h_iff := (isVanEckFrom_add_five_eq_four_iff vanEckNthTerm 0 N_0 i
      (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones h_no2 (by { omega })).1.mp hm_eq4
    have h2_ne := Ne.symm (isVanEckFrom_no_step_two_repeat vanEckNthTerm 0 N_0 i
      (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones h_no2 (by { omega }))
    exact ⟨i, by { omega }, hm_eq4, h_iff.1, h_iff.2.1, h2_ne, h_iff.2.2⟩
}
