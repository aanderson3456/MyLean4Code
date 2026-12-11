/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.LevenshteinAsymptoticOptimality
import VTlean.KulkarniKiyavashClosedForm
import VTlean.RootDualN9

open B List.Vector Finset BigOperators

/-!
# Explicit All-`n` Quantitative Relative-Gap Rates for `VT_0(n)` (`Pillar 5`, Round 6)

Upgrades Round 5's qualitative `∃ N` theorem (`levenshtein_vt0_asymptotically_optimal`)
to explicit, non-asymptotic all-`n` relative-gap inequalities with **zero existential `N`**,
zero `sorry`, and zero open hypotheses:

1. **Computable Integer Fifth-Root Floor (`fifthRootFloor n = ⌊n^{1/5}⌋`):**
   - `fifthRootFloor_pow_le` & `lt_succ_fifthRootFloor_pow`:
     `(fifthRootFloor n) ^ 5 ≤ n < (fifthRootFloor n + 1) ^ 5` for all `n : Nat`.
   - `one_le_fifthRootFloor`: `1 ≤ fifthRootFloor n` for all `1 ≤ n`.
   - `le_fifthRootFloor_of_pow_le`: `k ^ 5 ≤ n → k ≤ fifthRootFloor n`.

2. **Pure Fourth-Central-Moment Chebyshev Quantitative Rate (`C0 = 3`, `7 ≤ k`, `k^5 ≤ n`):**
   - `chebyshev_fourth_moment_power_rate`: proves directly from Round 5's fourth-moment
     Chebyshev envelope (`levenshtein_rational_vt0_envelope`) that for all `7 ≤ k` and
     `k ^ 5 ≤ n`, `(C.card : Rat) ≤ (1 + 3 / (k : Rat)) * |VT_0(n)|`.

3. **Unconditional All-`n` (`1 ≤ n`) Quantitative `n^{-1/5}` & `O(1 / n)` Rates:**
   - `quantitative_vt0_power_rate`: for **all** `n k : Nat` with `1 ≤ k` and `k ^ 5 ≤ n`,
     `(C.card : Rat) ≤ (1 + 3 / (k : Rat)) * ((Finset.VTCode n 0).card : Rat)`.
   - `quantitative_vt0_asymptotic_rate`: for **all** `1 ≤ n` and every SDECC `C`,
     `(C.card : Rat) ≤ (1 + 3 / (fifthRootFloor n : Rat)) * ((Finset.VTCode n 0).card : Rat)`.
   - Bonus `O(1 / n)` Kulkarni–Kiyavash relative-gap rate (`quantitative_vt0_linear_kk_rate`
     for all `2 ≤ n` and `quantitative_vt0_unit_fifth_root_rate` with constant `C0 = 1`
     for all `1 ≤ n`).
-/

/-! ## Section 1: Computable Integer Fifth-Root Floor `⌊n^{1/5}⌋` -/

/-- Explicit integer constant `C0 = 3` for the fourth-moment quantitative `n^{-1/5}` rate. -/
abbrev quantitativeRateC0 : Nat := 3

/-- Computable integer fifth-root floor `⌊n^{1/5}⌋`. -/
def fifthRootFloor : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let r := fifthRootFloor m
    if (r + 1) ^ 5 ≤ m + 1 then r + 1 else r

/-- Exact two-sided fifth-power sandwich `(fifthRootFloor n)^5 ≤ n < (fifthRootFloor n + 1)^5`. -/
theorem fifthRootFloor_spec (n : Nat) :
    (fifthRootFloor n) ^ 5 ≤ n ∧ n < (fifthRootFloor n + 1) ^ 5 := by
  induction n with
  | zero => decide
  | succ m ih =>
    dsimp [fifthRootFloor]
    set r := fifthRootFloor m
    rcases ih with ⟨h_lo, h_hi⟩
    split_ifs with h_step
    · refine ⟨h_step, ?_⟩
      have h_le : m + 1 ≤ (r + 1) ^ 5 := by omega
      have h_pow_lt : (r + 1) ^ 5 < (r + 1 + 1) ^ 5 :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self (r + 1)) (by decide : 5 ≠ 0)
      omega
    · exact ⟨by omega, by omega⟩

theorem fifthRootFloor_pow_le (n : Nat) : (fifthRootFloor n) ^ 5 ≤ n :=
  (fifthRootFloor_spec n).1

theorem lt_succ_fifthRootFloor_pow (n : Nat) : n < (fifthRootFloor n + 1) ^ 5 :=
  (fifthRootFloor_spec n).2

theorem one_le_fifthRootFloor {n : Nat} (hn : 1 ≤ n) : 1 ≤ fifthRootFloor n := by
  by_contra hlt
  have h0 : fifthRootFloor n = 0 := by omega
  have h_hi := lt_succ_fifthRootFloor_pow n
  rw [h0] at h_hi
  omega

theorem le_fifthRootFloor_of_pow_le {k n : Nat} (hkn : k ^ 5 ≤ n) :
    k ≤ fifthRootFloor n := by
  by_contra hgt
  have h_succ : fifthRootFloor n + 1 ≤ k := by omega
  have h_pow : (fifthRootFloor n + 1) ^ 5 ≤ k ^ 5 :=
    Nat.pow_le_pow_left h_succ 5
  have h_hi := lt_succ_fifthRootFloor_pow n
  omega

theorem fifthRootFloor_mono {m n : Nat} (hmn : m ≤ n) :
    fifthRootFloor m ≤ fifthRootFloor n :=
  le_fifthRootFloor_of_pow_le (Nat.le_trans (fifthRootFloor_pow_le m) hmn)

/-! ## Section 2: Pure Fourth-Central-Moment Chebyshev Quantitative Rate (`7 ≤ k`) -/

private lemma sixteen_mul_sq_le_pow5 {k : Nat} (hk : 7 ≤ k) :
    (4 * k) * (4 * k) ≤ k ^ 5 := by
  obtain ⟨t, rfl⟩ : ∃ t : Nat, k = 7 + t := ⟨k - 7, by omega⟩
  suffices h_int : (((4 * (7 + t)) * (4 * (7 + t)) : Nat) : Int) ≤ (((7 + t) ^ 5 : Nat) : Int) by
    exact_mod_cast h_int
  have ht : (0 : Int) ≤ (t : Int) := Nat.cast_nonneg t
  have h_diff :
      (((7 + t) ^ 5 : Nat) : Int) - (((4 * (7 + t)) * (4 * (7 + t)) : Nat) : Int) =
        (t : Int) ^ 5 + 35 * (t : Int) ^ 4 + 490 * (t : Int) ^ 3 +
          3414 * (t : Int) ^ 2 + 11781 * (t : Int) + 16023 := by
    push_cast
    ring
  have h_pos : (0 : Int) ≤
      (t : Int) ^ 5 + 35 * (t : Int) ^ 4 + 490 * (t : Int) ^ 3 +
        3414 * (t : Int) ^ 2 + 11781 * (t : Int) + 16023 := by positivity
  linarith

private lemma chebyshev_poly_rate_ineq {k : Nat} (hk : 7 ≤ k) :
    let K : Rat := (k : Rat)
    (4 * K + 1) / (4 * K - 6) + (4 * K + 1) ^ 4 / (432 * K ^ 5) ≤ 1 + 3 / K := by
  obtain ⟨t, rfl⟩ : ∃ t : Nat, k = 7 + t := ⟨k - 7, by omega⟩
  intro K
  have hT : (0 : Rat) ≤ (t : Rat) := Nat.cast_nonneg t
  have hK_eq : K = 7 + (t : Rat) := by dsimp [K]; push_cast; ring
  have hK_pos : (0 : Rat) < K := by rw [hK_eq]; linarith
  have h4K6_pos : (0 : Rat) < 4 * K - 6 := by rw [hK_eq]; linarith
  have h_den_pos : (0 : Rat) < (4 * K - 6) * (432 * K ^ 5) := by positivity
  have h_poly_nonneg :
      (0 : Rat) ≤
        1136 * (t : Rat) ^ 5 + 32496 * (t : Rat) ^ 4 + 354400 * (t : Rat) ^ 3 +
          1785568 * (t : Rat) ^ 2 + 3848076 * (t : Rat) + 2072762 := by
    positivity
  have h_cross :
      (4 * K + 1) * (432 * K ^ 5) + (4 * K + 1) ^ 4 * (4 * K - 6) ≤
        (K + 3) * (432 * K ^ 4 * (4 * K - 6)) := by
    have h_id :
        (K + 3) * (432 * K ^ 4 * (4 * K - 6)) -
          ((4 * K + 1) * (432 * K ^ 5) + (4 * K + 1) ^ 4 * (4 * K - 6)) =
          1136 * (t : Rat) ^ 5 + 32496 * (t : Rat) ^ 4 + 354400 * (t : Rat) ^ 3 +
            1785568 * (t : Rat) ^ 2 + 3848076 * (t : Rat) + 2072762 := by
      rw [hK_eq]
      ring
    linarith
  have h_lhs_eq :
      (4 * K + 1) / (4 * K - 6) + (4 * K + 1) ^ 4 / (432 * K ^ 5) =
        ((4 * K + 1) * (432 * K ^ 5) + (4 * K + 1) ^ 4 * (4 * K - 6)) /
          ((4 * K - 6) * (432 * K ^ 5)) := by
    have h1 : (4 * K - 6) ≠ 0 := ne_of_gt h4K6_pos
    have h2 : (432 * K ^ 5 : Rat) ≠ 0 := ne_of_gt (by positivity : (0 : Rat) < 432 * K ^ 5)
    field_simp [h1, h2]
  have h_rhs_eq :
      1 + 3 / K =
        ((K + 3) * (432 * K ^ 4 * (4 * K - 6))) / ((4 * K - 6) * (432 * K ^ 5)) := by
    have h0 : K ≠ 0 := ne_of_gt hK_pos
    have h1 : (4 * K - 6) ≠ 0 := ne_of_gt h4K6_pos
    have h1' : K * 4 - 6 ≠ 0 := by linarith
    field_simp [h0, h1, h1']
  rw [h_lhs_eq, h_rhs_eq]
  exact div_le_div_of_nonneg_right h_cross (le_of_lt h_den_pos)

/-- **Pure Fourth-Central-Moment Chebyshev Quantitative Rate (`7 ≤ k`, `k^5 ≤ n`):**
Proves `(C.card : Rat) ≤ (1 + 3 / k) * |VT_0(n)|` directly from Round 5's fourth-moment
Chebyshev envelope `levenshtein_rational_vt0_envelope` with `q = (n + 1) / (4 * k)`,
`r = (2 * k - 3) * q`, and `δ = 6 * q`. -/
theorem chebyshev_fourth_moment_power_rate {n k : Nat} (hk : 7 ≤ k) (hkn : k ^ 5 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ (1 + (3 : Rat) / (k : Rat)) * ((Finset.VTCode n 0).card : Rat) := by
  have hk_pos : 0 < k := by omega
  have h4k_pos : 0 < 4 * k := by omega
  have hn_pos : 0 < n := by
    have hk5_pos : 0 < k ^ 5 := Nat.pow_pos hk_pos
    omega
  let q : Nat := (n + 1) / (4 * k)
  have h4k_le_q : 4 * k ≤ q := by
    have h_sq : (4 * k) * (4 * k) ≤ n + 1 :=
      Nat.le_trans (sixteen_mul_sq_le_pow5 hk) (Nat.le_succ_of_le hkn)
    have h_div : ((4 * k) * (4 * k)) / (4 * k) ≤ (n + 1) / (4 * k) :=
      Nat.div_le_div_right h_sq
    rwa [Nat.mul_div_right _ h4k_pos] at h_div
  have hq_pos : 0 < q := by omega
  let r : Nat := (2 * k - 3) * q
  let δ : Nat := 6 * q
  have hr_pos : 0 < r := Nat.mul_pos (by omega) hq_pos
  have hδ_pos : 0 < δ := Nat.mul_pos (by decide) hq_pos
  have h_gap : 2 * r + δ ≤ n + 1 := by
    have h_eq : 2 * r + δ = (4 * k) * q := by
      dsimp [r, δ]
      have hk_split : 2 * (2 * k - 3) + 6 = 4 * k := by omega
      calc
        2 * ((2 * k - 3) * q) + 6 * q = (2 * (2 * k - 3) + 6) * q := by ring
        _ = (4 * k) * q := by rw [hk_split]
    rw [h_eq]
    exact Nat.mul_div_le (n + 1) (4 * k)
  have hn1_le : n + 1 ≤ (4 * k + 1) * q := by
    have h_dm := Nat.div_add_mod (n + 1) (4 * k)
    have h_rem : (n + 1) % (4 * k) < 4 * k := Nat.mod_lt _ h4k_pos
    have h1 : (4 * k) * q + q = (4 * k + 1) * q := by ring
    change (4 * k) * q + (n + 1) % (4 * k) = n + 1 at h_dm
    omega
  have hk5_le_prod : k ^ 5 ≤ (4 * k + 1) * q :=
    Nat.le_trans (Nat.le_succ_of_le hkn) hn1_le
  set K : Rat := (k : Rat)
  set Q : Rat := (q : Rat)
  set N1 : Rat := ((n + 1 : Nat) : Rat)
  have hK_ge7 : (7 : Rat) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hQ_pos : (0 : Rat) < Q := by dsimp [Q]; exact_mod_cast hq_pos
  have h4K6_pos : (0 : Rat) < 4 * K - 6 := by linarith
  have h4K1_pos : (0 : Rat) < 4 * K + 1 := by linarith
  have hN1_le : N1 ≤ (4 * K + 1) * Q := by
    have hc : ((n + 1 : Nat) : Rat) ≤ (((4 * k + 1) * q : Nat) : Rat) := by
      exact_mod_cast hn1_le
    have h_rhs : (((4 * k + 1) * q : Nat) : Rat) = (4 * K + 1) * Q := by
      dsimp [K, Q]; push_cast; ring
    linarith
  have hK5_le : K ^ 5 ≤ (4 * K + 1) * Q := by
    have hc : ((k ^ 5 : Nat) : Rat) ≤ (((4 * k + 1) * q : Nat) : Rat) := by
      exact_mod_cast hk5_le_prod
    have h_lhs : ((k ^ 5 : Nat) : Rat) = K ^ 5 := by dsimp [K]; push_cast; ring
    have h_rhs : (((4 * k + 1) * q : Nat) : Rat) = (4 * K + 1) * Q := by
      dsimp [K, Q]; push_cast; ring
    linarith
  have h2r_eq : 2 * (r : Rat) = (4 * K - 6) * Q := by
    have h_sub : ((2 * k - 3 : Nat) : Rat) = 2 * K - 3 := by
      have h3 : 3 ≤ 2 * k := by omega
      rw [Nat.cast_sub h3]
      dsimp [K]; push_cast; ring
    dsimp [r, Q]
    push_cast
    rw [h_sub]
    ring
  have h_t1 : N1 / (2 * (r : Rat)) ≤ (4 * K + 1) / (4 * K - 6) := by
    rw [h2r_eq, div_le_div_iff₀ (mul_pos h4K6_pos hQ_pos) h4K6_pos]
    nlinarith
  have h_t2 : (3 * N1 ^ 3) / ((δ : Rat) ^ 4) ≤ (4 * K + 1) ^ 4 / (432 * K ^ 5) := by
    have hδ4 : ((δ : Rat) ^ 4) = 1296 * Q ^ 4 := by dsimp [δ, Q]; push_cast; ring
    have hN1_cube : N1 ^ 3 ≤ ((4 * K + 1) * Q) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_le 3
    have hK5_pos : (0 : Rat) < K ^ 5 := by positivity
    rw [hδ4, div_le_div_iff₀ (by positivity) (by positivity)]
    -- Need: (3 * N1^3) * (432 * K^5) ≤ (4*K + 1)^4 * (1296 * Q^4)
    have h_step1 : (3 * N1 ^ 3) * (432 * K ^ 5) ≤
        (3 * ((4 * K + 1) * Q) ^ 3) * (432 * ((4 * K + 1) * Q)) := by
      apply mul_le_mul
      · linarith
      · linarith
      · positivity
      · positivity
    linarith [show (3 * ((4 * K + 1) * Q) ^ 3) * (432 * ((4 * K + 1) * Q)) =
      (4 * K + 1) ^ 4 * (1296 * Q ^ 4) by ring]
  have h_poly := chebyshev_poly_rate_ineq hk
  dsimp only at h_poly
  have h_coeff : N1 / (2 * (r : Rat)) + (3 * N1 ^ 3) / ((δ : Rat) ^ 4) ≤ 1 + 3 / K := by
    linarith
  have h_env := levenshtein_rational_vt0_envelope hn_pos hr_pos hδ_pos h_gap C hC
  have h_vt_nn : (0 : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := Nat.cast_nonneg _
  exact le_trans h_env (mul_le_mul_of_nonneg_right h_coeff h_vt_nn)

/-! ## Section 3: Unconditional All-`n` `O(1 / n)` & `O(n^{-1/5})` Relative-Gap Theorems -/

/-- **Explicit All-`n` (`2 ≤ n`) Linear `O(1 / n)` Kulkarni–Kiyavash Relative-Gap Rate:**
Combining `(n - 1) * |C| ≤ 2^n - 2` (`KulkarniKiyavashClosedForm`) with
`2^n ≤ (n + 1) * |VT_0(n)|` (`LevenshteinAsymptoticOptimality`) proves unconditionally
for every `2 ≤ n` and every single-deletion-correcting code `C` that
`|C| ≤ (1 + 2 / (n - 1)) * |VT_0(n)|`. -/
theorem quantitative_vt0_linear_kk_rate {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (1 + (2 : Rat) / ((n - 1 : Nat) : Rat)) * ((Finset.VTCode n 0).card : Rat) := by
  have h_kk : (n - 1) * C.card ≤ 2 ^ n - 2 := kulkarni_kiyavash_closed_form hn C hC
  have h_vt : 2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card :=
    levenshtein_two_pow_le_succ_mul_vt0 n
  have h_nat : (n - 1) * C.card ≤ (n + 1) * (Finset.VTCode n 0).card :=
    Nat.le_trans h_kk (Nat.le_trans (Nat.sub_le (2 ^ n) 2) h_vt)
  have h_q : (((n - 1 : Nat) : Rat) * (C.card : Rat)) ≤
      (((n + 1 : Nat) : Rat) * ((Finset.VTCode n 0).card : Rat)) := by
    exact_mod_cast h_nat
  have hn1_pos : (0 : Rat) < ((n - 1 : Nat) : Rat) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have h_id : 1 + (2 : Rat) / ((n - 1 : Nat) : Rat) =
      ((n + 1 : Nat) : Rat) / ((n - 1 : Nat) : Rat) := by
    have h_ne : ((n - 1 : Nat) : Rat) ≠ 0 := ne_of_gt hn1_pos
    have h_add : ((n - 1 : Nat) : Rat) + 2 = ((n + 1 : Nat) : Rat) := by
      have h_nat_eq : (n - 1) + 2 = n + 1 := by omega
      exact_mod_cast h_nat_eq
    field_simp [h_ne]
    linarith
  rw [h_id, div_mul_eq_mul_div, le_div_iff₀ hn1_pos]
  linarith

/-- **Power-Parameterized Quantitative `VT_0(n)` Rate (`∀ n k, 1 ≤ k → k^5 ≤ n`, `C0 = 3`):**
Combines the pure fourth-central-moment Chebyshev rate (`7 ≤ k`), the unconditional
`n ≤ 9` shield (`RootDualN9`), and `quantitative_vt0_linear_kk_rate` (`10 ≤ n, k ≤ 6`). -/
theorem quantitative_vt0_power_rate (n k : Nat) (hk : 1 ≤ k) (hkn : k ^ 5 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (1 + (quantitativeRateC0 : Rat) / (k : Rat)) * ((Finset.VTCode n 0).card : Rat) := by
  by_cases hk7 : 7 ≤ k
  · simpa [quantitativeRateC0] using chebyshev_fourth_moment_power_rate hk7 hkn C hC
  · by_cases hn9 : n ≤ 9
    · have h_opt : (C.card : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := by
        exact_mod_cast absolute_optimality_up_to_9 hn9 C hC
      have hk_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
      have h_vt_nn : (0 : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := Nat.cast_nonneg _
      have h_ge1 : (1 : Rat) ≤ 1 + (quantitativeRateC0 : Rat) / (k : Rat) := by
        have h_nn : (0 : Rat) ≤ (quantitativeRateC0 : Rat) / (k : Rat) := by
          dsimp [quantitativeRateC0]; positivity
        linarith
      exact le_trans h_opt (by simpa [one_mul] using mul_le_mul_of_nonneg_right h_ge1 h_vt_nn)
    · have hn2 : 2 ≤ n := by omega
      have h_kk := quantitative_vt0_linear_kk_rate hn2 C hC
      have hk_le6 : (k : Rat) ≤ 6 := by
        have : k ≤ 6 := by omega
        exact_mod_cast this
      have hk_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
      have hn1_ge9 : (9 : Rat) ≤ ((n - 1 : Nat) : Rat) := by
        have : 9 ≤ n - 1 := by omega
        exact_mod_cast this
      have hn1_pos : (0 : Rat) < ((n - 1 : Nat) : Rat) := by linarith
      have h_frac : (2 : Rat) / ((n - 1 : Nat) : Rat) ≤ (quantitativeRateC0 : Rat) / (k : Rat) := by
        dsimp [quantitativeRateC0]
        rw [div_le_div_iff₀ hn1_pos hk_pos]
        linarith
      have h_vt_nn : (0 : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := Nat.cast_nonneg _
      exact le_trans h_kk (mul_le_mul_of_nonneg_right (by linarith) h_vt_nn)

/-- **Crown Explicit Non-Asymptotic All-`n` (`1 ≤ n`) Quantitative `n^{-1/5}` Rate (`C0 = 3`):**
For every block length `1 ≤ n` and every binary single-deletion-correcting code `C`,
`|C| ≤ (1 + 3 / fifthRootFloor n) * |VT_0(n)|` with **zero existential `N`**. -/
theorem quantitative_vt0_asymptotic_rate {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (1 + (quantitativeRateC0 : Rat) / (fifthRootFloor n : Rat)) *
        ((Finset.VTCode n 0).card : Rat) :=
  quantitative_vt0_power_rate n (fifthRootFloor n)
    (one_le_fifthRootFloor hn) (fifthRootFloor_pow_le n) C hC

/-- **Bonus Unit-Constant (`C0 = 1`) All-`n` Fifth-Root Rate via Linear KK Envelope (`1 ≤ n`):**
Since `n ≤ 9` satisfies `|C| ≤ |VT_0(n)|` and `10 ≤ n` satisfies
`2 * fifthRootFloor n ≤ n - 1` (`2 * k ≤ k^5 - 1 ≤ n - 1` for `2 ≤ k`, and `2 ≤ 9 ≤ n - 1`
for `k = 1`), the constant `C0` sharpens all the way down to `1` across all `1 ≤ n`! -/
theorem quantitative_vt0_unit_fifth_root_rate {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      (1 + (1 : Rat) / (fifthRootFloor n : Rat)) * ((Finset.VTCode n 0).card : Rat) := by
  by_cases hn9 : n ≤ 9
  · have h_opt : (C.card : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := by
      exact_mod_cast absolute_optimality_up_to_9 hn9 C hC
    have hk_pos : (0 : Rat) < (fifthRootFloor n : Rat) := by
      exact_mod_cast one_le_fifthRootFloor hn
    have h_vt_nn : (0 : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := Nat.cast_nonneg _
    have h_ge1 : (1 : Rat) ≤ 1 + (1 : Rat) / (fifthRootFloor n : Rat) := by
      have h_nn : (0 : Rat) ≤ (1 : Rat) / (fifthRootFloor n : Rat) := by positivity
      linarith
    exact le_trans h_opt (by simpa [one_mul] using mul_le_mul_of_nonneg_right h_ge1 h_vt_nn)
  · have hn2 : 2 ≤ n := by omega
    have h_kk := quantitative_vt0_linear_kk_rate hn2 C hC
    set k := fifthRootFloor n
    have hk1 : 1 ≤ k := one_le_fifthRootFloor hn
    have hk5 : k ^ 5 ≤ n := fifthRootFloor_pow_le n
    have h_2k_le : 2 * k ≤ n - 1 := by
      by_cases hk_eq1 : k = 1
      · omega
      · obtain ⟨t, ht⟩ : ∃ t : Nat, k = 2 + t := ⟨k - 2, by omega⟩
        have h_pow_ge : 2 * k + 1 ≤ k ^ 5 := by
          rw [ht]
          suffices h_int : ((2 * (2 + t) + 1 : Nat) : Int) ≤ (((2 + t) ^ 5 : Nat) : Int) by
            exact_mod_cast h_int
          have ht0 : (0 : Int) ≤ (t : Int) := Nat.cast_nonneg t
          have h_diff :
              (((2 + t) ^ 5 : Nat) : Int) - ((2 * (2 + t) + 1 : Nat) : Int) =
                (t : Int) ^ 5 + 10 * (t : Int) ^ 4 + 40 * (t : Int) ^ 3 +
                  80 * (t : Int) ^ 2 + 78 * (t : Int) + 27 := by
            push_cast; ring
          have hp : (0 : Int) ≤
              (t : Int) ^ 5 + 10 * (t : Int) ^ 4 + 40 * (t : Int) ^ 3 +
                80 * (t : Int) ^ 2 + 78 * (t : Int) + 27 := by positivity
          linarith
        omega
    have hk_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast hk1
    have hn1_pos : (0 : Rat) < ((n - 1 : Nat) : Rat) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    have h_2k_q : 2 * (k : Rat) ≤ ((n - 1 : Nat) : Rat) := by
      have hc : ((2 * k : Nat) : Rat) ≤ ((n - 1 : Nat) : Rat) := by exact_mod_cast h_2k_le
      simpa [Nat.cast_mul] using hc
    have h_frac : (2 : Rat) / ((n - 1 : Nat) : Rat) ≤ (1 : Rat) / (k : Rat) := by
      rw [div_le_div_iff₀ hn1_pos hk_pos]
      linarith
    have h_vt_nn : (0 : Rat) ≤ ((Finset.VTCode n 0).card : Rat) := Nat.cast_nonneg _
    exact le_trans h_kk (mul_le_mul_of_nonneg_right (by linarith) h_vt_nn)
