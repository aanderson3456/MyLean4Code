import Roads.Road04_SpectralMirskyNewman
import Roads.Road05_ForbiddenSetsAndPalettes

/-!
# Sub-Road 04.02 — Mod-`8` Octagonal Spectral Sieve (`z^4 = -1`) & Joint `2`-Free / Pisano-`8`

Specializes `isVanEckFrom_cyclotomic_mod_identity` to `M = 8` at primitive `8`th roots (`z^4 = -1`,
instantiated at `octagonalZeta = (1 + i) / √2`): `8 ∣ d` vanishes, `r = 4` carries weight `2`,
`2`-freeness restricts `r = 2` to `d ≥ 10`, and `FibonacciSet` annihilates `r = 4, 6` while lifting
`2`-free `r = 2` gaps to `d ≥ 34` (`F_9 = 34`).
-/

namespace R04Sub02

/-- Canonical primitive `8`th root of unity `(1 + i) / √2 = exp(πi / 4)` in `ℂ`. -/
noncomputable def octagonalZeta : ℂ :=
  (1 + Complex.I) / (Real.sqrt 2 : ℂ)

/-- Primitive `8`th roots of unity in `ℂ` are characterized by `z ^ 4 = -1`. -/
theorem isPrimitiveRoot_eight_iff (z : ℂ) : IsPrimitiveRoot z 8 ↔ z ^ 4 = -1 := by {
  constructor
  · intro hprim
    have h4_ne : z ^ 4 ≠ 1 := fun h4 => absurd (hprim.dvd_of_pow_eq_one 4 h4) (by { decide })
    have h_fac : (z ^ 4 - 1) * (z ^ 4 + 1) = 0 := by { linear_combination hprim.pow_eq_one }
    rcases mul_eq_zero.mp h_fac with hsub | hadd
    · exact False.elim (h4_ne (sub_eq_zero.mp hsub))
    · exact eq_neg_of_add_eq_zero_left hadd
  · intro hz4
    have hz8 : z ^ 8 = 1 := by { linear_combination (z ^ 4 - 1) * hz4 }
    refine (IsPrimitiveRoot.iff_def z 8).mpr ⟨hz8, fun l hl => ?_⟩
    by_contra hndvd
    have hmod_ne : l % 8 ≠ 0 := fun hm0 => hndvd (Nat.dvd_of_mod_eq_zero hm0)
    have h_tbl : ∀ r ∈ Finset.Ico 1 8,
        ∃ c ∈ Finset.Icc 1 4, ∃ u ∈ Finset.range 4, r * c = 4 * (2 * u + 1) := by { decide }
    rcases h_tbl (l % 8) (Finset.mem_Ico.mpr ⟨by { omega }, Nat.mod_lt l (by { omega })⟩) with
      ⟨c, _, u, _, hrc⟩
    have hzr : z ^ (l % 8) = 1 := (pow_mod_eq_of_pow_eq_one z 8 l hz8).trans hl
    have h1 : z ^ ((l % 8) * c) = 1 := by { rw [pow_mul, hzr, one_pow] }
    have h2 : z ^ (4 * (2 * u + 1)) = -1 := by {
      rw [pow_mul, hz4, pow_add, pow_mul]
      norm_num
    }
    rw [hrc, h2] at h1
    norm_num at h1
}

/-- `octagonalZeta` squares to `Complex.I`, satisfies `z^4 = -1`, and is a primitive `8`th root. -/
theorem octagonalZeta_spec :
    octagonalZeta ^ 2 = Complex.I ∧ octagonalZeta ^ 4 = -1 ∧
      IsPrimitiveRoot octagonalZeta 8 ∧ ‖octagonalZeta‖ = 1 := by {
  have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by {
    exact_mod_cast Real.sq_sqrt (by { norm_num } : (0 : ℝ) ≤ 2)
  }
  have hz2 : octagonalZeta ^ 2 = Complex.I := by {
    unfold octagonalZeta
    rw [div_pow, hsq2]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  }
  have hz4 : octagonalZeta ^ 4 = -1 := by {
    calc octagonalZeta ^ 4 = (octagonalZeta ^ 2) ^ 2 := by { ring }
      _ = -1 := by { rw [hz2, Complex.I_sq] }
  }
  have hprim : IsPrimitiveRoot octagonalZeta 8 :=
    (isPrimitiveRoot_eight_iff octagonalZeta).mpr hz4
  exact ⟨hz2, hz4, hprim, hprim.norm'_eq_one (by { omega })⟩
}

/-- Weights at `z ^ 4 = -1`: `8 ∣ d` vanishes identically and `d % 8 = 4` has real weight `2`. -/
lemma octagonal_mod_eight_weights (g : ℕ → ℕ) (A N : ℕ) (z : ℂ) (hz4 : z ^ 4 = -1) :
    (z ^ 8 = 1 ∧ ‖z‖ = 1) ∧
      (∀ d, 8 ∣ d → 1 - z⁻¹ ^ d = 0 ∧ (1 - z⁻¹ ^ d) * fromGapPoly g A N d z = 0) ∧
      (∀ d, d % 8 = 4 → 1 - z⁻¹ ^ d = 2) := by {
  have hprim : IsPrimitiveRoot z 8 := (isPrimitiveRoot_eight_iff z).mpr hz4
  have hz8 : z ^ 8 = 1 := hprim.pow_eq_one
  refine ⟨⟨hz8, hprim.norm'_eq_one (by { omega })⟩, ?_, ?_⟩
  · intro d hd
    have hd0 : d % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hinv : z⁻¹ ^ d = 1 := by {
      rw [inv_pow_eq_of_pow_eq_one (by { omega }) hz8 (by { omega }) hd0, if_pos rfl]
    }
    have hsub : 1 - z⁻¹ ^ d = 0 := by { rw [hinv, sub_self] }
    refine ⟨hsub, ?_⟩
    rw [hsub, zero_mul]
  · intro d hd4
    rw [inv_pow_eq_of_pow_eq_one (by { omega }) hz8 (by { omega }) hd4, if_neg (by { omega })]
    change 1 - z ^ 4 = 2
    rw [hz4]
    norm_num
}

/-- **Mod-`8` Octagonal Spectral Sieve (`z ^ 4 = -1`)**: gaps divisible by `8` vanish, `r = 4`
carries real weight `2`, and `r = 1, 2, 3, 5, 6, 7` carry reduced cyclotomic weights `1 ± z^k`. -/
theorem isVanEckFrom_octagonal_mod_eight_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (z : ℂ) (hz4 : z ^ 4 = -1) :
    (1 + z ^ 3) * fromModGapPoly g A N 8 1 z + (1 + z ^ 2) * fromModGapPoly g A N 8 2 z +
        (1 + z) * fromModGapPoly g A N 8 3 z + 2 * fromModGapPoly g A N 8 4 z +
        (1 - z ^ 3) * fromModGapPoly g A N 8 5 z + (1 - z ^ 2) * fromModGapPoly g A N 8 6 z +
        (1 - z) * fromModGapPoly g A N 8 7 z =
      fromSpectralRHS g A N z := by {
  have hz8 : z ^ 8 = 1 := (octagonal_mod_eight_weights g A N z hz4).1.1
  have h_cyc := isVanEckFrom_cyclotomic_mod_identity g M_0 A N 8 h_rec hA (by { omega }) z hz8
  have h_ico : Finset.Ico 1 8 =
      insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (insert 6 {7}))))) := by { decide }
  rw [h_ico, Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_singleton] at h_cyc
  change (1 - z ^ 7) * fromModGapPoly g A N 8 1 z +
      ((1 - z ^ 6) * fromModGapPoly g A N 8 2 z + ((1 - z ^ 5) * fromModGapPoly g A N 8 3 z +
      ((1 - z ^ 4) * fromModGapPoly g A N 8 4 z + ((1 - z ^ 3) * fromModGapPoly g A N 8 5 z +
      ((1 - z ^ 2) * fromModGapPoly g A N 8 6 z + (1 - z ^ 1) * fromModGapPoly g A N 8 7 z))))) =
    fromSpectralRHS g A N z at h_cyc
  have hz7 : z ^ 7 = z ^ 4 * z ^ 3 := by { ring }
  have hz6 : z ^ 6 = z ^ 4 * z ^ 2 := by { ring }
  have hz5 : z ^ 5 = z ^ 4 * z := by { ring }
  rw [hz7, hz6, hz5, hz4] at h_cyc
  linear_combination h_cyc
}

/-- **Canonical `octagonalZeta` Gaussian-Even Sieve**: at `octagonalZeta = (1 + i) / √2`, classes
`r = 2, 4, 6` carry exact weights `1 + i`, `2`, `1 - i`, with norm bounded by `2 * #seenValues`. -/
theorem isVanEckFrom_octagonalZeta_identity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (1 + octagonalZeta ^ 3) * fromModGapPoly g A N 8 1 octagonalZeta +
        (1 + Complex.I) * fromModGapPoly g A N 8 2 octagonalZeta +
        (1 + octagonalZeta) * fromModGapPoly g A N 8 3 octagonalZeta +
        2 * fromModGapPoly g A N 8 4 octagonalZeta +
        (1 - octagonalZeta ^ 3) * fromModGapPoly g A N 8 5 octagonalZeta +
        (1 - Complex.I) * fromModGapPoly g A N 8 6 octagonalZeta +
        (1 - octagonalZeta) * fromModGapPoly g A N 8 7 octagonalZeta =
      fromSpectralRHS g A N octagonalZeta ∧
      ‖fromSpectralRHS g A N octagonalZeta‖ ≤ 2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  have hsp := octagonalZeta_spec
  have hid := isVanEckFrom_octagonal_mod_eight_identity g M_0 A N h_rec hA octagonalZeta hsp.2.1
  rw [hsp.1] at hid
  exact ⟨hid, fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA octagonalZeta
    (le_of_eq hsp.2.2.2)⟩
}

/-- **`2`-Free Mod-`8` Octagonal Missing-`2` Skew**: in a `2`-free window `[A, N)`, `r = 2` is
restricted to `10 ≤ g (m + 1)` and the octagonal sum has norm at most `2 * #seenValues`. -/
theorem two_free_octagonal_mod_eight_skew (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (z : ℂ) (hz4 : z ^ 4 = -1) :
    fromModGapFiber g A N 8 2 =
        (Finset.Ico A N).filter (fun m => 10 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2) ∧
      ‖(1 + z ^ 3) * fromModGapPoly g A N 8 1 z +
          (1 + z ^ 2) * (∑ m ∈ (Finset.Ico A N).filter
            (fun m => 10 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2), z ^ m) +
          (1 + z) * fromModGapPoly g A N 8 3 z + 2 * fromModGapPoly g A N 8 4 z +
          (1 - z ^ 3) * fromModGapPoly g A N 8 5 z + (1 - z ^ 2) * fromModGapPoly g A N 8 6 z +
          (1 - z) * fromModGapPoly g A N 8 7 z‖ ≤
        2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  have h_fib2 : fromModGapFiber g A N 8 2 =
      (Finset.Ico A N).filter (fun m => 10 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2) := by {
    ext m
    simp only [fromModGapFiber, fromPosIdx, Finset.mem_filter]
    constructor
    · intro hm
      have hne2 := h_no2 m hm.1.1
      have hpos := hm.1.2
      have hmod := hm.2
      exact ⟨hm.1.1, by { omega }, hm.2⟩
    · rintro ⟨hm_ico, hge10, hmod⟩
      exact ⟨⟨hm_ico, by { omega }⟩, hmod⟩
  }
  refine ⟨h_fib2, ?_⟩
  have h_p2 : ∑ m ∈ (Finset.Ico A N).filter (fun m => 10 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2),
      z ^ m = fromModGapPoly g A N 8 2 z := by { rw [fromModGapPoly, h_fib2] }
  rw [h_p2, isVanEckFrom_octagonal_mod_eight_identity g M_0 A N h_rec hA z hz4]
  exact fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA z
    (le_of_eq (octagonal_mod_eight_weights g A N z hz4).1.2)
}

/-- **Pisano-`8` (`FibonacciSet`) Octagonal Spectral Reduction**: on any `FibonacciSet` window
`[A, N)`, `r = 4, 6` vanish identically via Road 05's `mem_fibonacciSet_mod_eight_ne_four_six`. -/
theorem pisano_eight_fibonacci_spectral_reduction (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_fib : ∀ m ∈ Finset.Ico A N, g (m + 1) ∈ FibonacciSet) (z : ℂ) (hz4 : z ^ 4 = -1) :
    (fromModGapPoly g A N 8 4 z = 0 ∧ fromModGapPoly g A N 8 6 z = 0) ∧
      (1 + z ^ 3) * fromModGapPoly g A N 8 1 z + (1 + z ^ 2) * fromModGapPoly g A N 8 2 z +
          (1 + z) * fromModGapPoly g A N 8 3 z + (1 - z ^ 3) * fromModGapPoly g A N 8 5 z +
          (1 - z) * fromModGapPoly g A N 8 7 z =
        fromSpectralRHS g A N z := by {
  have hp4 : fromModGapPoly g A N 8 4 z = 0 := by {
    unfold fromModGapPoly
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    exact False.elim ((mem_fibonacciSet_mod_eight_ne_four_six
      (h_fib m (Finset.mem_filter.mp hmf.1).1)).1 hmf.2)
  }
  have hp6 : fromModGapPoly g A N 8 6 z = 0 := by {
    unfold fromModGapPoly
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    exact False.elim ((mem_fibonacciSet_mod_eight_ne_four_six
      (h_fib m (Finset.mem_filter.mp hmf.1).1)).2 hmf.2)
  }
  have hid := isVanEckFrom_octagonal_mod_eight_identity g M_0 A N h_rec hA z hz4
  rw [hp4, hp6] at hid
  exact ⟨⟨hp4, hp6⟩, by { linear_combination hid }⟩
}

/-- Smallest `2`-free Fibonacci number congruent to `2` modulo `8` is `F_9 = 34`. -/
lemma mem_fibonacciSet_two_free_mod_eight_two_ge_34 {x : ℕ}
    (hx : x ∈ FibonacciSet) (hne2 : x ≠ 2) (hmod : x % 8 = 2) : 34 ≤ x := by {
  rcases hx with ⟨k, rfl⟩
  by_cases hk9 : k < 9
  · by_cases hk3 : k = 3
    · subst hk3
      exact False.elim (hne2 rfl)
    · have h_lt9 : ∀ n ∈ (Finset.range 9).erase 3, Nat.fib n % 8 ≠ 2 := by { decide }
      exact False.elim (h_lt9 k (Finset.mem_erase.mpr ⟨hk3, Finset.mem_range.mpr hk9⟩) hmod)
  · have h34 : Nat.fib 9 = 34 := by { decide }
    rw [← h34]
    exact Nat.fib_mono (by { omega })
}

/-- **Joint `2`-Free & Pisano-`8` (`FibonacciSet`) Octagonal Reduction**: on a `2`-free
`FibonacciSet` window `[A, N)`, `r = 4, 6` vanish and `r = 2` jumps to `34 ≤ g (m + 1)`. -/
theorem joint_two_free_pisano_eight_octagonal_reduction (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2)
    (h_fib : ∀ m ∈ Finset.Ico A N, g (m + 1) ∈ FibonacciSet) (z : ℂ) (hz4 : z ^ 4 = -1) :
    fromModGapFiber g A N 8 2 =
        (Finset.Ico A N).filter (fun m => 34 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2) ∧
      ‖(1 + z ^ 3) * fromModGapPoly g A N 8 1 z +
          (1 + z ^ 2) * (∑ m ∈ (Finset.Ico A N).filter
            (fun m => 34 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2), z ^ m) +
          (1 + z) * fromModGapPoly g A N 8 3 z + (1 - z ^ 3) * fromModGapPoly g A N 8 5 z +
          (1 - z) * fromModGapPoly g A N 8 7 z‖ ≤
        2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  have h_fib2 : fromModGapFiber g A N 8 2 =
      (Finset.Ico A N).filter (fun m => 34 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2) := by {
    ext m
    simp only [fromModGapFiber, fromPosIdx, Finset.mem_filter]
    constructor
    · intro hm
      exact ⟨hm.1.1, mem_fibonacciSet_two_free_mod_eight_two_ge_34
        (h_fib m hm.1.1) (h_no2 m hm.1.1) hm.2, hm.2⟩
    · rintro ⟨hm_ico, hge34, hmod⟩
      exact ⟨⟨hm_ico, by { omega }⟩, hmod⟩
  }
  refine ⟨h_fib2, ?_⟩
  have h_p2 : ∑ m ∈ (Finset.Ico A N).filter (fun m => 34 ≤ g (m + 1) ∧ g (m + 1) % 8 = 2),
      z ^ m = fromModGapPoly g A N 8 2 z := by { rw [fromModGapPoly, h_fib2] }
  rw [h_p2, (pisano_eight_fibonacci_spectral_reduction g M_0 A N h_rec hA h_fib z hz4).2]
  exact fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA z
    (le_of_eq (octagonal_mod_eight_weights g A N z hz4).1.2)
}

/-- **Octagonal (`z ^ 4 = -1`) Missing-`2` (`d ≥ 10`) Excess Criterion for `InfiniteTwos`**:
violating `2 * #seenValues` on arbitrarily late windows `[A, N)` forces `InfiniteTwos`. -/
theorem infinite_twos_of_octagonal_mod_eight_excess
    (h_oct : ∀ K : ℕ, ∃ A N : ℕ, ∃ z : ℂ, K ≤ A ∧ z ^ 4 = -1 ∧
      2 * (((Finset.Ico A N).image vanEckNthTerm).card : ℝ) <
        ‖(1 + z ^ 3) * fromModGapPoly vanEckNthTerm A N 8 1 z +
          (1 + z ^ 2) * (∑ m ∈ (Finset.Ico A N).filter
            (fun m => 10 ≤ vanEckNthTerm (m + 1) ∧ vanEckNthTerm (m + 1) % 8 = 2), z ^ m) +
          (1 + z) * fromModGapPoly vanEckNthTerm A N 8 3 z +
          2 * fromModGapPoly vanEckNthTerm A N 8 4 z +
          (1 - z ^ 3) * fromModGapPoly vanEckNthTerm A N 8 5 z +
          (1 - z ^ 2) * fromModGapPoly vanEckNthTerm A N 8 6 z +
          (1 - z) * fromModGapPoly vanEckNthTerm A N 8 7 z‖) :
    InfiniteTwos := by {
  intro K
  rcases h_oct K with ⟨A, N, z, hKA, hz4, h_gt⟩
  by_contra h_none
  push Not at h_none
  have h_no2 : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) ≠ 2 := by {
    intro m hm
    have hmi := Finset.mem_Ico.mp hm
    exact h_none (m + 1) (by { omega })
  }
  have h_le := (two_free_octagonal_mod_eight_skew vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) h_no2 z hz4).2
  linarith
}

end R04Sub02
