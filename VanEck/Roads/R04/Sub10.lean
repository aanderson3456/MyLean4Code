import Roads.Road04_SpectralMirskyNewman

/-!
# Sub-Road 04.10 — Finite-Field `ZMod p` Algebraic-Number-Free Mirsky–Newman Sieve

Applies `isVanEckFrom_sum_return_chain_diff_eq` directly to `M = ZMod p` (`h m = ω ^ m`, `ω ^ d = 1`
of order `d ∣ p - 1`), proving `ℂ`/`ℝ`-free mod-`d` sieves and `2`-free mod-3/4/6/12 balances.
-/

namespace R04Sub10

/-- Computable `ZMod p` generating sum of the windowed gap fiber `fromGapFiber g A N k`. -/
def zmodGapPoly (p : ℕ) (g : ℕ → ℕ) (A N k : ℕ) (ω : ZMod p) : ZMod p :=
  ∑ m ∈ fromGapFiber g A N k, ω ^ m

/-- Computable `ZMod p` generating sum of the modular gap fiber `fromModGapFiber g A N d r`. -/
def zmodModGapPoly (p : ℕ) (g : ℕ → ℕ) (A N d r : ℕ) (ω : ZMod p) : ZMod p :=
  ∑ m ∈ fromModGapFiber g A N d r, ω ^ m

/-- Computable `ZMod p` windowed boundary sum (frontier minus window births minus pre-anchors). -/
def zmodBoundaryRHS (p : ℕ) (g : ℕ → ℕ) (A N : ℕ) (ω : ZMod p) : ZMod p :=
  (∑ q ∈ fromLastIdx g A N, ω ^ q) - (∑ m ∈ fromZeroIdx g A N, ω ^ m) -
    ∑ q ∈ fromPreAnchorIdx g A N, ω ^ q

/-- Algebraic link factorization in `ZMod p` for `ω ^ d = 1` (`1 ≤ d`, `k ≤ m`), without `ℂ`. -/
lemma zmod_pow_diff_eq_sub_mod_mul (p : ℕ) (ω : ZMod p) {m k d : ℕ} (hd : 1 ≤ d)
    (hω : ω ^ d = 1) (hle : k ≤ m) :
    (1 - ω ^ (d - k % d)) * ω ^ m = ω ^ m - ω ^ (m - k) := by {
  have hr_lt : k % d < d := Nat.mod_lt k (by { omega })
  have hω_k : ω ^ k = ω ^ (k % d) := by {
    conv_lhs => rw [(Nat.div_add_mod k d).symm]
    rw [pow_add, pow_mul, hω, one_pow, one_mul]
  }
  have hm_split : ω ^ m = ω ^ (m - k) * ω ^ (k % d) := by {
    conv_lhs => rw [(Nat.sub_add_cancel hle).symm]
    rw [pow_add, hω_k]
  }
  have hω_cancel : ω ^ (d - k % d) * ω ^ (k % d) = 1 := by {
    rw [← pow_add, Nat.sub_add_cancel (by { omega }), hω]
  }
  calc (1 - ω ^ (d - k % d)) * ω ^ m
    _ = (1 - ω ^ (d - k % d)) * (ω ^ (m - k) * ω ^ (k % d)) := by { rw [hm_split] }
    _ = ω ^ (m - k) * ω ^ (k % d) - ω ^ (m - k) * (ω ^ (d - k % d) * ω ^ (k % d)) := by { ring }
    _ = ω ^ m - ω ^ (m - k) := by { rw [hω_cancel, mul_one, ← hm_split] }
}

/-- **Windowed Aperiodic `ZMod p` Mirsky–Newman Identity**: applying
`isVanEckFrom_sum_return_chain_diff_eq` directly to `M = ZMod p` (`h m = ω ^ m`, `ω ^ d = 1`). -/
theorem isVanEckFrom_zmod_aperiodic_mirsky_newman (p : ℕ) (g : ℕ → ℕ) (M_0 A N d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hd : 1 ≤ d) (ω : ZMod p) (hω : ω ^ d = 1) :
    ∑ k ∈ Finset.Icc 1 N, (1 - ω ^ (d - k % d)) * zmodGapPoly p g A N k ω =
      zmodBoundaryRHS p g A N ω := by {
  unfold zmodGapPoly zmodBoundaryRHS
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun m => ω ^ m),
    sum_chain_diff_eq_sum_fromPosIdx g A N (fun m => ω ^ m),
    fromPosIdx_eq_biUnion_fromGapFiber g M_0 A N h_rec hA,
    Finset.sum_biUnion (fromGapFiber_pairwiseDisjoint g A N (Finset.Icc 1 N : Set ℕ))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp hmf.1
  rw [hmf.2]
  exact zmod_pow_diff_eq_sub_mod_mul p ω hd hω
    (hmf.2 ▸ isVanEckFrom_succ_le g M_0 m h_rec (by { omega }))
}

/-- **General Finite-Field `ZMod p` Modular Mirsky–Newman Sieve**: for `ω : ZMod p` with
`ω ^ d = 1` (`1 ≤ d`, e.g. of multiplicative order `d ∣ p - 1`), all gaps divisible by `d`
annihilate in `ZMod p` and the return-forest sum collapses to the `d - 1` nonzero classes. -/
theorem isVanEckFrom_zmod_mirsky_newman_sieve (p : ℕ) (g : ℕ → ℕ) (M_0 A N d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hd : 1 ≤ d) (ω : ZMod p) (hω : ω ^ d = 1) :
    ∑ r ∈ Finset.Ico 1 d, (1 - ω ^ (d - r)) * zmodModGapPoly p g A N d r ω =
      zmodBoundaryRHS p g A N ω := by {
  unfold zmodModGapPoly zmodBoundaryRHS
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun m => ω ^ m),
    sum_chain_diff_eq_sum_fromPosIdx g A N (fun m => ω ^ m),
    fromPosIdx_eq_biUnion_fromModGapFiber g A N d hd,
    Finset.sum_biUnion (fromModGapFiber_pairwiseDisjoint g A N d (Finset.range d : Set ℕ))]
  have h_split : Finset.range d = insert 0 (Finset.Ico 1 d) := by {
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  }
  rw [h_split, Finset.sum_insert (by { simp })]
  have h_zero : ∑ m ∈ fromModGapFiber g A N d 0, (ω ^ m - ω ^ (m - g (m + 1))) = 0 := by {
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    rw [← zmod_pow_diff_eq_sub_mod_mul p ω hd hω hle, hmf.2, Nat.sub_zero, hω, sub_self, zero_mul]
  }
  rw [h_zero, zero_add]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
  rw [← zmod_pow_diff_eq_sub_mod_mul p ω hd hω (isVanEckFrom_succ_le g M_0 m h_rec (by { omega })),
    hmf.2]
}

/-- **Periodic `ZMod p` Mirsky–Newman Vanishing**: on `[A + P, A + 2 * P)` for a `P`-periodic tail,
both `zmodBoundaryRHS` and the modular `ZMod p` sieve vanish whenever `d ∣ P` and `ω ^ d = 1`. -/
theorem periodic_window_zmod_mirsky_newman_vanishing (p : ℕ) (g : ℕ → ℕ) (M_0 A P d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hd : 1 ≤ d) (hdvd : d ∣ P)
    (h_per : ∀ t, g (A + t) = g (A + P + t)) (ω : ZMod p) (hω : ω ^ d = 1) :
    zmodBoundaryRHS p g (A + P) (A + 2 * P) ω = 0 ∧
      ∑ r ∈ Finset.Ico 1 d, (1 - ω ^ (d - r)) *
          zmodModGapPoly p g (A + P) (A + 2 * P) d r ω = 0 := by {
  have hRHS : zmodBoundaryRHS p g (A + P) (A + 2 * P) ω = 0 := by {
    unfold zmodBoundaryRHS
    rw [periodic_window_fromZeroIdx_empty g M_0 A P h_rec hA h_per, Finset.sum_empty, sub_zero,
      periodic_sum_lastIdx_eq_shift_preAnchor g A P h_per (fun q => ω ^ q)]
    have hωP : ω ^ P = 1 := by {
      rcases hdvd with ⟨c, rfl⟩
      rw [pow_mul, hω, one_pow]
    }
    rw [Finset.sum_congr rfl (s₂ := fromPreAnchorIdx g (A + P) (A + 2 * P)) (g := fun q => ω ^ q)
      (fun q _ => by { rw [pow_add, hωP, mul_one] }), sub_self]
  }
  refine ⟨hRHS, ?_⟩
  rw [isVanEckFrom_zmod_mirsky_newman_sieve p g M_0 (A + P) (A + 2 * P) d h_rec (by { omega })
    hd ω hω, hRHS]
}

/-- Finite-check criterion for exact multiplicative order `d` (`IsPrimitiveRoot ω d`) in `ZMod p`,
ensuring every nonzero class `r ∈ [1, d)` carries a nonzero weight `1 - ω ^ (d - r)`. -/
lemma isPrimitiveRoot_zmod_of_pow_and_ico (p d : ℕ) (ω : ZMod p) (hd : 1 ≤ d)
    (hpow : ω ^ d = 1) (hne : ∀ r ∈ Finset.Ico 1 d, ω ^ r ≠ 1) :
    IsPrimitiveRoot ω d ∧ ∀ r ∈ Finset.Ico 1 d, 1 - ω ^ (d - r) ≠ 0 := by {
  have hprim : IsPrimitiveRoot ω d := by {
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hpow, fun l hl => Nat.dvd_of_mod_eq_zero (by_contra fun hmod => ?_)⟩
    have hr_mem : l % d ∈ Finset.Ico 1 d :=
      Finset.mem_Ico.mpr ⟨by { omega }, Nat.mod_lt l (by { omega })⟩
    have h1 : ω ^ l = ω ^ (l % d) := by {
      conv_lhs => rw [(Nat.div_add_mod l d).symm]
      rw [pow_add, pow_mul, hpow, one_pow, one_mul]
    }
    exact hne (l % d) hr_mem (h1.symm.trans hl)
  }
  refine ⟨hprim, fun r hr hzero => ?_⟩
  have hri := Finset.mem_Ico.mp hr
  exact hne (d - r) (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩) (sub_eq_zero.mp hzero).symm
}

/-- **Universal `2`-Free Missing-`2` Modular Gap Floor (`d + 2 ≤ g (m + 1)`)**: for `d ≥ 3` on a
`2`-free window `[A, N)`, class `2 mod d` has only gaps `≥ d + 2` and vanishes if gaps `< d + 2`. -/
lemma fromModGapFiber_two_of_two_free (p : ℕ) (g : ℕ → ℕ) (A N d : ℕ) (hd : 3 ≤ d)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (ω : ZMod p) :
    fromModGapFiber g A N d 2 =
        (Finset.Ico A N).filter (fun m => d + 2 ≤ g (m + 1) ∧ g (m + 1) % d = 2) ∧
      ((∀ m ∈ Finset.Ico A N, g (m + 1) < d + 2) → zmodModGapPoly p g A N d 2 ω = 0) := by {
  have h_fib : fromModGapFiber g A N d 2 =
      (Finset.Ico A N).filter (fun m => d + 2 ≤ g (m + 1) ∧ g (m + 1) % d = 2) := by {
    ext m
    simp only [fromModGapFiber, fromPosIdx, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm_ico, _⟩, hmod⟩
      have hdiv := (Nat.div_add_mod (g (m + 1)) d).symm
      rw [hmod] at hdiv
      cases hq : g (m + 1) / d with
      | zero =>
        rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv
        exact False.elim (h_no2 m hm_ico hdiv)
      | succ q =>
        rw [hq] at hdiv
        have h_mul : d ≤ d * (q + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos q)
        exact ⟨hm_ico, hdiv.symm ▸ Nat.add_le_add_right h_mul 2, hmod⟩
    · rintro ⟨hm_ico, hge, hmod⟩
      exact ⟨⟨hm_ico, by { omega }⟩, hmod⟩
  }
  refine ⟨h_fib, fun h_lt => ?_⟩
  unfold zmodModGapPoly
  rw [h_fib]
  refine Finset.sum_eq_zero (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hlt_m := h_lt m hmf.1
  omega
}

/-- **`2`-Free Mod-3 Balance in `ZMod 7` (`ω = 2`, order `3 ∣ 7 - 1`)**: multiples of `3` vanish,
`2 mod 3` gaps satisfy `5 ≤ g (m + 1)`, and `4 * F_{3,1} + 6 * F_{3,2} = RHS` in `ZMod 7`. -/
theorem two_free_zmod7_mod3_balance (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    IsPrimitiveRoot (2 : ZMod 7) 3 ∧
      fromModGapFiber g A N 3 2 =
        (Finset.Ico A N).filter (fun m => 5 ≤ g (m + 1) ∧ g (m + 1) % 3 = 2) ∧
      4 * zmodModGapPoly 7 g A N 3 1 2 + 6 * zmodModGapPoly 7 g A N 3 2 2 =
        zmodBoundaryRHS 7 g A N 2 := by {
  have hprim := (isPrimitiveRoot_zmod_of_pow_and_ico 7 3 2 (by { omega }) (by { decide })
    (by { decide })).1
  have hsieve := isVanEckFrom_zmod_mirsky_newman_sieve 7 g M_0 A N 3 h_rec hA (by { omega }) 2
    (by { decide })
  rw [(by { decide } : Finset.Ico 1 3 = insert 1 {2}), Finset.sum_insert (by { decide }),
    Finset.sum_singleton, (by { decide } : (1 - (2 : ZMod 7) ^ (3 - 1)) = 4),
    (by { decide } : (1 - (2 : ZMod 7) ^ (3 - 2)) = 6)] at hsieve
  exact ⟨hprim, (fromModGapFiber_two_of_two_free 7 g A N 3 (by { omega }) h_no2 2).1, hsieve⟩
}

/-- **`2`-Free Mod-4 Balance in `ZMod 5` (`ω = 2`, order `4 ∣ 5 - 1`)**: multiples of `4` vanish,
`2 mod 4` gaps satisfy `6 ≤ g (m + 1)`, and `3 * F_{4,1} + 2 * F_{4,2} + 4 * F_{4,3} = RHS`. -/
theorem two_free_zmod5_mod4_balance (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    IsPrimitiveRoot (2 : ZMod 5) 4 ∧
      fromModGapFiber g A N 4 2 =
        (Finset.Ico A N).filter (fun m => 6 ≤ g (m + 1) ∧ g (m + 1) % 4 = 2) ∧
      3 * zmodModGapPoly 5 g A N 4 1 2 + 2 * zmodModGapPoly 5 g A N 4 2 2 +
          4 * zmodModGapPoly 5 g A N 4 3 2 =
        zmodBoundaryRHS 5 g A N 2 := by {
  have hprim := (isPrimitiveRoot_zmod_of_pow_and_ico 5 4 2 (by { omega }) (by { decide })
    (by { decide })).1
  have hsieve := isVanEckFrom_zmod_mirsky_newman_sieve 5 g M_0 A N 4 h_rec hA (by { omega }) 2
    (by { decide })
  rw [(by { decide } : Finset.Ico 1 4 = insert 1 (insert 2 {3})),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }), Finset.sum_singleton,
    (by { decide } : (1 - (2 : ZMod 5) ^ (4 - 1)) = 3),
    (by { decide } : (1 - (2 : ZMod 5) ^ (4 - 2)) = 2),
    (by { decide } : (1 - (2 : ZMod 5) ^ (4 - 3)) = 4), ← add_assoc] at hsieve
  exact ⟨hprim, (fromModGapFiber_two_of_two_free 5 g A N 4 (by { omega }) h_no2 2).1, hsieve⟩
}

/-- **`2`-Free Mod-6 Balance in `ZMod 7` (`ω = 3`, order `6 ∣ 7 - 1`)**: multiples of `6` vanish,
`2 mod 6` gaps satisfy `8 ≤ g (m + 1)`, and nonzero classes carry weights `3, 4, 2, 6, 5`. -/
theorem two_free_zmod7_mod6_balance (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    IsPrimitiveRoot (3 : ZMod 7) 6 ∧
      fromModGapFiber g A N 6 2 =
        (Finset.Ico A N).filter (fun m => 8 ≤ g (m + 1) ∧ g (m + 1) % 6 = 2) ∧
      3 * zmodModGapPoly 7 g A N 6 1 3 + 4 * zmodModGapPoly 7 g A N 6 2 3 +
          2 * zmodModGapPoly 7 g A N 6 3 3 + 6 * zmodModGapPoly 7 g A N 6 4 3 +
          5 * zmodModGapPoly 7 g A N 6 5 3 =
        zmodBoundaryRHS 7 g A N 3 := by {
  have hprim := (isPrimitiveRoot_zmod_of_pow_and_ico 7 6 3 (by { omega }) (by { decide })
    (by { decide })).1
  have hsieve := isVanEckFrom_zmod_mirsky_newman_sieve 7 g M_0 A N 6 h_rec hA (by { omega }) 3
    (by { decide })
  rw [(by { decide } : Finset.Ico 1 6 = insert 1 (insert 2 (insert 3 (insert 4 {5})))),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }), Finset.sum_singleton,
    (by { decide } : (1 - (3 : ZMod 7) ^ (6 - 1)) = 3),
    (by { decide } : (1 - (3 : ZMod 7) ^ (6 - 2)) = 4),
    (by { decide } : (1 - (3 : ZMod 7) ^ (6 - 3)) = 2),
    (by { decide } : (1 - (3 : ZMod 7) ^ (6 - 4)) = 6),
    (by { decide } : (1 - (3 : ZMod 7) ^ (6 - 5)) = 5)] at hsieve
  have hassoc : ∀ a b c d e : ZMod 7, a + (b + (c + (d + e))) = a + b + c + d + e :=
    fun _ _ _ _ _ => by { ring }
  rw [hassoc] at hsieve
  exact ⟨hprim, (fromModGapFiber_two_of_two_free 7 g A N 6 (by { omega }) h_no2 3).1, hsieve⟩
}

/-- **`2`-Free Mod-12 Balance in `ZMod 13` (`ω = 2`, order `12 ∣ 13 - 1`)**: multiples of `12`
vanish, `2 mod 12` gaps (weight `4`) satisfy `14 ≤ g (m + 1)`, and gaps `< 14` kill `2 mod 12`. -/
theorem two_free_zmod13_mod12_balance (g : ℕ → ℕ) (M_0 A N : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    IsPrimitiveRoot (2 : ZMod 13) 12 ∧
      fromModGapFiber g A N 12 2 =
        (Finset.Ico A N).filter (fun m => 14 ≤ g (m + 1) ∧ g (m + 1) % 12 = 2) ∧
      4 * zmodModGapPoly 13 g A N 12 2 2 +
          ∑ r ∈ (Finset.Ico 1 12).erase 2,
            (1 - (2 : ZMod 13) ^ (12 - r)) * zmodModGapPoly 13 g A N 12 r 2 =
        zmodBoundaryRHS 13 g A N 2 ∧
      ((∀ m ∈ Finset.Ico A N, g (m + 1) < 14) →
        ∑ r ∈ (Finset.Ico 1 12).erase 2,
            (1 - (2 : ZMod 13) ^ (12 - r)) * zmodModGapPoly 13 g A N 12 r 2 =
          zmodBoundaryRHS 13 g A N 2) := by {
  have hprim := (isPrimitiveRoot_zmod_of_pow_and_ico 13 12 2 (by { omega }) (by { decide })
    (by { decide })).1
  have htwo := fromModGapFiber_two_of_two_free 13 g A N 12 (by { omega }) h_no2 2
  have hsieve := isVanEckFrom_zmod_mirsky_newman_sieve 13 g M_0 A N 12 h_rec hA (by { omega }) 2
    (by { decide })
  rw [← Finset.add_sum_erase (Finset.Ico 1 12) _ (by { decide } : (2 : ℕ) ∈ Finset.Ico 1 12),
    (by { decide } : (1 - (2 : ZMod 13) ^ (12 - 2)) = 4)] at hsieve
  refine ⟨hprim, htwo.1, hsieve, fun hlt => ?_⟩
  rw [htwo.2 hlt, mul_zero, zero_add] at hsieve
  exact hsieve
}

end R04Sub10
