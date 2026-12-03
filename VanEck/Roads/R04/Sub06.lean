import Roads.Road04_SpectralMirskyNewman

/-!
# Sub-Road 04.06 — High-Pass `(1 - z)^2` & `(1 + z)^2` Spectral Filter Energy Identities

Proves `(1 + z)` & `(1 - z)` spectral filter identities, exact discrete `L^2` Parseval averages
(`M ≥ N + 1`, so `M ≥ N + 2`) via adjacent collisions in `Last`, `Zero`, `Pre`, and `2`-free bounds.
-/

namespace R04Sub06

/-- Count of adjacent index pairs `(k, k + 1)` with `k ∈ S` and `k + 1 ∈ T`. -/
def adjPairs (S T : Finset ℕ) : ℕ := (S.filter (fun k => k + 1 ∈ T)).card

/-- Non-singleton frontier endpoints `L \ Z` (`fromBoundaryCoeff = +1`). -/
def fromActiveLast (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ := fromLastIdx g A N \ fromZeroIdx g A N

/-- Non-singleton chain-start endpoints `(Z \ L) ∪ P` (`fromBoundaryCoeff = -1`). -/
def fromActiveStart (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (fromZeroIdx g A N \ fromLastIdx g A N) ∪ fromPreAnchorIdx g A N

/-- Active non-singleton chain count `#Last - #(Last ∩ Zero)` on `[A, N)`. -/
def fromActiveRank (g : ℕ → ℕ) (A N : ℕ) : ℝ :=
  ((fromLastIdx g A N).card : ℝ) - ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ)

/-- Net signed adjacent boundary correlation `∑_{k < N} c(k) c(k + 1)` in `Last`, `Zero`, `Pre`. -/
def fromBoundaryAdjCorr (g : ℕ → ℕ) (A N : ℕ) : ℤ :=
  (adjPairs (fromActiveLast g A N) (fromActiveLast g A N) : ℤ) +
    (adjPairs (fromActiveStart g A N) (fromActiveStart g A N) : ℤ) -
    (adjPairs (fromActiveLast g A N) (fromActiveStart g A N) : ℤ) -
    (adjPairs (fromActiveStart g A N) (fromActiveLast g A N) : ℤ)

/-- Shifted coefficient sequence for multiplying a formal series by `1 + s * z`. -/
@[simp] def shiftComb (f : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => f 0
  | k + 1 => f (k + 1) + s * f k

/-- **Pointwise `(1 + z)` & `(1 - z)` Spectral Filter Identities**: `(1 + z)` kills `z = -1`,
while `(1 - z)` double-kills `z = 1` via `-(1 - z)^2 Q(z)` and amplifies `z = -1` energy by `4`. -/
theorem spectral_filter_pointwise_identities (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (1 + (-1 : ℂ)) * fromSpectralLHS g A N (-1) = 0 ∧
      (∀ z : ℂ, z ≠ 0 → (1 + z) * fromSpectralLHS g A N z = (1 + z) * fromSpectralRHS g A N z) ∧
      (∀ z : ℂ, (1 - z) * fromSpectralRHS g A N z = -(1 - z) ^ 2 * fromCutwidthPoly g A N z) ∧
      ‖(1 - (-1 : ℂ)) * fromSpectralLHS g A N (-1)‖ ^ 2 = 4 * ‖fromSpectralLHS g A N (-1)‖ ^ 2 ∧
      ‖(1 - (-1 : ℂ)) * fromSpectralLHS g A N (-1)‖ ^ 2 =
        16 * ‖fromModGapPoly g A N 2 1 (-1)‖ ^ 2 := by {
  refine ⟨by { norm_num }, fun z hz => ?_, fun z => ?_, ?_, ?_⟩
  · rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA z hz]
  · rw [← mul_sub_one_fromCutwidthPoly_eq_spectralRHS g M_0 A N h_rec hA z]
    ring
  · rw [norm_mul, (by { norm_num } : ‖(1 - (-1 : ℂ))‖ = 2)]
    ring
  · rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA (-1) (by { norm_num }),
      ← isVanEckFrom_parity_balance_neg_one g M_0 A N h_rec hA,
      (by { ring } : (1 - (-1 : ℂ)) * (2 * fromModGapPoly g A N 2 1 (-1)) =
        (4 : ℂ) * fromModGapPoly g A N 2 1 (-1)), norm_mul, (by { norm_num } : ‖(4 : ℂ)‖ = 4)]
    ring
}

/-- Parametric Discrete Parseval for `(1 + s * ζ^j)` (`f N = 0`, `s^2 = 1`, `N + 1 ≤ M`). -/
lemma shiftComb_parseval {N M : ℕ} {ζ : ℂ} (hNM : N + 1 ≤ M) (hζ : IsPrimitiveRoot ζ M)
    (f : ℕ → ℤ) (hfN : f N = 0) (s : ℤ) (hs : s ^ 2 = 1) :
    ∑ j ∈ Finset.range M,
        ‖(1 + (s : ℂ) * ζ ^ j) * ∑ k ∈ Finset.range N, (f k : ℂ) * (ζ ^ j) ^ k‖ ^ 2 =
      (M : ℝ) * (2 * ∑ k ∈ Finset.range N, ‖(f k : ℂ)‖ ^ 2 +
        2 * (s : ℝ) * ((∑ k ∈ Finset.range N, f k * f (k + 1) : ℤ) : ℝ)) := by {
  have hid : ∀ j ∈ Finset.range M, ‖(1 + (s : ℂ) * ζ ^ j) *
      ∑ k ∈ Finset.range N, (f k : ℂ) * (ζ ^ j) ^ k‖ ^ 2 =
        ‖∑ k ∈ Finset.range (N + 1), (shiftComb f s k : ℂ) * (ζ ^ j) ^ k‖ ^ 2 := fun j _ => by {
    congr 2
    symm
    rw [Finset.sum_range_succ', Finset.sum_congr rfl (g := fun k => (f (k + 1) : ℂ) *
      (ζ ^ j) ^ (k + 1) + ((s : ℂ) * ζ ^ j) * ((f k : ℂ) * (ζ ^ j) ^ k)) (fun _ _ => by {
      simp only [shiftComb, Int.cast_add, Int.cast_mul, pow_succ]
      ring
    }), Finset.sum_add_distrib, ← Finset.mul_sum, add_right_comm, shiftComb,
      ← Finset.sum_range_succ' (fun k => (f k : ℂ) * (ζ ^ j) ^ k) N, Finset.sum_range_succ, hfN,
      Int.cast_zero, zero_mul, add_zero]
    ring
  }
  have hn : ∀ (g : ℕ → ℤ) (m : ℕ), ∑ k ∈ Finset.range m, ‖(g k : ℂ)‖ ^ 2 =
      ∑ k ∈ Finset.range m, (g k : ℝ) ^ 2 :=
    fun _ _ => Finset.sum_congr rfl (fun _ _ => by { rw [Complex.norm_intCast, sq_abs] })
  rw [Finset.sum_congr rfl hid, discrete_parseval_sum_range (by { omega }) hNM hζ, hn, hn,
    Finset.sum_range_succ', Int.cast_sum]
  have h_hd : (∑ k ∈ Finset.range N, (f (k + 1) : ℝ) ^ 2) + (shiftComb f s 0 : ℝ) ^ 2 =
      ∑ k ∈ Finset.range N, (f k : ℝ) ^ 2 := by {
    rw [shiftComb, ← Finset.sum_range_succ' (fun k => (f k : ℝ) ^ 2) N, Finset.sum_range_succ,
      hfN, Int.cast_zero, sq, zero_mul, add_zero]
  }
  rw [Finset.sum_congr rfl (g := fun k => (f (k + 1) : ℝ) ^ 2 + (f k : ℝ) ^ 2 +
      2 * (s : ℝ) * ((f k * f (k + 1) : ℤ) : ℝ)) (fun _ _ => by {
    simp only [shiftComb, Int.cast_add, Int.cast_mul]
    nlinarith [(by { exact_mod_cast hs } : (s : ℝ) ^ 2 = 1)]
  }), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [h_hd]
}

/-- Endpoint vanishing `c(N) = 0` and evaluation `∑_{k < N} c(k) c(k + 1) = fromBoundaryAdjCorr`. -/
lemma fromBoundaryCoeff_adj_eq (g : ℕ → ℕ) (A N : ℕ) :
    fromBoundaryCoeff g A N N = 0 ∧
      ∑ k ∈ Finset.range N, fromBoundaryCoeff g A N k * fromBoundaryCoeff g A N (k + 1) =
        fromBoundaryAdjCorr g A N := by {
  have hsub := fromBoundarySets_subset_range g A N
  have hL : fromActiveLast g A N ⊆ Finset.range N := Finset.sdiff_subset.trans hsub.1
  have hS : fromActiveStart g A N ⊆ Finset.range N :=
    Finset.union_subset (Finset.sdiff_subset.trans hsub.2.1) hsub.2.2
  have h_act : ∀ k, fromBoundaryCoeff g A N k = (if k ∈ fromActiveLast g A N then 1 else 0) -
      (if k ∈ fromActiveStart g A N then 1 else 0) := fun k => by {
    unfold fromBoundaryCoeff fromActiveLast fromActiveStart
    by_cases hkP : k ∈ fromPreAnchorIdx g A N
    · have hkA := Finset.mem_range.mp (Finset.mem_filter.mp hkP).1
      have hnL : k ∉ fromLastIdx g A N :=
        fun h => Nat.not_le_of_gt hkA (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
      have hnZ : k ∉ fromZeroIdx g A N :=
        fun h => Nat.not_le_of_gt hkA (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
      simp [hkP, hnL, hnZ]
    · by_cases hkL : k ∈ fromLastIdx g A N
      · by_cases hkZ : k ∈ fromZeroIdx g A N
        · simp [hkP, hkL, hkZ]
        · simp [hkP, hkL, hkZ]
      · simp [hkP, hkL]
  }
  have hp : ∀ (U V : Finset ℕ), U ⊆ Finset.range N → ∑ k ∈ Finset.range N,
      (if k ∈ U then (1 : ℤ) else 0) * (if k + 1 ∈ V then 1 else 0) = (adjPairs U V : ℤ) :=
    fun U V hU => by { simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU, Finset.sum_const, nsmul_eq_mul,
      mul_one, adjPairs] }
  have hn : ∀ {S : Finset ℕ}, S ⊆ Finset.range N → N ∉ S :=
    fun hS h => (Finset.mem_range.mp (hS h)).false
  refine ⟨by { simp [fromBoundaryCoeff, hn hsub.1, hn hsub.2.1, hn hsub.2.2] }, ?_⟩
  rw [Finset.sum_congr rfl (fun k _ => by {
      rw [h_act k, h_act (k + 1), sub_mul, mul_sub, mul_sub] }),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hp _ _ hL, hp _ _ hL, hp _ _ hS, hp _ _ hS]
  unfold fromBoundaryAdjCorr
  ring
}

/-- **Exact `(1 + z)` & `(1 - z)` Spectral Filter Discrete Parseval Identities** (`N + 1 ≤ M`). -/
theorem isVanEckFrom_filtered_parseval_exact (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hNM : N + 1 ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖(1 + ζ ^ j) * fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
        (M : ℝ) * (4 * fromActiveRank g A N + 2 * (fromBoundaryAdjCorr g A N : ℝ)) ∧
      ∑ j ∈ Finset.range M, ‖(1 - ζ ^ j) * fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
        (M : ℝ) * (4 * fromActiveRank g A N - 2 * (fromBoundaryAdjCorr g A N : ℝ)) := by {
  have hadj := fromBoundaryCoeff_adj_eq g A N
  have h_gen : ∀ (s : ℤ), s ^ 2 = 1 → ∑ j ∈ Finset.range M,
      ‖(1 + (s : ℂ) * ζ ^ j) * fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 =
        (M : ℝ) * (4 * fromActiveRank g A N + 2 * (s : ℝ) * (fromBoundaryAdjCorr g A N : ℝ)) :=
    fun s hs => by {
      rw [Finset.sum_congr rfl (g := fun j => ‖(1 + (s : ℂ) * ζ ^ j) *
          ∑ k ∈ Finset.range N, (fromBoundaryCoeff g A N k : ℂ) * (ζ ^ j) ^ k‖ ^ 2) (fun j _ => by {
        rw [isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA (ζ ^ j)
          (pow_ne_zero j (hζ.ne_zero (by { omega }))), fromSpectralRHS_eq_sum_boundaryCoeff]
      }), shiftComb_parseval hNM hζ _ hadj.1 s hs,
        sum_norm_sq_fromBoundaryCoeff_eq g M_0 A N h_rec hA, hadj.2]
      unfold fromActiveRank
      ring
    }
  exact ⟨by { simpa using h_gen 1 (by { ring }) },
    by { simpa [sub_eq_add_neg] using h_gen (-1) (by { ring }) }⟩
}

/-- **Van Eck Forbidden-Adjacency Laws**: `Zero → Last` is `≤ 1` and `Zero → Zero` is `0`. -/
lemma adjPairs_zero_bounds (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hg0 : g 0 = 0) :
    adjPairs (fromZeroIdx g A N) (fromLastIdx g A N) ≤ 1 ∧
      adjPairs (fromZeroIdx g A N) (fromZeroIdx g A N) = 0 := by {
  refine ⟨Finset.card_le_one.mpr (fun k1 hk1 k2 hk2 => ?_),
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => ?_))⟩
  · have h1 := Finset.mem_filter.mp hk1
    have h2 := Finset.mem_filter.mp hk2
    have hz := ((Finset.mem_filter.mp h2.1).2).trans ((Finset.mem_filter.mp h1.1).2).symm
    rcases lt_trichotomy k1 k2 with hlt | heq | hgt
    · exact absurd hz ((Finset.mem_filter.mp h1.2).2 (k2 + 1)
        (Finset.mem_Ioo.mpr ⟨by { omega }, (Finset.mem_Ico.mp (Finset.mem_filter.mp h2.2).1).2⟩))
    · exact heq
    · exact absurd hz.symm ((Finset.mem_filter.mp h2.2).2 (k1 + 1)
        (Finset.mem_Ioo.mpr ⟨by { omega }, (Finset.mem_Ico.mp (Finset.mem_filter.mp h1.2).1).2⟩))
  · have hz1 := Finset.mem_filter.mp (Finset.mem_filter.mp hk).1
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 (k + 1) h_rec
      (Nat.le_succ_of_le (hA.trans (Finset.mem_Ico.mp hz1.1).1))).mpr
        ⟨0, Nat.succ_pos k, hg0.trans hz1.2.symm⟩
    exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2 (Nat.ne_of_gt hpos)
}

/-- Active-endpoint adjacent collision bounds (`SS ≤ #Pre`, `SL ≤ 2`, `ActiveLast → V ≤ Rank`). -/
lemma adjPairs_active_bounds (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hg0 : g 0 = 0) :
    (adjPairs (fromActiveStart g A N) (fromActiveStart g A N) : ℝ) ≤
        ((fromPreAnchorIdx g A N).card : ℝ) ∧
      (adjPairs (fromActiveStart g A N) (fromActiveLast g A N) : ℝ) ≤ 2 ∧
      ∀ V : Finset ℕ, (adjPairs (fromActiveLast g A N) V : ℝ) ≤ fromActiveRank g A N := by {
  have hz := adjPairs_zero_bounds g M_0 A N h_rec hA hg0
  refine ⟨?_, ?_, fun V => ?_⟩
  · exact_mod_cast Finset.card_le_card (s := (fromActiveStart g A N).filter
      (fun k => k + 1 ∈ fromActiveStart g A N)) (fun k hk => by {
      by_contra hnP
      have hkf := Finset.mem_filter.mp hk
      have hkZ := (Finset.mem_sdiff.mp ((Finset.mem_union.mp hkf.1).resolve_right hnP)).1
      have hnP1 : k + 1 ∉ fromPreAnchorIdx g A N := fun h => Nat.not_le_of_gt
        (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        (Nat.le_succ_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hkZ).1).1)
      have hk1Z := (Finset.mem_sdiff.mp ((Finset.mem_union.mp hkf.2).resolve_right hnP1)).1
      exact Finset.notMem_empty k (Finset.card_eq_zero.mp hz.2 ▸ Finset.mem_filter.mpr ⟨hkZ, hk1Z⟩)
    })
  · have hc := (Finset.card_le_card
      (s := (fromActiveStart g A N).filter (fun k => k + 1 ∈ fromActiveLast g A N))
      (t := (fromZeroIdx g A N).filter (fun k => k + 1 ∈ fromLastIdx g A N) ∪ {A - 1})
      (fun k hk => by {
        have hkf := Finset.mem_filter.mp hk
        have hk1L := (Finset.mem_sdiff.mp hkf.2).1
        rcases Finset.mem_union.mp hkf.1 with hZL' | hP
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hZL').1, hk1L⟩)
        · have hkA := Finset.mem_range.mp (Finset.mem_filter.mp hP).1
          have hk1A := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1L).1).1
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by { omega }))
      })).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hc
    exact_mod_cast hc.trans (Nat.add_le_add_right hz.1 1)
  · have hc1 := Finset.card_sdiff_add_card_inter (fromLastIdx g A N) (fromZeroIdx g A N)
    have hle : (adjPairs (fromActiveLast g A N) V : ℝ) +
        ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ) ≤ ((fromLastIdx g A N).card : ℝ) := by {
      exact_mod_cast (Nat.add_le_add_right (Finset.card_filter_le (fromActiveLast g A N) _)
        _).trans_eq hc1 }
    unfold fromActiveRank
    linarith
}

/-- **Sharp `(6 R + 4) M` High-Pass & `(6 R + 2 #Pre) M` Low-Pass Bounds** (beating `8 R M`). -/
theorem isVanEckFrom_filtered_energy_sharp_bounds (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hg0 : g 0 = 0)
    (hNM : N + 1 ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖(1 - ζ ^ j) * fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 ≤
        (M : ℝ) * (6 * fromActiveRank g A N + 4) ∧
      ∑ j ∈ Finset.range M, ‖(1 + ζ ^ j) * fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 ≤
        (M : ℝ) * (6 * fromActiveRank g A N + 2 * ((fromPreAnchorIdx g A N).card : ℝ)) := by {
  have hfp := isVanEckFrom_filtered_parseval_exact g M_0 A N M h_rec hA hNM hζ
  have hb := adjPairs_active_bounds g M_0 A N h_rec hA hg0
  rw [hfp.2, hfp.1]
  unfold fromBoundaryAdjCorr
  push_cast
  exact ⟨by { nlinarith [hb.2.1, hb.2.2 (fromActiveStart g A N), Nat.cast_nonneg (α := ℝ) M,
      Nat.cast_nonneg (α := ℝ) (adjPairs (fromActiveLast g A N) (fromActiveLast g A N)),
      Nat.cast_nonneg (α := ℝ) (adjPairs (fromActiveStart g A N) (fromActiveStart g A N))] },
    by { nlinarith [hb.1, hb.2.2 (fromActiveLast g A N), Nat.cast_nonneg (α := ℝ) M,
      Nat.cast_nonneg (α := ℝ) (adjPairs (fromActiveLast g A N) (fromActiveStart g A N)),
      Nat.cast_nonneg (α := ℝ) (adjPairs (fromActiveStart g A N) (fromActiveLast g A N))] }⟩
}

/-- **`2`-Free High-Pass `2`-Deleted Gap Energy Bound** (`M ≥ N + 2`). -/
theorem two_free_highpass_deleted_energy_le (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hg0 : g 0 = 0)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) (hNM2 : N + 2 ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖(1 - ζ ^ j) * fromDeletedSpectralLHS g A N (ζ ^ j)‖ ^ 2 ≤
      (M : ℝ) * (6 * fromActiveRank g A N + 4) := by {
  rw [Finset.sum_congr rfl (g := fun j => ‖(1 - ζ ^ j) * fromSpectralLHS g A N (ζ ^ j)‖ ^ 2)
    (fun j _ => by { rw [fromDeletedSpectralLHS_eq_of_two_free g A N h_no2 (ζ ^ j)] })]
  exact (isVanEckFrom_filtered_energy_sharp_bounds g M_0 A N M h_rec hA hg0 (by { omega }) hζ).1
}

/-- **High-Pass `2`-Deleted Parseval Excess Criterion for `InfiniteTwos`** (`M ≥ N + 2`). -/
theorem infinite_twos_of_highpass_parseval_excess
    (h_win : ∀ K : ℕ, ∃ A N M : ℕ, ∃ ζ : ℂ, K ≤ A ∧ N + 2 ≤ M ∧ IsPrimitiveRoot ζ M ∧
      (M : ℝ) * (6 * fromActiveRank vanEckNthTerm A N + 4) <
        ∑ j ∈ Finset.range M,
          ‖(1 - ζ ^ j) * fromDeletedSpectralLHS vanEckNthTerm A N (ζ ^ j)‖ ^ 2) :
    InfiniteTwos := by {
  intro K
  rcases h_win K with ⟨A, N, M, ζ, hKA, hNM2, hζ, h_gt⟩
  by_contra h_none
  push Not at h_none
  linarith [two_free_highpass_deleted_energy_le vanEckNthTerm 0 A N M
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) rfl
    (fun m hm => h_none (m + 1) (Nat.lt_succ_of_le (hKA.trans (Finset.mem_Ico.mp hm).1))) hNM2 hζ]
}

end R04Sub06
