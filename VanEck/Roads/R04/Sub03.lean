import Roads.Road04_SpectralMirskyNewman

/-!
# Sub-Road 04.03 — Active-Chain Cutwidth Coefficient Bijection (`α(k) = #{links crossing k}`)
Formal polynomial & inverse-DFT coefficient bijections onto `fromActiveLinkSet`, palette/anchor
bijections and bounds, and `∑ α(k)^2` Parseval upper/lower identities on `IsVanEckFrom` windows.
-/

namespace R04Sub03

/-- Active positive window links `m ∈ fromPosIdx g A N` whose `[m - g(m+1), m)` crosses `k`. -/
def fromActiveLinkSet (g : ℕ → ℕ) (A N k : ℕ) : Finset ℕ :=
  (fromPosIdx g A N).filter (fun m => m - g (m + 1) ≤ k ∧ k < m)

/-- Formal cutwidth polynomial in `ℂ[X]` summed over active-link geometric blocks. -/
noncomputable def fromCutwidthFormalPoly (g : ℕ → ℕ) (A N : ℕ) : Polynomial ℂ :=
  ∑ m ∈ fromPosIdx g A N, ∑ j ∈ Finset.Ico (m - g (m + 1)) m, Polynomial.X ^ j

/-- Formal polynomial evaluation and `X^k` coefficient bijection onto `fromActiveLinkSet`. -/
theorem fromCutwidthFormalPoly_eval_and_coeff_eq (g : ℕ → ℕ) (A N : ℕ) :
    (∀ z : ℂ, (fromCutwidthFormalPoly g A N).eval z = fromCutwidthPoly g A N z) ∧
      ∀ k : ℕ, (fromCutwidthFormalPoly g A N).coeff k =
        ((fromActiveLinkSet g A N k).card : ℂ) := by {
  refine ⟨fun z => ?_, fun k => ?_⟩
  · rw [fromCutwidthFormalPoly, fromCutwidthPoly_eq_sum_posIdx, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun m _ => (Polynomial.eval_finset_sum _ _ z).trans
      (Finset.sum_congr rfl (fun _ _ => by { simp })))
  · rw [fromCutwidthFormalPoly, fromActiveLinkSet, Polynomial.finset_sum_coeff]
    have h_in : ∀ m ∈ fromPosIdx g A N,
        (∑ j ∈ Finset.Ico (m - g (m + 1)) m, (Polynomial.X : Polynomial ℂ) ^ j).coeff k =
          if m - g (m + 1) ≤ k ∧ k < m then 1 else 0 := fun m _ => by {
      have hc : ∀ j ∈ Finset.Ico (m - g (m + 1)) m,
          ((Polynomial.X : Polynomial ℂ) ^ j).coeff k = if j = k then 1 else 0 :=
        fun j _ => (Polynomial.coeff_X_pow j k).trans (if_congr eq_comm rfl rfl)
      rw [Polynomial.finset_sum_coeff, Finset.sum_congr rfl hc, Finset.sum_ite_eq']
      simp only [Finset.mem_Ico]
    }
    rw [Finset.sum_congr rfl h_in, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
}

/-- Inverse-DFT extraction of the `z^k` coefficient (`k < M`, `N ≤ M`) of `fromCutwidthPoly`. -/
theorem dft_fromCutwidthPoly_coeff_eq (g : ℕ → ℕ) (A N M k : ℕ) {ζ : ℂ}
    (hM : 1 ≤ M) (hNM : N ≤ M) (hkM : k < M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, (starRingEnd ℂ (ζ ^ j)) ^ k * fromCutwidthPoly g A N (ζ ^ j) =
      (M : ℂ) * ((fromActiveLinkSet g A N k).card : ℂ) := by {
  have hd (j : ℕ) : (starRingEnd ℂ (ζ ^ j)) ^ k * fromCutwidthPoly g A N (ζ ^ j) =
      ∑ m ∈ fromPosIdx g A N, (starRingEnd ℂ (ζ ^ j)) ^ k *
        ∑ r ∈ Finset.Ico (m - g (m + 1)) m, (ζ ^ j) ^ r :=
    (congrArg _ (fromCutwidthPoly_eq_sum_posIdx g A N (ζ ^ j))).trans (Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl (fun j _ => hd j), Finset.sum_comm]
  have hm_eq : ∀ m ∈ fromPosIdx g A N, ∑ j ∈ Finset.range M, (starRingEnd ℂ (ζ ^ j)) ^ k *
        (∑ r ∈ Finset.Ico (m - g (m + 1)) m, (ζ ^ j) ^ r) =
      if m - g (m + 1) ≤ k ∧ k < m then (M : ℂ) else 0 := by {
    intro m hm
    have hmN := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    have hfg : (Finset.Ico (m - g (m + 1)) m).filter (fun r => r % M = k) =
        (Finset.Ico (m - g (m + 1)) m).filter (· = k) := Finset.filter_congr (fun r hr => by {
      have hrM : r < M := lt_of_lt_of_le (lt_trans (Finset.mem_Ico.mp hr).2 hmN) hNM
      rw [Nat.mod_eq_of_lt hrM] })
    rw [dft_sum_pow_finset_eq hM hζ _ k hkM, hfg, Finset.filter_eq']
    by_cases hmk : m - g (m + 1) ≤ k ∧ k < m
    · rw [if_pos (Finset.mem_Ico.mpr hmk), if_pos hmk, Finset.card_singleton, Nat.cast_one, mul_one]
    · rw [if_neg (fun hi => hmk (Finset.mem_Ico.mp hi)), if_neg hmk, Finset.card_empty,
        Nat.cast_zero, mul_zero]
  }
  rw [Finset.sum_congr rfl hm_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl
}

/-- Active-value injectivity and shared prefix-window palette inclusion on `fromActiveLinkSet`. -/
lemma isVanEckFrom_activeLink_injOn_val (g : ℕ → ℕ) (M_0 A N k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    Set.InjOn g (fromActiveLinkSet g A N k) ∧ (fromActiveLinkSet g A N k).image g ⊆
      ((Finset.Ico 0 (k + 1)).image g) ∩ ((Finset.Ico A N).image g) := by {
  refine ⟨fun m1 hm1 m2 hm2 heq => ?_, fun v hv => ?_⟩
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm1) with ⟨h1p, h1l, h1r⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm2) with ⟨h2p, h2l, h2r⟩
    rcases Finset.mem_filter.mp h1p with ⟨h1i, h1pos⟩
    rcases Finset.mem_filter.mp h2p with ⟨h2i, h2pos⟩
    have h1A := (Finset.mem_Ico.mp h1i).1
    have h2A := (Finset.mem_Ico.mp h2i).1
    rcases lt_trichotomy m1 m2 with hlt | hsame | hgt
    · exact absurd heq ((isVanEckFrom_pos_link g M_0 m2 h_rec (by { omega }) h2pos).2.2
        m1 (by { omega }) hlt)
    · exact hsame
    · exact absurd heq.symm ((isVanEckFrom_pos_link g M_0 m1 h_rec (by { omega }) h1pos).2.2
        m2 (by { omega }) hgt)
  · rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hmp, hml, _⟩
    rcases Finset.mem_filter.mp hmp with ⟨hmi, hmpos⟩
    have hmA := (Finset.mem_Ico.mp hmi).1
    have hl := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) hmpos
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem g hmi⟩
    rw [← hl.2.1]
    exact Finset.mem_image_of_mem g (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by { omega }⟩)
}

/-- Interior anchor bijection (`A ≤ k + 1`) onto `fromPreAnchorIdx g (k + 1) N`. -/
theorem isVanEckFrom_activeCutwidth_eq_preAnchor_card (g : ℕ → ℕ) (M_0 A N k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hkA : A ≤ k + 1) :
    fromActiveCutwidth g A N k = (fromPreAnchorIdx g (k + 1) N).card := by {
  change (fromActiveLinkSet g A N k).card = (fromPreAnchorIdx g (k + 1) N).card
  refine Finset.card_nbij (fun m => m - g (m + 1)) ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmp, hml, hmr⟩
    rcases Finset.mem_filter.mp hmp with ⟨hmi, hmpos⟩
    have hm_k1 : m ∈ fromPosIdx g (k + 1) N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, (Finset.mem_Ico.mp hmi).2⟩, hmpos⟩
    rcases Finset.mem_union.mp
        (isVanEckFrom_backPtr_mem g M_0 (k + 1) N m h_rec (by { omega }) hm_k1) with h1 | h2
    · have hp_ge := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp h1).1).1
      omega
    · exact h2
  · intro m1 hm1 m2 hm2 heq
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm1)).1
    have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm2)).1
    have h1A := (Finset.mem_Ico.mp h1.1).1
    have h2A := (Finset.mem_Ico.mp h2.1).1
    exact isVanEckFrom_backPtr_inj g M_0 m1 m2 h_rec (by { omega }) (by { omega }) h1.2 h2.2 heq
  · intro p hp
    have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    rcases isVanEckFrom_backPtr_surj g M_0 (k + 1) N p h_rec (by { omega })
        (Finset.mem_union_right _ (Finset.mem_coe.mp hp)) with ⟨m, hm, hm_eq⟩
    rcases Finset.mem_filter.mp hm with ⟨hmi, hmpos⟩
    have hm_b := Finset.mem_Ico.mp hmi
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by { omega }, hm_b.2⟩, hmpos⟩, by { omega }, by { omega }⟩), hm_eq⟩
}

/-- Sharp cutwidth bounds: `0 ≤ α(k) ≤ #((Ico 0 (k + 1)).image g)` and `≤ #Last + #Pre`. -/
theorem isVanEckFrom_activeCutwidth_bounds (g : ℕ → ℕ) (M_0 A N k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    0 ≤ fromActiveCutwidth g A N k ∧
      fromActiveCutwidth g A N k ≤
        (((Finset.Ico 0 (k + 1)).image g) ∩ ((Finset.Ico A N).image g)).card ∧
      fromActiveCutwidth g A N k ≤ ((Finset.Ico 0 (k + 1)).image g).card ∧
      fromActiveCutwidth g A N k ≤ (fromLastIdx g A N).card ∧
      fromActiveCutwidth g A N k ≤ (fromLastIdx g A N).card + (fromPreAnchorIdx g A N).card := by {
  have hinj := isVanEckFrom_activeLink_injOn_val g M_0 A N k h_rec hA
  have h_inter : fromActiveCutwidth g A N k ≤
      (((Finset.Ico 0 (k + 1)).image g) ∩ ((Finset.Ico A N).image g)).card := by {
    change (fromActiveLinkSet g A N k).card ≤ _
    rw [← Finset.card_image_of_injOn hinj.1]
    exact Finset.card_le_card hinj.2
  }
  have h_pref := h_inter.trans (Finset.card_le_card Finset.inter_subset_left)
  have h_last : fromActiveCutwidth g A N k ≤ (fromLastIdx g A N).card := by {
    rw [fromLastIdx_card_eq_image_card]
    exact h_inter.trans (Finset.card_le_card Finset.inter_subset_right)
  }
  exact ⟨Nat.zero_le _, h_inter, h_pref, h_last, by { omega }⟩
}

/-- Pairwise link-interval overlap identity for `∑_{k < N} α(k)^2`. -/
theorem sum_activeCutwidth_sq_eq_link_overlap (g : ℕ → ℕ) (A N : ℕ) :
    ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k) ^ 2 = ∑ m1 ∈ fromPosIdx g A N,
      ∑ m2 ∈ fromPosIdx g A N,
        (Finset.Ico (m1 - g (m1 + 1)) m1 ∩ Finset.Ico (m2 - g (m2 + 1)) m2).card := by {
  have h_sq (k : ℕ) : (fromActiveCutwidth g A N k) ^ 2 = ∑ m1 ∈ fromPosIdx g A N,
      ∑ m2 ∈ fromPosIdx g A N,
        if k ∈ Finset.Ico (m1 - g (m1 + 1)) m1 ∩ Finset.Ico (m2 - g (m2 + 1)) m2
          then 1 else 0 := by {
    have hc : fromActiveCutwidth g A N k =
        ∑ m ∈ fromPosIdx g A N, if k ∈ Finset.Ico (m - g (m + 1)) m then 1 else 0 := by {
      simp only [fromActiveCutwidth, Finset.mem_Ico, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_one] }
    rw [hc, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m1 _ =>
      (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl (fun m2 _ => ?_)))
    by_cases h1 : k ∈ Finset.Ico (m1 - g (m1 + 1)) m1
    · by_cases h2 : k ∈ Finset.Ico (m2 - g (m2 + 1)) m2
      · rw [if_pos h1, if_pos h2, if_pos (Finset.mem_inter.mpr ⟨h1, h2⟩), mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun hi => h2 (Finset.mem_inter.mp hi).2), mul_zero]
    · rw [if_neg h1, if_neg (fun hi => h1 (Finset.mem_inter.mp hi).1), zero_mul]
  }
  rw [Finset.sum_congr rfl (fun k _ => h_sq k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m1 hm1 =>
    Finset.sum_comm.trans (Finset.sum_congr rfl (fun m2 _ => ?_)))
  have hm1N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1).2
  have hsub : Finset.Ico (m1 - g (m1 + 1)) m1 ∩ Finset.Ico (m2 - g (m2 + 1)) m2 ⊆
      Finset.range N := fun x hx =>
    Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp (Finset.mem_inter.mp hx).1).2 hm1N)
  rw [sum_ite_mem_range_eq _ hsub, Finset.sum_const, smul_eq_mul, mul_one]
}

/-- Parseval cutwidth energy upper bounds via `fromCutwidthPoly_discrete_parseval_exact`. -/
theorem fromCutwidthPoly_parseval_upper_bounds (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖fromCutwidthPoly g A N (ζ ^ j)‖ ^ 2 ≤
        (M : ℝ) * ((fromLastIdx g A N).card : ℝ) * ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ) ∧
      ∑ j ∈ Finset.range M, ‖fromCutwidthPoly g A N (ζ ^ j)‖ ^ 2 ≤
        (M : ℝ) * ∑ k ∈ Finset.range N, (((Finset.Ico 0 (k + 1)).image g).card : ℝ) ^ 2 := by {
  rw [fromCutwidthPoly_discrete_parseval_exact g A N M hM hNM hζ]
  have h1 := (fromCutwidthPoly_eval_one_and_disk_max g M_0 A N h_rec hA 1 (by { simp })).1
  simp only [fromCutwidthPoly, one_pow, mul_one, ← Nat.cast_sum, Nat.cast_inj] at h1
  have h_sum1 : ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) =
      ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ) := by { exact_mod_cast h1 }
  refine ⟨?_, ?_⟩
  · have h_le1 : ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) ^ 2 ≤ ∑ k ∈ Finset.range N,
        ((fromLastIdx g A N).card : ℝ) * (fromActiveCutwidth g A N k : ℝ) := by {
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hb : (fromActiveCutwidth g A N k : ℝ) ≤ ((fromLastIdx g A N).card : ℝ) := by {
        exact_mod_cast (isVanEckFrom_activeCutwidth_bounds g M_0 A N k h_rec hA).2.2.2.1
      }
      nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (fromActiveCutwidth g A N k : ℝ))]
    }
    rw [← Finset.mul_sum, h_sum1] at h_le1
    linarith [mul_le_mul_of_nonneg_left h_le1 (Nat.cast_nonneg M)]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by {
        exact_mod_cast (isVanEckFrom_activeCutwidth_bounds g M_0 A N k h_rec hA).2.2.1 }) 2))
      (Nat.cast_nonneg M)
}

/-- Spectral quotient Parseval identity decomposing `M * ∑ α(k)^2` via `(ζ^j - 1) Q = S`. -/
theorem isVanEckFrom_cutwidth_sq_spectral_quotient_eq (g : ℕ → ℕ) (M_0 A N M : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    (M : ℝ) * ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) ^ 2 =
      (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ)) ^ 2 +
        ∑ j ∈ Finset.Ico 1 M, ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 / ‖ζ ^ j - 1‖ ^ 2 := by {
  rw [← fromCutwidthPoly_discrete_parseval_exact g A N M hM hNM hζ]
  have h_split : Finset.range M = insert 0 (Finset.Ico 1 M) := by {
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  }
  rw [h_split, Finset.sum_insert (by { simp }), pow_zero,
    (fromCutwidthPoly_eval_one_and_disk_max g M_0 A N h_rec hA 1 (by { simp })).1,
    ← Nat.cast_sum, Complex.norm_natCast, Nat.cast_sum]
  refine congrArg ((∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ)) ^ 2 + ·)
    (Finset.sum_congr rfl (fun j hj => ?_))
  have hji := Finset.mem_Ico.mp hj
  have hj_ne1 := hζ.pow_ne_one_of_pos_of_lt (by { omega }) hji.2
  have hjM : (ζ ^ j) ^ M = 1 := by { rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow] }
  have h_fac := (mul_sub_one_fromCutwidthPoly_eq_spectralRHS g M_0 A N h_rec hA (ζ ^ j)).trans
    (isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA (ζ ^ j)
      (ne_zero_of_pow_eq_one_pos hM hjM)).symm
  have h_mul : ‖ζ ^ j - 1‖ ^ 2 * ‖fromCutwidthPoly g A N (ζ ^ j)‖ ^ 2 =
      ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 := by { rw [← mul_pow, ← norm_mul, h_fac] }
  exact eq_div_of_mul_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hj_ne1)))
    (by { linarith })
}

/-- Root-free spectral sharpening of Cauchy–Schwarz on `∑ α(k)^2` via `M = N` Parseval. -/
theorem isVanEckFrom_sum_activeCutwidth_sq_lower_bound (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℝ)) ^ 2 +
        ((N : ℝ) / 2) * (((fromLastIdx g A N).card : ℝ) -
          ((fromLastIdx g A N ∩ fromZeroIdx g A N).card : ℝ)) ≤
      (N : ℝ) * ∑ k ∈ Finset.range N, (fromActiveCutwidth g A N k : ℝ) ^ 2 := by {
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))
  have hζ : IsPrimitiveRoot ζ N := root_of_unity_exists N (by { omega })
  rw [isVanEckFrom_cutwidth_sq_spectral_quotient_eq g M_0 A N N h_rec hA hN (le_refl N) hζ]
  have h_div : ∀ j ∈ Finset.Ico 1 N, ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 / 4 ≤
      ‖fromSpectralLHS g A N (ζ ^ j)‖ ^ 2 / ‖ζ ^ j - 1‖ ^ 2 := by {
    intro j hj
    have hji := Finset.mem_Ico.mp hj
    have hj_ne1 := hζ.pow_ne_one_of_pos_of_lt (by { omega }) hji.2
    have h_pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hj_ne1))
    have h1 := norm_sub_le (ζ ^ j) 1
    rw [norm_pow, hζ.norm'_eq_one (by { omega }), one_pow, norm_one] at h1
    exact div_le_div_of_nonneg_left (sq_nonneg _) h_pos (by { nlinarith [norm_nonneg (ζ ^ j - 1)] })
  }
  have h_sum_ge := Finset.sum_le_sum h_div
  rw [← Finset.sum_div] at h_sum_ge
  have h_split : Finset.range N = insert 0 (Finset.Ico 1 N) := by {
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  }
  have h_pars := isVanEckFrom_discrete_parseval_exact g M_0 A N N h_rec hA hN (le_refl N) hζ
  have h_zero : ‖fromSpectralLHS g A N (ζ ^ 0)‖ ^ 2 = 0 := by { simp [fromSpectralLHS] }
  rw [h_split, Finset.sum_insert (by { simp }), h_zero, zero_add] at h_pars
  rw [h_pars] at h_sum_ge
  linarith
}

end R04Sub03
