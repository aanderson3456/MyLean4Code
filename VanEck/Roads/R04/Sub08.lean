import Roads.Road04_SpectralMirskyNewman

/-!
# Sub-Road 04.08 — Cross-Fiber Spectral Inner Product & Back-Pointer Orthogonality

Computes the discrete Fourier inner product of distinct `(1 - z⁻ᵈ)`-weighted gap polynomials over
`M`-th roots (`N ≤ M`): same-head and same-anchor (`isVanEckFrom_backPtr_inj`) cross-terms vanish.
-/

namespace R04Sub08

/-- Forward 2-link chain transition pairs `(m, n) ∈ F_a × F_b` satisfying `n - b = m`. -/
def fromChainTransPairs (g : ℕ → ℕ) (A N a b : ℕ) : Finset (ℕ × ℕ) :=
  (fromGapFiber g A N a ×ˢ fromGapFiber g A N b).filter (fun mn => mn.2 - b = mn.1)

/-- All directed 2-link chain transitions `(m, n) ∈ F_a × F_b` (`n - b = m` or `m - a = n`). -/
def fromBidirChainPairs (g : ℕ → ℕ) (A N a b : ℕ) : Finset (ℕ × ℕ) :=
  (fromGapFiber g A N a ×ˢ fromGapFiber g A N b).filter
    (fun mn => mn.2 - b = mn.1 ∨ mn.1 - a = mn.2)

/-- For `1 ≤ a, b` with `a ≠ b`, both same-head (`m = n`) and same-anchor (`m - a = n - b`, via
`isVanEckFrom_backPtr_inj`) cross-fiber pair sets on `[A, N)` are empty. -/
lemma same_head_and_anchor_pairs_empty (g : ℕ → ℕ) (M_0 A N a b : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b) :
    (fromGapFiber g A N a ×ˢ fromGapFiber g A N b).filter (fun mn => mn.1 = mn.2) = ∅ ∧
      (fromGapFiber g A N a ×ˢ fromGapFiber g A N b).filter
        (fun mn => mn.1 - a = mn.2 - b) = ∅ := by {
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun mn hmn => ?_),
    Finset.eq_empty_iff_forall_notMem.mpr (fun mn hmn => ?_)⟩
  · rcases Finset.mem_filter.mp hmn with ⟨hp, heq⟩
    rcases Finset.mem_product.mp hp with ⟨hma, hnb⟩
    exact hne (((heq ▸ (Finset.mem_filter.mp hma).2).symm).trans (Finset.mem_filter.mp hnb).2)
  · rcases Finset.mem_filter.mp hmn with ⟨hp, hsub⟩
    rcases Finset.mem_product.mp hp with ⟨hma, hnb⟩
    rcases Finset.mem_filter.mp hma with ⟨hmi, hva⟩
    rcases Finset.mem_filter.mp hnb with ⟨hni, hvb⟩
    have hmA := (Finset.mem_Ico.mp hmi).1
    have hnA := (Finset.mem_Ico.mp hni).1
    have heq := isVanEckFrom_backPtr_inj g M_0 mn.1 mn.2 h_rec (by { omega }) (by { omega })
      (by { omega }) (by { omega }) (by { rw [hva, hvb, hsub] })
    exact hne (((heq ▸ hva).symm).trans hvb)
}

/-- Every `(m, n) ∈ fromChainTransPairs g A N a b` (`1 ≤ a, b`) encodes three consecutive
occurrences `m - a < m < m + b = n` of `g m`, bijecting with `{m ∈ F_a | m + b ∈ F_b}`. -/
lemma mem_fromChainTransPairs_spec (g : ℕ → ℕ) (M_0 A N a b : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ mn ∈ fromChainTransPairs g A N a b,
        mn.2 = mn.1 + b ∧ a ≤ mn.1 ∧ g (mn.1 - a) = g mn.1 ∧ g mn.2 = g mn.1) ∧
      (fromChainTransPairs g A N a b).card =
        ((fromGapFiber g A N a).filter (fun m => m + b ∈ fromGapFiber g A N b)).card := by {
  have hsp : ∀ mn ∈ fromChainTransPairs g A N a b,
      mn.2 = mn.1 + b ∧ a ≤ mn.1 ∧ g (mn.1 - a) = g mn.1 ∧ g mn.2 = g mn.1 := fun mn hmn => by {
    rcases Finset.mem_filter.mp hmn with ⟨hp, hsub⟩
    rcases Finset.mem_product.mp hp with ⟨hma, hnb⟩
    rcases Finset.mem_filter.mp hma with ⟨hmi, hva⟩
    rcases Finset.mem_filter.mp hnb with ⟨hni, hvb⟩
    have hmA := (Finset.mem_Ico.mp hmi).1
    have hnA := (Finset.mem_Ico.mp hni).1
    have hla := hva ▸ isVanEckFrom_pos_link g M_0 mn.1 h_rec (by { omega }) (by { omega })
    have hlb := hvb ▸ isVanEckFrom_pos_link g M_0 mn.2 h_rec (by { omega }) (by { omega })
    have hle := hlb.1
    exact ⟨by { omega }, hla.1, hla.2.1, (hsub ▸ hlb.2.1).symm⟩
  }
  refine ⟨hsp, Finset.card_nbij Prod.fst ?_ ?_ ?_⟩
  · intro mn hmn
    have hp := Finset.mem_product.mp (Finset.mem_filter.mp hmn).1
    exact Finset.mem_filter.mpr ⟨hp.1, (hsp mn hmn).1 ▸ hp.2⟩
  · intro mn1 h1 mn2 h2 heq
    change mn1.1 = mn2.1 at heq
    have e1 := (hsp mn1 h1).1
    have e2 := (hsp mn2 h2).1
    exact Prod.ext heq (by { omega })
  · intro m hm
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hma, hmb⟩
    exact ⟨(m, m + b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hma, hmb⟩, by { omega }⟩), rfl⟩
}

/-- Forward (`n - b = m`) and backward (`m - a = n`) 2-link events are disjoint on `F_a ×ˢ F_b`. -/
lemma fromBidirChainPairs_card_eq (g : ℕ → ℕ) (M_0 A N a b : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (fromBidirChainPairs g A N a b).card =
      (fromChainTransPairs g A N a b).card + (fromChainTransPairs g A N b a).card := by {
  let S2 := (fromGapFiber g A N a ×ˢ fromGapFiber g A N b).filter (fun mn => mn.1 - a = mn.2)
  have hdisj : Disjoint (fromChainTransPairs g A N a b) S2 :=
    Finset.disjoint_left.mpr (fun mn h1 h2 => by {
      have he1 := (mem_fromChainTransPairs_spec g M_0 A N a b h_rec hA ha hb).1 mn h1
      have hf2 := (Finset.mem_filter.mp h2).2
      omega
    })
  have hswap : S2.card = (fromChainTransPairs g A N b a).card := by {
    refine Finset.card_nbij Prod.swap (fun mn hmn => ?_) (fun _ _ _ _ h => Prod.swap_inj.mp h) ?_
    · rcases Finset.mem_filter.mp hmn with ⟨hp, hsub⟩
      rcases Finset.mem_product.mp hp with ⟨hma, hnb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hnb, hma⟩, hsub⟩
    · intro nm hnm
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hnm) with ⟨hp, hsub⟩
      rcases Finset.mem_product.mp hp with ⟨hnb, hma⟩
      exact ⟨(nm.2, nm.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hma, hnb⟩, hsub⟩), Prod.swap_prod_mk⟩
  }
  rw [fromBidirChainPairs, Finset.filter_or, ← fromChainTransPairs,
    Finset.card_union_of_disjoint hdisj, hswap]
}

/-- Bilinear discrete Fourier correlation of two exponent-bounded sums over `M`-th roots. -/
lemma dft_bilinear_finset_eq (S T : Finset ℕ) (u v : ℕ → ℕ) {M : ℕ} {ζ : ℂ}
    (hM : 1 ≤ M) (hζ : IsPrimitiveRoot ζ M) (hu : ∀ x ∈ S, u x < M) (hv : ∀ y ∈ T, v y < M) :
    ∑ j ∈ Finset.range M, (∑ x ∈ S, (ζ ^ j) ^ (u x)) * starRingEnd ℂ (∑ y ∈ T, (ζ ^ j) ^ (v y)) =
      (M : ℂ) * (((S ×ˢ T).filter (fun xy => u xy.1 = v xy.2)).card : ℂ) := by {
  have h_prod : ∀ j ∈ Finset.range M,
      (∑ x ∈ S, (ζ ^ j) ^ (u x)) * starRingEnd ℂ (∑ y ∈ T, (ζ ^ j) ^ (v y)) =
        ∑ xy ∈ S ×ˢ T, (ζ ^ j) ^ (u xy.1) * (starRingEnd ℂ (ζ ^ j)) ^ (v xy.2) := fun j _ => by {
    rw [map_sum, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by { rw [map_pow] })
  }
  rw [Finset.sum_congr rfl h_prod, Finset.sum_comm]
  have h_term : ∀ xy ∈ S ×ˢ T,
      ∑ j ∈ Finset.range M, (ζ ^ j) ^ (u xy.1) * (starRingEnd ℂ (ζ ^ j)) ^ (v xy.2) =
        if u xy.1 = v xy.2 then (M : ℂ) else 0 := fun xy hxy => by {
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [sum_root_unity_mul_conj_pow_eq hM hζ (u xy.1) (v xy.2),
      Nat.mod_eq_of_lt (hu xy.1 hx), Nat.mod_eq_of_lt (hv xy.2 hy)]
  }
  rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
}

/-- Anchor-shifted gap polynomial at `ζ ^ j` equals `∑_{m ∈ F_d} (ζ ^ j) ^ (m - d)`. -/
lemma inv_pow_mul_fromGapPoly_root (g : ℕ → ℕ) (M_0 A N M d j : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    (ζ ^ j)⁻¹ ^ d * fromGapPoly g A N d (ζ ^ j) =
      ∑ m ∈ fromGapFiber g A N d, (ζ ^ j) ^ (m - d) := by {
  have hjM : (ζ ^ j) ^ M = 1 := by { rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow] }
  have hz := ne_zero_of_pow_eq_one_pos hM hjM
  unfold fromGapPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rcases Finset.mem_filter.mp hm with ⟨hmi, hvd⟩
  have hmA := (Finset.mem_Ico.mp hmi).1
  have hdiff := zpow_diff_eq_one_sub_inv_pow_curr (ζ ^ j) hz
    (hvd ▸ isVanEckFrom_succ_le g M_0 m h_rec (by { omega }))
  linear_combination -hdiff
}

/-- **Same-Head & Back-Pointer Spectral Orthogonality (`a ≠ b`)**: both `F_a, F_b` and
`z⁻ᵃ F_a, z⁻ᵇ F_b` are strictly orthogonal across `M`-th roots of unity (`N ≤ M`). -/
theorem cross_fiber_head_and_anchor_ortho (g : ℕ → ℕ) (M_0 A N M a b : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b)
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M,
        fromGapPoly g A N a (ζ ^ j) * starRingEnd ℂ (fromGapPoly g A N b (ζ ^ j)) = 0 ∧
      ∑ j ∈ Finset.range M, ((ζ ^ j)⁻¹ ^ a * fromGapPoly g A N a (ζ ^ j)) *
        starRingEnd ℂ ((ζ ^ j)⁻¹ ^ b * fromGapPoly g A N b (ζ ^ j)) = 0 := by {
  have hemp := same_head_and_anchor_pairs_empty g M_0 A N a b h_rec hA ha hb hne
  have hla : ∀ m ∈ fromGapFiber g A N a, m < M :=
    fun m hm => lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2 hNM
  have hlb : ∀ n ∈ fromGapFiber g A N b, n < M :=
    fun n hn => lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2 hNM
  refine ⟨?_, ?_⟩
  · unfold fromGapPoly
    rw [dft_bilinear_finset_eq _ _ (fun m => m) (fun n => n) hM hζ hla hlb,
      hemp.1, Finset.card_empty, Nat.cast_zero, mul_zero]
  · rw [Finset.sum_congr rfl (fun j _ => by {
        rw [inv_pow_mul_fromGapPoly_root g M_0 A N M a j h_rec hA hM hζ,
          inv_pow_mul_fromGapPoly_root g M_0 A N M b j h_rec hA hM hζ] }),
      dft_bilinear_finset_eq _ _ (fun m => m - a) (fun n => n - b) hM hζ
        (fun m hm => lt_of_le_of_lt (Nat.sub_le m a) (hla m hm))
        (fun n hn => lt_of_le_of_lt (Nat.sub_le n b) (hlb n hn)),
      hemp.2, Finset.card_empty, Nat.cast_zero, mul_zero]
}

/-- **Directed Head-to-Anchor Spectral Correlation**: inner product of `F_a` with `z⁻ᵇ F_b`
(`N ≤ M`) counts forward 2-link transitions `fromChainTransPairs g A N a b`. -/
lemma cross_fiber_head_anchor_corr_eq (g : ℕ → ℕ) (M_0 A N M a b : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hM : 1 ≤ M) (hNM : N ≤ M)
    (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, fromGapPoly g A N a (ζ ^ j) *
        starRingEnd ℂ ((ζ ^ j)⁻¹ ^ b * fromGapPoly g A N b (ζ ^ j)) =
      (M : ℂ) * ((fromChainTransPairs g A N a b).card : ℂ) := by {
  have hla : ∀ m ∈ fromGapFiber g A N a, m < M :=
    fun m hm => lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2 hNM
  have hlb : ∀ n ∈ fromGapFiber g A N b, n - b < M := fun n hn => lt_of_le_of_lt (Nat.sub_le n b)
    (lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2 hNM)
  rw [Finset.sum_congr rfl (fun j _ => by {
      rw [inv_pow_mul_fromGapPoly_root g M_0 A N M b j h_rec hA hM hζ, fromGapPoly] }),
    dft_bilinear_finset_eq _ _ (fun m => m) (fun n => n - b) hM hζ hla hlb,
    Finset.filter_congr (fun _ _ => eq_comm)]
  rfl
}

/-- **Cross-Fiber Spectral Inner Product (`a ≠ b`)**: same-head and same-anchor terms vanish,
leaving `-(M : ℂ) * #(fromBidirChainPairs g A N a b)`. -/
theorem cross_fiber_spectral_inner_eq_of_ne (g : ℕ → ℕ) (M_0 A N M a b : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b)
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ((1 - (ζ ^ j)⁻¹ ^ a) * fromGapPoly g A N a (ζ ^ j)) *
        starRingEnd ℂ ((1 - (ζ ^ j)⁻¹ ^ b) * fromGapPoly g A N b (ζ ^ j)) =
      -(M : ℂ) * ((fromBidirChainPairs g A N a b).card : ℂ) := by {
  have hortho := cross_fiber_head_and_anchor_ortho g M_0 A N M a b h_rec hA ha hb hne hM hNM hζ
  have hc_ab := cross_fiber_head_anchor_corr_eq g M_0 A N M a b h_rec hA hM hNM hζ
  have hc_ba : ∑ j ∈ Finset.range M, ((ζ ^ j)⁻¹ ^ a * fromGapPoly g A N a (ζ ^ j)) *
      starRingEnd ℂ (fromGapPoly g A N b (ζ ^ j)) =
      (M : ℂ) * ((fromChainTransPairs g A N b a).card : ℂ) := by {
    have h_conj : ∀ u v : ℂ, u * starRingEnd ℂ v = starRingEnd ℂ (v * starRingEnd ℂ u) :=
      fun u v => by { rw [map_mul, Complex.conj_conj, mul_comm] }
    rw [Finset.sum_congr rfl (fun j _ => h_conj _ _), ← map_sum,
      cross_fiber_head_anchor_corr_eq g M_0 A N M b a h_rec hA hM hNM hζ,
      map_mul, map_natCast, map_natCast]
  }
  have h_alg : ∀ x y p q : ℂ, ((1 - p) * x) * starRingEnd ℂ ((1 - q) * y) =
      (x * starRingEnd ℂ y + (p * x) * starRingEnd ℂ (q * y)) -
        x * starRingEnd ℂ (q * y) - (p * x) * starRingEnd ℂ y := fun x y p q => by {
    simp only [sub_mul, one_mul, map_sub]
    ring
  }
  rw [Finset.sum_congr rfl (fun j _ => h_alg _ _ _ _), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hortho.1, hortho.2, hc_ab, hc_ba,
    fromBidirChainPairs_card_eq g M_0 A N a b h_rec hA ha hb]
  push_cast
  ring
}

/-- **Exact Ordered Cross-Fiber Inner Product & Orthogonality Criterion (`1 ≤ a < b`)**:
reduces to directed 2-link transitions (`n - b = m` or `m - a = n`) and vanishes iff empty. -/
theorem isVanEckFrom_cross_fiber_spectral_inner_lt (g : ℕ → ℕ) (M_0 A N M a b : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hab : a < b)
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ((1 - (ζ ^ j)⁻¹ ^ a) * fromGapPoly g A N a (ζ ^ j)) *
        starRingEnd ℂ ((1 - (ζ ^ j)⁻¹ ^ b) * fromGapPoly g A N b (ζ ^ j)) =
      -(M : ℂ) * (((fromChainTransPairs g A N a b).card : ℂ) +
        ((fromChainTransPairs g A N b a).card : ℂ)) ∧
    (∑ j ∈ Finset.range M, ((1 - (ζ ^ j)⁻¹ ^ a) * fromGapPoly g A N a (ζ ^ j)) *
        starRingEnd ℂ ((1 - (ζ ^ j)⁻¹ ^ b) * fromGapPoly g A N b (ζ ^ j)) = 0 ↔
      fromBidirChainPairs g A N a b = ∅) := by {
  have hb : 1 ≤ b := by { omega }
  have h_main := cross_fiber_spectral_inner_eq_of_ne g M_0 A N M a b h_rec hA ha hb
    (by { omega }) hM hNM hζ
  refine ⟨?_, ?_⟩
  · rw [h_main, fromBidirChainPairs_card_eq g M_0 A N a b h_rec hA ha hb]
    push_cast
    ring
  · rw [h_main, mul_eq_zero, neg_eq_zero]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by { omega })
    simp only [hM_ne, false_or, Nat.cast_eq_zero, Finset.card_eq_zero]
}

/-- **Two-Fiber Combined `L^2` Energy & Pythagorean Deficit Law (`1 ≤ a < b`)**: distinct weighted
gap fibers interfere purely destructively across `M`-th roots (`N ≤ M`). -/
theorem cross_fiber_two_sum_parseval_deficit (g : ℕ → ℕ) (M_0 A N M a b : ℕ) {ζ : ℂ}
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (ha : 1 ≤ a) (hab : a < b)
    (hM : 1 ≤ M) (hNM : N ≤ M) (hζ : IsPrimitiveRoot ζ M) :
    ∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ a) * fromGapPoly g A N a (ζ ^ j) +
        (1 - (ζ ^ j)⁻¹ ^ b) * fromGapPoly g A N b (ζ ^ j)‖ ^ 2 =
      (∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ a) * fromGapPoly g A N a (ζ ^ j)‖ ^ 2) +
        (∑ j ∈ Finset.range M, ‖(1 - (ζ ^ j)⁻¹ ^ b) * fromGapPoly g A N b (ζ ^ j)‖ ^ 2) -
        2 * (M : ℝ) * ((fromBidirChainPairs g A N a b).card : ℝ) := by {
  have h_inner := cross_fiber_spectral_inner_eq_of_ne g M_0 A N M a b h_rec hA ha
    (by { omega }) (by { omega }) hM hNM hζ
  have h_norm : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := fun w => by {
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  }
  have h_add_sq : ∀ u v : ℂ, (‖u + v‖ : ℂ) ^ 2 = ((‖u‖ : ℂ) ^ 2 + (‖v‖ : ℂ) ^ 2) +
      (u * starRingEnd ℂ v + starRingEnd ℂ (u * starRingEnd ℂ v)) := fun u v => by {
    rw [h_norm, h_norm, h_norm, map_add]
    conv_rhs => rw [map_mul (starRingEnd ℂ) u, Complex.conj_conj]
    ring
  }
  apply Complex.ofReal_inj.mp
  push_cast
  rw [Finset.sum_congr rfl (fun j _ => h_add_sq _ _), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum, h_inner,
    map_mul, map_neg, map_natCast, map_natCast]
  ring
}

end R04Sub08
