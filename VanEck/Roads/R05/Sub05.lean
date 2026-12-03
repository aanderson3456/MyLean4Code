import Roads.Road05_ForbiddenSetsAndPalettes

/-!
# Sub-Road 05.05 — Even-Only Tails (`g m % 2 = 0`) & `2ℕ \ {2}` Parity-Subtrack Decoupling

Studies `OnlyEvenFrom g N_0` (`∀ m ≥ N_0, g m % 2 = 0`) and `EvenGeFourFrom g N_0`
(`∀ m ≥ N_0, g m = 0 ∨ (4 ≤ g m ∧ g m % 2 = 0)`): complete stutter-freeness, strict parity
preservation decoupling even and odd indices into non-interacting return forests, subtrack
`2`-window injectivity, `0`-spacing `z_2 - z_1 ≥ 4`, and independent subtrack conservation laws.
-/

namespace R05Sub05

/-- Tail predicate asserting that `g m` is even for every index `m ≥ N_0`. -/
def OnlyEvenFrom (g : ℕ → ℕ) (N_0 : ℕ) : Prop := ∀ m ≥ N_0, g m % 2 = 0

/-- Tail predicate asserting `g m ∈ {0} ∪ {4, 6, 8, ...}` (`2ℕ \ {2}`) for every `m ≥ N_0`. -/
def EvenGeFourFrom (g : ℕ → ℕ) (N_0 : ℕ) : Prop := ∀ m ≥ N_0, g m = 0 ∨ (4 ≤ g m ∧ g m % 2 = 0)

/-- Parity-`r` subtrack of the post-cut window `[A, N)`. -/
def subtrackIco (r A N : ℕ) : Finset ℕ := (Finset.Ico A N).filter (fun m => m % 2 = r % 2)

/-- Parity-`r` positive-link indices `m ∈ [A, N)` with `0 < g (m + 1)`. -/
def subtrackPosIdx (g : ℕ → ℕ) (r A N : ℕ) : Finset ℕ :=
  (fromPosIdx g A N).filter (fun m => m % 2 = r % 2)

/-- Parity-`r` birth indices `m ∈ [A, N)` with `g (m + 1) = 0`. -/
def subtrackZeroIdx (g : ℕ → ℕ) (r A N : ℕ) : Finset ℕ :=
  (fromZeroIdx g A N).filter (fun m => m % 2 = r % 2)

/-- Parity-`r` frontier indices `p ∈ [A, N)` with no later occurrence in `(p, N)`. -/
def subtrackLastIdx (g : ℕ → ℕ) (r A N : ℕ) : Finset ℕ :=
  (fromLastIdx g A N).filter (fun p => p % 2 = r % 2)

/-- Parity-`r` pre-cut anchors `p < A` whose values reappear in `[A, N)`. -/
def subtrackPreAnchorIdx (g : ℕ → ℕ) (r A N : ℕ) : Finset ℕ :=
  (fromPreAnchorIdx g A N).filter (fun p => p % 2 = r % 2)

/-- **Equivalence & Small-Gap Exclusion**: `EvenGeFourFrom` is `OnlyEvenFrom` plus `2`-freeness,
excluding `1` under `OnlyEvenFrom` and excluding `{1, 2, 3}` under `EvenGeFourFrom`. -/
theorem evenGeFourFrom_iff_and_small_exclusion (g : ℕ → ℕ) (N_0 : ℕ) :
    (EvenGeFourFrom g N_0 ↔ (OnlyEvenFrom g N_0 ∧ ∀ m ≥ N_0, g m ≠ 2)) ∧
      (OnlyEvenFrom g N_0 → ∀ m ≥ N_0, g m ≠ 1 ∧ (0 < g m → 2 ≤ g m)) ∧
      (EvenGeFourFrom g N_0 → ∀ m ≥ N_0, g m = 0 ∨ 3 < g m) := by {
  refine ⟨⟨fun h4 => ⟨fun m hm => ?_, fun m hm => ?_⟩, fun ⟨hev, hn2⟩ m hm => ?_⟩,
    fun hev m hm => ?_, fun h4 m hm => ?_⟩
  · have h := h4 m hm
    omega
  · have h := h4 m hm
    omega
  · have h1 := hev m hm
    have h2 := hn2 m hm
    omega
  · have h := hev m hm
    omega
  · have h := h4 m hm
    omega
}

/-- **Complete Stutter-Freeness**: under `OnlyEvenFrom g N_0`, `1` never occurs from `N_0` onward
and no two consecutive terms `g k, g (k + 1)` can be equal once `M_0 ≤ k + 1` and `N_0 ≤ k + 2`. -/
theorem onlyEvenFrom_complete_stutter_free (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0) :
    (∀ m ≥ N_0, g m ≠ 1) ∧ (∀ k, M_0 ≤ k + 1 → N_0 ≤ k + 2 → g k ≠ g (k + 1)) ∧
      (∀ k ≥ max M_0 N_0, g k ≠ g (k + 1)) := by {
  have h_stut : ∀ k, M_0 ≤ k + 1 → N_0 ≤ k + 2 → g k ≠ g (k + 1) := fun k hM hN heq => by {
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 k (k + 1) h_rec hM (by { omega }) heq
      (fun _ hj1 hj2 => by { omega })
    have hev2 := h_ev (k + 2) hN
    change g (k + 2) = (k + 1) - k at hgap
    omega
  }
  refine ⟨fun m hm => ?_, h_stut, fun k hk => h_stut k (by { omega }) (by { omega })⟩
  have hm_ev := h_ev m hm
  omega
}

/-- **Strict Parity Preservation on Back-Pointers**: for every post-cut step `m` (`M_0 ≤ m` and
`N_0 ≤ m + 1`), `(m - g (m + 1)) % 2 = m % 2`, decoupling positive links by index parity. -/
lemma onlyEvenFrom_backPtr_parity_eq (g : ℕ → ℕ) (M_0 N_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0) (hm : M_0 ≤ m) (hN : N_0 ≤ m + 1) :
    (m - g (m + 1)) % 2 = m % 2 ∧
      (0 < g (m + 1) → g (m + 1) ≤ m ∧ g (m - g (m + 1)) = g m ∧
        (m - g (m + 1)) % 2 = m % 2 ∧ ∀ k, m - g (m + 1) < k → k < m → g k ≠ g m) := by {
  have hle := isVanEckFrom_succ_le g M_0 m h_rec hm
  have hev1 := h_ev (m + 1) hN
  have hpar : (m - g (m + 1)) % 2 = m % 2 := by { omega }
  refine ⟨hpar, fun hpos => ?_⟩
  have hl := isVanEckFrom_pos_link g M_0 m h_rec hm hpos
  exact ⟨hl.1, hl.2.1, hpar, hl.2.2⟩
}

/-- **Global Post-Cut Parity Decoupling of Values**: in any `OnlyEvenFrom` tail, equal values at
indices `i, j ≥ max M_0 N_0` must share the same index parity (`i % 2 = j % 2`). -/
theorem onlyEvenFrom_same_parity_of_eq (g : ℕ → ℕ) (M_0 N_0 i j : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0)
    (hi : max M_0 N_0 ≤ i) (hj : max M_0 N_0 ≤ j) (heq : g i = g j) :
    i % 2 = j % 2 := by {
  have h_le : ∀ d a b, b - a = d → max M_0 N_0 ≤ a → a ≤ b → g a = g b → a % 2 = b % 2 :=
    fun d => Nat.strong_induction_on d (fun d ih a b hd ha hab hgab => by {
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hpos : 0 < g (b + 1) :=
          (isVanEckFrom_pos_iff_seen g M_0 b h_rec (by { omega })).mpr ⟨a, hlt, hgab⟩
        rcases (onlyEvenFrom_backPtr_parity_eq g M_0 N_0 b h_rec h_ev
          (by { omega }) (by { omega })).2 hpos with ⟨hble, hg_bp, hpar_b, hno⟩
        have hap : a ≤ b - g (b + 1) := by_contra (fun hlt_p => hno a (by { omega }) hlt hgab)
        exact (ih ((b - g (b + 1)) - a) (by { omega }) a (b - g (b + 1)) rfl ha hap
          (hgab.trans hg_bp.symm)).trans hpar_b
    })
  rcases le_total i j with hij | hji
  · exact h_le (j - i) i j rfl hi hij heq
  · exact (h_le (i - j) j i rfl hj hji heq.symm).symm
}

/-- **Disjoint Subtrack Palettes, Intrinsic Frontiers & Subtrack Image Cardinality**. -/
theorem onlyEvenFrom_palette_disjoint_and_lastIdx (g : ℕ → ℕ) (M_0 N_0 r A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0) (hA : max M_0 N_0 ≤ A) :
    Disjoint ((subtrackIco 0 A N).image g) ((subtrackIco 1 A N).image g) ∧
      subtrackLastIdx g r A N =
        (subtrackIco r A N).filter (fun p => ∀ q ∈ subtrackIco r A N, p < q → g q ≠ g p) ∧
      ((subtrackIco r A N).image g).card = (subtrackLastIdx g r A N).card := by {
  refine ⟨Finset.disjoint_left.mpr (fun v hv0 hv1 => ?_), Finset.ext (fun p => ?_), ?_⟩
  · rcases Finset.mem_image.mp hv0 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv1 with ⟨j, hj, hj_eq⟩
    have hi_f := Finset.mem_filter.mp hi
    have hj_f := Finset.mem_filter.mp hj
    have hp := onlyEvenFrom_same_parity_of_eq g M_0 N_0 i j h_rec h_ev
      (by { have h := (Finset.mem_Ico.mp hi_f.1).1
            omega }) (by { have h := (Finset.mem_Ico.mp hj_f.1).1
                           omega }) hj_eq.symm
    omega
  · simp only [subtrackLastIdx, fromLastIdx, subtrackIco, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_Ioo]
    refine ⟨fun ⟨⟨hp_i, hp_n⟩, hp_r⟩ => ⟨⟨hp_i, hp_r⟩, fun q ⟨hq_i, _⟩ hpq => hp_n q ⟨hpq, hq_i.2⟩⟩,
      fun ⟨⟨hp_i, hp_r⟩, hp_sub⟩ => ⟨⟨hp_i, fun q hq hqp => ?_⟩, hp_r⟩⟩
    have hp := onlyEvenFrom_same_parity_of_eq g M_0 N_0 p q h_rec h_ev
      (by { omega }) (by { omega }) hqp.symm
    exact hp_sub q ⟨⟨by { omega }, hq.2⟩, hp.symm.trans hp_r⟩ hq.1 hqp
  · symm
    refine Finset.card_nbij g (fun p hp => Finset.mem_image_of_mem g (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩))
      (fun p1 h1 p2 h2 heq => ?_) (fun v hv => ?_)
    · have f1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have f2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      rcases lt_trichotomy p1 p2 with hlt | h_eq | hgt
      · exact absurd heq.symm (f1.2 p2 (Finset.mem_Ioo.mpr ⟨hlt, (Finset.mem_Ico.mp f2.1).2⟩))
      · exact h_eq
      · exact absurd heq (f2.2 p1 (Finset.mem_Ioo.mpr ⟨hgt, (Finset.mem_Ico.mp f1.1).2⟩))
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨q, hq, rfl⟩
      have hqf := Finset.mem_filter.mp hq
      have hqi := Finset.mem_Ico.mp hqf.1
      let S := (Finset.Ico A N).filter (fun i => g i = g q)
      have hmx := Finset.mem_filter.mp (Finset.max'_mem S ⟨q, Finset.mem_filter.mpr ⟨hqf.1, rfl⟩⟩)
      have hmxi := Finset.mem_Ico.mp hmx.1
      have hp := onlyEvenFrom_same_parity_of_eq g M_0 N_0 _ q h_rec h_ev
        (by { omega }) (by { omega }) hmx.2
      refine ⟨_, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmx.1,
        fun t ht hgt => ?_⟩, hp.trans hqf.2⟩), hmx.2⟩
      have hti := Finset.mem_Ioo.mp ht
      have hle := Finset.le_max' S t (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, hti.2⟩, hgt.trans hmx.2⟩)
      omega
}

/-- **Subtrack `2`-Window & Full `4`-Window Injectivity under `EvenGeFourFrom`**: every full
`4`-term block `[i, i + 3]` and every parity-subtrack `2`-window `{k, k + 1}` is injective. -/
theorem evenGeFourFrom_subtrack_two_window_inj (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ge4 : EvenGeFourFrom g N_0) :
    (∀ i, max M_0 N_0 ≤ i → Set.InjOn g (Finset.Icc i (i + 3) : Set ℕ)) ∧
      (∀ r k, max M_0 N_0 ≤ 2 * k + r →
        Set.InjOn (fun t => g (2 * t + r)) (Finset.Icc k (k + 1) : Set ℕ) ∧
          g (2 * k + r) ≠ g (2 * (k + 1) + r)) := by {
  have h_free : ∀ m > N_0, g m = 0 ∨ 3 < g m :=
    fun m hm => (evenGeFourFrom_iff_and_small_exclusion g N_0).2.2 h_ge4 m (by { omega })
  have hinj4 : ∀ i, max M_0 N_0 ≤ i → Set.InjOn g (Finset.Icc i (i + 3) : Set ℕ) :=
    fun i hi x hx y hy heq => by {
      have hxi := Finset.mem_Icc.mp hx
      have hyi := Finset.mem_Icc.mp hy
      rcases lt_trichotomy x y with hlt | h_eq | hgt
      · exact False.elim (isVanEckFrom_small_interval_free_window_inj g M_0 N_0 3 x y
          h_rec h_free (by { omega }) hlt (by { omega }) heq)
      · exact h_eq
      · exact False.elim (isVanEckFrom_small_interval_free_window_inj g M_0 N_0 3 y x
          h_rec h_free (by { omega }) hgt (by { omega }) heq.symm)
    }
  refine ⟨hinj4, fun r k hk => ⟨fun x hx y hy heq => ?_,
    isVanEckFrom_small_interval_free_window_inj g M_0 N_0 3 (2 * k + r) (2 * (k + 1) + r)
      h_rec h_free hk (by { omega }) (by { omega })⟩⟩
  have hxi := Finset.mem_Icc.mp hx
  have hyi := Finset.mem_Icc.mp hy
  have h2 : 2 * x + r = 2 * y + r := hinj4 (2 * k + r) hk
    (Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩)
    (Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩) heq
  omega
}

/-- **Even `0`-Spacing `z_2 - z_1 ≥ 4` & Quarter Zero-Density Bound under `EvenGeFourFrom`**. -/
theorem evenGeFourFrom_zero_spacing_and_density (g : ℕ → ℕ) (M_0 N_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ge4 : EvenGeFourFrom g N_0) :
    (∀ z_1 z_2, max M_0 N_0 ≤ z_1 → z_1 < z_2 → g z_1 = 0 → g z_2 = 0 →
        4 ≤ z_2 - z_1 ∧ (z_2 - z_1) % 2 = 0) ∧
      (∀ a L, max M_0 N_0 ≤ a →
        4 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ L + 3) := by {
  have h_ev : OnlyEvenFrom g N_0 := (evenGeFourFrom_iff_and_small_exclusion g N_0).1.mp h_ge4 |>.1
  have h_free : ∀ m > N_0, g m = 0 ∨ 3 < g m :=
    fun m hm => (evenGeFourFrom_iff_and_small_exclusion g N_0).2.2 h_ge4 m (by { omega })
  refine ⟨fun z_1 z_2 hz1 hlt hz1_0 hz2_0 => ⟨?_, ?_⟩,
    fun a L ha => isVanEckFrom_small_interval_free_zeros_window_bound g M_0 N_0 3 a L
      h_rec h_free ha⟩
  · by_contra hlt4
    exact isVanEckFrom_small_interval_free_window_inj g M_0 N_0 3 z_1 z_2 h_rec h_free
      hz1 hlt (by { omega }) (hz1_0.trans hz2_0.symm)
  · have hpar := onlyEvenFrom_same_parity_of_eq g M_0 N_0 z_1 z_2 h_rec h_ev hz1
      (by { omega }) (hz1_0.trans hz2_0.symm)
    omega
}

/-- **Independent Even/Odd Subtrack Return-Forest Conservation Law**: for every `r` and every
`AddCommGroup`-valued test function `h`, the parity-`r` subtrack telescopes independently. -/
theorem onlyEvenFrom_subtrack_sum_chain_diff_eq {M : Type*} [AddCommGroup M]
    (g : ℕ → ℕ) (M_0 N_0 r A N : ℕ) (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0)
    (hM : M_0 ≤ A) (hN : N_0 ≤ A + 1) (h : ℕ → M) :
    ∑ m ∈ subtrackIco r A N, (h m - h (m - g (m + 1))) =
        ∑ p ∈ subtrackLastIdx g r A N, h p - ∑ m ∈ subtrackZeroIdx g r A N, h m -
          ∑ p ∈ subtrackPreAnchorIdx g r A N, h p ∧
      ∑ m ∈ subtrackPosIdx g r A N, (h m - h (m - g (m + 1))) =
        ∑ m ∈ subtrackIco r A N, (h m - h (m - g (m + 1))) := by {
  let hr : ℕ → M := fun k => if k % 2 = r % 2 then h k else 0
  have h_tot := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hM hr
  have h_lhs : ∑ m ∈ Finset.Ico A N, (hr m - hr (m - g (m + 1))) =
      ∑ m ∈ subtrackIco r A N, (h m - h (m - g (m + 1))) := by {
    rw [subtrackIco, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmi := Finset.mem_Ico.mp hm
    have hpar := (onlyEvenFrom_backPtr_parity_eq g M_0 N_0 m h_rec h_ev
      (by { omega }) (by { omega })).1
    by_cases hmr : m % 2 = r % 2
    · simp [hr, hmr, hpar]
    · simp [hr, hmr, hpar]
  }
  rw [h_lhs] at h_tot
  rw [subtrackLastIdx, subtrackZeroIdx, subtrackPreAnchorIdx]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at h_tot
  refine ⟨h_tot, ?_⟩
  have hp_eq : subtrackPosIdx g r A N = (subtrackIco r A N).filter (fun m => 0 < g (m + 1)) := by {
    ext m
    simp [subtrackPosIdx, fromPosIdx, subtrackIco, and_right_comm]
  }
  rw [hp_eq, ← Finset.sum_filter_add_sum_filter_not (subtrackIco r A N) (fun m => 0 < g (m + 1))]
  have hz0 : ∑ m ∈ (subtrackIco r A N).filter (fun m => ¬ 0 < g (m + 1)),
      (h m - h (m - g (m + 1))) = 0 := Finset.sum_eq_zero (fun m hm => by {
    have hnot := (Finset.mem_filter.mp hm).2
    rw [(by { omega } : g (m + 1) = 0), Nat.sub_zero, sub_self]
  })
  rw [hz0, add_zero]
}

/-- **Independent Subtrack Count, Distinct-Value & First-Moment Gap-Sum Conservation**. -/
theorem onlyEvenFrom_subtrack_card_and_sum_conservation (g : ℕ → ℕ) (M_0 N_0 r A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0) (hA : max M_0 N_0 ≤ A) :
    (subtrackLastIdx g r A N).card =
        (subtrackZeroIdx g r A N).card + (subtrackPreAnchorIdx g r A N).card ∧
      ((subtrackIco r A N).image g).card =
        (subtrackZeroIdx g r A N).card + (subtrackPreAnchorIdx g r A N).card ∧
      ∑ m ∈ subtrackIco r A N, g (m + 1) + ∑ m ∈ subtrackZeroIdx g r A N, m +
          ∑ p ∈ subtrackPreAnchorIdx g r A N, p = ∑ p ∈ subtrackLastIdx g r A N, p := by {
  have hc := (onlyEvenFrom_subtrack_sum_chain_diff_eq g M_0 N_0 r A N h_rec h_ev
    (by { omega }) (by { omega }) (fun _ => (1 : ℤ))).1
  simp only [sub_self, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hcard : (subtrackLastIdx g r A N).card =
      (subtrackZeroIdx g r A N).card + (subtrackPreAnchorIdx g r A N).card := by { omega }
  have himg := (onlyEvenFrom_palette_disjoint_and_lastIdx g M_0 N_0 r A N h_rec h_ev hA).2.2
  have hs := (onlyEvenFrom_subtrack_sum_chain_diff_eq g M_0 N_0 r A N h_rec h_ev
    (by { omega }) (by { omega }) (fun k => (k : ℤ))).1
  have hs_id : ∑ m ∈ subtrackIco r A N, ((m : ℤ) - ((m - g (m + 1) : ℕ) : ℤ)) =
      ∑ m ∈ subtrackIco r A N, (g (m + 1) : ℤ) := Finset.sum_congr rfl (fun m hm => by {
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    omega
  })
  rw [hs_id] at hs
  refine ⟨hcard, himg.trans hcard, ?_⟩
  zify
  linarith
}

/-- Exact cardinality `(subtrackIco r A (A + 2 * L)).card = L` of an even-span subtrack window. -/
lemma subtrackIco_card_even_span (r A L : ℕ) : (subtrackIco r A (A + 2 * L)).card = L := by {
  induction L with
  | zero => simp [subtrackIco]
  | succ L ih =>
    have h_ins : Finset.Ico A (A + 2 * (L + 1)) =
        insert (A + 2 * L + 1) (insert (A + 2 * L) (Finset.Ico A (A + 2 * L))) := by {
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    }
    rw [subtrackIco, h_ins, Finset.filter_insert, Finset.filter_insert, ← subtrackIco]
    by_cases hb : (A + 2 * L) % 2 = r % 2
    · have hb1 : (A + 2 * L + 1) % 2 ≠ r % 2 := by { omega }
      have hnm : A + 2 * L ∉ subtrackIco r A (A + 2 * L) := fun hm =>
        (ne_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2) rfl
      rw [if_neg hb1, if_pos hb, Finset.card_insert_of_notMem hnm, ih]
    · have hb1 : (A + 2 * L + 1) % 2 = r % 2 := by { omega }
      have hnm : A + 2 * L + 1 ∉ subtrackIco r A (A + 2 * L) := fun hm => by {
        have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
        omega
      }
      rw [if_pos hb1, if_neg hb, Finset.card_insert_of_notMem hnm, ih]
}

/-- **Zero-Free Subtrack Existence & Pre-Anchor Squeeze**: one parity subtrack has zero births
(`subtrackZeroIdx = ∅`), capping `#image` by `#Pre` and forcing `4 * L ≤ #Pre * (A + 2 * L)`. -/
theorem onlyEvenFrom_zeroFree_subtrack_squeeze (g : ℕ → ℕ) (M_0 N_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g N_0) (hA : max M_0 N_0 ≤ A) :
    ∃ r < 2, (∀ N, subtrackZeroIdx g r A N = ∅ ∧
        ((subtrackIco r A N).image g).card = (subtrackPreAnchorIdx g r A N).card) ∧
      (EvenGeFourFrom g N_0 → ∀ L,
        4 * L ≤ (subtrackPreAnchorIdx g r A (A + 2 * L)).card * (A + 2 * L)) := by {
  classical
  have hex_r : ∃ r < 2, ∀ m ≥ A, m % 2 = r → g (m + 1) ≠ 0 := by {
    by_cases hz : ∃ n, A + 1 ≤ n ∧ g n = 0
    · rcases hz with ⟨n0, hn0, hn0_0⟩
      refine ⟨n0 % 2, Nat.mod_lt n0 (by { decide }), fun m hm hmr hm0 => ?_⟩
      have hp := onlyEvenFrom_same_parity_of_eq g M_0 N_0 n0 (m + 1) h_rec h_ev
        (by { omega }) (by { omega }) (hn0_0.trans hm0.symm)
      omega
    · exact ⟨0, by { decide }, fun m hm _ hm0 => hz ⟨m + 1, by { omega }, hm0⟩⟩
  }
  rcases hex_r with ⟨r, hr2, hno0⟩
  have hrmod : r % 2 = r := Nat.mod_eq_of_lt hr2
  have hemp : ∀ N, subtrackZeroIdx g r A N = ∅ := fun N => Finset.eq_empty_iff_forall_notMem.mpr
    (fun m hm => hno0 m (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
      ((Finset.mem_filter.mp hm).2.trans hrmod)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2)
  refine ⟨r, hr2, fun N => ⟨hemp N, ?_⟩, fun hge4 L => ?_⟩
  · have hc := (onlyEvenFrom_subtrack_card_and_sum_conservation g M_0 N_0 r A N h_rec h_ev hA).2.1
    rw [hemp N, Finset.card_empty, zero_add] at hc
    exact hc
  · have hc := onlyEvenFrom_subtrack_card_and_sum_conservation g M_0 N_0 r A (A + 2 * L)
      h_rec h_ev hA
    have hlow : 4 * L ≤ ∑ m ∈ subtrackIco r A (A + 2 * L), g (m + 1) :=
      le_trans (le_of_eq (by { rw [Finset.sum_const, smul_eq_mul, subtrackIco_card_even_span,
        mul_comm] })) (Finset.sum_le_sum (fun m hm => (hge4 (m + 1) (by {
        have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        omega })).resolve_left (hno0 m (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
        ((Finset.mem_filter.mp hm).2.trans hrmod)) |>.1))
    have hup : ∑ p ∈ subtrackLastIdx g r A (A + 2 * L), p ≤
        (subtrackLastIdx g r A (A + 2 * L)).card * (A + 2 * L) :=
      le_trans (Finset.sum_le_sum (fun p hp => le_of_lt
        (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2))
        (by { rw [Finset.sum_const, smul_eq_mul] })
    have hc0 := hc.1
    rw [hemp (A + 2 * L), Finset.card_empty, zero_add] at hc0
    rw [hc0] at hup
    have hsum := hc.2.2
    omega
}

/-- **Low-Cut `EvenGeFourFrom` Impossibility (`max M_0 N_0 ≤ 2`) & `vanEckNthTerm` Squeeze**. -/
theorem evenGeFourFrom_low_cut_and_forest_squeeze (N_0 N : ℕ) :
    (∀ (g : ℕ → ℕ) (M_0 : ℕ), IsVanEckFrom g M_0 → max M_0 N_0 ≤ 2 → ¬ EvenGeFourFrom g N_0) ∧
      (EvenGeFourFrom vanEckNthTerm (N_0 + 1) →
        4 * (N - (posZeroIndices N).card - N_0) ≤
          (posZeroIndices N).card * (N - (posZeroIndices N).card)) := by {
  refine ⟨fun g M_0 h_rec h2 hge4 => ?_, fun hge4 => small_interval_free_forest_squeeze 3 N_0 N
    (fun m hm => (evenGeFourFrom_iff_and_small_exclusion vanEckNthTerm (N_0 + 1)).2.2 hge4 m
      (by { omega }))⟩
  have h_ev : OnlyEvenFrom g N_0 := (evenGeFourFrom_iff_and_small_exclusion g N_0).1.mp hge4 |>.1
  rcases onlyEvenFrom_zeroFree_subtrack_squeeze g M_0 N_0 2 h_rec h_ev h2 with ⟨r, hr2, _, hsq⟩
  have hbd : 4 * 2 ≤ (subtrackPreAnchorIdx g r 2 6).card * 6 := hsq hge4 2
  have h_sub : subtrackPreAnchorIdx g r 2 6 ⊆ (Finset.range 2).filter (fun p => p % 2 = r % 2) :=
    fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hle1 : ((Finset.range 2).filter (fun p => p % 2 = r % 2)).card ≤ 1 := by {
    rcases (by { omega } : r = 0 ∨ r = 1) with rfl | rfl
    · decide
    · decide
  }
  have hc_le := le_trans (Finset.card_le_card h_sub) hle1
  omega
}

end R05Sub05
