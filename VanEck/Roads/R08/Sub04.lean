/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 08.04: Rational Sublinear-`LimSup` (`q * g n < p * n`) Cutoff & Forever-Death Bounds.
-/
import Roads.Road08_DormancyAndGrowthJump

namespace R08Sub04

/-- Exact post-cutoff anchor horizon `B = ⌊(q * A - 1) / (q - p)⌋` for rational slope `p / q`. -/
def rationalCutoff (p q A : ℕ) : ℕ := (q * A - 1) / (q - p)

/-- Distinct symbols appearing in `g` strictly before cut `A` (`[0, A)`). -/
def seenBefore (g : ℕ → ℕ) (A : ℕ) : Finset ℕ := (Finset.range A).image g

open Classical in
/-- Symbols seen before `A` that reappear at or after `A`. -/
noncomputable def survivingSeen (g : ℕ → ℕ) (A : ℕ) : Finset ℕ :=
  (seenBefore g A).filter (fun v => ∃ m ≥ A, g m = v)

open Classical in
/-- Symbols seen before `A` that are permanently extinct from `A` onward. -/
noncomputable def deadSeen (g : ℕ → ℕ) (A : ℕ) : Finset ℕ :=
  (seenBefore g A).filter (fun v => ∀ m ≥ A, g m ≠ v)

/-- Exact arithmetic & phase-transition anatomy of `rationalCutoff p q A` (`0 < p < q`). -/
lemma rationalCutoff_anatomy {p q : ℕ} (hp : 0 < p) (hpq : p < q) (A : ℕ) :
    A ≤ rationalCutoff p q A ∧ rationalCutoff p q A = A + (p * A - 1) / (q - p) ∧
      rationalCutoff p q A - A = (p * A - 1) / (q - p) ∧
      ∀ m ≥ A, (m < rationalCutoff p q A ↔ ∃ i < A, q * (m - i) < p * (m + 1)) := by {
  unfold rationalCutoff
  have hd : 0 < q - p := by { omega }
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp only [Nat.mul_zero, Nat.zero_sub, Nat.zero_div, Nat.zero_add, le_rfl, true_and]
    exact fun m _ => ⟨fun h => by { omega }, fun ⟨_, hi, _⟩ => by { omega }⟩
  · have hpA : 1 ≤ p * A := Nat.mul_pos hp hA
    have hq_add : p + (q - p) = q := by { omega }
    have hqA : q * A = p * A + A * (q - p) := by { nlinarith }
    have hdiv : (q * A - 1) / (q - p) = A + (p * A - 1) / (q - p) := by {
      rw [(by { omega } : q * A - 1 = (p * A - 1) + A * (q - p)),
        Nat.add_mul_div_right _ _ hd, Nat.add_comm] }
    refine ⟨hdiv.symm ▸ Nat.le_add_right A _, hdiv, hdiv.symm ▸ Nat.add_sub_cancel_left A _,
      fun m hmA => ?_⟩
    have heuc := Nat.div_add_mod (q * A - 1) (q - p)
    have hmod := Nat.mod_lt (q * A - 1) hd
    have hqA1 : (q * A - 1) + 1 = q * A := by { omega }
    refine ⟨fun hm_lt => ⟨A - 1, by { omega }, ?_⟩, fun ⟨i, hiA, hineq⟩ => by_contra fun hge => ?_⟩
    · have hle_m := Nat.mul_le_mul_left (q - p) (by { omega } : m + 1 ≤ (q * A - 1) / (q - p))
      have hqm : p * (m + 1) + (q - p) * (m + 1) = q * m + q := by { nlinarith }
      have hq_sub : q * (A - 1) + q = q * A := by {
        rw [← mul_add_one, (by { omega } : A - 1 + 1 = A)] }
      have hm_q : q * (m - (A - 1)) + q * (A - 1) = q * m := by {
        rw [← Nat.mul_add, (by { omega } : m - (A - 1) + (A - 1) = m)] }
      omega
    · have hm_sub : (m - i) + i = m := by { omega }
      have hle_m := Nat.mul_le_mul_left (q - p) (by { omega } : (q * A - 1) / (q - p) ≤ m)
      have hi_le := Nat.mul_le_mul_left q (by { omega } : i + 1 ≤ A)
      nlinarith
}

/-- Partition `seenBefore = survivingSeen ⊔ deadSeen`, anchor-image bijection, and filtration. -/
lemma seenBefore_partition_and_filtration (g : ℕ → ℕ) (A M : ℕ) :
    Disjoint (survivingSeen g A) (deadSeen g A) ∧
      survivingSeen g A ∪ deadSeen g A = seenBefore g A ∧
      (seenBefore g A).card = (survivingSeen g A).card + (deadSeen g A).card ∧
      (fromPreAnchorIdx g A M).image g = seenBefore g A ∩ (Finset.Ico A M).image g ∧
      (fromPreAnchorIdx g A M).card = ((fromPreAnchorIdx g A M).image g).card ∧
      (∀ B ≥ A, deadSeen g A ⊆ deadSeen g B) ∧
      ∀ v, (∃ K, v ∈ deadSeen g K) ↔ (∃ i, g i = v) ∧ ∃ K, ∀ m ≥ K, g m ≠ v := by {
  classical
  have hdisj : Disjoint (survivingSeen g A) (deadSeen g A) := Finset.disjoint_left.mpr
    fun v h1 h2 => Exists.elim (Finset.mem_filter.mp h1).2 fun m ⟨hmA, hmv⟩ =>
      (Finset.mem_filter.mp h2).2 m hmA hmv
  have hunion : survivingSeen g A ∪ deadSeen g A = seenBefore g A := Finset.ext fun v => by {
    simp only [survivingSeen, deadSeen, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hv => if hex : ∃ m ≥ A, g m = v then
      Or.inl ⟨hv, hex⟩ else Or.inr ⟨hv, fun m hm hmv => hex ⟨m, hm, hmv⟩⟩⟩ }
  have himg : (fromPreAnchorIdx g A M).image g = seenBefore g A ∩ (Finset.Ico A M).image g :=
    Finset.ext fun v => by {
      simp only [Finset.mem_image, Finset.mem_inter, seenBefore, Finset.mem_range, Finset.mem_Ico]
      refine ⟨fun ⟨i, hi, hgi⟩ => Exists.elim (Finset.mem_filter.mp hi).2.2 fun q0 ⟨hq0, hgq0⟩ =>
        ⟨⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, hgi⟩,
          ⟨q0, Finset.mem_Ico.mp hq0, hgq0.trans hgi⟩⟩,
        fun ⟨⟨i0, hi0, hgi0⟩, ⟨q0, ⟨hq1, hq2⟩, hgq0⟩⟩ => ?_⟩
      cases h_occ : lastOccBeforeFn g A v with
      | none => exact False.elim (((lastOccBeforeFn_eq_none_iff g A v).mp h_occ) i0 hi0 hgi0)
      | some idx =>
        have hsp := lastOccBeforeFn_eq_some_spec g A v idx h_occ
        exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.1, fun r hr =>
          hsp.2.1.symm ▸ hsp.2.2 r (Finset.mem_Ioo.mp hr).1 (Finset.mem_Ioo.mp hr).2,
          ⟨q0, Finset.mem_Ico.mpr ⟨hq1, hq2⟩, hgq0.trans hsp.2.1.symm⟩⟩, hsp.2.1⟩ }
  have hinj : Set.InjOn g (fromPreAnchorIdx g A M : Set ℕ) := fun x hx y hy hxy =>
    by_contra fun hne => (lt_or_gt_of_ne hne).elim
      (fun h => (Finset.mem_filter.mp hx).2.1 y
        (Finset.mem_Ioo.mpr ⟨h, Finset.mem_range.mp (Finset.mem_filter.mp hy).1⟩) hxy.symm)
      (fun h => (Finset.mem_filter.mp hy).2.1 x
        (Finset.mem_Ioo.mpr ⟨h, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩) hxy)
  refine ⟨hdisj, hunion, hunion ▸ Finset.card_union_of_disjoint hdisj, himg,
    (Finset.card_image_of_injOn hinj).symm, fun B hB v hv => Finset.mem_filter.mpr
      ⟨Finset.image_subset_image (fun x hx => Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hx) hB)) (Finset.mem_filter.mp hv).1,
        fun m hm => (Finset.mem_filter.mp hv).2 m (le_trans hB hm)⟩, fun v =>
      ⟨fun ⟨K, hv⟩ => Exists.elim (Finset.mem_image.mp (Finset.mem_filter.mp hv).1)
        fun i ⟨_, hgi⟩ => ⟨⟨i, hgi⟩, ⟨K, (Finset.mem_filter.mp hv).2⟩⟩,
        fun ⟨⟨i, hgi⟩, ⟨K, habs⟩⟩ => ⟨max (i + 1) K, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨i, Finset.mem_range.mpr (by { omega }), hgi⟩,
          fun m hm => habs m (le_trans (le_max_right _ _) hm)⟩⟩⟩⟩
}

/-- Uniform Rational Sublinear Cutoff (`sublinear_limsup_uniform_preAnchor_cutoff` generalized). -/
theorem rational_sublinear_uniform_preAnchor_cutoff (g : ℕ → ℕ) (M_0 N_0 p q A B M : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q)
    (h_sub : ∀ n, N_0 < n → n ≤ M → q * g n < p * n)
    (hB_cut : rationalCutoff p q A ≤ B) (hB_hor : max M_0 N_0 ≤ B) (hBM : B ≤ M) :
    fromPreAnchorIdx g A M = fromPreAnchorIdx g A B := by {
  classical
  refine Finset.Subset.antisymm (fun i hiM => by_contra fun hi_not => ?_)
    (fromPreAnchorIdx_mono g A hBM)
  have hif := Finset.mem_filter.mp hiM
  have hi_lt : i < A := Finset.mem_range.mp hif.1
  rcases hif.2.2 with ⟨q0, hq0, hq0_eq⟩
  rcases exists_next_occ_from g i A M ⟨q0, lt_of_lt_of_le hi_lt (Finset.mem_Ico.mp hq0).1,
      (Finset.mem_Ico.mp hq0).1, (Finset.mem_Ico.mp hq0).2, hq0_eq⟩ with
    ⟨m, him, hAm, hmM, hm_eq, hm_min⟩
  have hBm : B ≤ m := by_contra fun hlt => hi_not (Finset.mem_filter.mpr
    ⟨hif.1, hif.2.1, ⟨m, Finset.mem_Ico.mpr ⟨hAm, by { omega }⟩, hm_eq⟩⟩)
  have hN0 : N_0 ≤ B := le_trans (le_max_right M_0 N_0) hB_hor
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 i m h_rec
    (le_trans (le_trans (le_max_left M_0 N_0) hB_hor) hBm) him hm_eq.symm fun j hij hjm =>
    hm_eq ▸ if hjA : A ≤ j then hm_min j hij hjA hjm
      else hif.2.1 j (Finset.mem_Ioo.mpr ⟨hij, by { omega }⟩)
  have hlt_sub := h_sub (m + 1) (by { omega }) (by { omega })
  rw [hgap] at hlt_sub
  exact absurd (((rationalCutoff_anatomy hp hpq A).2.2.2 m hAm).mpr ⟨i, hi_lt, hlt_sub⟩)
    (by { omega })
}

/-- Exact Fixed-`(p, q)` Anchor-Cutoff Equivalence (`∃ N_0, ∀ n > N_0, q * g n < p * n`). -/
theorem isVanEckFrom_eventually_rational_sublinear_iff_cutoff (g : ℕ → ℕ) (M_0 p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q) :
    (∃ N_0, ∀ n > N_0, q * g n < p * n) ↔ ∃ A_0, ∀ A ≥ A_0, ∀ M ≥ rationalCutoff p q A,
      fromPreAnchorIdx g A M = fromPreAnchorIdx g A (rationalCutoff p q A) := by {
  refine ⟨fun ⟨N_0, h_sub⟩ => ⟨max M_0 N_0, fun A hA M hM =>
    rational_sublinear_uniform_preAnchor_cutoff g M_0 N_0 p q A (rationalCutoff p q A) M h_rec hp
      hpq (fun n hn _ => h_sub n hn) le_rfl (le_trans hA (rationalCutoff_anatomy hp hpq A).1) hM⟩,
    fun ⟨A_0, h_cut⟩ => ?_⟩
  let B_0 := max (max M_0 1) A_0
  refine ⟨rationalCutoff p q B_0 + 1, fun n hn => by_contra fun hge => ?_⟩
  have hB0_le := (rationalCutoff_anatomy hp hpq B_0).1
  have hB0_M0 : M_0 ≤ B_0 := le_trans (le_max_left M_0 1) (le_max_left _ A_0)
  have hB0_pos : 1 ≤ B_0 := le_trans (le_max_right M_0 1) (le_max_left _ A_0)
  have hgn_pos : 0 < g (n - 1 + 1) := by_contra fun h0 => by {
    rw [(by { omega } : n - 1 + 1 = n)] at h0
    rw [(by { omega } : g n = 0), Nat.mul_zero] at hge
    exact hge (Nat.mul_pos hp (by { omega })) }
  have hl := isVanEckFrom_pos_link g M_0 (n - 1) h_rec (by { omega }) hgn_pos
  let i := (n - 1) - g (n - 1 + 1)
  let A := max B_0 (i + 1)
  have hiA : i < A := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right B_0 (i + 1))
  have hcut_le : rationalCutoff p q A ≤ n - 1 := by {
    change rationalCutoff p q (max B_0 (i + 1)) ≤ n - 1
    rcases le_total (i + 1) B_0 with hiB | hBi
    · rw [max_eq_left hiB]
      omega
    · rw [max_eq_right hBi]
      by_contra hlt
      rcases ((rationalCutoff_anatomy hp hpq (i + 1)).2.2.2 (n - 1) (by { omega })).mp
        (by { omega }) with ⟨j, hj_lt, hj_ineq⟩
      have hle_q := Nat.mul_le_mul_left q (by { omega } : n - 1 - i ≤ n - 1 - j)
      have hn1 : n - 1 + 1 = n := by { omega }
      have hgn_eq : g n = n - 1 - i := hn1 ▸ (Nat.sub_sub_self hl.1).symm
      rw [hn1] at hj_ineq
      rw [hgn_eq] at hge
      omega }
  have hAn1 : A ≤ n - 1 := le_trans (rationalCutoff_anatomy hp hpq A).1 hcut_le
  have hi_mem : i ∈ fromPreAnchorIdx g A n := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hiA, fun j hj => hl.2.1 ▸ hl.2.2 j (Finset.mem_Ioo.mp hj).1
      (lt_of_lt_of_le (Finset.mem_Ioo.mp hj).2 hAn1),
      ⟨n - 1, Finset.mem_Ico.mpr ⟨hAn1, by { omega }⟩, hl.2.1.symm⟩⟩
  rw [h_cut A (le_trans (le_max_right _ A_0) (le_max_left B_0 _)) n (by { omega })] at hi_mem
  rcases (Finset.mem_filter.mp hi_mem).2.2 with ⟨r, hr, hreq⟩
  exact hl.2.2 r (lt_of_lt_of_le hiA (Finset.mem_Ico.mp hr).1)
    (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hcut_le) (hreq.trans hl.2.1)
}

/-- Rational Window-Absence Forever-Death: absence on `[A, B)` forces permanent extinction. -/
theorem rational_sublinear_window_absence_forever_death (g : ℕ → ℕ) (M_0 N_0 p q A B v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q) (h_sub : ∀ n > N_0, q * g n < p * n)
    (hB_cut : rationalCutoff p q A ≤ B) (hB_hor : max M_0 N_0 ≤ B)
    (h_seen : ∃ i < A, g i = v) (h_abs : ∀ j, A ≤ j → j < B → g j ≠ v) :
    v ∈ deadSeen g A ∧ ∀ m ≥ A, g m ≠ v := by {
  classical
  rcases h_seen with ⟨i0, hi0, hi0_eq⟩
  have hv_seen : v ∈ seenBefore g A := Finset.mem_image.mpr ⟨i0, Finset.mem_range.mpr hi0, hi0_eq⟩
  have hall : ∀ m ≥ A, g m ≠ v := fun m hm hmv => by {
    have hBm : B ≤ m := by_contra fun hlt => h_abs m hm (by { omega }) hmv
    have hv_in : v ∈ (fromPreAnchorIdx g A (m + 1)).image g :=
      (seenBefore_partition_and_filtration g A (m + 1)).2.2.2.1.symm ▸ Finset.mem_inter.mpr
        ⟨hv_seen, Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm, by { omega }⟩, hmv⟩⟩
    rw [rational_sublinear_uniform_preAnchor_cutoff g M_0 N_0 p q A B (m + 1) h_rec hp hpq
      (fun n hn _ => h_sub n hn) hB_cut hB_hor (by { omega }),
      (seenBefore_partition_and_filtration g A B).2.2.2.1] at hv_in
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hv_in).2 with ⟨j, hj, hj_eq⟩
    exact h_abs j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hj_eq }
  exact ⟨Finset.mem_filter.mpr ⟨hv_seen, hall⟩, hall⟩
}

/-- Dormancy-Horizon Forever-Death (`sublinear_limsup_forever_death` generalized). -/
theorem rational_sublinear_forever_death (g : ℕ → ℕ) (M_0 N_0 p q i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q) (h_sub : ∀ n > N_0, q * g n < p * n)
    (hi_hor : max M_0 N_0 ≤ rationalCutoff p q (i + 1))
    (h_dorm : ∀ j, i < j → j < rationalCutoff p q (i + 1) → g j ≠ g i) : ∀ m > i, g m ≠ g i := by {
  exact fun m hm => (rational_sublinear_window_absence_forever_death g M_0 N_0 p q (i + 1)
    (rationalCutoff p q (i + 1)) (g i) h_rec hp hpq h_sub le_rfl hi_hor ⟨i, by { omega }, rfl⟩
    (fun j hj1 hj2 => h_dorm j (by { omega }) hj2)).2 m (by { omega })
}

/-- Surviving-Symbol Post-Cutoff Window `[A, B)` & `#SurvivingSeen(A) ≤ B - A` Bound. -/
theorem rational_sublinear_surviving_seen_window_bound (g : ℕ → ℕ) (M_0 N_0 p q A B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q) (h_sub : ∀ n > N_0, q * g n < p * n)
    (hB_cut : rationalCutoff p q A ≤ B) (hB_hor : max M_0 N_0 ≤ B) :
    survivingSeen g A = seenBefore g A ∩ (Finset.Ico A B).image g ∧
      (fromPreAnchorIdx g A B).image g = survivingSeen g A ∧
      (survivingSeen g A).card = (fromPreAnchorIdx g A B).card ∧
      (M_0 ≤ A → ((Finset.Ico A B).image g).card =
        ((Finset.Ioc A B).filter (fun n => g n = 0)).card + (survivingSeen g A).card) ∧
      (survivingSeen g A).card ≤ B - A := by {
  classical
  have hpf := seenBefore_partition_and_filtration g A B
  have hinter : survivingSeen g A = seenBefore g A ∩ (Finset.Ico A B).image g := Finset.ext
    fun v => by {
      simp only [survivingSeen, Finset.mem_filter, Finset.mem_inter, Finset.mem_image,
        Finset.mem_Ico]
      refine ⟨fun ⟨hv, m, hmA, hmv⟩ => ⟨hv, by_contra fun hnot => ?_⟩,
        fun ⟨hv, m, ⟨hmA, _⟩, hmv⟩ => ⟨hv, m, hmA, hmv⟩⟩
      rcases Finset.mem_image.mp hv with ⟨i, hi, hgi⟩
      exact (rational_sublinear_window_absence_forever_death g M_0 N_0 p q A B v h_rec hp hpq
        h_sub hB_cut hB_hor ⟨i, Finset.mem_range.mp hi, hgi⟩
        (fun j hj1 hj2 hjv => hnot ⟨j, ⟨hj1, hj2⟩, hjv⟩)).2 m hmA hmv }
  have himg : (fromPreAnchorIdx g A B).image g = survivingSeen g A := hpf.2.2.2.1.trans hinter.symm
  have hcard : (survivingSeen g A).card = (fromPreAnchorIdx g A B).card :=
    (himg ▸ hpf.2.2.2.2.1).symm
  refine ⟨hinter, himg, hcard, fun hMA => hcard.symm ▸
    isVanEckFrom_seen_card_eq_zeros_add_anchors g M_0 A B h_rec hMA, hinter ▸ le_trans
    (Finset.card_le_card Finset.inter_subset_right)
    (le_trans Finset.card_image_le (by { rw [Nat.card_Ico] }))⟩
}

/-- Quantitative Forever-Death Bounds: `#DeadSeen(A) ≥ #Seen(B) - (B - A) ≥ #Seen(A) - (B - A)`. -/
theorem rational_sublinear_quantitative_forever_death (g : ℕ → ℕ) (M_0 N_0 p q A B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q) (h_sub : ∀ n > N_0, q * g n < p * n)
    (hB_cut : rationalCutoff p q A ≤ B) (hB_hor : max M_0 N_0 ≤ B) :
    seenBefore g B = deadSeen g A ∪ (Finset.Ico A B).image g ∧
      (seenBefore g B).card = (deadSeen g A).card + ((Finset.Ico A B).image g).card ∧
      (seenBefore g B).card - (B - A) ≤ (deadSeen g A).card ∧
      (seenBefore g A).card - (B - A) ≤ (deadSeen g A).card := by {
  classical
  have hAB : A ≤ B := le_trans (rationalCutoff_anatomy hp hpq A).1 hB_cut
  have hpart := (seenBefore_partition_and_filtration g A B).2.1
  have hsurv : survivingSeen g A ⊆ (Finset.Ico A B).image g :=
    (rational_sublinear_surviving_seen_window_bound g M_0 N_0 p q A B h_rec hp hpq h_sub
      hB_cut hB_hor).1.symm ▸ Finset.inter_subset_right
  have hrng : Finset.range B = Finset.range A ∪ Finset.Ico A B := by {
    rw [← Nat.Ico_zero_eq_range, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le A) hAB] }
  have heq_B : seenBefore g B = deadSeen g A ∪ (Finset.Ico A B).image g := by {
    unfold seenBefore
    rw [hrng, Finset.image_union]
    change seenBefore g A ∪ (Finset.Ico A B).image g = _
    rw [← hpart, Finset.union_comm (survivingSeen g A), Finset.union_assoc,
      Finset.union_eq_right.mpr hsurv] }
  have hdisj : Disjoint (deadSeen g A) ((Finset.Ico A B).image g) := Finset.disjoint_left.mpr
    fun v hv1 hv2 => Exists.elim (Finset.mem_image.mp hv2) fun m ⟨hm, hgm⟩ =>
      (Finset.mem_filter.mp hv1).2 m (Finset.mem_Ico.mp hm).1 hgm
  have hcard_B := heq_B ▸ Finset.card_union_of_disjoint hdisj
  have himg_le : ((Finset.Ico A B).image g).card ≤ B - A :=
    le_trans Finset.card_image_le (by { rw [Nat.card_Ico] })
  have hmono_AB : (seenBefore g A).card ≤ (seenBefore g B).card := Finset.card_le_card
    (Finset.image_subset_image fun x hx => Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hx) hAB))
  exact ⟨heq_B, hcard_B, by { omega }, by { omega }⟩
}

/-- Recurrence Window Compression (`sublinear_limsup_seen_compressed_if_recurrent` generalized). -/
theorem rational_sublinear_seen_compressed_if_recurrent (g : ℕ → ℕ) (M_0 N_0 p q A B : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : 0 < p) (hpq : p < q) (h_sub : ∀ n > N_0, q * g n < p * n)
    (hB_cut : rationalCutoff p q A ≤ B) (hB_hor : max M_0 N_0 ≤ B)
    (h_inf : ∀ i, ∃ m > i, g m = g i) : deadSeen g A = ∅ ∧
      seenBefore g B = (Finset.Ico A B).image g ∧ (seenBefore g B).card ≤ B - A := by {
  classical
  have hemp : deadSeen g A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
    Exists.elim (Finset.mem_image.mp (Finset.mem_filter.mp hv).1) fun i ⟨_, hgi⟩ =>
      Exists.elim (recurrent_after_any_horizon g h_inf i A) fun m ⟨hmA, hmeq⟩ =>
        (Finset.mem_filter.mp hv).2 m hmA (hmeq.trans hgi)
  have hquant := rational_sublinear_quantitative_forever_death g M_0 N_0 p q A B h_rec hp hpq
    h_sub hB_cut hB_hor
  rw [hemp, Finset.empty_union, Finset.card_empty, Nat.zero_add] at hquant
  exact ⟨hemp, hquant.1, hquant.2.1.trans_le
    (le_trans Finset.card_image_le (by { rw [Nat.card_Ico] }))⟩
}

/-- Master `vanEckNthTerm` Rational Sublinear Cutoff & Forever-Death Theorem (`0 < p < q`). -/
theorem vanEck_rational_sublinear_cutoff_and_death {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ((∃ N_0, ∀ n > N_0, q * vanEckNthTerm n < p * n) ↔ ∃ A_0, ∀ A ≥ A_0, ∀ M ≥ rationalCutoff p q A,
      fromPreAnchorIdx vanEckNthTerm A M =
        fromPreAnchorIdx vanEckNthTerm A (rationalCutoff p q A)) ∧
    ∀ N_0 A, (∀ n > N_0, q * vanEckNthTerm n < p * n) → N_0 ≤ rationalCutoff p q A →
      (survivingSeen vanEckNthTerm A).card ≤ (p * A - 1) / (q - p) ∧
      (seenBefore vanEckNthTerm A).card - (p * A - 1) / (q - p) ≤ (deadSeen vanEckNthTerm A).card ∧
      (seenBefore vanEckNthTerm (rationalCutoff p q A)).card - (p * A - 1) / (q - p) ≤
        (deadSeen vanEckNthTerm A).card := by {
  have hrec0 := vanEckNthTerm_isVanEckFrom 0
  refine ⟨isVanEckFrom_eventually_rational_sublinear_iff_cutoff vanEckNthTerm 0 p q hrec0 hp hpq,
    fun N_0 A h_sub hN0 => ?_⟩
  have hhor : max 0 N_0 ≤ rationalCutoff p q A := by { omega }
  have hsurv := (rational_sublinear_surviving_seen_window_bound vanEckNthTerm 0 N_0 p q A
    (rationalCutoff p q A) hrec0 hp hpq h_sub le_rfl hhor).2.2.2.2
  have hdead := rational_sublinear_quantitative_forever_death vanEckNthTerm 0 N_0 p q A
    (rationalCutoff p q A) hrec0 hp hpq h_sub le_rfl hhor
  rw [(rationalCutoff_anatomy hp hpq A).2.2.1] at hsurv hdead
  exact ⟨hsurv, hdead.2.2.2, hdead.2.2.1⟩
}

end R08Sub04
