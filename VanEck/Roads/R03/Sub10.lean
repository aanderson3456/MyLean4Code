/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 03.10: Rational Reciprocal-Gap Kraft Inequality (`∑ (1 / g(m+1) : ℚ)` vs Multiplicity).
-/
import Roads.Road03_NonlinearForestPotentials
import Roads.Road06_OnesZerosTwosTriad

namespace R03Sub10

/-- **Rational Reciprocal Lagrange Identity**: expresses `(∑ f) * (∑ f⁻¹) - |S|^2` over `ℚ`. -/
theorem finset_reciprocal_lagrange_rat {α : Type*} (S : Finset α) (f : α → ℚ)
    (hnz : ∀ x ∈ S, f x ≠ 0) :
    2 * ((∑ x ∈ S, f x) * (∑ x ∈ S, (f x)⁻¹) - (S.card : ℚ) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 / (f x * f y) := by {
  have h_in : ∀ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 / (f x * f y) =
      f x * (∑ y ∈ S, (f y)⁻¹) + (∑ y ∈ S, f y) * (f x)⁻¹ - (S.card : ℚ) * 2 := by {
    intro x hx
    have h_pair : ∀ y ∈ S, (f x - f y) ^ 2 / (f x * f y) =
        f x * (f y)⁻¹ + f y * (f x)⁻¹ - 2 := fun y hy => by {
      have hx0 := hnz x hx
      have hy0 := hnz y hy
      field_simp
      ring
    }
    rw [Finset.sum_congr rfl h_pair, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  }
  rw [Finset.sum_congr rfl h_in, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring
}

/-- **Rational Reciprocal Cauchy–Schwarz Inequality**: `(S.card : ℚ)^2 ≤ (∑ f) * (∑ f⁻¹)`. -/
theorem finset_cauchy_schwarz_inv_rat {α : Type*} (S : Finset α) (f : α → ℚ)
    (hpos : ∀ x ∈ S, 0 < f x) :
    (S.card : ℚ) ^ 2 ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, (f x)⁻¹) ∧
      ∀ B : ℚ, 0 < B → ∑ x ∈ S, f x ≤ B → (S.card : ℚ) ^ 2 / B ≤ ∑ x ∈ S, (f x)⁻¹ := by {
  have h_id := finset_reciprocal_lagrange_rat S f (fun x hx => (hpos x hx).ne')
  have h_nn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 / (f x * f y) :=
    Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun y hy =>
      div_nonneg (sq_nonneg _) (mul_nonneg (hpos x hx).le (hpos y hy).le)))
  have h_cs : (S.card : ℚ) ^ 2 ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, (f x)⁻¹) := by { linarith }
  refine ⟨h_cs, fun B hB hle => (div_le_iff₀ hB).mpr ?_⟩
  have h_inv : 0 ≤ ∑ x ∈ S, (f x)⁻¹ := Finset.sum_nonneg (fun x hx => inv_nonneg.mpr (hpos x hx).le)
  linarith [mul_le_mul_of_nonneg_right hle h_inv]
}

/-- Indices `m ∈ [A, N)` whose return gap satisfies `g (m + 1) = 1`. -/
def fromOneFiber (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => g (m + 1) = 1)

/-- Indices `m ∈ [A, N)` whose return gap satisfies `3 ≤ g (m + 1)`. -/
def fromGeThreeFiber (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => 3 ≤ g (m + 1))

/-- Positive links in `[A, N)` whose back-pointer `m - g (m + 1)` stays inside `[A, N)`. -/
def inWindowPosIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (fromPosIdx g A N).filter (fun m => A ≤ m - g (m + 1))

/-- In-window return-link chain of value `v` inside `[A, N)`. -/
def valueInWindowChain (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ :=
  (inWindowPosIdx g A N).filter (fun m => g m = v)

/-- Average in-window return multiplicity per distinct value seen in `[A, N)`. -/
def avgReturnMult (g : ℕ → ℕ) (A N : ℕ) : ℚ :=
  ((inWindowPosIdx g A N).card : ℚ) / ((((Finset.Ico A N).image g).card : ℕ) : ℚ)

/-- Inductive span bound `∑_{n ∈ S} g(n + 1) ≤ U - A` for in-window links of value `v`. -/
lemma inWindow_chain_sum_le_sub (g : ℕ → ℕ) (M_0 A U v : ℕ) (S : Finset ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (hS : ∀ n ∈ S, M_0 ≤ n ∧ n ≤ U ∧ g n = v ∧ 0 < g (n + 1) ∧ A ≤ n - g (n + 1)) :
    ∑ n ∈ S, g (n + 1) ≤ U - A := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S U with
  | h k ih =>
    cases k with
    | zero =>
      rw [Finset.card_eq_zero.mp h_card, Finset.sum_empty]
      exact Nat.zero_le _
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hm_sp := hS m hm_mem
      let S' := S.erase m
      rw [← Finset.add_sum_erase S (fun n => g (n + 1)) hm_mem]
      have hl := isVanEckFrom_pos_link g M_0 m h_rec hm_sp.1 hm_sp.2.2.2.1
      by_cases hS'_ne : S'.Nonempty
      · let m' := S'.max' hS'_ne
        have hm'_er := Finset.mem_erase.mp (Finset.max'_mem S' hS'_ne)
        have hm'_lt : m' < m := Nat.lt_of_le_of_ne (Finset.le_max' S m' hm'_er.2) hm'_er.1
        have hm'_le : m' ≤ m - g (m + 1) := by {
          by_contra hgt
          exact hl.2.2 m' (by { omega }) hm'_lt ((hS m' hm'_er.2).2.2.1.trans hm_sp.2.2.1.symm)
        }
        have h_ih := ih k' (Nat.lt_succ_self k') m' S' (fun n hn =>
          ⟨(hS n (Finset.erase_subset m S hn)).1, Finset.le_max' S' n hn,
            (hS n (Finset.erase_subset m S hn)).2.2.1,
            (hS n (Finset.erase_subset m S hn)).2.2.2⟩)
          ((Finset.card_erase_of_mem hm_mem).trans (by { omega }))
        change g (m + 1) + ∑ n ∈ S', g (n + 1) ≤ U - A
        omega
      · change g (m + 1) + ∑ n ∈ S', g (n + 1) ≤ U - A
        rw [Finset.not_nonempty_iff_eq_empty.mp hS'_ne, Finset.sum_empty, add_zero]
        omega
}

/-- **Value-Chain Span & Rational Reciprocal Kraft Inequality** along each chain `v` in `[A, N)`. -/
theorem valueInWindowChain_kraft_rat (g : ℕ → ℕ) (M_0 A N v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ valueInWindowChain g A N v, g (m + 1) ≤ N - A ∧
      ((valueInWindowChain g A N v).card : ℚ) ^ 2 ≤
        (∑ m ∈ valueInWindowChain g A N v, (g (m + 1) : ℚ)) *
          (∑ m ∈ valueInWindowChain g A N v, (g (m + 1) : ℚ)⁻¹) ∧
      (A < N → ((valueInWindowChain g A N v).card : ℚ) ^ 2 / ((N - A : ℕ) : ℚ) ≤
        ∑ m ∈ valueInWindowChain g A N v, (g (m + 1) : ℚ)⁻¹) := by {
  let C := valueInWindowChain g A N v
  have h_span : ∑ m ∈ C, g (m + 1) ≤ N - A := by {
    refine (inWindow_chain_sum_le_sub g M_0 A (N - 1) v C h_rec (fun m hm => ?_)).trans
      (by { omega })
    have h1 := Finset.mem_filter.mp hm
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    have h_ico := Finset.mem_Ico.mp h3.1
    exact ⟨by { omega }, by { omega }, h1.2, h3.2, h2.2⟩
  }
  have h_pos : ∀ m ∈ C, (0 : ℚ) < (g (m + 1) : ℚ) := fun m hm =>
    Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
  have h_cs := finset_cauchy_schwarz_inv_rat C (fun m => (g (m + 1) : ℚ)) h_pos
  refine ⟨h_span, h_cs.1, fun hAN => h_cs.2 ((N - A : ℕ) : ℚ) (Nat.cast_pos.mpr (by { omega })) ?_⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr h_span
}

/-- Disjoint value-fiber decomposition of `inWindowPosIdx g A N` over `(Finset.Ico A N).image g`. -/
lemma inWindowPosIdx_sum_fiber_eq {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ)
    (A N : ℕ) (w : ℕ → M) :
    ∑ v ∈ (Finset.Ico A N).image g, ∑ m ∈ valueInWindowChain g A N v, w m =
      ∑ m ∈ inWindowPosIdx g A N, w m := by {
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_image, valueInWindowChain,
      inWindowPosIdx, fromPosIdx, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hm, _⟩ => hm, fun hm => ⟨g m, ⟨m, hm.1.1, rfl⟩, hm, rfl⟩⟩
  · intro v1 _ v2 _ hne
    exact Finset.disjoint_left.mpr (fun m hm1 hm2 =>
      hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2))
}

/-- **Return-Multiplicity Conservation**: `∑_{v} |chain(v)| = |inWindowPosIdx| = W - |seen|`. -/
theorem inWindowPosIdx_card_and_fiber_sum (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ v ∈ (Finset.Ico A N).image g, (valueInWindowChain g A N v).card =
        (inWindowPosIdx g A N).card ∧
      (inWindowPosIdx g A N).card + (fromPreAnchorIdx g A N).card = (fromPosIdx g A N).card ∧
      (inWindowPosIdx g A N).card + ((Finset.Ico A N).image g).card = N - A := by {
  have h_fib := inWindowPosIdx_sum_fiber_eq g A N (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h_fib
  have h_cr : ((fromPosIdx g A N).filter (fun m => ¬ A ≤ m - g (m + 1))).card =
      (fromPreAnchorIdx g A N).card := by {
    refine Finset.card_nbij (fun m => m - g (m + 1)) ?_ ?_ ?_
    · intro m hm
      have hmf := Finset.mem_filter.mp hm
      exact (Finset.mem_union.mp (isVanEckFrom_backPtr_mem g M_0 A N m h_rec hA hmf.1)).resolve_left
        (fun h1 => hmf.2 (Finset.mem_Ico.mp (Finset.mem_sdiff.mp h1).1).1)
    · intro m1 hm1 m2 hm2 h_eq
      have p1 := Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1
      have p2 := Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1
      have i1 := Finset.mem_Ico.mp p1.1
      have i2 := Finset.mem_Ico.mp p2.1
      exact isVanEckFrom_backPtr_inj g M_0 m1 m2 h_rec (by { omega }) (by { omega }) p1.2 p2.2 h_eq
    · intro p hp
      have hp_mem := Finset.mem_coe.mp hp
      have hp_lt : p < A := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
      rcases isVanEckFrom_backPtr_surj g M_0 A N p h_rec hA (Finset.mem_union_right _ hp_mem) with
        ⟨m, hm_pos, hm_eq⟩
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm_pos, by { omega }⟩), hm_eq⟩
  }
  have h_part := Finset.card_filter_add_card_filter_not (s := fromPosIdx g A N)
    (fun m => A ≤ m - g (m + 1))
  rw [h_cr] at h_part
  have h_pz := sum_fromPosIdx_add_fromZeroIdx g A N (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at h_pz
  have h_last := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  rw [fromLastIdx_card_eq_image_card] at h_last
  change (inWindowPosIdx g A N).card + (fromPreAnchorIdx g A N).card =
    (fromPosIdx g A N).card at h_part
  exact ⟨h_fib, h_part, by { omega }⟩
}

/-- **`2`-Free Reciprocal Dichotomy & Subset Kraft Bound** on `S ⊆ fromPosIdx g A N`. -/
lemma two_free_pos_inv_and_subset_kraft_rat (g : ℕ → ℕ) (A N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ fromPosIdx g A N) (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    (∀ d : ℕ, 0 < d → d ≠ 2 → ((d : ℚ)⁻¹ = 1 ↔ d = 1) ∧ (3 ≤ d → (d : ℚ)⁻¹ ≤ 1 / 3)) ∧
      ∑ m ∈ S, (g (m + 1) : ℚ)⁻¹ ≤
        ((S.card : ℚ) + 2 * ((fromOneFiber g A N).card : ℚ)) / 3 := by {
  have h_dic : ∀ d : ℕ, 0 < d → d ≠ 2 →
      ((d : ℚ)⁻¹ = 1 ↔ d = 1) ∧ (3 ≤ d → (d : ℚ)⁻¹ ≤ 1 / 3) := fun d hd hne2 => by {
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
    have h_mul : (d : ℚ) * (d : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
    have h_nn : 0 ≤ (d : ℚ)⁻¹ := inv_nonneg.mpr hd_pos.le
    refine ⟨⟨fun h1 => ?_, fun h1 => by { rw [h1, Nat.cast_one, inv_one] }⟩, fun h3 => ?_⟩
    · rw [h1, mul_one] at h_mul
      exact_mod_cast h_mul
    · have h3q : (3 : ℚ) ≤ (d : ℚ) := by { exact_mod_cast h3 }
      nlinarith
  }
  refine ⟨h_dic, ?_⟩
  have h_pt : ∑ m ∈ S, 3 * (g (m + 1) : ℚ)⁻¹ ≤
      ∑ m ∈ S, ((1 : ℚ) + 2 * (if g (m + 1) = 1 then (1 : ℚ) else 0)) :=
    Finset.sum_le_sum (fun m hm => by {
      have hp := Finset.mem_filter.mp (hS hm)
      by_cases h1 : g (m + 1) = 1
      · rw [if_pos h1, h1]
        norm_num
      · rw [if_neg h1]
        have hne2 := h_no2 m hp.1
        linarith [(h_dic (g (m + 1)) hp.2 hne2).2 (by { omega })]
    })
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole] at h_pt
  have h_le1 : ((S.filter (fun m => g (m + 1) = 1)).card : ℚ) ≤ (fromOneFiber g A N).card := by {
    exact_mod_cast Finset.card_le_card (fun m hm => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hS (Finset.mem_filter.mp hm).1)).1, (Finset.mem_filter.mp hm).2⟩)
  }
  linarith
}

/-- **`2`-Free `fromPosIdx` Kraft Partition & Cauchy–Schwarz First-Moment Squeeze**. -/
theorem two_free_fromPosIdx_kraft_and_cs_rat (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    (fromPosIdx g A N).card = (fromOneFiber g A N).card + (fromGeThreeFiber g A N).card ∧
      ∑ m ∈ fromPosIdx g A N, (g (m + 1) : ℚ)⁻¹ ≤
        ((fromOneFiber g A N).card : ℚ) + ((fromGeThreeFiber g A N).card : ℚ) / 3 ∧
      3 * ((fromPosIdx g A N).card : ℚ) ^ 2 ≤
        (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℚ)) *
          (((fromPosIdx g A N).card : ℚ) + 2 * ((fromOneFiber g A N).card : ℚ)) := by {
  have h1_eq : fromOneFiber g A N = (fromPosIdx g A N).filter (fun m => g (m + 1) = 1) :=
    Finset.ext (fun m => by {
      simp only [fromOneFiber, fromPosIdx, Finset.mem_filter]
      exact ⟨fun ⟨hm, h1⟩ => ⟨⟨hm, by { omega }⟩, h1⟩, fun ⟨⟨hm, _⟩, h1⟩ => ⟨hm, h1⟩⟩
    })
  have h3_eq : fromGeThreeFiber g A N = (fromPosIdx g A N).filter (fun m => ¬ g (m + 1) = 1) :=
    Finset.ext (fun m => by {
      simp only [fromGeThreeFiber, fromPosIdx, Finset.mem_filter]
      refine ⟨fun ⟨hm, h3⟩ => ⟨⟨hm, by { omega }⟩, by { omega }⟩, fun ⟨⟨hm, hp⟩, hn1⟩ => ⟨hm, ?_⟩⟩
      have hne2 := h_no2 m hm
      omega
    })
  have h_card : (fromPosIdx g A N).card =
      (fromOneFiber g A N).card + (fromGeThreeFiber g A N).card := by {
    rw [h1_eq, h3_eq, Finset.card_filter_add_card_filter_not]
  }
  have h_card_q : ((fromPosIdx g A N).card : ℚ) =
      ((fromOneFiber g A N).card : ℚ) + ((fromGeThreeFiber g A N).card : ℚ) := by {
    exact_mod_cast h_card
  }
  have h_kr := (two_free_pos_inv_and_subset_kraft_rat g A N (fromPosIdx g A N)
    Finset.Subset.rfl h_no2).2
  have h_cs := (finset_cauchy_schwarz_inv_rat (fromPosIdx g A N) (fun m => (g (m + 1) : ℚ))
    (fun m hm => Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2)).1
  have hz : ∑ m ∈ fromZeroIdx g A N, (g (m + 1) : ℚ) = 0 :=
    Finset.sum_eq_zero (fun m hm => by { rw [(Finset.mem_filter.mp hm).2, Nat.cast_zero] })
  rw [← (by {
    rw [← sum_fromPosIdx_add_fromZeroIdx g A N (fun m => (g (m + 1) : ℚ)), hz, add_zero]
  } : ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℚ) = ∑ m ∈ fromPosIdx g A N, (g (m + 1) : ℚ))] at h_cs
  have h_nn : 0 ≤ ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℚ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h_mul := mul_le_mul_of_nonneg_left h_kr h_nn
  exact ⟨h_card, by { linarith }, by { linarith }⟩
}

/-- **Second-Moment & Average Return-Multiplicity Kraft Bounds** across seen values. -/
theorem seen_return_mult_kraft_squeeze_rat (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hAN : A < N) :
    ∑ v ∈ (Finset.Ico A N).image g, ((valueInWindowChain g A N v).card : ℚ) ^ 2 ≤
        ((N - A : ℕ) : ℚ) * ∑ m ∈ inWindowPosIdx g A N, (g (m + 1) : ℚ)⁻¹ ∧
      (avgReturnMult g A N) ^ 2 ≤
        (avgReturnMult g A N + 1) * ∑ m ∈ inWindowPosIdx g A N, (g (m + 1) : ℚ)⁻¹ := by {
  let V := (Finset.Ico A N).image g
  let Vq : ℚ := (V.card : ℚ)
  let Iq : ℚ := ((inWindowPosIdx g A N).card : ℚ)
  let R : ℚ := ∑ m ∈ inWindowPosIdx g A N, (g (m + 1) : ℚ)⁻¹
  have hW_pos : (0 : ℚ) < ((N - A : ℕ) : ℚ) := Nat.cast_pos.mpr (by { omega })
  have hV_pos : 0 < Vq := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨g A, Finset.mem_image_of_mem g (Finset.mem_Ico.mpr ⟨le_rfl, hAN⟩)⟩)
  have h_sq : ∑ v ∈ V, ((valueInWindowChain g A N v).card : ℚ) ^ 2 ≤ ((N - A : ℕ) : ℚ) * R := by {
    dsimp only [V, R]
    rw [← inWindowPosIdx_sum_fiber_eq g A N (fun m => (g (m + 1) : ℚ)⁻¹), Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hk := (valueInWindowChain_kraft_rat g M_0 A N v h_rec hA).2.2 hAN
    rw [div_le_iff₀ hW_pos] at hk
    linarith
  }
  have h_cf := inWindowPosIdx_card_and_fiber_sum g M_0 A N h_rec hA
  have h_cs_v : Iq ^ 2 ≤ Vq * ∑ v ∈ V, ((valueInWindowChain g A N v).card : ℚ) ^ 2 := by {
    dsimp only [Iq, Vq, V]
    have hc := finset_cauchy_schwarz_nat ((Finset.Ico A N).image g)
      (fun v => (valueInWindowChain g A N v).card)
    rw [h_cf.1] at hc
    exact_mod_cast hc
  }
  have h_prod := h_cs_v.trans (mul_le_mul_of_nonneg_left h_sq hV_pos.le)
  have h_add : Iq + Vq = ((N - A : ℕ) : ℚ) := by {
    dsimp only [Iq, Vq, V]
    exact_mod_cast h_cf.2.2
  }
  have h_alg : (Iq / Vq + 1) * R - (Iq / Vq) ^ 2 =
      (Vq * (((N - A : ℕ) : ℚ) * R) - Iq ^ 2) / Vq ^ 2 := by {
    have hV_ne0 : Vq ≠ 0 := hV_pos.ne'
    rw [← h_add]
    field_simp
  }
  have h_div_nn := div_nonneg (sub_nonneg.mpr h_prod) (sq_nonneg Vq)
  refine ⟨h_sq, ?_⟩
  change (Iq / Vq) ^ 2 ≤ (Iq / Vq + 1) * R
  linarith
}

/-- **Sharp `17/33` Post-Cut Kraft Cap & Multiplicity Bound** via Road 06 `3/11` `1`-density. -/
theorem postCut_eleven_kraft_and_avgReturnMult_bound {g : ℕ → ℕ} {M_0 A : ℕ} (L : ℕ)
    (hT : PostCutTwoFree g M_0 A) (hL : 0 < L) :
    33 * ∑ m ∈ fromPosIdx g A (A + L), (g (m + 1) : ℚ)⁻¹ ≤
        17 * (L : ℚ) - 11 * ((fromZeroIdx g A (A + L)).card : ℚ) + 20 ∧
      33 * (avgReturnMult g A (A + L)) ^ 2 ≤
        (avgReturnMult g A (A + L) + 1) *
          (17 * (L : ℚ) - 11 * ((((Finset.Ico A (A + L)).image g).card : ℕ) : ℚ) + 20) := by {
  have h_no2 : ∀ m ∈ Finset.Ico A (A + L), g (m + 1) ≠ 2 := fun m hm =>
    hT.no_two (m + 1) (Nat.le_succ_of_le (Finset.mem_Ico.mp hm).1)
  have h_kr_pos := (two_free_pos_inv_and_subset_kraft_rat g A (A + L) (fromPosIdx g A (A + L))
    Finset.Subset.rfl h_no2).2
  have h_kr_in := (two_free_pos_inv_and_subset_kraft_rat g A (A + L) (inWindowPosIdx g A (A + L))
    (Finset.filter_subset _ _) h_no2).2
  have h_ones : 11 * ((fromOneFiber g A (A + L)).card : ℚ) ≤ 3 * (L : ℚ) + 10 := by {
    have ho := postCut_ones_eleven_window_bound hT A L le_rfl
    have hc1 : (fromOneFiber g A (A + L)).card =
        ((Finset.Icc (A + 1) (A + L)).filter (fun n => g n = 1)).card := by {
      have h_eq : Finset.Ioc A (A + L) = Finset.Icc (A + 1) (A + L) := Finset.ext (fun _ => by {
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      })
      rw [← h_eq]
      simp only [fromOneFiber, Finset.card_filter]
      exact sum_ico_succ_eq_sum_ioc (fun n => if g n = 1 then 1 else 0) A L
    }
    rw [← hc1] at ho
    exact_mod_cast ho
  }
  have h_pz := sum_fromPosIdx_add_fromZeroIdx g A (A + L) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico,
    Nat.add_sub_cancel_left] at h_pz
  have h_pz_q : ((fromPosIdx g A (A + L)).card : ℚ) +
      ((fromZeroIdx g A (A + L)).card : ℚ) = (L : ℚ) := by { exact_mod_cast h_pz }
  have h_MA : M_0 ≤ A := Nat.le_of_add_right_le hT.cut_le
  have h_cf := (inWindowPosIdx_card_and_fiber_sum g M_0 A (A + L) hT.rec_from h_MA).2.2
  rw [Nat.add_sub_cancel_left] at h_cf
  have h_cf_q : ((inWindowPosIdx g A (A + L)).card : ℚ) +
      ((((Finset.Ico A (A + L)).image g).card : ℕ) : ℚ) = (L : ℚ) := by { exact_mod_cast h_cf }
  have h_in33 : 33 * ∑ m ∈ inWindowPosIdx g A (A + L), (g (m + 1) : ℚ)⁻¹ ≤
      17 * (L : ℚ) - 11 * ((((Finset.Ico A (A + L)).image g).card : ℕ) : ℚ) + 20 := by { linarith }
  have h_mult := (seen_return_mult_kraft_squeeze_rat g M_0 A (A + L) hT.rec_from h_MA
    (Nat.lt_add_of_pos_right hL)).2
  have h_avg_nn : 0 ≤ avgReturnMult g A (A + L) + 1 := by {
    unfold avgReturnMult
    positivity
  }
  have h_mul := mul_le_mul_of_nonneg_left h_in33 h_avg_nn
  exact ⟨by { linarith }, by { linarith }⟩
}

/-- **Sharp `17/33` Reciprocal Kraft Excess Forces a `2`** in `vanEckNthTerm` after `N_0`. -/
theorem vanEck_two_after_of_recip_kraft_excess (N_0 A L : ℕ)
    (hA : max N_0 3 + 1 ≤ A) (hL : 0 < L)
    (h_ex : 17 * (L : ℚ) - 11 * ((fromZeroIdx vanEckNthTerm A (A + L)).card : ℚ) + 20 <
      33 * ∑ m ∈ fromPosIdx vanEckNthTerm A (A + L), (vanEckNthTerm (m + 1) : ℚ)⁻¹) :
    ∃ m > N_0, vanEckNthTerm m = 2 := by {
  by_contra h_none
  push Not at h_none
  have hT := vanEck_postCutTwoFree N_0 h_none
  have hT_A : PostCutTwoFree vanEckNthTerm 0 A :=
    ⟨hT.rec_from, by { omega }, ⟨0, by { omega }, rfl⟩,
      fun n hn => hT.no_two n (by { omega }),
      fun n hn => hT.no_one_stutter n (by { omega }),
      fun n hn => hT.small_next_ge_three n (by { omega })⟩
  linarith [(postCut_eleven_kraft_and_avgReturnMult_bound L hT_A hL).1]
}

end R03Sub10
