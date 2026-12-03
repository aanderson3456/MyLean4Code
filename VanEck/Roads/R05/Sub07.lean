/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R05Sub07

/-- **Prime & Composite Multiple `{0, 1}`-Palette Exclusion (`d ≥ 3`)**: `vanEckNthTerm` cannot
eventually stay in `{0, 1} ∪ {n | d ∣ n}`. -/
theorem vanEck_not_eventually_zero_one_union_dvd (d : ℕ) (hd : 3 ≤ d) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ({0, 1} : Set ℕ) ∪ {n | d ∣ n}) := by {
  rintro ⟨N_0, h_pal⟩
  have h1_mod2 : 1 % d ≠ 2 := by {
    rw [Nat.mod_eq_of_lt (by { omega })]
    decide
  }
  refine vanEck_not_eventually_singleExceptMod d 1 hd h1_mod2 ⟨N_0, fun m hm => ?_⟩
  rcases h_pal m hm with hx01 | hdvd
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx01
    rcases hx01 with h0 | h1
    · exact Or.inr (h0 ▸ Nat.zero_mod d)
    · exact Or.inl h1
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hdvd)
}

/-- **Infinitely Many Terms `≥ 2` Non-Divisible by `d` (`d ≥ 3`)**: for every prime or composite
`d ≥ 3`, `2 ≤ vanEckNthTerm m ∧ ¬ (d ∣ vanEckNthTerm m)` holds infinitely often. -/
theorem vanEck_infinitely_often_ge_two_and_not_dvd (d N : ℕ) (hd : 3 ≤ d) :
    ∃ m > N, 2 ≤ vanEckNthTerm m ∧ ¬ (d ∣ vanEckNthTerm m) := by {
  by_contra hnot
  push Not at hnot
  refine vanEck_not_eventually_zero_one_union_dvd d hd ⟨N, fun m hm => ?_⟩
  by_cases hge2 : 2 ≤ vanEckNthTerm m
  · exact Or.inr (hnot m hm hge2)
  · refine Or.inl ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
}

/-- Dyadic exponential domination (`K = 2 ^ m - 1`) over degree-`r` polynomial bounds. -/
lemma poly_log_dom_two_pow (r C D A B : ℕ) :
    ∃ K, A + (C * (K + 1) ^ r + D) * B ≤ 2 ^ K := by {
  let M_0 := A + (C + D) * B + 1
  let k := r + M_0 + 2
  let m := k + 2
  have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by { decide })
  let K := 2 ^ m - 1
  refine ⟨K, ?_⟩
  have hK1 : K + 1 = 2 ^ m := by { omega }
  have hp_pos : 1 ≤ (K + 1) ^ r := hK1 ▸ Nat.one_le_pow r (2 ^ m) hm_pos
  have hA : A ≤ A * (K + 1) ^ r := Nat.le_mul_of_pos_right A hp_pos
  have hDB : D * B ≤ (D * B) * (K + 1) ^ r := Nat.le_mul_of_pos_right (D * B) hp_pos
  have h_lin : A + (C * (K + 1) ^ r + D) * B ≤ M_0 * (K + 1) ^ r := by {
    have h_id : M_0 * (K + 1) ^ r =
        A * (K + 1) ^ r + C * B * (K + 1) ^ r + (D * B) * (K + 1) ^ r + (K + 1) ^ r := by {
      change (A + (C + D) * B + 1) * (K + 1) ^ r = _
      ring
    }
    have h_lhs : A + (C * (K + 1) ^ r + D) * B = A + C * B * (K + 1) ^ r + D * B := by { ring }
    omega
  }
  have hM0_pow : M_0 ≤ 2 ^ (M_0 + 2) :=
    le_trans (by { nlinarith } : M_0 ≤ (M_0 + 1) ^ 2) (succ_sq_le_pow_two_add_two M_0)
  have h_mul_pow : M_0 * (K + 1) ^ r ≤ 2 ^ ((M_0 + 2) + m * r) := by {
    rw [hK1, ← pow_mul, pow_add]
    exact Nat.mul_le_mul_right (2 ^ (m * r)) hM0_pow
  }
  have h_sq : (M_0 + 2) + m * r + 1 ≤ (k + 1) ^ 2 := by {
    change (M_0 + 2) + (r + M_0 + 2 + 2) * r + 1 ≤ (r + M_0 + 2 + 1) ^ 2
    nlinarith
  }
  have h_exp_2m : (M_0 + 2) + m * r + 1 ≤ 2 ^ m := le_trans h_sq (succ_sq_le_pow_two_add_two k)
  have h_2K : 2 ^ ((M_0 + 2) + m * r) ≤ 2 ^ K :=
    Nat.pow_le_pow_right (by { decide }) (by { omega } : (M_0 + 2) + m * r ≤ K)
  omega
}

/-- **Polynomial-Logarithmic Unbounded-Gap Engine**: polynomial growth `≤ C * (K + 1) ^ r + D` of
occurrences of `s` in `[A, 2 ^ K]` forces arbitrarily large consecutive `s`-gaps. -/
theorem unbounded_consec_gaps_of_poly_log_count (s A M X r C D : ℕ) (hAM : A ≤ M)
    (h_inf : ∀ H_idx, ∃ m > H_idx, vanEckNthTerm m = s)
    (h_cnt : ∀ K,
      ((Finset.Icc A (2 ^ K)).filter (fun m => vanEckNthTerm m = s)).card ≤
        C * (K + 1) ^ r + D) :
    ∃ p q, M < p ∧ IsConsecValOcc s p q ∧ X < q - p := by {
  by_contra hnot
  rcases h_inf M with ⟨m_0, hm0_gt, hm0_s⟩
  have h_bdd : ∀ p q, m_0 ≤ p → IsConsecValOcc s p q → q - p ≤ X := fun p q hp hc =>
    by_contra (fun hgt => hnot ⟨p, q, by { omega }, hc, by { omega }⟩)
  rcases poly_log_dom_two_pow r C D m_0 (X + 1) with ⟨K, h_top⟩
  have h_low := occ_card_ge_of_bounded_consec s m_0 X (C * (K + 1) ^ r + D) hm0_s h_inf h_bdd
  have h_sub :
      (Finset.Icc m_0 (m_0 + (C * (K + 1) ^ r + D) * (X + 1))).filter
          (fun m => vanEckNthTerm m = s) ⊆
        (Finset.Icc A (2 ^ K)).filter (fun m => vanEckNthTerm m = s) := by {
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxi, hxs⟩
    have hxb := Finset.mem_Icc.mp hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxs⟩
  }
  have h_up := le_trans (Finset.card_le_card h_sub) (h_cnt K)
  omega
}

/-- **Polynomial-Logarithmic `{0, 1, 2} ∪ Mℕ` (`M ≥ 5`) Exclusion**: no `S ⊆ ModOneTwoSet M`
(`M ≥ 5`) covered up to `2 ^ K` by `≤ C * (K + 1) ^ r + D` values contains a tail of `a(m)`. -/
theorem poly_log_modOneTwoSet_impossible (S : Set ℕ) (P_fin : ℕ → Finset ℕ) (M r C D : ℕ)
    (hM : 5 ≤ M) (h_sub : ∀ x, x ∈ S → x ∈ ModOneTwoSet M)
    (h_cov : ∀ K x, x ∈ S → x ≤ 2 ^ K → x ∈ P_fin K)
    (h_card : ∀ K, (P_fin K).card ≤ C * (K + 1) ^ r + D) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ S) := by {
  rintro ⟨N_0, hS⟩
  have h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M := fun m hm => h_sub _ (hS m hm)
  have hM4 : 4 ≤ M := by { omega }
  rcases modM_one_locked M N_0 hM4 h_pal with ⟨T_0, hT0, r_0, hr0_lt, hr0⟩
  rcases modM_two_locked M N_0 T_0 r_0 hM4 h_pal hT0 hr0_lt hr0 with ⟨T_1, hT1, r_1, hr1_lt, hr1⟩
  have hr0' : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0 := fun m hm => hr0 m (by { omega })
  rcases modM_zero_locked M N_0 T_1 r_0 r_1 hM4 h_pal (by { omega }) hr0_lt hr1_lt hr0' hr1 with
    ⟨M_1, hM1, z_star, _, hz⟩
  have hr0_M1 : ∀ m > M_1, vanEckNthTerm m = 1 → m % M = r_0 := fun m hm => hr0' m (by { omega })
  have hr1_M1 : ∀ m > M_1, vanEckNthTerm m = 2 → m % M = r_1 := fun m hm => hr1 m (by { omega })
  have h_st2 := fun H => modM_step_two_forced_at M N_0 M_1 r_0 r_1 z_star H hM4 h_pal
    (by { omega }) hr0_lt hr1_lt hr0_M1 hr1_M1 hz
  have hcnt2 : ∀ K, ((Finset.Icc (M_1 + 4) (2 ^ K)).filter
      (fun m => vanEckNthTerm m = 2)).card ≤ C * (K + 1) ^ r + D :=
    fun K => le_trans (palette_small_val_card_le S P_fin N_0 M_1 2 K (by { decide }) hS
      (by { omega }) (h_cov K) (fun v a b ha hab hva hvb => (modM_span_decomp M N_0 M_1 r_0 r_1 v
        hM4 h_pal (by { omega }) hr0_lt hr1_lt hr0_M1 hr1_M1 _ a b rfl ha hab hva hvb).2.1))
      (h_card K)
  rcases unbounded_consec_gaps_of_poly_log_count 2 (M_1 + 4) (M_1 + 4)
      (max (vanEckPrefixMax (M_1 + 2)) (vanEckPrefixMax 0)) r C D le_rfl
      (fun H => (h_st2 H).2) hcnt2 with ⟨m₁, m₂, hm₁_gt, hcm, hm_gap⟩
  have hm_lt : m₁ < m₂ := hcm.1
  have hm2_mod : m₂ % M = (z_star + 2) % M := (hr1_M1 m₂ (by { omega }) hcm.2.2.1).trans (h_st2 0).1
  have hm2_val : vanEckNthTerm (m₂ + 1) = m₂ - m₁ := consecValOcc_next_eq hcm
  rcases mod_large_val_birth_span M M_1 z_star 0 (m₂ + 1) hz (by { omega }) with
    ⟨a, ha_M1, _, ha_le, ha_eq, ha_mod⟩
  have hsp := (modM_span_decomp M N_0 M_1 r_0 r_1 (vanEckNthTerm (m₂ + 1)) hM4 h_pal
    (by { omega }) hr0_lt hr1_lt hr0_M1 hr1_M1 _ a (m₂ + 1) rfl ha_M1 ha_le ha_eq rfl).2.2
  have heq_add : (a + 1) + ((m₂ + 1) - a) = m₂ + 2 := by { omega }
  have hm_lhs : ((a + 1) + ((m₂ + 1) - a)) % M = (z_star + ((m₂ + 1) - a) % M) % M :=
    by { rw [Nat.add_mod, ha_mod] }
  have hm_rhs : (m₂ + 2) % M = (z_star + 4) % M :=
    by { rw [add_mod_of_left_mod hm2_mod, Nat.mod_add_mod, Nat.add_assoc] }
  have h_span4 : ((m₂ + 1) - a) % M = 4 := mod_cancel_left (Nat.mod_lt _ (by { omega }))
    (by { omega }) (hm_lhs.symm.trans ((congrArg (· % M) heq_add).trans hm_rhs))
  have hb1_le := (stepBit_spec (HasValStep (vanEckNthTerm (m₂ + 1)) a (m₂ + 1) 1)).1
  have hb2_le := (stepBit_spec (HasValStep (vanEckNthTerm (m₂ + 1)) a (m₂ + 1) 2)).1
  rw [h_span4, Nat.mod_eq_of_lt (by { omega })] at hsp
  omega
}

/-- Multiplicative `S`-unit predicate: `x` is a product `∏_t L[t] ^ e_t` (`e_t ≥ 0`). -/
def IsSUnit : List ℕ → ℕ → Prop
  | [], x => x = 1
  | b :: bs, x => ∃ e y, IsSUnit bs y ∧ x = b ^ e * y

/-- Finite `S`-unit cover of all `L`-generated `S`-units up to `2 ^ K`. -/
def sUnitFinset : List ℕ → ℕ → Finset ℕ
  | [], _ => {1}
  | b :: bs, K => (Finset.range (K + 1) ×ˢ sUnitFinset bs K).image (fun ey => b ^ ey.1 * ey.2)

/-- Every `L`-generated `S`-unit (`∀ b ∈ L, 2 ≤ b`) up to `2 ^ K` lies in `sUnitFinset L K`, whose
cardinality is at most `(K + 1) ^ L.length`. -/
lemma isSUnit_mem_finset_and_card (L : List ℕ) (hL : ∀ b ∈ L, 2 ≤ b) (K : ℕ) :
    (sUnitFinset L K).card ≤ (K + 1) ^ L.length ∧
      ∀ x, IsSUnit L x → 1 ≤ x ∧ (x ≤ 2 ^ K → x ∈ sUnitFinset L K) := by {
  induction L with
  | nil =>
    refine ⟨by { simp [sUnitFinset] }, ?_⟩
    rintro x rfl
    exact ⟨le_rfl, fun _ => Finset.mem_singleton_self 1⟩
  | cons b bs ih =>
    have hb : 2 ≤ b := hL b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, 2 ≤ b' := fun b' hb' => hL b' (List.mem_cons_of_mem b hb')
    rcases ih hbs with ⟨hcard_bs, hmem_bs⟩
    refine ⟨?_, fun x hx => ?_⟩
    · calc (sUnitFinset (b :: bs) K).card
        _ ≤ (Finset.range (K + 1) ×ˢ sUnitFinset bs K).card := Finset.card_image_le
        _ = (K + 1) * (sUnitFinset bs K).card := by { rw [Finset.card_product, Finset.card_range] }
        _ ≤ (K + 1) * (K + 1) ^ bs.length := Nat.mul_le_mul_left (K + 1) hcard_bs
        _ = (K + 1) ^ (b :: bs).length := by { rw [List.length_cons, pow_succ, Nat.mul_comm] }
    · rcases hx with ⟨e, y, hy_u, rfl⟩
      have hy_pos : 1 ≤ y := (hmem_bs y hy_u).1
      have hb_pos : 1 ≤ b ^ e := Nat.one_le_pow e b (by { omega })
      refine ⟨Nat.mul_pos hb_pos hy_pos, fun hle => ?_⟩
      have he_pow : 2 ^ e ≤ b ^ e * y := le_trans (Nat.pow_le_pow_left hb e)
        (Nat.le_mul_of_pos_right (b ^ e) hy_pos)
      have he_le : e ≤ K := (Nat.pow_le_pow_iff_right (by { decide } : 1 < 2)).mp
        (le_trans he_pow hle)
      have hy_le : y ≤ 2 ^ K := le_trans (Nat.le_mul_of_pos_left y hb_pos) hle
      exact Finset.mem_image.mpr ⟨(e, y), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by { omega }), (hmem_bs y hy_u).2 hy_le⟩, rfl⟩
}

/-- **Master `S`-Unit Multiple Palette Exclusion (`M ≥ 5`)**: for any bases `L` (`∀ b ∈ L, 2 ≤ b`)
and `M ≥ 5`, `vanEckNthTerm` cannot eventually stay in `{0, 1, 2} ∪ {x | IsSUnit L x ∧ M ∣ x}`. -/
theorem vanEck_not_eventually_sUnit_dvd (L : List ℕ) (M : ℕ) (hL : ∀ b ∈ L, 2 ≤ b) (hM : 5 ≤ M) :
    ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ∈ ({0, 1, 2} : Set ℕ) ∪ {x | IsSUnit L x ∧ M ∣ x}) := by {
  let S : Set ℕ := ({0, 1, 2} : Set ℕ) ∪ {x | IsSUnit L x ∧ M ∣ x}
  let P_fin : ℕ → Finset ℕ := fun K => insert 0 (insert 1 (insert 2 (sUnitFinset L K)))
  refine poly_log_modOneTwoSet_impossible S P_fin M L.length 1 3 hM ?_ ?_ ?_
  · intro x hx
    rcases hx with hx012 | ⟨_, hdvd⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx012
      exact Or.inl (by { omega })
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hdvd)
  · intro K x hx hle
    rcases hx with hx012 | ⟨hsu, _⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx012
      rcases hx012 with rfl | rfl | rfl
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 2 _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (((isSUnit_mem_finset_and_card L hL K).2 x hsu).2 hle)))
  · intro K
    have c1 := Finset.card_insert_le 0 (insert 1 (insert 2 (sUnitFinset L K)))
    have c2 := Finset.card_insert_le 1 (insert 2 (sUnitFinset L K))
    have c3 := Finset.card_insert_le 2 (sUnitFinset L K)
    have c4 := (isSUnit_mem_finset_and_card L hL K).1
    change (insert 0 (insert 1 (insert 2 (sUnitFinset L K)))).card ≤ 1 * (K + 1) ^ L.length + 3
    omega
}

/-- **Biprime Positive-Power Palette Forces `InfiniteTwos`**: for ANY primes `p, q` (so `4 ≤ p * q`,
including `5 ≤ p * q`), `{0, 1, 2} ∪ {p ^ i * q ^ j | i, j ≥ 1}` forces `InfiniteTwos`. -/
theorem biprime_pos_powers_forces_infinite_twos (p q N_0 : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h_pal : ∀ m > N_0,
      vanEckNthTerm m ∈ ({0, 1, 2} : Set ℕ) ∪ {x | ∃ i ≥ 1, ∃ j ≥ 1, x = p ^ i * q ^ j}) :
    InfiniteTwos := by {
  refine modOneTwoSet_forces_infinite_twos (p * q) N_0
    (Nat.mul_le_mul hp.two_le hq.two_le) (fun m hm => ?_)
  rcases h_pal m hm with hx012 | ⟨i, hi, j, hj, hx⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx012
    exact Or.inl (by { omega })
  · have hdvd : p * q ∣ p ^ i * q ^ j :=
      by { simpa only [pow_one] using Nat.mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj) }
    rw [hx]
    exact Or.inr (Nat.mod_eq_zero_of_dvd hdvd)
}

/-- **Biprime Positive-Power Palette Exclusion (`p * q ≥ 5`)**: for any primes `p, q` with
`5 ≤ p * q` (including all `p ≠ q`), `{0, 1, 2} ∪ {p ^ i * q ^ j | i, j ≥ 1}` is impossible. -/
theorem vanEck_not_eventually_biprime_pos_powers (p q : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : 5 ≤ p * q) :
    ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ∈ ({0, 1, 2} : Set ℕ) ∪ {x | ∃ i ≥ 1, ∃ j ≥ 1, x = p ^ i * q ^ j}) := by {
  rintro ⟨N_0, h_pal⟩
  have hL : ∀ b ∈ ([p, q] : List ℕ), 2 ≤ b :=
    List.forall_mem_cons.mpr ⟨hp.two_le, List.forall_mem_singleton.mpr hq.two_le⟩
  refine vanEck_not_eventually_sUnit_dvd [p, q] (p * q) hL hpq ⟨N_0, fun m hm => ?_⟩
  rcases h_pal m hm with hx012 | ⟨i, hi, j, hj, hx⟩
  · exact Or.inl hx012
  · have hdvd : p * q ∣ p ^ i * q ^ j :=
      by { simpa only [pow_one] using Nat.mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj) }
    rw [hx]
    exact Or.inr ⟨⟨i, q ^ j, ⟨j, 1, rfl, (Nat.mul_one _).symm⟩, rfl⟩, hdvd⟩
}

/-- **Prime-Power Palette Exclusion (`p ≥ 5`)**: for every prime `p ≥ 5`, `vanEckNthTerm` cannot
eventually stay inside `{0, 1, 2} ∪ {p ^ k | k ≥ 1}`. -/
theorem vanEck_not_eventually_prime_pos_powers (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ¬ (∃ N_0, ∀ m > N_0,
        vanEckNthTerm m ∈ ({0, 1, 2} : Set ℕ) ∪ {x | ∃ k ≥ 1, x = p ^ k}) := by {
  rintro ⟨N_0, h_pal⟩
  have hL : ∀ b ∈ ([p] : List ℕ), 2 ≤ b := List.forall_mem_singleton.mpr hp.two_le
  refine vanEck_not_eventually_sUnit_dvd [p] p hL hp5 ⟨N_0, fun m hm => ?_⟩
  rcases h_pal m hm with hx012 | ⟨k, hk, hx⟩
  · exact Or.inl hx012
  · have hdvd : p ∣ p ^ k := by { simpa only [pow_one] using pow_dvd_pow p hk }
    rw [hx]
    exact Or.inr ⟨⟨k, 1, rfl, (Nat.mul_one _).symm⟩, hdvd⟩
}

end R05Sub07
