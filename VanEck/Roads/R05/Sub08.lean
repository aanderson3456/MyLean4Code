/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 05.08 — Polynomial-Value Palettes (`Squares`, `Cubes`, `Scaled Polynomials M * P(k)`).
-/
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R05Sub08

/-- Palette `{0, 1} ∪ {M * P k : k ∈ ℕ}`. -/
def OneScaledPolySet (M : ℕ) (P : ℕ → ℕ) : Set ℕ := {x | x ≤ 1 ∨ ∃ k, x = M * P k}
/-- Palette `{0, 1, 2} ∪ {M * P k : k ∈ ℕ}`. -/
def TwoScaledPolySet (M : ℕ) (P : ℕ → ℕ) : Set ℕ := {x | x ≤ 2 ∨ ∃ k, x = M * P k}
/-- Monomial palette `{0, 1, 2} ∪ {M * k^d : k ∈ ℕ}`. -/
abbrev TwoScaledMonomialSet (M d : ℕ) : Set ℕ := TwoScaledPolySet M (fun k => k ^ d)
/-- Palette of perfect squares `{k^2 : k ∈ ℕ}`. -/
def SquaresSet : Set ℕ := {x | ∃ k, x = k ^ 2}
/-- Palette of perfect cubes `{k^3 : k ∈ ℕ}`. -/
def CubesSet : Set ℕ := {x | ∃ k, x = k ^ 3}

/-- Universal `{0, 1} ∪ {M * P k}` (`M ≥ 3`) exclusion and infinitely-often escape. -/
theorem vanEck_not_eventually_one_union_scaled_poly (M : ℕ) (P : ℕ → ℕ) (hM : 3 ≤ M) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ OneScaledPolySet M P) ∧
      (∀ N, ∃ m > N, 2 ≤ vanEckNthTerm m ∧ ∀ k, vanEckNthTerm m ≠ M * P k) := by {
  have h_no_one : ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ OneScaledPolySet M P) := by {
    rintro ⟨N_0, h_pal⟩
    have h1_mod2 : 1 % M ≠ 2 := by {
      rw [Nat.mod_eq_of_lt (by { omega })]
      omega
    }
    refine vanEck_not_eventually_singleExceptMod M 1 hM h1_mod2 ⟨N_0, fun m hm => ?_⟩
    rcases h_pal m hm with hle | ⟨k, hk⟩
    · rcases (by { omega } : vanEckNthTerm m = 0 ∨ vanEckNthTerm m = 1) with h0 | h1
      · exact Or.inr (h0.symm ▸ Nat.zero_mod M)
      · exact Or.inl h1
    · exact Or.inr (hk.symm ▸ Nat.mul_mod_right M (P k))
  }
  refine ⟨h_no_one, fun N => by_contra (fun hnot => ?_)⟩
  push Not at hnot
  exact h_no_one ⟨N, fun m hm =>
    if hle : vanEckNthTerm m ≤ 1 then Or.inl hle else Or.inr (hnot m hm (by { omega }))⟩
}

/-- Refutes `{0, 1} ∪ {3 k^2}`, `{0, 1} ∪ {4 k^2}`, `{0, 1} ∪ {(3k)(9k-1)}`, `{0, 1} ∪ {k^3-k}`. -/
theorem vanEck_not_eventually_mod_locked_poly_examples :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 1 ∨ ∃ k, vanEckNthTerm m = 3 * k ^ 2) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 1 ∨ ∃ k, vanEckNthTerm m = 4 * k ^ 2) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 1 ∨ ∃ k, vanEckNthTerm m = 3 * k * (9 * k - 1)) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 1 ∨ ∃ k, vanEckNthTerm m = k ^ 3 - k) := by {
  refine ⟨(vanEck_not_eventually_one_union_scaled_poly 3 (fun k => k ^ 2) (by { decide })).1,
    (vanEck_not_eventually_one_union_scaled_poly 4 (fun k => k ^ 2) (by { decide })).1,
    fun ⟨N_0, h⟩ => (vanEck_not_eventually_one_union_scaled_poly 3 (fun k => k * (9 * k - 1))
      (by { decide })).1 ⟨N_0, fun m hm => (h m hm).imp_right
        (fun ⟨k, hk⟩ => ⟨k, by { rw [hk, Nat.mul_assoc] }⟩)⟩, ?_⟩
  rintro ⟨N_0, h⟩
  refine (vanEck_not_eventually_one_union_scaled_poly 6 (fun k => (k ^ 3 - k) / 6)
    (by { decide })).1 ⟨N_0, fun m hm => (h m hm).imp_right (fun ⟨k, hk⟩ => ⟨k, ?_⟩)⟩
  have hdvd : (k ^ 3 - k) % 6 = 0 := by {
    cases k with
    | zero => rfl
    | succ n =>
      have h_id : (n + 1) ^ 3 - (n + 1) = n * (n + 1) * (n + 2) := by {
        have hc : (n + 1) ^ 3 = n * (n + 1) * (n + 2) + (n + 1) := by { ring }
        omega
      }
      rw [h_id, Nat.mul_mod, Nat.mul_mod n, Nat.add_mod n 1, Nat.add_mod n 2]
      exact (by { decide } :
        ∀ r < 6, r * ((r + 1 % 6) % 6) % 6 * ((r + 2 % 6) % 6) % 6 = 0)
        (n % 6) (Nat.mod_lt n (by { decide }))
  }
  exact hk.trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)).symm
}

/-- Staying inside `TwoScaledPolySet M P` or `TwoScaledMonomialSet M d` (`M ≥ 4`) forces `2` i.o. -/
theorem twoScaledMonomial_forces_infinite_twos (M d N_0 : ℕ) (P : ℕ → ℕ) (hM : 4 ≤ M) :
    ((∀ m > N_0, vanEckNthTerm m ∈ TwoScaledPolySet M P) → InfiniteTwos) ∧
      ((∀ m > N_0, vanEckNthTerm m ∈ TwoScaledMonomialSet M d) → InfiniteTwos) := by {
  have hp : ∀ Q : ℕ → ℕ, (∀ m > N_0, vanEckNthTerm m ∈ TwoScaledPolySet M Q) → InfiniteTwos :=
    fun Q h_pal => modOneTwoSet_forces_infinite_twos M N_0 hM (fun m hm =>
      (h_pal m hm).imp_right (fun ⟨k, hk⟩ => hk.symm ▸ Nat.mul_mod_right M (Q k)))
  exact ⟨hp P, hp (fun k => k ^ d)⟩
}

/-- Square-root-counting (`[0, B^2]`) engine forcing unbounded consecutive occurrence gaps. -/
lemma unbounded_consec_gaps_of_sqrt_palette (S : Set ℕ) (P_sq : ℕ → Finset ℕ) (N_0 M_1 s X C D : ℕ)
    (hs_pos : 0 < s) (hS : ∀ m > N_0, vanEckNthTerm m ∈ S) (hM1 : N_0 ≤ M_1)
    (h_inf : ∀ H, ∃ m > H, vanEckNthTerm m = s) (h_cov : ∀ B x, x ∈ S → x ≤ B ^ 2 → x ∈ P_sq B)
    (h_card : ∀ B, (P_sq B).card ≤ C * B + D)
    (h_no2 : ∀ v a b, M_1 < a → a ≤ b → vanEckNthTerm a = v → vanEckNthTerm b = v →
      NoTwoValSteps v a b s) :
    ∃ p q, M_1 + s + 2 < p ∧ IsConsecValOcc s p q ∧ X < q - p := by {
  by_contra hnot
  rcases h_inf (M_1 + s + 2) with ⟨m_0, hm0_gt, hm0_s⟩
  have h_bdd : ∀ p q, m_0 ≤ p → IsConsecValOcc s p q → q - p ≤ X := fun p q hp hc =>
    by_contra (fun hgt => hnot ⟨p, q, by { omega }, hc, by { omega }⟩)
  let B := C * (X + 1) + (D * (X + 1) + m_0)
  let S_m := (Finset.Icc (M_1 + s + 2) (B ^ 2)).filter (fun m => vanEckNthTerm m = s)
  have h_inj : Set.InjOn (fun m => vanEckNthTerm (m - 1)) (S_m : Set ℕ) :=
    fun m₁ hm₁ m₂ hm₂ heq => by {
      have hf₁ := Finset.mem_filter.mp hm₁
      have hf₂ := Finset.mem_filter.mp hm₂
      rcases lt_trichotomy m₁ m₂ with hlt | h_eq | hgt
      · exact absurd heq (no_two_steps_pred_inj_lt hs_pos h_no2
          (Finset.mem_Icc.mp hf₁.1).1 hlt hf₁.2 hf₂.2)
      · exact h_eq
      · exact absurd heq.symm (no_two_steps_pred_inj_lt hs_pos h_no2
          (Finset.mem_Icc.mp hf₂.1).1 hgt hf₂.2 hf₁.2)
    }
  have h_up : S_m.card ≤ C * B + D := (Finset.card_image_of_injOn h_inj).symm ▸
    le_trans (Finset.card_le_card (fun v hv => by {
      rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      have hmb := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      exact h_cov B _ (hS (m - 1) (by { omega }))
        (le_trans (vanEckNthTerm_le_n (m - 1)) (by { omega }))
    })) (h_card B)
  have h_top : m_0 + (C * B + D) * (X + 1) ≤ B ^ 2 := by {
    have h1 : m_0 + (C * B + D) * (X + 1) = C * (X + 1) * B + (D * (X + 1) + m_0) * 1 := by { ring }
    have h2 : B ^ 2 = C * (X + 1) * B + (D * (X + 1) + m_0) * B := by { ring }
    rw [h1, h2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by { omega })) _
  }
  have h_sub : ((Finset.Icc m_0 (m_0 + (C * B + D) * (X + 1))).filter
      (fun m => vanEckNthTerm m = s)).card ≤ S_m.card := Finset.card_le_card (fun x hx => by {
    rcases Finset.mem_filter.mp hx with ⟨hxi, hxs⟩
    have hxb := Finset.mem_Icc.mp hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxs⟩
  })
  have h_low := occ_card_ge_of_bounded_consec s m_0 X (C * B + D) hm0_s h_inf h_bdd
  omega
}

/-- `O(√N)` `{0, 1, 2} ∪ Mℕ` (`M ≥ 5`) exclusion engine for `|[0, B^2] ∩ S| ≤ C * B + D`. -/
theorem sqrt_modOneTwoSet_impossible (S : Set ℕ) (P_sq : ℕ → Finset ℕ) (M C D : ℕ)
    (hM : 5 ≤ M) (h_sub : ∀ x, x ∈ S → x ∈ ModOneTwoSet M)
    (h_cov : ∀ B x, x ∈ S → x ≤ B ^ 2 → x ∈ P_sq B) (h_card : ∀ B, (P_sq B).card ≤ C * B + D) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ S) := by {
  rintro ⟨N_0, hS⟩
  have h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M := fun m hm => h_sub _ (hS m hm)
  have hM4 : 4 ≤ M := by { omega }
  rcases modM_one_locked M N_0 hM4 h_pal with ⟨T_0, hT0, r_0, hr0_lt, hr0⟩
  rcases modM_two_locked M N_0 T_0 r_0 hM4 h_pal hT0 hr0_lt hr0 with ⟨T_1, hT1, r_1, hr1_lt, hr1⟩
  have hr0' : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0 := fun m hm => hr0 m (by { omega })
  rcases modM_zero_locked M N_0 T_1 r_0 r_1 hM4 h_pal (by { omega }) hr0_lt hr1_lt hr0' hr1 with
    ⟨M_1, hM1, z_star, _, hz⟩
  have hr0_m : ∀ m > M_1, vanEckNthTerm m = 1 → m % M = r_0 := fun m hm => hr0' m (by { omega })
  have hr1_m : ∀ m > M_1, vanEckNthTerm m = 2 → m % M = r_1 := fun m hm => hr1 m (by { omega })
  have h_st := fun H => modM_step_two_forced_at M N_0 M_1 r_0 r_1 z_star H hM4 h_pal
    (by { omega }) hr0_lt hr1_lt hr0_m hr1_m hz
  rcases unbounded_consec_gaps_of_sqrt_palette S P_sq N_0 M_1 2
      (max (vanEckPrefixMax (M_1 + 2)) (vanEckPrefixMax 0)) C D (by { decide }) hS
      (by { omega }) (fun H => (h_st H).2) h_cov h_card
      (fun v a b ha hab hva hvb => (modM_span_decomp M N_0 M_1 r_0 r_1 v hM4 h_pal
        (by { omega }) hr0_lt hr1_lt hr0_m hr1_m _ a b rfl ha hab hva hvb).2.1) with
    ⟨m₁, m₂, hm₁_gt, hcm, hm_gap⟩
  have hm_lt : m₁ < m₂ := hcm.1
  have hm2_mod : m₂ % M = (z_star + 2) % M := (hr1_m m₂ (by { omega }) hcm.2.2.1).trans (h_st 0).1
  have hm2_val : vanEckNthTerm (m₂ + 1) = m₂ - m₁ := consecValOcc_next_eq hcm
  rcases mod_large_val_birth_span M M_1 z_star 0 (m₂ + 1) hz (by { omega }) with
    ⟨a, ha_M1, _, ha_le, ha_eq, ha_mod⟩
  have hsp := (modM_span_decomp M N_0 M_1 r_0 r_1 (vanEckNthTerm (m₂ + 1)) hM4 h_pal (by { omega })
    hr0_lt hr1_lt hr0_m hr1_m _ a (m₂ + 1) rfl ha_M1 ha_le ha_eq rfl).2.2
  have heq_add : (a + 1) + ((m₂ + 1) - a) = m₂ + 2 := by { omega }
  have hm_lhs : ((a + 1) + ((m₂ + 1) - a)) % M = (z_star + ((m₂ + 1) - a) % M) % M := by {
    rw [Nat.add_mod, ha_mod]
  }
  have hm_rhs : (m₂ + 2) % M = (z_star + 4) % M := by {
    rw [add_mod_of_left_mod hm2_mod, Nat.mod_add_mod, Nat.add_assoc]
  }
  have h_span4 : ((m₂ + 1) - a) % M = 4 := mod_cancel_left (Nat.mod_lt _ (by { omega }))
    (by { omega }) (hm_lhs.symm.trans ((congrArg (· % M) heq_add).trans hm_rhs))
  have hb1_le := (stepBit_spec (HasValStep (vanEckNthTerm (m₂ + 1)) a (m₂ + 1) 1)).1
  have hb2_le := (stepBit_spec (HasValStep (vanEckNthTerm (m₂ + 1)) a (m₂ + 1) 2)).1
  rw [h_span4, Nat.mod_eq_of_lt (by { omega })] at hsp
  omega
}

/-- Unconditional impossibility of `{0, 1, 2} ∪ {M * k^d}` for every `M ≥ 5` and `d ≥ 2`. -/
theorem vanEck_not_eventually_twoScaledMonomial_ge_five (M d : ℕ) (hM : 5 ≤ M) (hd : 2 ≤ d) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ TwoScaledMonomialSet M d) := by {
  let P_sq : ℕ → Finset ℕ := fun B =>
    Finset.range 3 ∪ (Finset.range (B + 1)).image (fun k => M * k ^ d)
  refine sqrt_modOneTwoSet_impossible (TwoScaledMonomialSet M d) P_sq M 1 4 hM
    (fun x hx => hx.imp_right (fun ⟨k, hk⟩ => hk.symm ▸ Nat.mul_mod_right M (k ^ d))) ?_ ?_
  · intro B x hx hle
    rcases hx with hx2 | ⟨k, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by { omega }))
    · have hkB : k ≤ B := by {
        by_cases hk0 : k = 0
        · omega
        · have hk2 : k ^ 2 ≤ B ^ 2 := le_trans (Nat.pow_le_pow_right (by { omega }) hd)
            (le_trans (Nat.le_mul_of_pos_left _ (by { omega })) hle)
          nlinarith
      }
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by { omega }), rfl⟩)
  · intro B
    have hu := Finset.card_union_le (Finset.range 3)
      ((Finset.range (B + 1)).image (fun k => M * k ^ d))
    have hi : ((Finset.range (B + 1)).image (fun k => M * k ^ d)).card ≤ B + 1 :=
      le_trans Finset.card_image_le (le_of_eq (Finset.card_range (B + 1)))
    have hr3 : (Finset.range 3).card = 3 := Finset.card_range 3
    change (Finset.range 3 ∪ (Finset.range (B + 1)).image (fun k => M * k ^ d)).card ≤ 1 * B + 4
    omega
}

/-- Quadratic modular (`k^2 % 3 ≠ 2`, `k^2 % 4 ∈ {0, 1}`, `k^2 % 8 ∈ {0, 1, 4}`) & gap laws. -/
theorem mem_squaresSet_residues_and_gap {x : ℕ} (hx : x ∈ SquaresSet) :
    x % 3 ≠ 2 ∧ (x % 4 = 0 ∨ x % 4 = 1) ∧
      (x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 4) ∧ (x ≤ 1 ∨ 4 ≤ x) := by {
  rcases hx with ⟨k, rfl⟩
  have h8 : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by {
    rw [Nat.pow_mod]
    exact (by { decide } : ∀ r < 8, r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4)
      (k % 8) (Nat.mod_lt k (by { decide }))
  }
  refine ⟨by { rw [Nat.pow_mod]
               exact (by { decide } : ∀ r < 3, r ^ 2 % 3 ≠ 2) (k % 3)
                 (Nat.mod_lt k (by { decide })) }, by { omega }, h8, ?_⟩
  rcases lt_or_ge k 2 with hk2 | hk2
  · exact Or.inl ((by { decide } : ∀ r < 2, r ^ 2 ≤ 1) k hk2)
  · exact Or.inr (Nat.pow_le_pow_left hk2 2)
}

/-- Cubic modular (`k^3 % 9 ∈ {0, 1, 8}`, `k^3 % 8 ∉ {2, 4, 6}`) & gap (`x ≤ 1 ∨ 8 ≤ x`) laws. -/
theorem mem_cubesSet_residues_and_gap {x : ℕ} (hx : x ∈ CubesSet) :
    (x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 8) ∧
      (x % 8 ≠ 2 ∧ x % 8 ≠ 4 ∧ x % 8 ≠ 6) ∧ (x ≤ 1 ∨ 8 ≤ x) := by {
  rcases hx with ⟨k, rfl⟩
  refine ⟨by { rw [Nat.pow_mod]
               exact (by { decide } : ∀ r < 9, r ^ 3 % 9 = 0 ∨ r ^ 3 % 9 = 1 ∨ r ^ 3 % 9 = 8)
                 (k % 9) (Nat.mod_lt k (by { decide })) },
    by { rw [Nat.pow_mod]
         exact (by { decide } : ∀ r < 8, r ^ 3 % 8 ≠ 2 ∧ r ^ 3 % 8 ≠ 4 ∧ r ^ 3 % 8 ≠ 6)
           (k % 8) (Nat.mod_lt k (by { decide })) }, ?_⟩
  rcases lt_or_ge k 2 with hk2 | hk2
  · exact Or.inl ((by { decide } : ∀ r < 2, r ^ 3 ≤ 1) k hk2)
  · exact Or.inr (Nat.pow_le_pow_left hk2 3)
}

/-- Return-gap modular (`% 3 ≠ 2`, `% 4 ∈ {0, 1}`) & `0`/`1`-gap (`≥ 4`) laws on `SquaresSet`. -/
theorem squares_tail_consec_obstructions (N_0 v p q : ℕ)
    (h_sq : ∀ m > N_0, vanEckNthTerm m ∈ SquaresSet) (hq : N_0 ≤ q) (hc : IsConsecValOcc v p q) :
    (q - p) % 3 ≠ 2 ∧ ((q - p) % 4 = 0 ∨ (q - p) % 4 = 1) ∧
      ((q - p) % 8 = 0 ∨ (q - p) % 8 = 1 ∨ (q - p) % 8 = 4) ∧
      (q - p = 1 ∨ 4 ≤ q - p) ∧ (((v = 0 ∧ 1 ≤ p) ∨ v = 1) → 4 ≤ q - p) := by {
  have hlt : p < q := hc.1
  have hmem := consecValOcc_next_eq hc ▸ h_sq (q + 1) (by { omega })
  rcases mem_squaresSet_residues_and_gap hmem with ⟨h3, h4, h8, hgap⟩
  refine ⟨h3, h4, h8, by { omega }, fun hv => ?_⟩
  rcases hv with ⟨rfl, hp1⟩ | rfl
  · have hge2 := consecutive_zeros_gap_ge_two q p hp1 hc.2.2.1 hc.2.1 hc.1
    omega
  · have hge3 := vanEck_one_gap_ge_three hc.1 hc.2.1 hc.2.2.1
    omega
}

/-- Return-gap modular (`% 9 ∈ {0, 1, 8}`) & `0`/`1`-gap (`≥ 8`) laws on `CubesSet` tails. -/
theorem cubes_tail_consec_obstructions (N_0 v p q : ℕ)
    (h_cb : ∀ m > N_0, vanEckNthTerm m ∈ CubesSet) (hq : N_0 ≤ q) (hc : IsConsecValOcc v p q) :
    ((q - p) % 9 = 0 ∨ (q - p) % 9 = 1 ∨ (q - p) % 9 = 8) ∧
      ((q - p) % 8 ≠ 2 ∧ (q - p) % 8 ≠ 4 ∧ (q - p) % 8 ≠ 6) ∧
      (q - p = 1 ∨ 8 ≤ q - p) ∧ (((v = 0 ∧ 1 ≤ p) ∨ v = 1) → 8 ≤ q - p) := by {
  have hlt : p < q := hc.1
  have hmem := consecValOcc_next_eq hc ▸ h_cb (q + 1) (by { omega })
  rcases mem_cubesSet_residues_and_gap hmem with ⟨h9, h8, hgap⟩
  refine ⟨h9, h8, by { omega }, fun hv => ?_⟩
  rcases hv with ⟨rfl, hp1⟩ | rfl
  · have hge2 := consecutive_zeros_gap_ge_two q p hp1 hc.2.2.1 hc.2.1 hc.1
    omega
  · have hge3 := vanEck_one_gap_ge_three hc.1 hc.2.1 hc.2.2.1
    omega
}

end R05Sub08
