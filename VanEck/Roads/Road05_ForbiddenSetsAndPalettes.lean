/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 5 — Forbidden Sets, Sparse Palettes & Pair-Exclusions (`{2, k}` and `[B3]` Frontier).

Main unconditional results proved in this file (zero `sorry`, standard axioms only):
1. Generalized linear-logarithmic counting engine (`unbounded_consec_gaps_of_linear_log_count`):
   upgrades logarithmic occurrence counting from `K + 2` to arbitrary `C * K + D`.
2. Universal Single-Exception Congruence Exclusion (`vanEck_not_eventually_singleExceptMod`):
   for every `M ≥ 3` and every `s` with `s % M ≠ 2`, `vanEckNthTerm` cannot eventually stay
   in `{x | x = s ∨ x % M = 0}` (`2` lies in every complementary infinitely-often target set).
   Corollaries: pure non-divisibility (`∀ M ≥ 3`), `{0, 1} ∪ Mℕ` exclusion, `{3} ∪ 4ℕ` exclusion,
   and `vanEck_not_eventually_powers_of_base` for ALL bases `B ≥ 2`!
3. Universal `{0, 1, 2} ∪ Mℕ` (`M ≥ 4`) Dichotomy (`modOneTwoSet_forces_infinite_twos`):
   staying inside `{x | x ≤ 2 ∨ x % M = 0}` (`M ≥ 4`) unconditionally forces `InfiniteTwos`,
   yielding `vanEck_infinitely_often_two_or_non_mul_ge_three` unconditionally.
4. Sublinear `{0, 1, 2} ∪ Mℕ` (`M ≥ 5`) Exclusion (`sublinear_modOneTwoSet_impossible`):
   refutes every palette `S ⊆ {x | x ≤ 2 ∨ x % M = 0}` (`M ≥ 5`) with `|S ∩ [0, 2^K]| ≤ C*K + D`.
   Corollaries: `vanEck_not_eventually_factorials` (`{0} ∪ {k!}`), `{0, 1, 2} ∪ {B^k}` (`B ≥ 5`),
   and general lacunary `M`-multiple palettes (`M ≥ 5`).
5. Small-interval `{1..K}`-free tail structure (`isVanEckFrom_small_interval_free_window_inj`,
   `isVanEckFrom_small_interval_free_zeros_window_bound`, `small_interval_free_forest_squeeze`).
6. `[B3]` (`FibonacciSet`) frontier: Pisano mod-`8` exclusion of `4` and `6`
   (`mem_fibonacciSet_mod_eight_ne_four_six`), `2 * K + 5` logarithmic counting (`fibFinset`),
   unbounded-gap forcing under `NoTwoValSteps`, and `{x ∈ FibonacciSet | x ≤ 2 ∨ x % 8 = 0}`
   impossibility.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

/-!
## Section 1: Modular Helpers & Generalized Linear-Logarithmic Unbounded-Gap Engine
-/

lemma lt_two_mul_mod_eq {u M : ℕ} (hu : u < 2 * M) :
    u % M = if u < M then u else u - M := by {
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by { omega })]
    exact Nat.mod_eq_of_lt (by { omega })
}

lemma add_mod_of_left_mod {a b r M : ℕ} (ha : a % M = r) :
    (a + b) % M = (r + b) % M := by {
  rw [Nat.add_mod, ha, Nat.add_mod_mod]
}

lemma add_mod_of_right_mod {a b r M : ℕ} (hb : b % M = r) :
    (a + b) % M = (a + r) % M := by {
  rw [Nat.add_mod, hb, Nat.mod_add_mod]
}

lemma mod_cancel_left {M c x y : ℕ} (hx : x < M) (hy : y < M)
    (h : (c + x) % M = (c + y) % M) : x = y := by {
  have hM : 0 < M := by { omega }
  let r := c % M
  have hr : r < M := Nat.mod_lt c hM
  have h1 : (r + x) % M = (c + x) % M := Nat.mod_add_mod c M x
  have h2 : (r + y) % M = (c + y) % M := Nat.mod_add_mod c M y
  have heq : (r + x) % M = (r + y) % M := h1.trans (h.trans h2.symm)
  rw [lt_two_mul_mod_eq (u := r + x) (by { omega }),
    lt_two_mul_mod_eq (u := r + y) (by { omega })] at heq
  split_ifs at heq with ha hb hb
  · omega
  · omega
  · omega
  · omega
}

lemma mod_eq_of_succ_mod_eq {M a b : ℕ} (hM : 1 ≤ M)
    (h : (a + 1) % M = (b + 1) % M) : a % M = b % M := by {
  have ha : a % M < M := Nat.mod_lt a hM
  have hb : b % M < M := Nat.mod_lt b hM
  have h1 : (1 + a % M) % M = (a + 1) % M := by {
    rw [Nat.add_mod_mod, Nat.add_comm]
  }
  have h2 : (1 + b % M) % M = (b + 1) % M := by {
    rw [Nat.add_mod_mod, Nat.add_comm]
  }
  exact mod_cancel_left ha hb (h1.trans (h.trans h2.symm))
}

/-- Birth-zero span anchor modulo arbitrary `M ≥ 1`: if all zeros `> M_1` share residue `z_star`,
any large positive term at `idx` was born at `a > max M_1 H_idx` with `(a + 1) % M = z_star`. -/
lemma mod_large_val_birth_span (M M_1 z_star H_idx idx : ℕ)
    (hz : ∀ m > M_1, vanEckNthTerm m = 0 → m % M = z_star)
    (h_large : max (vanEckPrefixMax (M_1 + 2)) (vanEckPrefixMax H_idx) < vanEckNthTerm idx) :
    ∃ a, M_1 < a ∧ H_idx < a ∧ a ≤ idx ∧
      vanEckNthTerm a = vanEckNthTerm idx ∧ (a + 1) % M = z_star := by {
  have hpos : 0 < vanEckNthTerm idx := by { omega }
  rcases pos_term_has_unique_birth_zero idx hpos with ⟨z_b, hzb_ge3, hzb_le, hzb_0, hzb_eq, _, _⟩
  have hgt_M1 : M_1 + 2 < z_b - 1 := by {
    by_contra hle
    have hpm := vanEckNthTerm_le_prefixMax (M_1 + 2) (z_b - 1) (by { omega })
    omega
  }
  have hgt_H : H_idx < z_b - 1 := by {
    by_contra hle
    have hpm := vanEckNthTerm_le_prefixMax H_idx (z_b - 1) (by { omega })
    omega
  }
  have hzb_mod : z_b % M = z_star := hz z_b (by { omega }) hzb_0
  have hsub : z_b - 1 + 1 = z_b := by { omega }
  refine ⟨z_b - 1, by { omega }, hgt_H, by { omega }, hzb_eq, ?_⟩
  rw [hsub]
  exact hzb_mod
}

/-- Generalized Logarithmic-Counting Unbounded-Gap Lemma: if occurrences of an infinitely-recurring
value `s` in `[A, 2^K]` grow at most linearly in `K` (`≤ C * K + D`), then `s` has arbitrarily
large consecutive occurrence gaps. -/
theorem unbounded_consec_gaps_of_linear_log_count (s A M X C D : ℕ) (hAM : A ≤ M)
    (h_inf : ∀ H_idx, ∃ m > H_idx, vanEckNthTerm m = s)
    (h_cnt : ∀ K,
      ((Finset.Icc A (2 ^ K)).filter (fun m => vanEckNthTerm m = s)).card ≤ C * K + D) :
    ∃ p q, M < p ∧ IsConsecValOcc s p q ∧ X < q - p := by {
  by_contra hnot
  rcases h_inf M with ⟨m_0, hm0_gt, hm0_s⟩
  have h_bdd : ∀ p q, m_0 ≤ p → IsConsecValOcc s p q → q - p ≤ X := fun p q hp hc =>
    by_contra (fun hgt => hnot ⟨p, q, by { omega }, hc, by { omega }⟩)
  let U := C * (X + 1)
  let V := m_0 + (2 * C + D) * (X + 1)
  let k := U + V
  let K := k + 2
  have h_low := occ_card_ge_of_bounded_consec s m_0 X (C * K + D) hm0_s h_inf h_bdd
  have h_top : m_0 + (C * K + D) * (X + 1) ≤ 2 ^ K := by {
    have hsq : m_0 + (C * (k + 2) + D) * (X + 1) ≤ (k + 1) ^ 2 := by {
      have hk : k = U + V := rfl
      have hU : U = C * (X + 1) := rfl
      have hV : V = m_0 + (2 * C + D) * (X + 1) := rfl
      nlinarith
    }
    exact le_trans hsq (succ_sq_le_pow_two_add_two k)
  }
  have h_sub :
      (Finset.Icc m_0 (m_0 + (C * K + D) * (X + 1))).filter (fun m => vanEckNthTerm m = s) ⊆
        (Finset.Icc A (2 ^ K)).filter (fun m => vanEckNthTerm m = s) := by {
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxi, hxs⟩
    have hxb := Finset.mem_Icc.mp hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxs⟩
  }
  have h_up := le_trans (Finset.card_le_card h_sub) (h_cnt K)
  omega
}

/-- Predecessor-injectivity count bound for any palette `S` covered up to `2^K` by `P_fin K`. -/
lemma palette_small_val_card_le (S : Set ℕ) (P_fin : ℕ → Finset ℕ) (N_0 M_1 s K : ℕ)
    (hs_pos : 0 < s) (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ S) (hM1 : N_0 ≤ M_1)
    (h_cov : ∀ x, x ∈ S → x ≤ 2 ^ K → x ∈ P_fin K)
    (h_no_two : ∀ v a b, M_1 < a → a ≤ b → vanEckNthTerm a = v → vanEckNthTerm b = v →
      NoTwoValSteps v a b s) :
    ((Finset.Icc (M_1 + s + 2) (2 ^ K)).filter (fun m => vanEckNthTerm m = s)).card ≤
      (P_fin K).card := by {
  let S_m := (Finset.Icc (M_1 + s + 2) (2 ^ K)).filter (fun m => vanEckNthTerm m = s)
  have h_inj : Set.InjOn (fun m => vanEckNthTerm (m - 1)) (S_m : Set ℕ) := by {
    intro m₁ hm₁ m₂ hm₂ heq
    have hf₁ := Finset.mem_filter.mp hm₁
    have hf₂ := Finset.mem_filter.mp hm₂
    have hb₁ := Finset.mem_Icc.mp hf₁.1
    have hb₂ := Finset.mem_Icc.mp hf₂.1
    rcases lt_trichotomy m₁ m₂ with hlt | h_eq | hgt
    · exact False.elim (no_two_steps_pred_inj_lt hs_pos h_no_two hb₁.1 hlt hf₁.2 hf₂.2 heq)
    · exact h_eq
    · exact False.elim (no_two_steps_pred_inj_lt hs_pos h_no_two hb₂.1 hgt hf₂.2 hf₁.2 heq.symm)
  }
  have h_sub : S_m.image (fun m => vanEckNthTerm (m - 1)) ⊆ P_fin K := by {
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    have hmb := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hle_m := vanEckNthTerm_le_n (m - 1)
    exact h_cov _ (h_pal (m - 1) (by { omega })) (by { omega })
  }
  calc S_m.card = (S_m.image (fun m => vanEckNthTerm (m - 1))).card :=
        (Finset.card_image_of_injOn h_inj).symm
    _ ≤ (P_fin K).card := Finset.card_le_card h_sub
}

/-!
## Section 2: Universal Single-Exception Congruence Exclusion (`{s} ∪ Mℕ`, `M ≥ 3, s % M ≠ 2`)
-/

/-- Palette consisting of multiples of `M` together with a single exceptional value `s`. -/
def SingleExceptModSet (M s : ℕ) : Set ℕ := {x | x = s ∨ x % M = 0}

lemma singleExceptMod_s_locked (M s N_0 : ℕ) (hM : 3 ≤ M) (hs_pos : 0 < s) (hs_mod : s % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M s) :
    ∃ T_0 ≥ N_0, ∃ r_s < M, ∀ m > T_0, vanEckNthTerm m = s → m % M = r_s := by {
  refine eventually_mod_eq_of_consec_dvd M N_0 s (by { omega }) ?_
  intro p q hp hc
  have hlt : p < q := hc.1
  have hnxt := consecValOcc_next_eq hc
  have hmem := h_pal (q + 1) (by { omega })
  rw [hnxt] at hmem
  rcases hmem with hs_eq | hdiv
  · exfalso
    rcases eq_or_lt_of_le (show 1 ≤ s by { omega }) with rfl | hs_gt1
    · have hge3 := one_occ_dist_ge_three hc.1 hc.2.1 hc.2.2.1
      omega
    · have hq1_s : vanEckNthTerm (q + 1) = s := hnxt.trans hs_eq
      have hq2_1 : vanEckNthTerm (q + 2) = 1 :=
        vanEck_consecutive_eq_implies_next_one q (hc.2.2.1.trans hq1_s.symm)
      rcases h_pal (q + 2) (by { omega }) with h1s | h1m
      · omega
      · rw [hq2_1, Nat.mod_eq_of_lt (by { omega })] at h1m
        omega
  · exact hdiv
}

lemma singleExceptMod_span_step {M s v a p b r_s : ℕ} (hM : 3 ≤ M)
    (hs_mod : s % M ≠ 0) (hr_lt : r_s < M) (hlast : IsConsecValOcc v p b) (hbs : b - p = s)
    (hm_b : (b + 1) % M = r_s) (h_aps : NoTwoValSteps v a p s)
    (h_mid : ∀ p₀, a ≤ p₀ → p₀ + s ≤ p → IsConsecValOcc v p₀ (p₀ + s) →
      (p₀ + s + 1) % M = r_s ∧
        (p - (p₀ + s)) % M = (s * stepBit (HasValStep v (p₀ + s) p s)) % M) :
    ¬ HasValStep v a p s := by {
  rintro ⟨p₀, hp₀a, hp₀p, hc₀⟩
  rcases h_mid p₀ hp₀a hp₀p hc₀ with ⟨hm0, hsp_mid⟩
  have hmid_ns : ¬ HasValStep v (p₀ + s) p s :=
    fun ⟨p₁, h1, h2, hc₁⟩ => h_aps p₀ p₁ hp₀a h1 h2 hc₀ hc₁
  rw [(stepBit_spec _).2.2.mpr hmid_ns, Nat.mul_zero, Nat.zero_mod] at hsp_mid
  have hlt := hlast.1
  have heq_add : (p₀ + s + 1) + ((p - (p₀ + s)) + s) = b + 1 := by { omega }
  have hm_sum : ((p₀ + s + 1) + ((p - (p₀ + s)) + s)) % M = r_s := by {
    rw [heq_add]
    exact hm_b
  }
  rw [Nat.add_mod, hm0] at hm_sum
  have hr0 : (r_s + 0) % M = r_s := by {
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt hr_lt
  }
  have hzero := mod_cancel_left (Nat.mod_lt _ (by { omega })) (by { omega } : 0 < M)
    (hm_sum.trans hr0.symm)
  rw [add_mod_of_left_mod hsp_mid, Nat.zero_add] at hzero
  exact hs_mod hzero
}

lemma singleExceptMod_span_decomp (M s N_0 T_0 r_s v : ℕ) (hM : 3 ≤ M) (hs_pos : 0 < s)
    (hs_mod : s % M ≠ 0) (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M s)
    (hT0 : N_0 ≤ T_0) (hr_lt : r_s < M) (hrs : ∀ m > T_0, vanEckNthTerm m = s → m % M = r_s) :
    ∀ d a b, b - a = d → T_0 < a → a ≤ b → vanEckNthTerm a = v → vanEckNthTerm b = v →
      NoTwoValSteps v a b s ∧ (b - a) % M = (s * stepBit (HasValStep v a b s)) % M := by {
  intro d
  refine Nat.strong_induction_on d (fun d ih a b hd hTa hab ha hb => ?_)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hns : ¬ HasValStep v a a s := fun ⟨p, hp1, hp2, _⟩ => by { omega }
    rw [(stepBit_spec _).2.2.mpr hns, Nat.mul_zero, Nat.sub_self]
    exact ⟨fun _ _ h1 h2 h3 _ _ => by { omega }, rfl⟩
  · rcases prev_consecValOcc_of_gt hlt ha hb with ⟨p, hap, hlast⟩
    have hpb : p < b := hlast.1
    have ih_ap := ih (p - a) (by { omega }) a p rfl hTa hap ha hlast.2.1
    have hsp := hasValStep_split_last hap hlast (s := s)
    have hmem := h_pal (b + 1) (by { omega })
    rw [consecValOcc_next_eq hlast] at hmem
    have hba_eq : b - a = (p - a) + (b - p) := by { omega }
    rcases hmem with hbs | hdiv
    · have hnots := singleExceptMod_span_step hM hs_mod hr_lt hlast hbs
        (hrs (b + 1) (by { omega }) ((consecValOcc_next_eq hlast).trans hbs)) ih_ap.1
        (fun p₀ hp₀a hp₀p hc₀ => ⟨hrs (p₀ + s + 1) (by { omega }) (consecValOcc_add_next_eq hc₀),
          (ih (p - (p₀ + s)) (by { omega }) (p₀ + s) p rfl (by { omega })
            hp₀p hc₀.2.2.1 hlast.2.1).2⟩)
      refine ⟨noTwoValSteps_extend hap hlast ih_ap.1 (fun _ => hnots), ?_⟩
      rw [propext hsp, (stepBit_spec _).2.1.mpr (Or.inr (by { omega })), Nat.mul_one]
      rw [(stepBit_spec _).2.2.mpr hnots, Nat.mul_zero, Nat.zero_mod] at ih_ap
      rw [hba_eq, add_mod_of_left_mod ih_ap.2, hbs, Nat.zero_add]
    · have hne_ps : b ≠ p + s := by {
        intro heq
        have hbp : b - p = s := by { omega }
        rw [hbp] at hdiv
        exact hs_mod hdiv
      }
      refine ⟨noTwoValSteps_extend hap hlast ih_ap.1 (fun heq => False.elim (hne_ps heq)), ?_⟩
      rw [propext (hsp.trans ⟨fun h => h.resolve_right hne_ps, Or.inl⟩)]
      rw [hba_eq, add_mod_of_right_mod hdiv, Nat.add_zero, ih_ap.2]
}

lemma singleExceptMod_zero_locked (M s N_0 T_0 r_s : ℕ) (hM : 3 ≤ M) (hs_pos : 0 < s)
    (hs_mod : s % M ≠ 0) (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M s)
    (hT0 : N_0 ≤ T_0) (hr_lt : r_s < M) (hrs : ∀ m > T_0, vanEckNthTerm m = s → m % M = r_s) :
    ∃ M_1 ≥ T_0, ∃ z_star < M, ∀ m > M_1, vanEckNthTerm m = 0 → m % M = z_star := by {
  rcases eventually_no_bad_consec_of_at_most_one T_0 0 (fun p q => q - p = s)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ hs1 hle hc₂ hs2 => by {
        have hlt1 := hc₁.1
        have hlt2 := hc₂.1
        have hq₁ : q₁ = p₁ + s := by { omega }
        have hq₂ : q₂ = p₂ + s := by { omega }
        subst hq₁ hq₂
        exact (singleExceptMod_span_decomp M s N_0 T_0 r_s 0 hM hs_pos hs_mod h_pal hT0 hr_lt hrs
          _ p₁ (p₂ + s) rfl hp₁ (by { omega }) hc₁.2.1 hc₂.2.2.1).1
          p₁ p₂ le_rfl hle le_rfl hc₁ hc₂
      }) with ⟨Ta, hTa, hnos⟩
  rcases eventually_mod_eq_of_consec_dvd M Ta 0 (by { omega }) (fun p q hp hc => by {
    have hlt := hc.1
    have hns := hnos p q hp hc
    have hmem := h_pal (q + 1) (by { omega })
    rw [consecValOcc_next_eq hc] at hmem
    rcases hmem with hbs | hdiv
    · exact False.elim (hns hbs)
    · exact hdiv
  }) with ⟨M_1, hM1, z_star, hz_lt, hz⟩
  exact ⟨M_1, le_trans hTa hM1, z_star, hz_lt, hz⟩
}

lemma singleExceptMod_nonzero_contradiction (M s N_0 : ℕ) (hM : 3 ≤ M) (hs_pos : 0 < s)
    (hs_mod0 : s % M ≠ 0) (hs_mod2 : s % M ≠ 2)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M s) : False := by {
  rcases singleExceptMod_s_locked M s N_0 hM hs_pos hs_mod0 h_pal with
    ⟨T_0, hT0, r_s, hr_lt, hrs⟩
  rcases singleExceptMod_zero_locked M s N_0 T_0 r_s hM hs_pos hs_mod0 h_pal hT0 hr_lt hrs with
    ⟨M_1, hM1, z_star, hz_lt, hz⟩
  rcases infinite_zeros_vanEck M_1 with ⟨z_nx, hznx_gt, hznx_0⟩
  let B := max z_nx (max (vanEckPrefixMax (M_1 + 2)) (vanEckPrefixMax 0))
  rcases vanEck_zero_gaps_unbounded B with ⟨Z1, Z2, hZ1_0, hZ2_0, hZ_lt, hZ_bet, hZ_gt⟩
  have hZ1_gt : M_1 < Z1 := by {
    by_contra hle
    rcases lt_or_eq_of_le (show Z1 ≤ z_nx by { omega }) with h1 | rfl
    · exact hZ_bet z_nx h1 (by { omega }) hznx_0
    · omega
  }
  have hZ2_1 : vanEckNthTerm (Z2 + 1) = Z2 - Z1 :=
    gap_between_zeros Z2 Z1 hZ2_0 (by { omega }) hZ1_0 hZ_lt hZ_bet
  have hZ2_mod : Z2 % M = z_star := hz Z2 (by { omega }) hZ2_0
  rcases mod_large_val_birth_span M M_1 z_star 0 (Z2 + 1) hz (by { omega }) with
    ⟨a, ha_M1, _, ha_le, ha_eq, ha_mod⟩
  have hsp := (singleExceptMod_span_decomp M s N_0 M_1 r_s (vanEckNthTerm (Z2 + 1)) hM hs_pos
    hs_mod0 h_pal (by { omega }) hr_lt (fun m hm => hrs m (by { omega }))
    _ a (Z2 + 1) rfl ha_M1 ha_le ha_eq rfl).2
  have heq_add : (a + 1) + ((Z2 + 1) - a) = Z2 + 2 := by { omega }
  have hm_lhs : ((a + 1) + ((Z2 + 1) - a)) % M = (z_star + ((Z2 + 1) - a) % M) % M := by {
    rw [Nat.add_mod, ha_mod]
  }
  have hm_rhs : (Z2 + 2) % M = (z_star + 2) % M := add_mod_of_left_mod hZ2_mod
  have h_span2 : ((Z2 + 1) - a) % M = 2 := mod_cancel_left (Nat.mod_lt _ (by { omega }))
    (by { omega }) (hm_lhs.symm.trans ((congrArg (· % M) heq_add).trans hm_rhs))
  rw [h_span2] at hsp
  have hb_le := (stepBit_spec (HasValStep (vanEckNthTerm (Z2 + 1)) a (Z2 + 1) s)).1
  rcases (by { omega } :
      stepBit (HasValStep (vanEckNthTerm (Z2 + 1)) a (Z2 + 1) s) = 0 ∨
        stepBit (HasValStep (vanEckNthTerm (Z2 + 1)) a (Z2 + 1) s) = 1) with hb0 | hb1
  · rw [hb0, Nat.mul_zero, Nat.zero_mod] at hsp
    omega
  · rw [hb1, Nat.mul_one] at hsp
    exact hs_mod2 hsp.symm
}

/-- **Universal Single-Exception Congruence Exclusion**: for every `M ≥ 3` and every `s` with
`s % M ≠ 2`, `vanEckNthTerm` cannot eventually stay inside `{x | x = s ∨ x % M = 0}`. -/
theorem vanEck_not_eventually_singleExceptMod (M s : ℕ) (hM : 3 ≤ M) (hs : s % M ≠ 2) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M s) := by {
  rintro ⟨N_0, h_pal⟩
  by_cases hs0 : s % M = 0
  · have h_sub : ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M 1 := by {
      intro m hm
      rcases h_pal m hm with rfl | hdiv
      · exact Or.inr hs0
      · exact Or.inr hdiv
    }
    have h1_mod0 : 1 % M ≠ 0 := by {
      rw [Nat.mod_eq_of_lt (by { omega })]
      omega
    }
    have h1_mod2 : 1 % M ≠ 2 := by {
      rw [Nat.mod_eq_of_lt (by { omega })]
      omega
    }
    exact singleExceptMod_nonzero_contradiction M 1 N_0 hM (by { decide }) h1_mod0 h1_mod2 h_sub
  · have hs_pos : 0 < s := by {
      by_contra h0
      have h0' : s = 0 := by { omega }
      subst h0'
      exact hs0 (Nat.zero_mod M)
    }
    exact singleExceptMod_nonzero_contradiction M s N_0 hM hs_pos hs0 hs h_pal
}

/-- Infinitely-often form: for every `M ≥ 3` and `s` with `s % M ≠ 2`, `vanEckNthTerm` hits the
complement `{x | x ≠ s ∧ x % M ≠ 0}` (which always contains `2`) infinitely often. -/
theorem vanEck_infinitely_often_outside_singleExceptMod (M s : ℕ) (hM : 3 ≤ M) (hs : s % M ≠ 2) :
    (2 ≠ s ∧ 2 % M ≠ 0) ∧ ∀ N, ∃ m > N, vanEckNthTerm m ≠ s ∧ vanEckNthTerm m % M ≠ 0 := by {
  have h2M : 2 % M = 2 := Nat.mod_eq_of_lt (by { omega })
  refine ⟨⟨fun h => hs (h ▸ h2M), by { omega }⟩, fun N => ?_⟩
  by_contra hnot
  push Not at hnot
  refine vanEck_not_eventually_singleExceptMod M s hM hs ⟨N, fun m hm => ?_⟩
  by_cases hms : vanEckNthTerm m = s
  · exact Or.inl hms
  · exact Or.inr (hnot m hm hms)
}

/-- For every `M ≥ 3`, `vanEckNthTerm m` is non-divisible by `M` infinitely often. -/
theorem vanEck_infinitely_often_not_dvd (M N : ℕ) (hM : 3 ≤ M) :
    ∃ m > N, vanEckNthTerm m % M ≠ 0 := by {
  have h0 : 0 % M ≠ 2 := by {
    rw [Nat.zero_mod]
    decide
  }
  rcases (vanEck_infinitely_often_outside_singleExceptMod M 0 hM h0).2 N with ⟨m, hm, _, hnd⟩
  exact ⟨m, hm, hnd⟩
}

/-- Palette `{0} ∪ {B^k : k ∈ ℕ}` of powers of base `B`. -/
def PowersOfBaseSet (B : ℕ) : Set ℕ := {x | x = 0 ∨ ∃ k, x = B ^ k}

/-- **All-Base Powers Exclusion**: for EVERY integer base `B ≥ 2`, `vanEckNthTerm` is not
eventually contained in `PowersOfBaseSet B = {0} ∪ {B^k : k ∈ ℕ}`. -/
theorem vanEck_not_eventually_powers_of_base (B : ℕ) (hB : 2 ≤ B) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ PowersOfBaseSet B) := by {
  rcases eq_or_lt_of_le hB with rfl | hB3
  · exact vanEck_not_eventually_powers_of_two
  · rintro ⟨N_0, h_pow⟩
    have h1_mod2 : 1 % B ≠ 2 := by {
      rw [Nat.mod_eq_of_lt (by { omega })]
      omega
    }
    refine vanEck_not_eventually_singleExceptMod B 1 (by { omega }) h1_mod2 ⟨N_0, fun m hm => ?_⟩
    rcases h_pow m hm with h0 | ⟨k, hpowk⟩
    · refine Or.inr ?_
      rw [h0]
      exact Nat.zero_mod B
    · cases k with
      | zero =>
        rw [pow_zero] at hpowk
        exact Or.inl hpowk
      | succ k' =>
        refine Or.inr ?_
        rw [hpowk, pow_succ]
        exact Nat.mul_mod_left _ _
}

/-!
## Section 3: Universal `{0, 1, 2} ∪ Mℕ` (`M ≥ 4`) Dichotomy & Forced `InfiniteTwos`
-/

/-- Palette `{0, 1, 2} ∪ Mℕ` (`{x | x ≤ 2 ∨ x % M = 0}`). -/
def ModOneTwoSet (M : ℕ) : Set ℕ := {x | x ≤ 2 ∨ x % M = 0}

lemma mem_modOneTwoSet_cases {M x : ℕ} (hx : x ∈ ModOneTwoSet M) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x % M = 0 := by {
  rcases hx with hle | hdiv
  · omega
  · exact Or.inr (Or.inr (Or.inr hdiv))
}

lemma modM_one_locked (M N_0 : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) :
    ∃ T_0 ≥ N_0, ∃ r_0 < M, ∀ m > T_0, vanEckNthTerm m = 1 → m % M = r_0 := by {
  refine eventually_mod_eq_of_consec_dvd M N_0 1 (by { omega }) ?_
  intro p q hp hc
  have hge3 := one_occ_dist_ge_three hc.1 hc.2.1 hc.2.2.1
  have hlt : p < q := hc.1
  have hmem := h_pal (q + 1) (by { omega })
  rw [consecValOcc_next_eq hc] at hmem
  rcases mem_modOneTwoSet_cases hmem with h0 | h1 | h2 | hdiv
  · omega
  · omega
  · omega
  · exact hdiv
}

lemma modM_two_trap_step (M N_0 T_0 r_0 p q : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) (hT0 : N_0 ≤ T_0) (hr0_lt : r_0 < M)
    (hr0 : ∀ m > T_0, vanEckNthTerm m = 1 → m % M = r_0)
    (hp : T_0 < p) (hc : IsConsecValOcc 2 p q) :
    ((q - p) % M = 0 ∨ (∃ m, q ≤ m ∧ vanEckNthTerm m = 2 ∧ (m + 1) % M = r_0)) ∧
      ((p + 1) % M = r_0 → (q - p) % M = 0) := by {
  have hlt : p < q := hc.1
  have hnxt := consecValOcc_next_eq hc
  have hmem := h_pal (q + 1) (by { omega })
  rw [hnxt] at hmem
  refine ⟨?_, ?_⟩
  · rcases mem_modOneTwoSet_cases hmem with h0 | h1 | h2 | hdiv
    · omega
    · exact Or.inr ⟨q, le_rfl, hc.2.2.1, hr0 (q + 1) (by { omega }) (hnxt.trans h1)⟩
    · have hq1 : vanEckNthTerm (q + 1) = 2 := hnxt.trans h2
      have hq2 := vanEck_consecutive_eq_implies_next_one q (hc.2.2.1.trans hq1.symm)
      exact Or.inr ⟨q + 1, by { omega }, hq1, hr0 (q + 2) (by { omega }) hq2⟩
    · exact Or.inl hdiv
  · intro hp_trap
    rcases mem_modOneTwoSet_cases hmem with h0 | h1 | h2 | hdiv
    · omega
    · have hm1 := hr0 (q + 1) (by { omega }) (hnxt.trans h1)
      have heq : q + 1 = (p + 1) + 1 := by { omega }
      rw [heq, add_mod_of_left_mod hp_trap] at hm1
      have hr0_z : (r_0 + 0) % M = r_0 := by {
        rw [Nat.add_zero]
        exact Nat.mod_eq_of_lt hr0_lt
      }
      have h10 := mod_cancel_left (by { omega } : 1 < M) (by { omega } : 0 < M)
        (hm1.trans hr0_z.symm)
      omega
    · have hq1 : vanEckNthTerm (q + 1) = 2 := hnxt.trans h2
      have hq2 := vanEck_consecutive_eq_implies_next_one q (hc.2.2.1.trans hq1.symm)
      have hm2 := hr0 (q + 2) (by { omega }) hq2
      have heq : q + 2 = (p + 1) + 3 := by { omega }
      rw [heq, add_mod_of_left_mod hp_trap] at hm2
      have hr0_z : (r_0 + 0) % M = r_0 := by {
        rw [Nat.add_zero]
        exact Nat.mod_eq_of_lt hr0_lt
      }
      have h30 := mod_cancel_left (by { omega } : 3 < M) (by { omega } : 0 < M)
        (hm2.trans hr0_z.symm)
      omega
    · exact hdiv
}

lemma modM_two_locked (M N_0 T_0 r_0 : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) (hT0 : N_0 ≤ T_0) (hr0_lt : r_0 < M)
    (hr0 : ∀ m > T_0, vanEckNthTerm m = 1 → m % M = r_0) :
    ∃ T_1 ≥ T_0, ∃ r_1 < M, ∀ m > T_1, vanEckNthTerm m = 2 → m % M = r_1 := by {
  by_cases hex : ∃ m₀ > T_0, vanEckNthTerm m₀ = 2 ∧ (m₀ + 1) % M = r_0
  · rcases hex with ⟨m₀, hm₀_gt, hm₀_2, hm₀_trap⟩
    have hall : ∀ m ≥ m₀, vanEckNthTerm m = 2 → (m + 1) % M = r_0 := by {
      intro m
      refine Nat.strong_induction_on m (fun m ih hm_ge hm_2 => ?_)
      rcases eq_or_lt_of_le hm_ge with rfl | hgt
      · exact hm₀_trap
      · rcases prev_consecValOcc_of_gt hgt hm₀_2 hm_2 with ⟨p, hp_ge, hc⟩
        have hlt_pm : p < m := hc.1
        have hp_tr := ih p hlt_pm hp_ge hc.2.1
        have hdiv := (modM_two_trap_step M N_0 T_0 r_0 p m hM h_pal hT0 hr0_lt hr0
          (by { omega }) hc).2 hp_tr
        have hm_eq : m + 1 = (p + 1) + (m - p) := by { omega }
        rw [hm_eq, add_mod_of_right_mod hdiv, Nat.add_zero]
        exact hp_tr
    }
    refine ⟨m₀, by { omega }, m₀ % M, Nat.mod_lt m₀ (by { omega }), fun m hm h2 => ?_⟩
    exact mod_eq_of_succ_mod_eq (by { omega }) ((hall m (by { omega }) h2).trans hm₀_trap.symm)
  · refine eventually_mod_eq_of_consec_dvd M T_0 2 (by { omega }) ?_
    intro p q hp hc
    have hlt_pq : p < q := hc.1
    rcases (modM_two_trap_step M N_0 T_0 r_0 p q hM h_pal hT0 hr0_lt hr0 hp hc).1 with
      hdiv | ⟨m, hm_ge, h2, hm⟩
    · exact hdiv
    · exact False.elim (hex ⟨m, by { omega }, h2, hm⟩)
}

lemma modM_span_step_one {M v a p b r_0 : ℕ} (hM : 4 ≤ M) (hr0_lt : r_0 < M)
    (hlast : IsConsecValOcc v p b) (hb1 : b - p = 1) (hm_b : (b + 1) % M = r_0)
    (h_ap1 : NoTwoValSteps v a p 1)
    (h_mid : ∀ p₀, a ≤ p₀ → p₀ + 1 ≤ p → IsConsecValOcc v p₀ (p₀ + 1) →
      (p₀ + 2) % M = r_0 ∧
      (p - (p₀ + 1)) % M = (stepBit (HasValStep v (p₀ + 1) p 1) +
        2 * stepBit (HasValStep v (p₀ + 1) p 2)) % M) :
    ¬ HasValStep v a p 1 := by {
  rintro ⟨p₀, hp₀a, hp₀p, hc₀⟩
  rcases h_mid p₀ hp₀a hp₀p hc₀ with ⟨hm0, hsp_mid⟩
  have hmid_n1 : ¬ HasValStep v (p₀ + 1) p 1 :=
    fun ⟨p₁, h1, h2, hc₁⟩ => h_ap1 p₀ p₁ hp₀a h1 h2 hc₀ hc₁
  rw [(stepBit_spec _).2.2.mpr hmid_n1, Nat.zero_add] at hsp_mid
  have hb2 := (stepBit_spec (HasValStep v (p₀ + 1) p 2)).1
  have hlt := hlast.1
  have heq : (p₀ + 2) + ((p - (p₀ + 1)) + 1) = b + 1 := by { omega }
  have hm_sum : ((p₀ + 2) + ((p - (p₀ + 1)) + 1)) % M = r_0 := by {
    rw [heq]
    exact hm_b
  }
  rw [Nat.add_mod, hm0] at hm_sum
  have hr0_z : (r_0 + 0) % M = r_0 := by {
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt hr0_lt
  }
  have hz := mod_cancel_left (Nat.mod_lt _ (by { omega })) (by { omega } : 0 < M)
    (hm_sum.trans hr0_z.symm)
  rw [add_mod_of_left_mod hsp_mid, Nat.mod_add_mod, Nat.mod_eq_of_lt (by { omega })] at hz
  omega
}

lemma modM_span_step_two {M v a p b r_1 : ℕ} (hM : 4 ≤ M) (hr1_lt : r_1 < M)
    (hlast : IsConsecValOcc v p b) (hb2 : b - p = 2) (hm_b : (b + 1) % M = r_1)
    (h_ap2 : NoTwoValSteps v a p 2)
    (h_mid : ∀ p₀, a ≤ p₀ → p₀ + 2 ≤ p → IsConsecValOcc v p₀ (p₀ + 2) →
      (p₀ + 3) % M = r_1 ∧
      (p - (p₀ + 2)) % M = (stepBit (HasValStep v (p₀ + 2) p 1) +
        2 * stepBit (HasValStep v (p₀ + 2) p 2)) % M) :
    ¬ HasValStep v a p 2 := by {
  rintro ⟨p₀, hp₀a, hp₀p, hc₀⟩
  rcases h_mid p₀ hp₀a hp₀p hc₀ with ⟨hm0, hsp_mid⟩
  have hmid_n2 : ¬ HasValStep v (p₀ + 2) p 2 :=
    fun ⟨p₁, h1, h2, hc₁⟩ => h_ap2 p₀ p₁ hp₀a h1 h2 hc₀ hc₁
  rw [(stepBit_spec _).2.2.mpr hmid_n2, Nat.mul_zero, Nat.add_zero] at hsp_mid
  have hb1 := (stepBit_spec (HasValStep v (p₀ + 2) p 1)).1
  have hlt := hlast.1
  have heq : (p₀ + 3) + ((p - (p₀ + 2)) + 2) = b + 1 := by { omega }
  have hm_sum : ((p₀ + 3) + ((p - (p₀ + 2)) + 2)) % M = r_1 := by {
    rw [heq]
    exact hm_b
  }
  rw [Nat.add_mod, hm0] at hm_sum
  have hr1_z : (r_1 + 0) % M = r_1 := by {
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt hr1_lt
  }
  have hz := mod_cancel_left (Nat.mod_lt _ (by { omega })) (by { omega } : 0 < M)
    (hm_sum.trans hr1_z.symm)
  rw [add_mod_of_left_mod hsp_mid, Nat.mod_add_mod, Nat.mod_eq_of_lt (by { omega })] at hz
  omega
}

lemma modM_span_ind_one {M T_1 r_0 v a p b : ℕ} (hM : 4 ≤ M) (hr0_lt : r_0 < M)
    (hr0 : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0)
    (hTa : T_1 < a) (hap : a ≤ p) (hlast : IsConsecValOcc v p b) (hb1 : b - p = 1)
    (ih_ap : NoTwoValSteps v a p 1 ∧ NoTwoValSteps v a p 2 ∧
      (p - a) % M = (stepBit (HasValStep v a p 1) + 2 * stepBit (HasValStep v a p 2)) % M)
    (ih_sub : ∀ x, a < x → x ≤ p → vanEckNthTerm x = v →
      (p - x) % M = (stepBit (HasValStep v x p 1) + 2 * stepBit (HasValStep v x p 2)) % M) :
    NoTwoValSteps v a b 1 ∧ NoTwoValSteps v a b 2 ∧
      (b - a) % M = (stepBit (HasValStep v a b 1) + 2 * stepBit (HasValStep v a b 2)) % M := by {
  have hpb : p < b := hlast.1
  have hsp1 := hasValStep_split_last hap hlast (s := 1)
  have hsp2 := hasValStep_split_last hap hlast (s := 2)
  have hnot1 := modM_span_step_one hM hr0_lt hlast hb1
    (hr0 (b + 1) (by { omega }) ((consecValOcc_next_eq hlast).trans hb1)) ih_ap.1
    (fun p₀ hp₀a hp₀p hc₀ => ⟨hr0 (p₀ + 2) (by { omega }) (consecValOcc_add_next_eq hc₀),
      ih_sub (p₀ + 1) (by { omega }) hp₀p hc₀.2.2.1⟩)
  refine ⟨noTwoValSteps_extend hap hlast ih_ap.1 (fun _ => hnot1),
    noTwoValSteps_extend hap hlast ih_ap.2.1 (fun h => by { omega }), ?_⟩
  rw [propext hsp1, (stepBit_spec _).2.1.mpr (Or.inr (by { omega })),
    propext (hsp2.trans ⟨fun h => h.resolve_right (by { omega }), Or.inl⟩)]
  rw [(stepBit_spec _).2.2.mpr hnot1, Nat.zero_add] at ih_ap
  have hba : b - a = (p - a) + 1 := by { omega }
  rw [hba, add_mod_of_left_mod ih_ap.2.2, Nat.mod_add_mod, Nat.add_comm _ 1]
}

lemma modM_span_ind_two {M T_1 r_1 v a p b : ℕ} (hM : 4 ≤ M) (hr1_lt : r_1 < M)
    (hr1 : ∀ m > T_1, vanEckNthTerm m = 2 → m % M = r_1)
    (hTa : T_1 < a) (hap : a ≤ p) (hlast : IsConsecValOcc v p b) (hb2 : b - p = 2)
    (ih_ap : NoTwoValSteps v a p 1 ∧ NoTwoValSteps v a p 2 ∧
      (p - a) % M = (stepBit (HasValStep v a p 1) + 2 * stepBit (HasValStep v a p 2)) % M)
    (ih_sub : ∀ x, a < x → x ≤ p → vanEckNthTerm x = v →
      (p - x) % M = (stepBit (HasValStep v x p 1) + 2 * stepBit (HasValStep v x p 2)) % M) :
    NoTwoValSteps v a b 1 ∧ NoTwoValSteps v a b 2 ∧
      (b - a) % M = (stepBit (HasValStep v a b 1) + 2 * stepBit (HasValStep v a b 2)) % M := by {
  have hpb : p < b := hlast.1
  have hsp1 := hasValStep_split_last hap hlast (s := 1)
  have hsp2 := hasValStep_split_last hap hlast (s := 2)
  have hnot2 := modM_span_step_two hM hr1_lt hlast hb2
    (hr1 (b + 1) (by { omega }) ((consecValOcc_next_eq hlast).trans hb2)) ih_ap.2.1
    (fun p₀ hp₀a hp₀p hc₀ => ⟨hr1 (p₀ + 3) (by { omega }) (consecValOcc_add_next_eq hc₀),
      ih_sub (p₀ + 2) (by { omega }) hp₀p hc₀.2.2.1⟩)
  refine ⟨noTwoValSteps_extend hap hlast ih_ap.1 (fun h => by { omega }),
    noTwoValSteps_extend hap hlast ih_ap.2.1 (fun _ => hnot2), ?_⟩
  rw [propext hsp2, (stepBit_spec _).2.1.mpr (Or.inr (by { omega })),
    propext (hsp1.trans ⟨fun h => h.resolve_right (by { omega }), Or.inl⟩), Nat.mul_one]
  rw [(stepBit_spec _).2.2.mpr hnot2, Nat.mul_zero, Nat.add_zero] at ih_ap
  have hba : b - a = (p - a) + 2 := by { omega }
  rw [hba, add_mod_of_left_mod ih_ap.2.2, Nat.mod_add_mod]
}

lemma modM_span_decomp (M N_0 T_1 r_0 r_1 v : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) (hT1 : N_0 ≤ T_1)
    (hr0_lt : r_0 < M) (hr1_lt : r_1 < M)
    (hr0 : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0)
    (hr1 : ∀ m > T_1, vanEckNthTerm m = 2 → m % M = r_1) :
    ∀ d a b, b - a = d → T_1 < a → a ≤ b → vanEckNthTerm a = v → vanEckNthTerm b = v →
      NoTwoValSteps v a b 1 ∧ NoTwoValSteps v a b 2 ∧
        (b - a) % M = (stepBit (HasValStep v a b 1) + 2 * stepBit (HasValStep v a b 2)) % M := by {
  intro d
  refine Nat.strong_induction_on d (fun d ih a b hd hTa hab ha hb => ?_)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hn : ∀ s > 0, ¬ HasValStep v a a s := fun s hs ⟨p, hp1, hp2, _⟩ => by { omega }
    rw [(stepBit_spec _).2.2.mpr (hn 1 (by { decide })),
      (stepBit_spec _).2.2.mpr (hn 2 (by { decide })), Nat.sub_self]
    exact ⟨fun _ _ h1 h2 h3 _ _ => by { omega }, fun _ _ h1 h2 h3 _ _ => by { omega }, rfl⟩
  · rcases prev_consecValOcc_of_gt hlt ha hb with ⟨p, hap, hlast⟩
    have hpb : p < b := hlast.1
    have ih_ap := ih (p - a) (by { omega }) a p rfl hTa hap ha hlast.2.1
    have ih_sub : ∀ x, a < x → x ≤ p → vanEckNthTerm x = v →
        (p - x) % M = (stepBit (HasValStep v x p 1) + 2 * stepBit (HasValStep v x p 2)) % M :=
      fun x hax hxp hx => (ih (p - x) (by { omega }) x p rfl (by { omega })
        hxp hx hlast.2.1).2.2
    have hmem := h_pal (b + 1) (by { omega })
    rw [consecValOcc_next_eq hlast] at hmem
    rcases mem_modOneTwoSet_cases hmem with h0 | h1 | h2 | hdiv
    · omega
    · exact modM_span_ind_one hM hr0_lt hr0 hTa hap hlast h1 ih_ap ih_sub
    · exact modM_span_ind_two hM hr1_lt hr1 hTa hap hlast h2 ih_ap ih_sub
    · have hsp1 := hasValStep_split_last hap hlast (s := 1)
      have hsp2 := hasValStep_split_last hap hlast (s := 2)
      have hne1 : b ≠ p + 1 := fun heq => by {
        rw [show b - p = 1 by { omega }, Nat.mod_eq_of_lt (by { omega })] at hdiv
        omega
      }
      have hne2 : b ≠ p + 2 := fun heq => by {
        rw [show b - p = 2 by { omega }, Nat.mod_eq_of_lt (by { omega })] at hdiv
        omega
      }
      refine ⟨noTwoValSteps_extend hap hlast ih_ap.1 (fun h => False.elim (hne1 h)),
        noTwoValSteps_extend hap hlast ih_ap.2.1 (fun h => False.elim (hne2 h)), ?_⟩
      rw [propext (hsp1.trans ⟨fun h => h.resolve_right hne1, Or.inl⟩),
        propext (hsp2.trans ⟨fun h => h.resolve_right hne2, Or.inl⟩)]
      have hba : b - a = (p - a) + (b - p) := by { omega }
      rw [hba, add_mod_of_right_mod hdiv, Nat.add_zero, ih_ap.2.2]
}

lemma modM_zero_locked (M N_0 T_1 r_0 r_1 : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) (hT1 : N_0 ≤ T_1)
    (hr0_lt : r_0 < M) (hr1_lt : r_1 < M)
    (hr0 : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0)
    (hr1 : ∀ m > T_1, vanEckNthTerm m = 2 → m % M = r_1) :
    ∃ M_1 ≥ T_1, ∃ z_star < M, ∀ m > M_1, vanEckNthTerm m = 0 → m % M = z_star := by {
  rcases eventually_no_bad_consec_of_at_most_one T_1 0 (fun p q => q - p = 1)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ h1 hle hc₂ h2 => by {
        have hlt1 := hc₁.1
        have hlt2 := hc₂.1
        have hq₁ : q₁ = p₁ + 1 := by { omega }
        have hq₂ : q₂ = p₂ + 1 := by { omega }
        subst hq₁ hq₂
        exact (modM_span_decomp M N_0 T_1 r_0 r_1 0 hM h_pal hT1 hr0_lt hr1_lt hr0 hr1
          _ p₁ (p₂ + 1) rfl hp₁ (by { omega }) hc₁.2.1 hc₂.2.2.1).1
          p₁ p₂ le_rfl hle le_rfl hc₁ hc₂
      }) with ⟨Ta, hTa, hno1⟩
  rcases eventually_no_bad_consec_of_at_most_one Ta 0 (fun p q => q - p = 2)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ h1 hle hc₂ h2 => by {
        have hlt1 := hc₁.1
        have hlt2 := hc₂.1
        have hq₁ : q₁ = p₁ + 2 := by { omega }
        have hq₂ : q₂ = p₂ + 2 := by { omega }
        subst hq₁ hq₂
        exact (modM_span_decomp M N_0 T_1 r_0 r_1 0 hM h_pal hT1 hr0_lt hr1_lt hr0 hr1
          _ p₁ (p₂ + 2) rfl (by { omega }) (by { omega }) hc₁.2.1 hc₂.2.2.1).2.1
          p₁ p₂ le_rfl hle le_rfl hc₁ hc₂
      }) with ⟨Tb, hTb, hno2⟩
  rcases eventually_mod_eq_of_consec_dvd M Tb 0 (by { omega }) (fun p q hp hc => by {
    have hlt := hc.1
    have hn1 := hno1 p q (by { omega }) hc
    have hn2 := hno2 p q hp hc
    have hmem := h_pal (q + 1) (by { omega })
    rw [consecValOcc_next_eq hc] at hmem
    rcases mem_modOneTwoSet_cases hmem with h0 | h1 | h2 | hdiv
    · omega
    · omega
    · omega
    · exact hdiv
  }) with ⟨M_1, hM1, z_star, hz_lt, hz⟩
  exact ⟨M_1, by { omega }, z_star, hz_lt, hz⟩
}

lemma mod_large_zero_gap_span_two (M M_1 z_star H_idx : ℕ) (hM : 3 ≤ M)
    (hz : ∀ m > M_1, vanEckNthTerm m = 0 → m % M = z_star) :
    ∃ a b, M_1 < a ∧ H_idx < a ∧ a ≤ b ∧ vanEckNthTerm a = vanEckNthTerm b ∧
      (a + 1) % M = z_star ∧ (b - a) % M = 2 := by {
  rcases infinite_zeros_vanEck M_1 with ⟨z_nx, hznx_gt, hznx_0⟩
  let B := max z_nx (max (vanEckPrefixMax (M_1 + 2)) (vanEckPrefixMax H_idx))
  rcases vanEck_zero_gaps_unbounded B with ⟨Z1, Z2, hZ1_0, hZ2_0, hZ_lt, hZ_bet, hZ_gt⟩
  have hZ1_gt : M_1 < Z1 := by {
    by_contra hle
    rcases lt_or_eq_of_le (show Z1 ≤ z_nx by { omega }) with h1 | rfl
    · exact hZ_bet z_nx h1 (by { omega }) hznx_0
    · omega
  }
  have hZ2_1 : vanEckNthTerm (Z2 + 1) = Z2 - Z1 :=
    gap_between_zeros Z2 Z1 hZ2_0 (by { omega }) hZ1_0 hZ_lt hZ_bet
  have hZ2_mod : Z2 % M = z_star := hz Z2 (by { omega }) hZ2_0
  rcases mod_large_val_birth_span M M_1 z_star H_idx (Z2 + 1) hz (by { omega }) with
    ⟨a, ha_M1, ha_H, ha_le, ha_eq, ha_mod⟩
  have heq_add : (a + 1) + ((Z2 + 1) - a) = Z2 + 2 := by { omega }
  have hm_lhs : ((a + 1) + ((Z2 + 1) - a)) % M = (z_star + ((Z2 + 1) - a) % M) % M := by {
    rw [Nat.add_mod, ha_mod]
  }
  have hm_rhs : (Z2 + 2) % M = (z_star + 2) % M := add_mod_of_left_mod hZ2_mod
  have h_span2 : ((Z2 + 1) - a) % M = 2 := mod_cancel_left (Nat.mod_lt _ (by { omega }))
    (by { omega }) (hm_lhs.symm.trans ((congrArg (· % M) heq_add).trans hm_rhs))
  exact ⟨a, Z2 + 1, ha_M1, ha_H, ha_le, ha_eq, ha_mod, h_span2⟩
}

lemma modM_step_two_forced_at (M N_0 M_1 r_0 r_1 z_star H_idx : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) (hM1 : N_0 ≤ M_1)
    (hr0_lt : r_0 < M) (hr1_lt : r_1 < M)
    (hr0 : ∀ m > M_1, vanEckNthTerm m = 1 → m % M = r_0)
    (hr1 : ∀ m > M_1, vanEckNthTerm m = 2 → m % M = r_1)
    (hz : ∀ m > M_1, vanEckNthTerm m = 0 → m % M = z_star) :
    r_1 = (z_star + 2) % M ∧ ∃ m > H_idx, vanEckNthTerm m = 2 := by {
  rcases mod_large_zero_gap_span_two M M_1 z_star H_idx (by { omega }) hz with
    ⟨a, b, ha_M1, ha_H, ha_le, ha_eq, ha_mod, h_span2⟩
  have hsp := modM_span_decomp M N_0 M_1 r_0 r_1 (vanEckNthTerm b)
    hM h_pal hM1 hr0_lt hr1_lt hr0 hr1 _ a b rfl ha_M1 ha_le ha_eq rfl
  have hb1_le := (stepBit_spec (HasValStep (vanEckNthTerm b) a b 1)).1
  have hb2_le := (stepBit_spec (HasValStep (vanEckNthTerm b) a b 2)).1
  have hbits_eq : stepBit (HasValStep (vanEckNthTerm b) a b 1) +
      2 * stepBit (HasValStep (vanEckNthTerm b) a b 2) = 2 := by {
    have hrhs := hsp.2.2
    rw [h_span2, Nat.mod_eq_of_lt (by { omega })] at hrhs
    exact hrhs.symm
  }
  rcases (stepBit_spec _).2.1.mp (by { omega } :
      stepBit (HasValStep (vanEckNthTerm b) a b 2) = 1) with ⟨p, hap, hp2, hcp⟩
  have hsp_ap := modM_span_decomp M N_0 M_1 r_0 r_1 (vanEckNthTerm b)
    hM h_pal hM1 hr0_lt hr1_lt hr0 hr1 _ a p rfl ha_M1 hap ha_eq hcp.2.1
  have hb1_zero : stepBit (HasValStep (vanEckNthTerm b) a b 1) = 0 := by { omega }
  have hn1 : ¬ HasValStep (vanEckNthTerm b) a p 1 := fun ⟨q, h1, h2, hcq⟩ =>
    ((stepBit_spec (HasValStep (vanEckNthTerm b) a b 1)).2.2.mp hb1_zero)
      ⟨q, h1, by { omega }, hcq⟩
  have hn2 : ¬ HasValStep (vanEckNthTerm b) a p 2 :=
    fun ⟨q, h1, h2, hcq⟩ => hsp.2.1 q p h1 h2 hp2 hcq hcp
  rw [(stepBit_spec _).2.2.mpr hn1, (stepBit_spec _).2.2.mpr hn2, Nat.mul_zero, Nat.add_zero,
    Nat.zero_mod] at hsp_ap
  have hp3_2 : vanEckNthTerm (p + 3) = 2 := consecValOcc_add_next_eq hcp
  have hp3_mod := hr1 (p + 3) (by { omega }) hp3_2
  have hp3_eq : p + 3 = ((a + 1) + (p - a)) + 2 := by { omega }
  have hap1_mod : ((a + 1) + (p - a)) % M = z_star := by {
    rw [add_mod_of_right_mod hsp_ap.2.2, Nat.add_zero]
    exact ha_mod
  }
  rw [hp3_eq, add_mod_of_left_mod hap1_mod] at hp3_mod
  exact ⟨hp3_mod.symm, ⟨p + 3, by { omega }, hp3_2⟩⟩
}

/-- **`{0, 2} ∪ Mℕ` (`M ≥ 3`) Forces `InfiniteTwos`**: even for `M = 3` (`{0, 2, 3, 6, 9, ...}`),
staying in `SingleExceptModSet M 2` unconditionally forces `2` to appear infinitely often. -/
theorem singleExceptMod_two_forces_infinite_twos (M N_0 : ℕ) (hM : 3 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ SingleExceptModSet M 2) : InfiniteTwos := by {
  have h2_mod : 2 % M ≠ 0 := by {
    rw [Nat.mod_eq_of_lt (by { omega })]
    decide
  }
  rcases singleExceptMod_s_locked M 2 N_0 hM (by { decide }) h2_mod h_pal with
    ⟨T_0, hT0, r_2, hr_lt, hr2⟩
  rcases singleExceptMod_zero_locked M 2 N_0 T_0 r_2 hM (by { decide }) h2_mod h_pal hT0 hr_lt
      hr2 with ⟨M_1, hM1, z_star, _, hz⟩
  intro H_idx
  rcases mod_large_zero_gap_span_two M M_1 z_star H_idx hM hz with
    ⟨a, b, ha_M1, ha_H, ha_le, ha_eq, _, h_span2⟩
  have hsp := (singleExceptMod_span_decomp M 2 N_0 M_1 r_2 (vanEckNthTerm b) hM (by { decide })
    h2_mod h_pal (by { omega }) hr_lt (fun m hm => hr2 m (by { omega }))
    _ a b rfl ha_M1 ha_le ha_eq rfl).2
  have hb_le := (stepBit_spec (HasValStep (vanEckNthTerm b) a b 2)).1
  rw [h_span2, Nat.mod_eq_of_lt (by { omega })] at hsp
  rcases (stepBit_spec _).2.1.mp (by { omega } :
      stepBit (HasValStep (vanEckNthTerm b) a b 2) = 1) with ⟨p, hap, _, hcp⟩
  exact ⟨p + 3, by { omega }, consecValOcc_add_next_eq hcp⟩
}

/-- **`{0, 1, 2} ∪ Mℕ` (`M ≥ 4`) Forces `InfiniteTwos`**: if `vanEckNthTerm` eventually stays inside
`{x | x ≤ 2 ∨ x % M = 0}` for some `M ≥ 4`, then `2` appears infinitely often! -/
theorem modOneTwoSet_forces_infinite_twos (M N_0 : ℕ) (hM : 4 ≤ M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) : InfiniteTwos := by {
  rcases modM_one_locked M N_0 hM h_pal with ⟨T_0, hT0, r_0, hr0_lt, hr0⟩
  rcases modM_two_locked M N_0 T_0 r_0 hM h_pal hT0 hr0_lt hr0 with ⟨T_1, hT1, r_1, hr1_lt, hr1⟩
  have hr0' : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0 :=
    fun m hm => hr0 m (by { omega })
  rcases modM_zero_locked M N_0 T_1 r_0 r_1 hM h_pal (by { omega }) hr0_lt hr1_lt hr0' hr1 with
    ⟨M_1, hM1, z_star, _, hz⟩
  intro N
  exact (modM_step_two_forced_at M N_0 M_1 r_0 r_1 z_star N hM h_pal (by { omega })
    hr0_lt hr1_lt (fun m hm => hr0' m (by { omega }))
    (fun m hm => hr1 m (by { omega })) hz).2
}

/-- Unconditional Dichotomy Corollary: for every `M ≥ 4`, `vanEckNthTerm` enters
`{x | x = 2 ∨ (3 ≤ x ∧ x % M ≠ 0)}` infinitely often. -/
theorem vanEck_infinitely_often_two_or_non_mul_ge_three (M N : ℕ) (hM : 4 ≤ M) :
    ∃ m > N, vanEckNthTerm m = 2 ∨ (3 ≤ vanEckNthTerm m ∧ vanEckNthTerm m % M ≠ 0) := by {
  by_cases hex : ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M
  · rcases hex with ⟨N_0, h_pal⟩
    rcases modOneTwoSet_forces_infinite_twos M N_0 hM h_pal N with ⟨m, hm, h2⟩
    exact ⟨m, hm, Or.inl h2⟩
  · push Not at hex
    rcases hex N with ⟨m, hm, hnot⟩
    have hgt2 : ¬ vanEckNthTerm m ≤ 2 := fun hle => hnot (Or.inl hle)
    have hndiv : vanEckNthTerm m % M ≠ 0 := fun hd => hnot (Or.inr hd)
    exact ⟨m, hm, Or.inr ⟨by { omega }, hndiv⟩⟩
}

/-!
## Section 4: Sublinear `{0, 1, 2} ∪ Mℕ` (`M ≥ 5`) Exclusion & `FactorialSet`
-/

lemma modOneTwo_sublinear_contradiction (S : Set ℕ) (P_fin : ℕ → Finset ℕ)
    (M C D N_0 M_1 r_0 r_1 z_star : ℕ) (hM : 5 ≤ M)
    (hS : ∀ m > N_0, vanEckNthTerm m ∈ S) (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M)
    (hM1 : N_0 ≤ M_1) (hr0_lt : r_0 < M) (hr1_lt : r_1 < M)
    (hr0 : ∀ m > M_1, vanEckNthTerm m = 1 → m % M = r_0)
    (hr1 : ∀ m > M_1, vanEckNthTerm m = 2 → m % M = r_1)
    (hz : ∀ m > M_1, vanEckNthTerm m = 0 → m % M = z_star)
    (h_cov : ∀ K x, x ∈ S → x ≤ 2 ^ K → x ∈ P_fin K)
    (h_card : ∀ K, (P_fin K).card ≤ C * K + D) : False := by {
  have hM4 : 4 ≤ M := by { omega }
  have h_r1 : r_1 = (z_star + 2) % M :=
    (modM_step_two_forced_at M N_0 M_1 r_0 r_1 z_star 0 hM4 h_pal hM1
      hr0_lt hr1_lt hr0 hr1 hz).1
  have h_inf2 : ∀ H, ∃ m > H, vanEckNthTerm m = 2 :=
    fun H => (modM_step_two_forced_at M N_0 M_1 r_0 r_1 z_star H hM4 h_pal hM1
      hr0_lt hr1_lt hr0 hr1 hz).2
  have hcnt2 : ∀ K, ((Finset.Icc (M_1 + 4) (2 ^ K)).filter
      (fun m => vanEckNthTerm m = 2)).card ≤ C * K + D :=
    fun K => le_trans (palette_small_val_card_le S P_fin N_0 M_1 2 K (by { decide }) hS hM1
      (h_cov K) (fun v a b ha hab hva hvb => (modM_span_decomp M N_0 M_1 r_0 r_1 v
        hM4 h_pal hM1 hr0_lt hr1_lt hr0 hr1 _ a b rfl ha hab hva hvb).2.1)) (h_card K)
  rcases unbounded_consec_gaps_of_linear_log_count 2 (M_1 + 4) (M_1 + 4)
      (max (vanEckPrefixMax (M_1 + 2)) (vanEckPrefixMax 0)) C D le_rfl h_inf2 hcnt2 with
    ⟨m₁, m₂, hm₁_gt, hcm, hm_gap⟩
  have hm_lt : m₁ < m₂ := hcm.1
  have hm2_mod : m₂ % M = (z_star + 2) % M := (hr1 m₂ (by { omega }) hcm.2.2.1).trans h_r1
  have hm2_val : vanEckNthTerm (m₂ + 1) = m₂ - m₁ := consecValOcc_next_eq hcm
  rcases mod_large_val_birth_span M M_1 z_star 0 (m₂ + 1) hz (by { omega }) with
    ⟨a, ha_M1, _, ha_le, ha_eq, ha_mod⟩
  have hsp := (modM_span_decomp M N_0 M_1 r_0 r_1 (vanEckNthTerm (m₂ + 1)) hM4 h_pal hM1
    hr0_lt hr1_lt hr0 hr1 _ a (m₂ + 1) rfl ha_M1 ha_le ha_eq rfl).2.2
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

/-- **Sublinear `{0, 1, 2} ∪ Mℕ` (`M ≥ 5`) Exclusion Engine**: no palette `S ⊆ ModOneTwoSet M`
(`M ≥ 5`) covered on `[0, 2^K]` by Finsets of cardinality `≤ C * K + D` can contain an eventual
tail of `vanEckNthTerm`. -/
theorem sublinear_modOneTwoSet_impossible (S : Set ℕ) (P_fin : ℕ → Finset ℕ) (M C D : ℕ)
    (hM : 5 ≤ M) (h_sub : ∀ x, x ∈ S → x ∈ ModOneTwoSet M)
    (h_cov : ∀ K x, x ∈ S → x ≤ 2 ^ K → x ∈ P_fin K)
    (h_card : ∀ K, (P_fin K).card ≤ C * K + D) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ S) := by {
  rintro ⟨N_0, hS⟩
  have h_pal : ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M := fun m hm => h_sub _ (hS m hm)
  have hM4 : 4 ≤ M := by { omega }
  rcases modM_one_locked M N_0 hM4 h_pal with ⟨T_0, hT0, r_0, hr0_lt, hr0⟩
  rcases modM_two_locked M N_0 T_0 r_0 hM4 h_pal hT0 hr0_lt hr0 with ⟨T_1, hT1, r_1, hr1_lt, hr1⟩
  have hr0' : ∀ m > T_1, vanEckNthTerm m = 1 → m % M = r_0 := fun m hm => hr0 m (by { omega })
  rcases modM_zero_locked M N_0 T_1 r_0 r_1 hM4 h_pal (by { omega }) hr0_lt hr1_lt hr0' hr1 with
    ⟨M_1, hM1, z_star, _, hz⟩
  exact modOneTwo_sublinear_contradiction S P_fin M C D N_0 M_1 r_0 r_1 z_star hM hS h_pal
    (by { omega }) hr0_lt hr1_lt (fun m hm => hr0' m (by { omega }))
    (fun m hm => hr1 m (by { omega })) hz h_cov h_card
}

/-- Palette of factorials `{0} ∪ {k! : k ∈ ℕ}` (`= {0, 1, 2, 6, 24, 120, ...}`). -/
def FactorialSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = Nat.factorial k}

def factorialFinset (K : ℕ) : Finset ℕ := insert 0 ((Finset.range (K + 2)).image Nat.factorial)

lemma two_pow_le_factorial_succ (k : ℕ) : 2 ^ k ≤ Nat.factorial (k + 1) := by {
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.factorial_succ]
    exact Nat.mul_le_mul (by { omega }) ih
}

lemma mem_factorialSet_sub_and_finset (K x : ℕ) (hx : x ∈ FactorialSet) :
    x ∈ ModOneTwoSet 6 ∧ (x ≤ 2 ^ K → x ∈ factorialFinset K) ∧
      (factorialFinset K).card ≤ 1 * K + 3 := by {
  refine ⟨?_, ?_, ?_⟩
  · rcases hx with rfl | ⟨k, rfl⟩
    · exact Or.inl (by { decide })
    · match k with
      | 0 => exact Or.inl (by { decide })
      | 1 => exact Or.inl (by { decide })
      | 2 => exact Or.inl (by { decide })
      | k' + 3 =>
        right
        have hdvd : 6 ∣ Nat.factorial (k' + 3) :=
          Nat.factorial_dvd_factorial (by { omega } : 3 ≤ k' + 3)
        exact Nat.mod_eq_zero_of_dvd hdvd
  · intro hle
    rcases hx with rfl | ⟨k, rfl⟩
    · exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩)
      by_contra hge
      have hk_ge : K + 2 ≤ k := by { omega }
      have h1 : 2 ^ (K + 1) ≤ Nat.factorial (K + 2) := two_pow_le_factorial_succ (K + 1)
      have h2 : Nat.factorial (K + 2) ≤ Nat.factorial k := Nat.factorial_le hk_ge
      have hpow : 2 ^ K < 2 ^ (K + 1) :=
        Nat.pow_lt_pow_right (by { decide }) (Nat.lt_succ_self K)
      omega
  · calc (factorialFinset K).card
      _ ≤ ((Finset.range (K + 2)).image Nat.factorial).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range (K + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 * K + 3 := by { rw [Finset.card_range, Nat.one_mul] }
}

/-- **Factorial Palette Exclusion**: `vanEckNthTerm` cannot eventually stay inside
`FactorialSet = {0} ∪ {k! : k ∈ ℕ}` (even though `0, 1, 2 ∈ FactorialSet`). -/
theorem vanEck_not_eventually_factorials :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FactorialSet) := by {
  exact sublinear_modOneTwoSet_impossible FactorialSet factorialFinset 6 1 3 (by { decide })
    (fun x hx => (mem_factorialSet_sub_and_finset 0 x hx).1)
    (fun K x hx hle => (mem_factorialSet_sub_and_finset K x hx).2.1 hle)
    (fun K => (mem_factorialSet_sub_and_finset K 0 (Or.inl rfl)).2.2)
}

/-- **Two-Adjoined Powers Exclusion (`B ≥ 5`)**: for every base `B ≥ 5`, `vanEckNthTerm` cannot
eventually stay inside `{0, 1, 2} ∪ {B^k : k ∈ ℕ}` (even with `2` explicitly adjoined!). -/
theorem vanEck_not_eventually_two_union_powers_of_base (B : ℕ) (hB : 5 ≤ B) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = B ^ k) := by {
  let S : Set ℕ := {x | x ≤ 2 ∨ ∃ k, x = B ^ k}
  let P_fin : ℕ → Finset ℕ := fun K =>
    insert 0 (insert 1 (insert 2 ((Finset.range (K + 1)).image (fun k => B ^ k))))
  refine sublinear_modOneTwoSet_impossible S P_fin B 1 4 hB ?_ ?_ ?_
  · intro x hx
    rcases hx with hle | ⟨k, rfl⟩
    · exact Or.inl hle
    · cases k with
      | zero =>
        rw [pow_zero]
        exact Or.inl (by { decide })
      | succ k' =>
        refine Or.inr ?_
        rw [pow_succ]
        exact Nat.mul_mod_left _ _
  · intro K x hx hle
    rcases hx with hx2 | ⟨k, rfl⟩
    · rcases (by { omega } : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 2 _))
    · have h2B : 2 ^ k ≤ B ^ k := Nat.pow_le_pow_left (by { omega }) k
      have hkK : k ≤ K := (Nat.pow_le_pow_iff_right (by { decide } : 1 < 2)).mp (le_trans h2B hle)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by { omega }), rfl⟩)))
  · intro K
    have c1 := Finset.card_insert_le 0 (insert 1 (insert 2
      ((Finset.range (K + 1)).image (fun k => B ^ k))))
    have c2 := Finset.card_insert_le 1 (insert 2 ((Finset.range (K + 1)).image (fun k => B ^ k)))
    have c3 := Finset.card_insert_le 2 ((Finset.range (K + 1)).image (fun k => B ^ k))
    have c4 : ((Finset.range (K + 1)).image (fun k => B ^ k)).card ≤ K + 1 := by {
      calc ((Finset.range (K + 1)).image (fun k => B ^ k)).card
        _ ≤ (Finset.range (K + 1)).card := Finset.card_image_le
        _ = K + 1 := Finset.card_range (K + 1)
    }
    change (insert 0 (insert 1 (insert 2 ((Finset.range (K + 1)).image (fun k => B ^ k))))).card ≤
      1 * K + 4
    omega
}

/-- **Lacunary `M`-Multiple Palette Exclusion (`M ≥ 5`)**: for any sequence `p : ℕ → ℕ` with
`1 ≤ p 0`, `2 * p k ≤ p (k + 1)`, and `∀ k, p k ≤ 2 ∨ p k % M = 0` (`M ≥ 5`), `vanEckNthTerm`
cannot eventually stay in `{x | x ≤ 2 ∨ ∃ k, x = p k}`. -/
theorem vanEck_not_eventually_lacunary_mod_mul (p : ℕ → ℕ) (M : ℕ) (hM : 5 ≤ M)
    (hp0 : 1 ≤ p 0) (hdbl : ∀ k, 2 * p k ≤ p (k + 1))
    (hmul : ∀ k, p k ≤ 2 ∨ p k % M = 0) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = p k) := by {
  have hpow : ∀ k, 2 ^ k ≤ p k := by {
    intro k
    induction k with
    | zero => exact hp0
    | succ k ih =>
      rw [pow_succ, Nat.mul_comm]
      exact le_trans (Nat.mul_le_mul_left 2 ih) (hdbl k)
  }
  let S : Set ℕ := {x | x ≤ 2 ∨ ∃ k, x = p k}
  let P_fin : ℕ → Finset ℕ := fun K =>
    insert 0 (insert 1 (insert 2 ((Finset.range (K + 1)).image p)))
  refine sublinear_modOneTwoSet_impossible S P_fin M 1 4 hM ?_ ?_ ?_
  · intro x hx
    rcases hx with hle | ⟨k, rfl⟩
    · exact Or.inl hle
    · exact hmul k
  · intro K x hx hle
    rcases hx with hx2 | ⟨k, rfl⟩
    · rcases (by { omega } : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 2 _))
    · have hkK : k ≤ K := (Nat.pow_le_pow_iff_right (by { decide } : 1 < 2)).mp
        (le_trans (hpow k) hle)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by { omega }), rfl⟩)))
  · intro K
    have c1 := Finset.card_insert_le 0 (insert 1 (insert 2 ((Finset.range (K + 1)).image p)))
    have c2 := Finset.card_insert_le 1 (insert 2 ((Finset.range (K + 1)).image p))
    have c3 := Finset.card_insert_le 2 ((Finset.range (K + 1)).image p)
    have c4 : ((Finset.range (K + 1)).image p).card ≤ K + 1 :=
      le_trans Finset.card_image_le (le_of_eq (Finset.card_range (K + 1)))
    change (insert 0 (insert 1 (insert 2 ((Finset.range (K + 1)).image p)))).card ≤ 1 * K + 4
    omega
}

/-!
## Section 5: Small-Interval Exclusion (`{1..K}`-Free Tails) & Return-Forest Squeeze
-/

/-- In any `IsVanEckFrom g M_0` sequence avoiding `{1, ..., K}` after `N_0`, every sliding window
`[i, i + K]` (`i ≥ max M_0 N_0`) consists of pairwise distinct values. -/
theorem isVanEckFrom_small_interval_free_window_inj (g : ℕ → ℕ) (M_0 N_0 K i j : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ m > N_0, g m = 0 ∨ K < g m)
    (hi : max M_0 N_0 ≤ i) (hij : i < j) (hj : j ≤ i + K) :
    g i ≠ g j := by {
  classical
  intro heq
  have hex : ∃ q, i < q ∧ g q = g i := ⟨j, hij, heq.symm⟩
  let q := Nat.find hex
  have hq_sp : i < q ∧ g q = g i := Nat.find_spec hex
  have hq_le : q ≤ j := Nat.find_min' hex ⟨hij, heq.symm⟩
  have h_no : ∀ k, i < k → k < q → g k ≠ g q :=
    fun k hik hkq hgk => Nat.find_min hex hkq ⟨hik, hgk.trans hq_sp.2⟩
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 i q h_rec (by { omega }) hq_sp.1
    hq_sp.2.symm h_no
  rcases h_free (q + 1) (by { omega }) with hz | hgt
  · omega
  · omega
}

lemma small_interval_free_block_zeros_le_one (g : ℕ → ℕ) (M_0 N_0 K m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ n > N_0, g n = 0 ∨ K < g n)
    (hm : max M_0 N_0 ≤ m) :
    ((Finset.Icc m (m + K)).filter (fun n => g n = 0)).card ≤ 1 := by {
  refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
  have hxf := Finset.mem_filter.mp hx
  have hyf := Finset.mem_filter.mp hy
  have hxi := Finset.mem_Icc.mp hxf.1
  have hyi := Finset.mem_Icc.mp hyf.1
  rcases lt_trichotomy x y with hlt | h_eq | hgt
  · exact False.elim (isVanEckFrom_small_interval_free_window_inj g M_0 N_0 K x y h_rec h_free
      (by { omega }) hlt (by { omega }) (hxf.2.trans hyf.2.symm))
  · exact h_eq
  · exact False.elim (isVanEckFrom_small_interval_free_window_inj g M_0 N_0 K y x h_rec h_free
      (by { omega }) hgt (by { omega }) (hyf.2.trans hxf.2.symm))
}

lemma small_interval_free_zeros_short_le (g : ℕ → ℕ) (M_0 N_0 K a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ n > N_0, g n = 0 ∨ K < g n)
    (ha : max M_0 N_0 ≤ a) (hLK : L ≤ K) :
    (K + 1) * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ L + K := by {
  by_cases hL0 : L = 0
  · subst hL0
    have hemp : Finset.Icc (a + 1) (a + 0) = ∅ := by { simp }
    rw [hemp]
    simp
  · have h_sub : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0) ⊆
        (Finset.Icc (a + 1) (a + 1 + K)).filter (fun n => g n = 0) := by {
      intro x hx
      have hxf := Finset.mem_filter.mp hx
      have hxi := Finset.mem_Icc.mp hxf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxi.1, by { omega }⟩, hxf.2⟩
    }
    have hc := le_trans (Finset.card_le_card h_sub)
      (small_interval_free_block_zeros_le_one g M_0 N_0 K (a + 1) h_rec h_free (by { omega }))
    rcases (by { omega } :
        ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card = 0 ∨
          ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card = 1) with hc0 | hc1
    · rw [hc0]
      omega
    · rw [hc1, Nat.mul_one]
      omega
}

/-- Zero-Density Bound under `{1..K}` Exclusion: in any window `[a + 1, a + L]` (`a ≥ max M_0 N_0`),
`(K + 1) * #zeros ≤ L + K` (at most `1 / (K + 1)` asymptotic zero density). -/
theorem isVanEckFrom_small_interval_free_zeros_window_bound (g : ℕ → ℕ) (M_0 N_0 K a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : ∀ n > N_0, g n = 0 ∨ K < g n)
    (ha : max M_0 N_0 ≤ a) :
    (K + 1) * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ L + K := by {
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hLK : L ≤ K
    · exact small_interval_free_zeros_short_le g M_0 N_0 K a L h_rec h_free ha hLK
    · let L' := L - (K + 1)
      let S := (Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)
      let S0 := (Finset.Icc (a + 1) (a + L')).filter (fun n => g n = 0)
      let Tail := (Finset.Icc (a + L' + 1) ((a + L' + 1) + K)).filter (fun n => g n = 0)
      have h_u : S ⊆ S0 ∪ Tail := by {
        intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxi := Finset.mem_Icc.mp hxf.1
        by_cases hle : x ≤ a + L'
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxi.1, hle⟩, hxf.2⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hxf.2⟩)
      }
      have hSc : S.card ≤ S0.card + Tail.card :=
        le_trans (Finset.card_le_card h_u) (Finset.card_union_le S0 Tail)
      have hTc := small_interval_free_block_zeros_le_one g M_0 N_0 K (a + L' + 1) h_rec h_free
        (by { omega })
      change Tail.card ≤ 1 at hTc
      have h_ih := ih L' (by { omega })
      have hmul : (K + 1) * S.card ≤ (K + 1) * (S0.card + 1) :=
        Nat.mul_le_mul_left (K + 1) (by { omega })
      rw [Nat.mul_add, Nat.mul_one] at hmul
      change (K + 1) * S.card ≤ L + K
      change (K + 1) * S0.card ≤ L' + K at h_ih
      omega
}

/-- Return-Forest Sum Squeeze under `{1..K}` Exclusion: if `a(m) = 0 ∨ K < a(m)` for all `m > N_0`,
then `(K + 1) * (N - Z - N_0) ≤ Z * (N - Z)`. -/
theorem small_interval_free_forest_squeeze (K N_0 N : ℕ)
    (h_free : ∀ m > N_0, vanEckNthTerm m = 0 ∨ K < vanEckNthTerm m) :
    (K + 1) * (N - (posZeroIndices N).card - N_0) ≤
      (posZeroIndices N).card * (N - (posZeroIndices N).card) := by {
  let SK := (Finset.Icc 1 N).filter (fun n => K + 1 ≤ vanEckNthTerm n)
  have h_cov : Finset.Icc 1 N ⊆ posZeroIndices N ∪ Finset.Icc 1 N_0 ∪ SK := by {
    intro n hn
    have hicc := Finset.mem_Icc.mp hn
    by_cases h0 : vanEckNthTerm n = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h0⟩))
    · by_cases hn0 : n ≤ N_0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hicc.1, hn0⟩))
      · rcases h_free n (by { omega }) with hz | hgt
        · exact False.elim (h0 hz)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by { omega }⟩)
  }
  have h_tot : N ≤ (posZeroIndices N).card + N_0 + SK.card := by {
    calc N = (Finset.Icc 1 N).card := by { simp }
      _ ≤ (posZeroIndices N ∪ Finset.Icc 1 N_0 ∪ SK).card := Finset.card_le_card h_cov
      _ ≤ (posZeroIndices N ∪ Finset.Icc 1 N_0).card + SK.card := Finset.card_union_le _ _
      _ ≤ ((posZeroIndices N).card + (Finset.Icc 1 N_0).card) + SK.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = (posZeroIndices N).card + N_0 + SK.card := by { simp }
  }
  have hSK_ge : N - (posZeroIndices N).card - N_0 ≤ SK.card := by { omega }
  have h_low : (K + 1) * SK.card ≤ ∑ n ∈ Finset.Icc 1 N, vanEckNthTerm n := by {
    have h1 : (K + 1) * SK.card = ∑ _n ∈ SK, (K + 1) := by {
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    }
    calc (K + 1) * SK.card = ∑ _n ∈ SK, (K + 1) := h1
      _ ≤ ∑ n ∈ SK, vanEckNthTerm n := Finset.sum_le_sum (fun n hn => (Finset.mem_filter.mp hn).2)
      _ ≤ ∑ n ∈ Finset.Icc 1 N, vanEckNthTerm n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
  }
  exact le_trans (Nat.mul_le_mul_left (K + 1) hSK_ge)
    (le_trans h_low (sum_vanEck_le_zeros_mul_complement N))
}

/-- `{1, 2}`-Free Forest Squeeze: excluding `{1, 2}` removes the `gapFiber N 1` slack completely,
yielding `3 * (N - Z - N_0) ≤ Z * (N - Z)` and `3 * #zeros ≤ L + 2` in every post-cut window. -/
theorem no_ones_or_twos_forest_squeeze (N_0 N : ℕ)
    (h_no_12 : ∀ m > N_0, vanEckNthTerm m ≠ 1 ∧ vanEckNthTerm m ≠ 2) :
    3 * (N - (posZeroIndices N).card - N_0) ≤
      (posZeroIndices N).card * (N - (posZeroIndices N).card) := by {
  refine small_interval_free_forest_squeeze 2 N_0 N (fun m hm => ?_)
  have h := h_no_12 m hm
  omega
}

/-!
## Section 6: The `[B3]` (`FibonacciSet`) Frontier — Pisano Mod-`8` & Logarithmic Counting
-/

lemma fib_add_six_eq (k : ℕ) : Nat.fib (k + 6) = 8 * Nat.fib (k + 1) + 5 * Nat.fib k := by {
  have h2 := Nat.fib_add_two (n := k)
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two (n := k + 1)
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two (n := k + 2)
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two (n := k + 3)
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two (n := k + 4)
  omega
}

/-- **Pisano Mod-`8` Exclusion for `FibonacciSet`**: no Fibonacci number is ever congruent to
`4` or `6` modulo `8` (`FibonacciSet % 8 = {0, 1, 2, 3, 5, 7}`). -/
theorem mem_fibonacciSet_mod_eight_ne_four_six {x : ℕ} (hx : x ∈ FibonacciSet) :
    x % 8 ≠ 4 ∧ x % 8 ≠ 6 := by {
  rcases hx with ⟨k, rfl⟩
  refine Nat.strong_induction_on k (fun n ih => ?_)
  by_cases hn6 : n < 6
  · rcases (by { omega } : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · have h_prev := ih (n - 6) (by { omega })
    have h_eq : n = (n - 6) + 6 := by { omega }
    rw [h_eq, fib_add_six_eq (n - 6)]
    omega
}

/-- In any `FibonacciSet` tail, consecutive occurrences of any value never have gap `4` or `6`
modulo `8`. -/
theorem fib_tail_no_consec_mod_eight_four_six (N_0 v p q : ℕ)
    (h_fib : ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet)
    (hp : N_0 ≤ q) (hc : IsConsecValOcc v p q) :
    (q - p) % 8 ≠ 4 ∧ (q - p) % 8 ≠ 6 := by {
  have hmem := h_fib (q + 1) (by { omega })
  rw [consecValOcc_next_eq hc] at hmem
  exact mem_fibonacciSet_mod_eight_ne_four_six hmem
}

lemma two_pow_le_fib_two_mul_add_three (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 3) := by {
  induction k with
  | zero => decide
  | succ k ih =>
    have h_step : 2 * (k + 1) + 3 = 2 * k + 5 := by { omega }
    have hf1 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) :=
      Nat.fib_add_two (n := 2 * k + 2)
    have hf2 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) :=
      Nat.fib_add_two (n := 2 * k + 3)
    rw [h_step, pow_succ]
    omega
}

/-- Finite Fibonacci cover `(Finset.range (2 * K + 5)).image Nat.fib` up to `2^K`. -/
def fibFinset (K : ℕ) : Finset ℕ := (Finset.range (2 * K + 5)).image Nat.fib

lemma mem_fibFinset_and_card (K x : ℕ) (hx : x ∈ FibonacciSet) (hle : x ≤ 2 ^ K) :
    x ∈ fibFinset K ∧ (fibFinset K).card ≤ 2 * K + 5 := by {
  refine ⟨?_, ?_⟩
  · rcases hx with ⟨n, rfl⟩
    refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hge
    have hn_ge : 2 * (K + 1) + 3 ≤ n := by { omega }
    have h1 : 2 ^ (K + 1) ≤ Nat.fib (2 * (K + 1) + 3) := two_pow_le_fib_two_mul_add_three (K + 1)
    have h2 : Nat.fib (2 * (K + 1) + 3) ≤ Nat.fib n := Nat.fib_mono hn_ge
    have hpow : 2 ^ K < 2 ^ (K + 1) :=
      Nat.pow_lt_pow_right (by { decide }) (Nat.lt_succ_self K)
    omega
  · exact le_trans Finset.card_image_le (le_of_eq (Finset.card_range (2 * K + 5)))
}

/-- **Fibonacci Unbounded-Gap Forcing Lemma (`[B3]` Engine)**: in any `FibonacciSet` tail, every
infinitely-recurring positive step value `s` obeying `NoTwoValSteps · · · s` after `M_1` has
unbounded consecutive occurrence gaps. -/
theorem fib_tail_unbounded_gaps_of_noTwoSteps (N_0 M_1 s X : ℕ) (hs_pos : 0 < s)
    (h_fib : ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet) (hM1 : N_0 ≤ M_1)
    (h_inf : ∀ H_idx, ∃ m > H_idx, vanEckNthTerm m = s)
    (h_no_two : ∀ v a b, M_1 < a → a ≤ b → vanEckNthTerm a = v → vanEckNthTerm b = v →
      NoTwoValSteps v a b s) :
    ∃ p q, M_1 + s + 2 < p ∧ IsConsecValOcc s p q ∧ X < q - p := by {
  have hcnt : ∀ K, ((Finset.Icc (M_1 + s + 2) (2 ^ K)).filter
      (fun m => vanEckNthTerm m = s)).card ≤ 2 * K + 5 :=
    fun K => le_trans (palette_small_val_card_le FibonacciSet fibFinset N_0 M_1 s K hs_pos h_fib
      hM1 (fun x hx hle => (mem_fibFinset_and_card K x hx hle).1) h_no_two)
      (mem_fibFinset_and_card K 0 ⟨0, rfl⟩ (Nat.zero_le _)).2
  exact unbounded_consec_gaps_of_linear_log_count s (M_1 + s + 2) (M_1 + s + 2) X 2 5
    le_rfl h_inf hcnt
}

/-- **Mod-`8` Fibonacci Sub-Palette Exclusion**: `vanEckNthTerm` cannot eventually stay inside
`{x ∈ FibonacciSet | x ≤ 2 ∨ x % 8 = 0}` (`= {0, 1, 2, 8, 144, 2584, ...}`, containing `0, 1, 2`
and every `F_{6m}`). -/
theorem vanEck_not_eventually_fib_mod_eight_subpalette :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet ∧
        (vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m % 8 = 0)) := by {
  let S : Set ℕ := {x | x ∈ FibonacciSet ∧ (x ≤ 2 ∨ x % 8 = 0)}
  exact sublinear_modOneTwoSet_impossible S fibFinset 8 2 5 (by { decide })
    (fun _ hx => hx.2)
    (fun K x hx hle => (mem_fibFinset_and_card K x hx.1 hle).1)
    (fun K => (mem_fibFinset_and_card K 0 ⟨0, rfl⟩ (Nat.zero_le _)).2)
}
