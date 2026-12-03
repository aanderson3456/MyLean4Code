/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 05.02 — Two-Exception Congruence Exclusions (`{0, a, b} ∪ Mℕ`) & Residue-Locked Pairs
(`Roads/R05/Sub02.lean`, `namespace R05Sub02`, zero `sorry`, standard axioms only):
1. Symmetric residue-locked two-exception engine (`vanEck_not_eventually_twoExceptMod_of_locked`,
   `twoExceptMod_two_locked_forces_infinite_twos`).
2. Unconditional stutter-free two-exception exclusion
   (`vanEck_not_eventually_stutterFree_twoExceptMod`,
   `two_union_stutterFree_twoExceptMod_forces_infinite_twos`) for `1 ∉ {a, b}`, `M ≥ 3`, covering
   both distinct-residue and same-residue (`a % M = b % M = r`) pairs.
3. Unconditional unit-adjoined two-exception exclusion (`vanEck_not_eventually_unitTwoExceptMod`)
   for `{0, 1, b} ∪ Mℕ` (`M ≥ 4`), yielding `two_union_unitTwoExceptMod_forces_infinite_twos` and
   `modLeThreeSet_forces_infinite_twos` (`{x | x ≤ 3 ∨ x % M = 0} → InfiniteTwos`, `M ≥ 5, M ≠ 6`).
-/
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R05Sub02

/-- Palette consisting of multiples of `M` together with two exceptional values `a` and `b`. -/
def TwoExceptModSet (M a b : ℕ) : Set ℕ := {x | x = a ∨ x = b ∨ x % M = 0}

lemma twoExceptModSet_symm {M a b x : ℕ} (hx : x ∈ TwoExceptModSet M a b) :
    x ∈ TwoExceptModSet M b a := by {
  rcases hx with ha | hb | hm
  · exact Or.inr (Or.inl ha)
  · exact Or.inl hb
  · exact Or.inr (Or.inr hm)
}

lemma chain_span_mod_zero_of_consec_dvd (M v : ℕ) :
    ∀ d u w, w - u = d → u ≤ w → vanEckNthTerm u = v → vanEckNthTerm w = v →
      (∀ p q, u ≤ p → q ≤ w → IsConsecValOcc v p q → (q - p) % M = 0) →
      (w - u) % M = 0 := by {
  intro d
  refine Nat.strong_induction_on d (fun d ih u w hd huw hu hw hdvd => ?_)
  rcases eq_or_lt_of_le huw with rfl | hlt
  · rw [Nat.sub_self, Nat.zero_mod]
  · rcases prev_consecValOcc_of_gt hlt hu hw with ⟨p, hup, hlast⟩
    have hpw : p < w := hlast.1
    have h1 : (p - u) % M = 0 := ih (p - u) (by { omega }) u p rfl hup hu hlast.2.1
      (fun p' q' h1 h2 hc => hdvd p' q' h1 (by { omega }) hc)
    have h2 : (w - p) % M = 0 := hdvd p w hup le_rfl hlast
    have hwu : w - u = (p - u) + (w - p) := by { omega }
    rw [hwu, add_mod_of_left_mod h1, Nat.zero_add]
    exact h2
}

/-! ## Section 1: Symmetric Residue-Locked Two-Exception Engine -/

lemma twoExcept_locked_span_step {M a b v u p w r_a : ℕ} (hM : 1 ≤ M)
    (ha_mod : a % M ≠ 0) (hab_mod : (a + b) % M ≠ 0) (hra_lt : r_a < M)
    (hlast : IsConsecValOcc v p w) (hwa : w - p = a) (hm_w : (w + 1) % M = r_a)
    (h_upa : NoTwoValSteps v u p a)
    (h_mid : ∀ p₀, u ≤ p₀ → p₀ + a ≤ p → IsConsecValOcc v p₀ (p₀ + a) →
      (p₀ + a + 1) % M = r_a ∧
        (p - (p₀ + a)) % M = (a * stepBit (HasValStep v (p₀ + a) p a) +
          b * stepBit (HasValStep v (p₀ + a) p b)) % M) :
    ¬ HasValStep v u p a := by {
  rintro ⟨p₀, hp₀u, hp₀p, hc₀⟩
  rcases h_mid p₀ hp₀u hp₀p hc₀ with ⟨hm0, hsp_mid⟩
  have hmid_na : ¬ HasValStep v (p₀ + a) p a :=
    fun ⟨p₁, h1, h2, hc₁⟩ => h_upa p₀ p₁ hp₀u h1 h2 hc₀ hc₁
  rw [(stepBit_spec _).2.2.mpr hmid_na, Nat.mul_zero, Nat.zero_add] at hsp_mid
  have hlt : p < w := hlast.1
  have heq : (p₀ + a + 1) + ((p - (p₀ + a)) + a) = w + 1 := by { omega }
  have hm_sum : ((p₀ + a + 1) + ((p - (p₀ + a)) + a)) % M = r_a := heq.symm ▸ hm_w
  rw [Nat.add_mod, hm0] at hm_sum
  have hra_z : (r_a + 0) % M = r_a := (Nat.add_zero r_a).symm ▸ Nat.mod_eq_of_lt hra_lt
  have hz := mod_cancel_left (Nat.mod_lt _ hM) hM (hm_sum.trans hra_z.symm)
  rw [add_mod_of_left_mod hsp_mid] at hz
  have hb_le := (stepBit_spec (HasValStep v (p₀ + a) p b)).1
  rcases (by { omega } : stepBit (HasValStep v (p₀ + a) p b) = 0 ∨
      stepBit (HasValStep v (p₀ + a) p b) = 1) with hb0 | hb1
  · rw [hb0, Nat.mul_zero, Nat.zero_mod, Nat.zero_add] at hz
    exact ha_mod hz
  · rw [hb1, Nat.mul_one, Nat.mod_add_mod, Nat.add_comm] at hz
    exact hab_mod hz
}

lemma twoExcept_locked_span_ind {M T_1 a b r_a v u p w : ℕ} (hM : 1 ≤ M)
    (hab : a ≠ b) (ha_mod : a % M ≠ 0) (hab_mod : (a + b) % M ≠ 0) (hra_lt : r_a < M)
    (hra : ∀ m > T_1, vanEckNthTerm m = a → m % M = r_a)
    (hTu : T_1 < u) (hup : u ≤ p) (hlast : IsConsecValOcc v p w) (hwa : w - p = a)
    (ih_up : NoTwoValSteps v u p a ∧ NoTwoValSteps v u p b ∧
      (p - u) % M = (a * stepBit (HasValStep v u p a) + b * stepBit (HasValStep v u p b)) % M)
    (ih_sub : ∀ x, u < x → x ≤ p → vanEckNthTerm x = v →
      (p - x) % M = (a * stepBit (HasValStep v x p a) + b * stepBit (HasValStep v x p b)) % M) :
    NoTwoValSteps v u w a ∧ NoTwoValSteps v u w b ∧
      (w - u) % M =
        (a * stepBit (HasValStep v u w a) + b * stepBit (HasValStep v u w b)) % M := by {
  have hpw : p < w := hlast.1
  have hspa := hasValStep_split_last hup hlast (s := a)
  have hspb := hasValStep_split_last hup hlast (s := b)
  have hnota := twoExcept_locked_span_step hM ha_mod hab_mod hra_lt hlast hwa
    (hra (w + 1) (by { omega }) ((consecValOcc_next_eq hlast).trans hwa)) ih_up.1
    (fun p₀ hp₀u hp₀p hc₀ => ⟨hra (p₀ + a + 1) (by { omega }) (consecValOcc_add_next_eq hc₀),
      ih_sub (p₀ + a) (lt_of_le_of_lt hp₀u hc₀.1) hp₀p hc₀.2.2.1⟩)
  refine ⟨noTwoValSteps_extend hup hlast ih_up.1 (fun _ => hnota),
    noTwoValSteps_extend hup hlast ih_up.2.1 (fun h => by { omega }), ?_⟩
  rw [propext hspa, (stepBit_spec _).2.1.mpr (Or.inr (by { omega })), Nat.mul_one,
    propext (hspb.trans ⟨fun h => h.resolve_right (by { omega }), Or.inl⟩)]
  rw [(stepBit_spec _).2.2.mpr hnota, Nat.mul_zero, Nat.zero_add] at ih_up
  have hwu : w - u = (p - u) + a := by { omega }
  rw [hwu, add_mod_of_left_mod ih_up.2.2, Nat.mod_add_mod, Nat.add_comm _ a]
}

lemma twoExcept_locked_span_decomp {M N_0 T_1 a b r_a r_b v : ℕ} (hM : 3 ≤ M)
    (hab : a ≠ b) (ha_mod : a % M ≠ 0) (hb_mod : b % M ≠ 0) (hab_mod : (a + b) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b) (hT1 : N_0 ≤ T_1)
    (hra_lt : r_a < M) (hrb_lt : r_b < M)
    (hra : ∀ m > T_1, vanEckNthTerm m = a → m % M = r_a)
    (hrb : ∀ m > T_1, vanEckNthTerm m = b → m % M = r_b) :
    ∀ d u w, w - u = d → T_1 < u → u ≤ w → vanEckNthTerm u = v → vanEckNthTerm w = v →
      NoTwoValSteps v u w a ∧ NoTwoValSteps v u w b ∧
        (w - u) % M =
          (a * stepBit (HasValStep v u w a) + b * stepBit (HasValStep v u w b)) % M := by {
  intro d
  refine Nat.strong_induction_on d (fun d ih u w hd hTu huw hu hw => ?_)
  rcases eq_or_lt_of_le huw with rfl | hlt
  · have hn : ∀ s > 0, ¬ HasValStep v u u s := fun s hs ⟨p, h1, h2, _⟩ => by { omega }
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => ha_mod (h ▸ Nat.zero_mod M))
    have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => hb_mod (h ▸ Nat.zero_mod M))
    rw [(stepBit_spec _).2.2.mpr (hn a ha0), (stepBit_spec _).2.2.mpr (hn b hb0),
      Nat.mul_zero, Nat.mul_zero, Nat.sub_self]
    exact ⟨fun _ _ h1 h2 h3 _ _ => by { omega }, fun _ _ h1 h2 h3 _ _ => by { omega }, rfl⟩
  · rcases prev_consecValOcc_of_gt hlt hu hw with ⟨p, hup, hlast⟩
    have hpw : p < w := hlast.1
    have ih_up := ih (p - u) (by { omega }) u p rfl hTu hup hu hlast.2.1
    have hmem := h_pal (w + 1) (by { omega })
    rw [consecValOcc_next_eq hlast] at hmem
    rcases hmem with hwa | hwb | hdiv
    · exact twoExcept_locked_span_ind (by { omega }) hab ha_mod hab_mod hra_lt hra hTu hup hlast
        hwa ih_up (fun x hux hxp hx => (ih (p - x) (by { omega }) x p rfl (by { omega })
          hxp hx hlast.2.1).2.2)
    · have hba_mod : (b + a) % M ≠ 0 := by { rwa [Nat.add_comm] }
      have hres := twoExcept_locked_span_ind (by { omega }) hab.symm hb_mod hba_mod hrb_lt hrb
        hTu hup hlast hwb ⟨ih_up.2.1, ih_up.1, Nat.add_comm _ _ ▸ ih_up.2.2⟩
        (fun x hux hxp hx => Nat.add_comm _ _ ▸
          (ih (p - x) (by { omega }) x p rfl (by { omega }) hxp hx hlast.2.1).2.2)
      exact ⟨hres.2.1, hres.1, Nat.add_comm _ _ ▸ hres.2.2⟩
    · have hnea : w ≠ p + a := fun heq => ha_mod (by { rwa [heq, Nat.add_sub_cancel_left] at hdiv })
      have hneb : w ≠ p + b := fun heq => hb_mod (by { rwa [heq, Nat.add_sub_cancel_left] at hdiv })
      refine ⟨noTwoValSteps_extend hup hlast ih_up.1 (fun h => False.elim (hnea h)),
        noTwoValSteps_extend hup hlast ih_up.2.1 (fun h => False.elim (hneb h)), ?_⟩
      rw [propext ((hasValStep_split_last hup hlast).trans ⟨fun h => h.resolve_right hnea, Or.inl⟩),
        propext ((hasValStep_split_last hup hlast).trans ⟨fun h => h.resolve_right hneb, Or.inl⟩)]
      have hwu : w - u = (p - u) + (w - p) := by { omega }
      rw [hwu, add_mod_of_right_mod hdiv, Nat.add_zero, ih_up.2.2]
}

lemma twoExcept_locked_zero_and_bridge {M N_0 T_1 a b r_a r_b : ℕ} (H_idx : ℕ) (hM : 3 ≤ M)
    (hab : a ≠ b) (ha_mod : a % M ≠ 0) (hb_mod : b % M ≠ 0) (hab_mod : (a + b) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b) (hT1 : N_0 ≤ T_1)
    (hra_lt : r_a < M) (hrb_lt : r_b < M)
    (hra : ∀ m > T_1, vanEckNthTerm m = a → m % M = r_a)
    (hrb : ∀ m > T_1, vanEckNthTerm m = b → m % M = r_b) :
    ∃ u w, T_1 < u ∧ H_idx < u ∧ u ≤ w ∧ vanEckNthTerm u = vanEckNthTerm w ∧
      (a * stepBit (HasValStep (vanEckNthTerm w) u w a) +
        b * stepBit (HasValStep (vanEckNthTerm w) u w b)) % M = 2 := by {
  have hdec := fun v d u w => twoExcept_locked_span_decomp (v := v) hM hab ha_mod hb_mod
    hab_mod h_pal hT1 hra_lt hrb_lt hra hrb d u w
  rcases eventually_no_bad_consec_of_at_most_one T_1 0 (fun p q => q - p = a)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ h1 hle hc₂ h2 => by {
        have hl1 := hc₁.1
        have hl2 := hc₂.1
        have hq1 : q₁ = p₁ + a := by { omega }
        have hq2 : q₂ = p₂ + a := by { omega }
        subst hq1 hq2
        exact (hdec 0 _ p₁ (p₂ + a) rfl hp₁ (by { omega }) hc₁.2.1 hc₂.2.2.1).1
          p₁ p₂ le_rfl hle le_rfl hc₁ hc₂
      }) with ⟨Ta, hTa, hnoa⟩
  rcases eventually_no_bad_consec_of_at_most_one Ta 0 (fun p q => q - p = b)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ h1 hle hc₂ h2 => by {
        have hl1 := hc₁.1
        have hl2 := hc₂.1
        have hq1 : q₁ = p₁ + b := by { omega }
        have hq2 : q₂ = p₂ + b := by { omega }
        subst hq1 hq2
        exact (hdec 0 _ p₁ (p₂ + b) rfl (by { omega }) (by { omega }) hc₁.2.1 hc₂.2.2.1).2.1
          p₁ p₂ le_rfl hle le_rfl hc₁ hc₂
      }) with ⟨Tb, hTb, hnob⟩
  rcases eventually_mod_eq_of_consec_dvd M Tb 0 (by { omega }) (fun p q hp hc => by {
    have hlt := hc.1
    have hmem := h_pal (q + 1) (by { omega })
    rw [consecValOcc_next_eq hc] at hmem
    rcases hmem with ha' | hb' | hdiv
    · exact False.elim (hnoa p q (by { omega }) hc ha')
    · exact False.elim (hnob p q hp hc hb')
    · exact hdiv
  }) with ⟨M_1, hM1, z_star, _, hz⟩
  rcases mod_large_zero_gap_span_two M M_1 z_star H_idx hM hz with
    ⟨u, w, hu_M1, hu_H, huw, hu_eq, _, h_span2⟩
  have hsp := (hdec (vanEckNthTerm w) _ u w rfl (by { omega }) huw hu_eq rfl).2.2
  exact ⟨u, w, by { omega }, hu_H, huw, hu_eq, hsp.symm.trans h_span2⟩
}

/-- **Residue-Locked Two-Exception Exclusion**: no residue-locked pair `(a, b)` with
`(a + b) % M ≠ 0` and `2 ∉ {a % M, b % M, (a + b) % M}` can contain a tail of `vanEckNthTerm`. -/
theorem vanEck_not_eventually_twoExceptMod_of_locked (M a b N_0 T_1 r_a r_b : ℕ) (hM : 3 ≤ M)
    (hab : a ≠ b) (ha0 : a % M ≠ 0) (hb0 : b % M ≠ 0) (hab0 : (a + b) % M ≠ 0)
    (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2) (hab2 : (a + b) % M ≠ 2)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b) (hT1 : N_0 ≤ T_1)
    (hra_lt : r_a < M) (hrb_lt : r_b < M)
    (hra : ∀ m > T_1, vanEckNthTerm m = a → m % M = r_a)
    (hrb : ∀ m > T_1, vanEckNthTerm m = b → m % M = r_b) : False := by {
  rcases twoExcept_locked_zero_and_bridge 0 hM hab ha0 hb0 hab0 h_pal hT1 hra_lt hrb_lt hra hrb
    with ⟨u, w, _, _, _, _, hmod2⟩
  have hba := (stepBit_spec (HasValStep (vanEckNthTerm w) u w a)).1
  have hbb := (stepBit_spec (HasValStep (vanEckNthTerm w) u w b)).1
  rcases (by { omega } : stepBit (HasValStep (vanEckNthTerm w) u w a) = 0 ∨
      stepBit (HasValStep (vanEckNthTerm w) u w a) = 1) with ha_z | ha_o
  · rcases (by { omega } : stepBit (HasValStep (vanEckNthTerm w) u w b) = 0 ∨
        stepBit (HasValStep (vanEckNthTerm w) u w b) = 1) with hb_z | hb_o
    · rw [ha_z, hb_z, Nat.mul_zero, Nat.mul_zero, Nat.zero_mod] at hmod2
      omega
    · rw [ha_z, hb_o, Nat.mul_zero, Nat.mul_one, Nat.zero_add] at hmod2
      exact hb2 hmod2
  · rcases (by { omega } : stepBit (HasValStep (vanEckNthTerm w) u w b) = 0 ∨
        stepBit (HasValStep (vanEckNthTerm w) u w b) = 1) with hb_z | hb_o
    · rw [ha_o, hb_z, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hmod2
      exact ha2 hmod2
    · rw [ha_o, hb_o, Nat.mul_one, Nat.mul_one] at hmod2
      exact hab2 hmod2
}

/-- **Residue-Locked `{0, a, 2} ∪ Mℕ` Forces `InfiniteTwos`**: if `vanEckNthTerm` stays inside
`TwoExceptModSet M a 2` (`M ≥ 3`, `a % M ∉ {0, 2}`, `(a + 2) % M ≠ 0`) with `a, 2` residue-locked,
then `2` appears infinitely often. -/
theorem twoExceptMod_two_locked_forces_infinite_twos (M a N_0 T_1 r_a r_2 : ℕ) (hM : 3 ≤ M)
    (ha0 : a % M ≠ 0) (ha2 : a % M ≠ 2) (ha_add2 : (a + 2) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a 2) (hT1 : N_0 ≤ T_1)
    (hra_lt : r_a < M) (hr2_lt : r_2 < M)
    (hra : ∀ m > T_1, vanEckNthTerm m = a → m % M = r_a)
    (hr2 : ∀ m > T_1, vanEckNthTerm m = 2 → m % M = r_2) : InfiniteTwos := by {
  have h2_mod : 2 % M = 2 := Nat.mod_eq_of_lt (by { omega })
  have hab : a ≠ 2 := fun h => ha2 (h ▸ h2_mod)
  intro H_idx
  rcases twoExcept_locked_zero_and_bridge H_idx hM hab ha0 (by { omega }) ha_add2 h_pal hT1
      hra_lt hr2_lt hra hr2 with ⟨u, w, _, hu_H, _, _, hmod2⟩
  have hba := (stepBit_spec (HasValStep (vanEckNthTerm w) u w a)).1
  have hb2 := (stepBit_spec (HasValStep (vanEckNthTerm w) u w 2)).1
  have hbit2 : stepBit (HasValStep (vanEckNthTerm w) u w 2) = 1 := by {
    by_contra hne1
    have hz2 : stepBit (HasValStep (vanEckNthTerm w) u w 2) = 0 := by { omega }
    rw [hz2, Nat.mul_zero, Nat.add_zero] at hmod2
    rcases (by { omega } : stepBit (HasValStep (vanEckNthTerm w) u w a) = 0 ∨
        stepBit (HasValStep (vanEckNthTerm w) u w a) = 1) with ha_z | ha_o
    · rw [ha_z, Nat.mul_zero, Nat.zero_mod] at hmod2
      omega
    · rw [ha_o, Nat.mul_one] at hmod2
      exact ha2 hmod2
  }
  rcases (stepBit_spec _).2.1.mp hbit2 with ⟨p, hup, _, hcp⟩
  exact ⟨p + 3, by { omega }, consecValOcc_add_next_eq hcp⟩
}

/-! ## Section 2: Unconditional Stutter-Free Two-Exception Exclusion (`1 ∉ {a, b}`) -/

lemma stutterFree_span_and_inner_le {M a b N_0 : ℕ} (hM : 3 ≤ M)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b) :
    (∀ u w, N_0 < u → u ≤ w → vanEckNthTerm u = a → vanEckNthTerm w = a →
      ¬ HasValStep a u w b → (w - u) % M = 0) ∧
    (∀ p₂ u, N_0 < p₂ → IsConsecValOcc a p₂ (p₂ + b) → N_0 + 2 ≤ u + a →
      u + a ≤ p₂ + b + 1 → IsConsecValOcc b u (u + a) → u + a + 1 ≤ p₂) := by {
  have hno1 : ∀ m > N_0, vanEckNthTerm m ≠ 1 := fun m hm h1 => by {
    rcases h_pal m hm with h | h | h
    · exact ha1 (h.symm.trans h1)
    · exact hb1 (h.symm.trans h1)
    · rw [h1, Nat.mod_eq_of_lt (by { omega })] at h
      omega
  }
  have hno2 : ∀ k > N_0, vanEckNthTerm k ≠ vanEckNthTerm (k + 2) := fun k hk heq2 => by {
    by_cases heq1 : vanEckNthTerm k = vanEckNthTerm (k + 1)
    · exact hno1 (k + 2) (by { omega }) (vanEck_consecutive_eq_implies_next_one k heq1)
    · have hc : IsConsecValOcc (vanEckNthTerm k) k (k + 2) :=
        ⟨by { omega }, rfl, heq2.symm, fun j hj1 hj2 =>
          (by { omega } : j = k + 1) ▸ Ne.symm heq1⟩
      have h2 : vanEckNthTerm (k + 3) = 2 := (consecValOcc_next_eq hc).trans (by { omega })
      rcases h_pal (k + 3) (by { omega }) with h | h | h
      · exact ha2 (h ▸ h2 ▸ Nat.mod_eq_of_lt (by { omega }))
      · exact hb2 (h ▸ h2 ▸ Nat.mod_eq_of_lt (by { omega }))
      · rw [h2, Nat.mod_eq_of_lt (by { omega })] at h
        omega
  }
  refine ⟨fun u w hu huw hua hwa hns => chain_span_mod_zero_of_consec_dvd M a _ u w rfl huw hua hwa
    (fun p q hup hqw hc => ?_), fun p₂ u hp₂ hc₂ hu_lo hu_hi hcu => ?_⟩
  · have hlt := hc.1
    have hnxt := consecValOcc_next_eq hc
    rcases h_pal (q + 1) (by { omega }) with h | h | h
    · exact False.elim (hno1 (q + 2) (by { omega })
        (vanEck_consecutive_eq_implies_next_one q (hc.2.2.1.trans h.symm)))
    · have hqb : q = p + b := by { omega }
      exact False.elim (hns ⟨p, hup, by { omega }, hqb ▸ hc⟩)
    · exact hnxt ▸ h
  · have hxa : vanEckNthTerm (u + a + 1) = a := consecValOcc_add_next_eq hcu
    have hm2 : vanEckNthTerm (p₂ + b + 1) = b := consecValOcc_add_next_eq hc₂
    by_contra hgt
    rcases (by { omega } : u + a + 1 < p₂ + b ∨ u + a + 1 = p₂ + b ∨
        u + a + 1 = p₂ + b + 1 ∨ u + a + 1 = p₂ + b + 2) with hlt | heq0 | heq1 | heq2
    · exact hc₂.2.2.2 (u + a + 1) (by { omega }) hlt hxa
    · exact hno2 (u + a) (by { omega })
        (((by { omega } : u + a + 2 = p₂ + b + 1).symm ▸ hm2) ▸ hcu.2.2.1)
    · exact hab (hxa.symm.trans (heq1 ▸ hm2))
    · exact hno2 (p₂ + b) (by { omega }) (hc₂.2.2.1.trans (heq2 ▸ hxa.symm))
}

lemma stutterFree_second_inner_step {M a b N_0 p₁ p₂' u₁ : ℕ} (hM : 3 ≤ M)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (ha0 : a % M ≠ 0)
    (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2) (hab_mod : a % M ≠ b % M)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b)
    (hp₁ : N_0 < p₁) (hp2_lo : p₁ + b ≤ p₂') (hcp2 : IsConsecValOcc a p₂' (p₂' + b))
    (hnab : ¬ HasValStep a (p₁ + b) p₂' b) (hp2q1 : (p₂' - (p₁ + b)) % M = 0)
    (hu1_lo : p₁ + b + 1 ≤ u₁) (hu1_hi : u₁ + a ≤ p₂' + b + 1)
    (hcu1 : IsConsecValOcc b u₁ (u₁ + a)) (hu1_m : (u₁ - (p₁ + b + 1)) % M = 0) : False := by {
  classical
  have h_ab := stutterFree_span_and_inner_le hM ha1 hb1 hab ha2 hb2 h_pal
  have h_ba := stutterFree_span_and_inner_le hM hb1 ha1 hab.symm hb2 ha2
    (fun m hm => twoExceptModSet_symm (h_pal m hm))
  have hlu1 := hcu1.1
  have hm₂ : vanEckNthTerm (p₂' + b + 1) = b := consecValOcc_add_next_eq hcp2
  by_cases hba2 : HasValStep b (u₁ + a) (p₂' + b + 1) a
  · let u₂ := Nat.find hba2
    rcases Nat.find_spec hba2 with ⟨hu2_lo, hu2_hi, hcu2⟩
    have hlu2 := hcu2.1
    have hu2_m : (u₂ - (u₁ + a)) % M = 0 := h_ba.1 (u₁ + a) u₂ (by { omega }) hu2_lo
      hcu1.2.2.1 hcu2.2.1 (fun ⟨u, h1, h2, hcu⟩ =>
        Nat.find_min hba2 (lt_of_lt_of_le hcu.1 h2) ⟨h1, by { omega }, hcu⟩)
    have hx2_le := h_ab.2 p₂' u₂ (by { omega }) hcp2 (by { omega }) hu2_hi hcu2
    have hx2_x1 : (u₂ + a + 1 - (u₁ + a + 1)) % M = 0 := h_ab.1 (u₁ + a + 1) (u₂ + a + 1)
      (by { omega }) (by { omega }) (consecValOcc_add_next_eq hcu1)
      (consecValOcc_add_next_eq hcu2)
      (fun ⟨p, h1, h2, hcp⟩ => hnab ⟨p, by { omega }, by { omega }, hcp⟩)
    have heq : u₂ + a + 1 - (u₁ + a + 1) = (u₂ - (u₁ + a)) + a := by { omega }
    rw [heq, add_mod_of_left_mod hu2_m, Nat.zero_add] at hx2_x1
    exact ha0 hx2_x1
  · have hm2_u1 : (p₂' + b + 1 - (u₁ + a)) % M = 0 :=
      h_ba.1 (u₁ + a) (p₂' + b + 1) (by { omega }) hu1_hi hcu1.2.2.1 hm₂ hba2
    have heq1 : p₂' + b + 1 - (p₁ + b + 1) = (p₂' - (p₁ + b)) + b := by { omega }
    have heq2 : p₂' + b + 1 - (p₁ + b + 1) =
        (u₁ - (p₁ + b + 1)) + a + (p₂' + b + 1 - (u₁ + a)) := by { omega }
    have hl : (p₂' + b + 1 - (p₁ + b + 1)) % M = b % M := by {
      rw [heq1, add_mod_of_left_mod hp2q1, Nat.zero_add]
    }
    have hr : (p₂' + b + 1 - (p₁ + b + 1)) % M = a % M := by {
      rw [heq2, add_mod_of_right_mod hm2_u1, Nat.add_zero,
        add_mod_of_left_mod hu1_m, Nat.zero_add]
    }
    exact hab_mod (hr.symm.trans hl)
}

lemma stutterFree_first_cross_step {M a b N_0 p₁ p₂' : ℕ} (hM : 3 ≤ M)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (ha0 : a % M ≠ 0) (hb0 : b % M ≠ 0)
    (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2) (h_nc : a % M ≠ b % M ∨ (a + 2) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b)
    (hp₁ : N_0 < p₁) (hc₁ : IsConsecValOcc a p₁ (p₁ + b))
    (hp2_lo : p₁ + b ≤ p₂') (hcp2 : IsConsecValOcc a p₂' (p₂' + b))
    (hnab : ¬ HasValStep a (p₁ + b) p₂' b) : False := by {
  classical
  have h_ab := stutterFree_span_and_inner_le hM ha1 hb1 hab ha2 hb2 h_pal
  have h_ba := stutterFree_span_and_inner_le hM hb1 ha1 hab.symm hb2 ha2
    (fun m hm => twoExceptModSet_symm (h_pal m hm))
  have hl1 := hc₁.1
  have hl2 := hcp2.1
  have hp2q1 : (p₂' - (p₁ + b)) % M = 0 :=
    h_ab.1 (p₁ + b) p₂' (by { omega }) hp2_lo hc₁.2.2.1 hcp2.2.1 hnab
  have hm₁ : vanEckNthTerm (p₁ + b + 1) = b := consecValOcc_add_next_eq hc₁
  have hm₂ : vanEckNthTerm (p₂' + b + 1) = b := consecValOcc_add_next_eq hcp2
  by_cases hba1 : HasValStep b (p₁ + b + 1) (p₂' + b + 1) a
  · let u₁ := Nat.find hba1
    rcases Nat.find_spec hba1 with ⟨hu1_lo, hu1_hi, hcu1⟩
    have hlu1 := hcu1.1
    have hu1_m : (u₁ - (p₁ + b + 1)) % M = 0 := h_ba.1 (p₁ + b + 1) u₁ (by { omega }) hu1_lo
      hm₁ hcu1.2.1 (fun ⟨u, h1, h2, hcu⟩ =>
        Nat.find_min hba1 (lt_of_lt_of_le hcu.1 h2) ⟨h1, by { omega }, hcu⟩)
    have hx1_le := h_ab.2 p₂' u₁ (by { omega }) hcp2 (by { omega }) hu1_hi hcu1
    have hx1_q1 : (u₁ + a + 1 - (p₁ + b)) % M = 0 := h_ab.1 (p₁ + b) (u₁ + a + 1)
      (by { omega }) (by { omega }) hc₁.2.2.1 (consecValOcc_add_next_eq hcu1)
      (fun ⟨p, h1, h2, hcp⟩ => hnab ⟨p, h1, by { omega }, hcp⟩)
    have ha2_z : (a + 2) % M = 0 := by {
      have heq : u₁ + a + 1 - (p₁ + b) = (u₁ - (p₁ + b + 1)) + (a + 2) := by { omega }
      rwa [heq, add_mod_of_left_mod hu1_m, Nat.zero_add] at hx1_q1
    }
    exact stutterFree_second_inner_step hM ha1 hb1 hab ha0 ha2 hb2
      (h_nc.resolve_right (fun hn2 => hn2 ha2_z)) h_pal hp₁ hp2_lo hcp2 hnab hp2q1
      hu1_lo hu1_hi hcu1 hu1_m
  · have hm2_m1 : (p₂' + b + 1 - (p₁ + b + 1)) % M = 0 :=
      h_ba.1 (p₁ + b + 1) (p₂' + b + 1) (by { omega }) (by { omega }) hm₁ hm₂ hba1
    have heq : p₂' + b + 1 - (p₁ + b + 1) = (p₂' - (p₁ + b)) + b := by { omega }
    rw [heq, add_mod_of_left_mod hp2q1, Nat.zero_add] at hm2_m1
    exact hb0 hm2_m1
}

lemma stutterFree_lock_first {M a b N_0 T : ℕ} (hM : 3 ≤ M) (hTN : N_0 ≤ T)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (ha0 : a % M ≠ 0) (hb0 : b % M ≠ 0)
    (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2) (h_nc : a % M ≠ b % M ∨ (a + 2) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b) :
    ∃ T' ≥ T, ∃ r_a < M, ∀ m > T', vanEckNthTerm m = a → m % M = r_a := by {
  classical
  rcases eventually_no_bad_consec_of_at_most_one T a (fun p q => q - p = b)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ h1 hle hc₂ h2 => by {
        have hl1 := hc₁.1
        have hl2 := hc₂.1
        have hq1 : q₁ = p₁ + b := by { omega }
        have hq2 : q₂ = p₂ + b := by { omega }
        subst hq1 hq2
        have hex : ∃ p, p₁ + b ≤ p ∧ IsConsecValOcc a p (p + b) := ⟨p₂, hle, hc₂⟩
        let p₂' := Nat.find hex
        rcases Nat.find_spec hex with ⟨hp2_lo, hcp2⟩
        exact stutterFree_first_cross_step hM ha1 hb1 hab ha0 hb0 ha2 hb2 h_nc h_pal
          (by { omega }) hc₁ hp2_lo hcp2
          (fun ⟨p, h1', h2', hcp⟩ => Nat.find_min hex (lt_of_lt_of_le hcp.1 h2') ⟨h1', hcp⟩)
      }) with ⟨Ta, hTa, hno_ab⟩
  rcases eventually_mod_eq_of_consec_dvd M Ta a (by { omega }) (fun p q hp hc => by {
    have hlt := hc.1
    have h1 := (stutterFree_span_and_inner_le hM ha1 hb1 hab ha2 hb2 h_pal).1 p q
      (by { omega }) (le_of_lt hlt) hc.2.1 hc.2.2.1
      (fun ⟨u, hu1, hu2, hcu⟩ => by {
        have hu_eq : u = p := le_antisymm
          (by_contra (fun hgt => hc.2.2.2 u (by { omega }) (lt_of_lt_of_le hcu.1 hu2) hcu.2.1)) hu1
        subst hu_eq
        have hqb : q = u + b := le_antisymm
          (by_contra (fun hgt => hc.2.2.2 (u + b) hcu.1 (by { omega }) hcu.2.2.1)) hu2
        exact hno_ab u q hp hc (by { omega })
      })
    exact h1
  }) with ⟨T', hT', r_a, hra_lt, hra⟩
  exact ⟨T', le_trans hTa hT', r_a, hra_lt, hra⟩
}

/-- **Unconditional Stutter-Free Two-Exception Exclusion (`1 ∉ {a, b}`, `M ≥ 3`)**: refutes
`TwoExceptModSet M a b` whenever `a % M ≠ 2`, `b % M ≠ 2`, and `(a, b)` is degenerate or
satisfies `(a + b) % M ∉ {0, 2}` and `a % M ≠ b % M ∨ (a + 2) % M ≠ 0`. -/
theorem vanEck_not_eventually_stutterFree_twoExceptMod (M a b : ℕ) (hM : 3 ≤ M)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2)
    (h_cond : a = b ∨ a % M = 0 ∨ b % M = 0 ∨
      ((a + b) % M ≠ 0 ∧ (a + b) % M ≠ 2 ∧ (a % M ≠ b % M ∨ (a + 2) % M ≠ 0))) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M a b) := by {
  rintro ⟨N_0, h_pal⟩
  by_cases hdeg : a = b ∨ a % M = 0 ∨ b % M = 0
  · rcases hdeg with rfl | ha0 | hb0
    · exact vanEck_not_eventually_singleExceptMod M a hM ha2 ⟨N_0, fun m hm => by {
        rcases h_pal m hm with h | h | h
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      }⟩
    · exact vanEck_not_eventually_singleExceptMod M b hM hb2 ⟨N_0, fun m hm => by {
        rcases h_pal m hm with rfl | h | h
        · exact Or.inr ha0
        · exact Or.inl h
        · exact Or.inr h
      }⟩
    · exact vanEck_not_eventually_singleExceptMod M a hM ha2 ⟨N_0, fun m hm => by {
        rcases h_pal m hm with h | rfl | h
        · exact Or.inl h
        · exact Or.inr hb0
        · exact Or.inr h
      }⟩
  · push Not at hdeg
    rcases hdeg with ⟨hab, ha0, hb0⟩
    rcases h_cond with rfl | h0 | h0 | ⟨hab0, hab2, h_nc⟩
    · exact hab rfl
    · exact ha0 h0
    · exact hb0 h0
    · have h_nc_sym : b % M ≠ a % M ∨ (b + 2) % M ≠ 0 := by {
        rcases h_nc with hne | hn2
        · exact Or.inl hne.symm
        · by_cases heq : a % M = b % M
          · exact Or.inr (fun hbz =>
              hn2 ((add_mod_of_left_mod heq).trans ((Nat.mod_add_mod b M 2).trans hbz)))
          · exact Or.inl (Ne.symm heq)
      }
      rcases stutterFree_lock_first hM le_rfl ha1 hb1 hab ha0 hb0 ha2 hb2 h_nc h_pal
        with ⟨Ta, hTa, r_a, hra_lt, hra⟩
      rcases stutterFree_lock_first hM hTa hb1 ha1 hab.symm hb0 ha0 hb2 ha2 h_nc_sym
        (fun m hm => twoExceptModSet_symm (h_pal m hm)) with ⟨T_1, hT1, r_b, hrb_lt, hrb⟩
      exact vanEck_not_eventually_twoExceptMod_of_locked M a b N_0 T_1 r_a r_b hM hab ha0 hb0
        hab0 ha2 hb2 hab2 h_pal (le_trans hTa hT1) hra_lt hrb_lt
        (fun m hm => hra m (by { omega })) hrb
}

/-- **Two-Adjoined Stutter-Free `{0, 2, a, b} ∪ Mℕ` Dichotomy**: staying inside
`{x | x = 2 ∨ x ∈ TwoExceptModSet M a b}` (`1 ∉ {a, b}`, `M ≥ 3`) forces `InfiniteTwos`. -/
theorem two_union_stutterFree_twoExceptMod_forces_infinite_twos (M a b N_0 : ℕ) (hM : 3 ≤ M)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (ha2 : a % M ≠ 2) (hb2 : b % M ≠ 2)
    (h_cond : a = b ∨ a % M = 0 ∨ b % M = 0 ∨
      ((a + b) % M ≠ 0 ∧ (a + b) % M ≠ 2 ∧ (a % M ≠ b % M ∨ (a + 2) % M ≠ 0)))
    (h_pal : ∀ m > N_0, vanEckNthTerm m = 2 ∨ vanEckNthTerm m ∈ TwoExceptModSet M a b) :
    InfiniteTwos := by {
  by_contra hfin
  unfold InfiniteTwos at hfin
  push Not at hfin
  rcases hfin with ⟨N_2, hno2⟩
  exact vanEck_not_eventually_stutterFree_twoExceptMod M a b hM ha1 hb1 ha2 hb2 h_cond
    ⟨max N_0 N_2, fun m hm => (h_pal m (by { omega })).resolve_left (hno2 m (by { omega }))⟩
}

/-! ## Section 3: Unconditional Unit-Adjoined Exclusion (`{0, 1, b} ∪ Mℕ`) & Forced `2` -/

lemma unitExcept_stutter_before_jump {M b N_0 p₂ s : ℕ} (hM : 4 ≤ M) (hb3 : 3 ≤ b)
    (hb2 : b % M ≠ 2) (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b)
    (hp₂ : N_0 < p₂) (hc₂ : IsConsecValOcc 1 p₂ (p₂ + b)) (hs_hi : s ≤ p₂ + b + 1)
    (hs0 : vanEckNthTerm s = b) (hs1 : vanEckNthTerm (s + 1) = b) :
    s + 2 ≤ p₂ := by {
  have hx1 : vanEckNthTerm (s + 2) = 1 :=
    vanEck_consecutive_eq_implies_next_one s (hs0.trans hs1.symm)
  have hm2 : vanEckNthTerm (p₂ + b + 1) = b := consecValOcc_add_next_eq hc₂
  have hnot2 : ∀ m > N_0, vanEckNthTerm m ≠ 2 := fun m hm h2 => by {
    rcases h_pal m hm with h | h | h
    · omega
    · exact hb2 (h ▸ h2 ▸ Nat.mod_eq_of_lt (by { omega }))
    · rw [h2, Nat.mod_eq_of_lt (by { omega })] at h
      omega
  }
  by_contra hgt
  rcases (by { omega } : s + 2 < p₂ + b ∨ s + 2 = p₂ + b ∨ s + 2 = p₂ + b + 1 ∨
      s + 2 = p₂ + b + 2 ∨ s + 2 = p₂ + b + 3) with hlt | heq0 | heq1 | heq2 | heq3
  · exact hc₂.2.2.2 (s + 2) (by { omega }) hlt hx1
  · have hc_b : IsConsecValOcc b (p₂ + b - 1) (p₂ + b + 1) :=
      ⟨by { omega }, (by { omega } : s + 1 = p₂ + b - 1) ▸ hs1, hm2, fun j hj1 hj2 => by {
        rw [(by { omega } : j = p₂ + b), hc₂.2.2.1]
        omega
      }⟩
    exact hnot2 (p₂ + b + 2) (by { omega }) ((consecValOcc_next_eq hc_b).trans (by { omega }))
  · have h1b : 1 = b := hx1.symm.trans (heq1 ▸ hm2)
    omega
  · have hge3 := one_occ_dist_ge_three (by { omega } : p₂ + b < s + 2) hc₂.2.2.1 hx1
    omega
  · have hc13 : IsConsecValOcc 1 (p₂ + b) (p₂ + b + 3) :=
      ⟨by { omega }, hc₂.2.2.1, heq3 ▸ hx1, fun j hj1 hj2 => by {
        rcases (by { omega } : j = p₂ + b + 1 ∨ j = p₂ + b + 2) with rfl | rfl
        · rw [hm2]
          omega
        · rw [(by { omega } : p₂ + b + 2 = s + 1), hs1]
          omega
      }⟩
    have hv4 : vanEckNthTerm (p₂ + b + 4) = 3 := (consecValOcc_next_eq hc13).trans (by { omega })
    rcases h_pal (p₂ + b + 4) (by { omega }) with h | hb_eq3 | h
    · omega
    · have hb_3 : b = 3 := hb_eq3.symm.trans hv4
      have hc3 : IsConsecValOcc 3 (p₂ + b + 2) (p₂ + b + 4) :=
        ⟨by { omega }, ((by { omega } : p₂ + b + 2 = s + 1) ▸ hs1).trans hb_3, hv4,
          fun j hj1 hj2 => (by { omega } : j = p₂ + b + 3) ▸ (heq3 ▸ hx1) ▸ (by { decide })⟩
      exact hnot2 (p₂ + b + 5) (by { omega }) ((consecValOcc_next_eq hc3).trans (by { omega }))
    · rw [hv4, Nat.mod_eq_of_lt (by { omega })] at h
      omega
}

lemma unitExcept_bad_b_step_false {M b N_0 p₁ p₂' : ℕ} (hM : 4 ≤ M) (hb3 : 3 ≤ b)
    (hb2 : b % M ≠ 2) (hb_add3 : (b + 3) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b)
    (hp₁ : N_0 < p₁) (hc₁ : IsConsecValOcc 1 p₁ (p₁ + b)) (hcp2 : IsConsecValOcc 1 p₂' (p₂' + b))
    (h1_span : ∀ w, p₁ + b ≤ w → w ≤ p₂' → vanEckNthTerm w = 1 → (w - (p₁ + b)) % M = 0)
    (hbad : ∃ u, p₁ + b + 1 ≤ u ∧ ∃ w ≤ p₂' + b + 1,
      IsConsecValOcc b u w ∧ (w - u = 1 ∨ w - u = b)) : False := by {
  classical
  let u₁ := Nat.find hbad
  rcases Nat.find_spec hbad with ⟨hu1_lo, w₁, hw1_hi, hcw1, hwb1⟩
  have hlu1 := hcw1.1
  have hu1_m : (u₁ - (p₁ + b + 1)) % M = 0 := chain_span_mod_zero_of_consec_dvd M b _
    (p₁ + b + 1) u₁ rfl hu1_lo (consecValOcc_add_next_eq hc₁) hcw1.2.1 (fun p q hup hqw hc => by {
      have hlt := hc.1
      have hnxt := consecValOcc_next_eq hc
      rcases h_pal (q + 1) (by { omega }) with h | h | h
      · exact False.elim (Nat.find_min hbad (lt_of_lt_of_le hlt hqw)
          ⟨hup, q, by { omega }, hc, Or.inl (hnxt.symm.trans h)⟩)
      · exact False.elim (Nat.find_min hbad (lt_of_lt_of_le hlt hqw)
          ⟨hup, q, by { omega }, hc, Or.inr (hnxt.symm.trans h)⟩)
      · exact hnxt ▸ h
    })
  rcases hwb1 with hw_one | hw_b
  · have hw_eq : w₁ = u₁ + 1 := by { omega }
    have hs_le := unitExcept_stutter_before_jump hM hb3 hb2 h_pal (by { omega }) hcp2
      (by { omega }) hcw1.2.1 (hw_eq ▸ hcw1.2.2.1)
    have hx_m := h1_span (u₁ + 2) (by { omega }) hs_le
      (vanEck_consecutive_eq_implies_next_one u₁ (hcw1.2.1.trans (hw_eq ▸ hcw1.2.2.1).symm))
    have heq : u₁ + 2 - (p₁ + b) = (u₁ - (p₁ + b + 1)) + 3 := by { omega }
    rw [heq, add_mod_of_left_mod hu1_m, Nat.zero_add, Nat.mod_eq_of_lt (by { omega })] at hx_m
    omega
  · have hw_eq : w₁ = u₁ + b := by { omega }
    have hwb_nx : vanEckNthTerm (w₁ + 1) = b := (consecValOcc_next_eq hcw1).trans hw_b
    have hs_le := unitExcept_stutter_before_jump hM hb3 hb2 h_pal (by { omega }) hcp2
      hw1_hi hcw1.2.2.1 hwb_nx
    have hx_m := h1_span (w₁ + 2) (by { omega }) hs_le
      (vanEck_consecutive_eq_implies_next_one w₁ (hcw1.2.2.1.trans hwb_nx.symm))
    have heq : w₁ + 2 - (p₁ + b) = (u₁ - (p₁ + b + 1)) + (b + 3) := by { omega }
    rw [heq, add_mod_of_left_mod hu1_m, Nat.zero_add] at hx_m
    exact hb_add3 hx_m
}

lemma unitExcept_no_two_b_jumps {M b N_0 p₁ p₂' : ℕ} (hM : 4 ≤ M) (hb3 : 3 ≤ b)
    (hb0 : b % M ≠ 0) (hb2 : b % M ≠ 2) (hb_add3 : (b + 3) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b)
    (hp₁ : N_0 < p₁) (hc₁ : IsConsecValOcc 1 p₁ (p₁ + b))
    (hp2_lo : p₁ + b ≤ p₂') (hcp2 : IsConsecValOcc 1 p₂' (p₂' + b))
    (hnb1 : ¬ HasValStep 1 (p₁ + b) p₂' b) : False := by {
  classical
  have h1_span : ∀ w, p₁ + b ≤ w → w ≤ p₂' → vanEckNthTerm w = 1 → (w - (p₁ + b)) % M = 0 := by {
    intro w hlo hhi hw1
    refine chain_span_mod_zero_of_consec_dvd M 1 _ (p₁ + b) w rfl hlo hc₁.2.2.1 hw1
      (fun p q hup hqw hc => ?_)
    have hlt := hc.1
    have hge3 := one_occ_dist_ge_three hlt hc.2.1 hc.2.2.1
    have hnxt := consecValOcc_next_eq hc
    rcases h_pal (q + 1) (by { omega }) with h | h | h
    · omega
    · have hqb : q = p + b := by { omega }
      exact False.elim (hnb1 ⟨p, hup, by { omega }, hqb ▸ hc⟩)
    · exact hnxt ▸ h
  }
  by_cases hbad : ∃ u, p₁ + b + 1 ≤ u ∧ ∃ w ≤ p₂' + b + 1,
      IsConsecValOcc b u w ∧ (w - u = 1 ∨ w - u = b)
  · exact unitExcept_bad_b_step_false hM hb3 hb2 hb_add3 h_pal hp₁ hc₁ hcp2 h1_span hbad
  · have hp2_m : (p₂' - (p₁ + b)) % M = 0 := h1_span p₂' hp2_lo le_rfl hcp2.2.1
    have hlt2 := hcp2.1
    have hm_m : (p₂' + b + 1 - (p₁ + b + 1)) % M = 0 := chain_span_mod_zero_of_consec_dvd M b _
      (p₁ + b + 1) (p₂' + b + 1) rfl (by { omega })
      (consecValOcc_add_next_eq hc₁) (consecValOcc_add_next_eq hcp2) (fun p q hup hqw hc => by {
        have hlt := hc.1
        have hnxt := consecValOcc_next_eq hc
        rcases h_pal (q + 1) (by { omega }) with h | h | h
        · exact False.elim (hbad ⟨p, hup, q, hqw, hc, Or.inl (hnxt.symm.trans h)⟩)
        · exact False.elim (hbad ⟨p, hup, q, hqw, hc, Or.inr (hnxt.symm.trans h)⟩)
        · exact hnxt ▸ h
      })
    have heq : p₂' + b + 1 - (p₁ + b + 1) = (p₂' - (p₁ + b)) + b := by { omega }
    rw [heq, add_mod_of_left_mod hp2_m, Nat.zero_add] at hm_m
    exact hb0 hm_m
}

lemma unitExcept_one_locked {M b N_0 : ℕ} (hM : 4 ≤ M) (hb3 : 3 ≤ b)
    (hb0 : b % M ≠ 0) (hb2 : b % M ≠ 2) (hb_add3 : (b + 3) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b) :
    ∃ T_0 ≥ N_0, ∃ r_0 < M, ∀ m > T_0, vanEckNthTerm m = 1 → m % M = r_0 := by {
  classical
  rcases eventually_no_bad_consec_of_at_most_one N_0 1 (fun p q => q - p = b)
      (fun p₁ q₁ p₂ q₂ hp₁ hc₁ h1 hle hc₂ h2 => by {
        have hl1 := hc₁.1
        have hl2 := hc₂.1
        have hq1 : q₁ = p₁ + b := by { omega }
        have hq2 : q₂ = p₂ + b := by { omega }
        subst hq1 hq2
        have hex : ∃ p, p₁ + b ≤ p ∧ IsConsecValOcc 1 p (p + b) := ⟨p₂, hle, hc₂⟩
        let p₂' := Nat.find hex
        rcases Nat.find_spec hex with ⟨hp2_lo, hcp2⟩
        exact unitExcept_no_two_b_jumps hM hb3 hb0 hb2 hb_add3 h_pal hp₁ hc₁ hp2_lo hcp2
          (fun ⟨p, h1', h2', hcp⟩ => Nat.find_min hex (lt_of_lt_of_le hcp.1 h2') ⟨h1', hcp⟩)
      }) with ⟨Ta, hTa, hno1b⟩
  rcases eventually_mod_eq_of_consec_dvd M Ta 1 (by { omega }) (fun p q hp hc => by {
    have hlt := hc.1
    have hge3 := one_occ_dist_ge_three hlt hc.2.1 hc.2.2.1
    have hnxt := consecValOcc_next_eq hc
    rcases h_pal (q + 1) (by { omega }) with h | h | h
    · omega
    · exact False.elim (hno1b p q hp hc (hnxt.symm.trans h))
    · exact hnxt ▸ h
  }) with ⟨T_0, hT0, r_0, hr0_lt, hr0⟩
  exact ⟨T_0, le_trans hTa hT0, r_0, hr0_lt, hr0⟩
}

lemma unitExcept_b_trap_step {M b N_0 T_0 r_0 p q : ℕ} (hM : 4 ≤ M)
    (hb_add1 : (b + 1) % M ≠ 0) (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b)
    (hT0 : N_0 ≤ T_0) (hr0_lt : r_0 < M) (hr0 : ∀ m > T_0, vanEckNthTerm m = 1 → m % M = r_0)
    (hp : T_0 < p) (hc : IsConsecValOcc b p q) :
    ((q - p) % M = 0 ∨ ∃ m ≥ q, vanEckNthTerm m = b ∧ (m + 1) % M = r_0) ∧
      ((p + 1) % M = r_0 → (q - p) % M = 0) := by {
  have hlt := hc.1
  have hnxt := consecValOcc_next_eq hc
  refine ⟨?_, ?_⟩
  · rcases h_pal (q + 1) (by { omega }) with h1 | hb' | hdiv
    · exact Or.inr ⟨q, le_rfl, hc.2.2.1, hr0 (q + 1) (by { omega }) h1⟩
    · have hq2 := vanEck_consecutive_eq_implies_next_one q (hc.2.2.1.trans hb'.symm)
      exact Or.inr ⟨q + 1, by { omega }, hb', hr0 (q + 2) (by { omega }) hq2⟩
    · exact Or.inl (hnxt ▸ hdiv)
  · intro hp_tr
    have hr0_z : (r_0 + 0) % M = r_0 := (Nat.add_zero r_0).symm ▸ Nat.mod_eq_of_lt hr0_lt
    rcases h_pal (q + 1) (by { omega }) with h1 | hb' | hdiv
    · have hm1 := hr0 (q + 1) (by { omega }) h1
      have heq : q + 1 = (p + 1) + 1 := by { omega }
      rw [heq, add_mod_of_left_mod hp_tr] at hm1
      have h10 := mod_cancel_left (by { omega } : 1 < M) (by { omega } : 0 < M)
        (hm1.trans hr0_z.symm)
      omega
    · have hq2 := vanEck_consecutive_eq_implies_next_one q (hc.2.2.1.trans hb'.symm)
      have hm2 := hr0 (q + 2) (by { omega }) hq2
      have heq : q + 2 = (p + 1) + (b + 1) := by { omega }
      rw [heq, add_mod_of_left_mod hp_tr, ← Nat.add_mod_mod] at hm2
      have hb10 := mod_cancel_left (Nat.mod_lt (b + 1) (by { omega })) (by { omega } : 0 < M)
        (hm2.trans hr0_z.symm)
      exact False.elim (hb_add1 hb10)
    · exact hnxt ▸ hdiv
}

lemma unitExcept_b_locked {M b N_0 T_0 r_0 : ℕ} (hM : 4 ≤ M) (hb_add1 : (b + 1) % M ≠ 0)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b) (hT0 : N_0 ≤ T_0)
    (hr0_lt : r_0 < M) (hr0 : ∀ m > T_0, vanEckNthTerm m = 1 → m % M = r_0) :
    ∃ T_1 ≥ T_0, ∃ r_b < M, ∀ m > T_1, vanEckNthTerm m = b → m % M = r_b := by {
  by_cases hex : ∃ m₀ > T_0, vanEckNthTerm m₀ = b ∧ (m₀ + 1) % M = r_0
  · rcases hex with ⟨m₀, hm₀_gt, hm₀_b, hm₀_tr⟩
    have hall : ∀ m ≥ m₀, vanEckNthTerm m = b → (m + 1) % M = r_0 := by {
      intro m
      refine Nat.strong_induction_on m (fun m ih hm_ge hm_b => ?_)
      rcases eq_or_lt_of_le hm_ge with rfl | hgt
      · exact hm₀_tr
      · rcases prev_consecValOcc_of_gt hgt hm₀_b hm_b with ⟨p, hp_ge, hc⟩
        have hlt_pm := hc.1
        have hp_tr := ih p hlt_pm hp_ge hc.2.1
        have hdiv := (unitExcept_b_trap_step hM hb_add1 h_pal hT0 hr0_lt hr0
          (by { omega }) hc).2 hp_tr
        have hm_eq : m + 1 = (p + 1) + (m - p) := by { omega }
        rw [hm_eq, add_mod_of_right_mod hdiv, Nat.add_zero]
        exact hp_tr
    }
    refine ⟨m₀, by { omega }, m₀ % M, Nat.mod_lt m₀ (by { omega }), fun m hm hb' => ?_⟩
    exact mod_eq_of_succ_mod_eq (by { omega }) ((hall m (by { omega }) hb').trans hm₀_tr.symm)
  · refine eventually_mod_eq_of_consec_dvd M T_0 b (by { omega }) (fun p q hp hc => ?_)
    have hlt := hc.1
    rcases (unitExcept_b_trap_step hM hb_add1 h_pal hT0 hr0_lt hr0 hp hc).1 with
      hdiv | ⟨m, hm_ge, hb', hm_tr⟩
    · exact hdiv
    · exact False.elim (hex ⟨m, by { omega }, hb', hm_tr⟩)
}

/-- **Unconditional Unit-Adjoined Two-Exception Exclusion (`{0, 1, b} ∪ Mℕ`, `M ≥ 4`)**:
refutes `TwoExceptModSet M 1 b` whenever `b % M ≠ 2` and `b % M = 0 ∨ b = 1 ∨
(b % M ≠ 1 ∧ (b + 1) % M ≠ 0 ∧ (b + 3) % M ≠ 0)`. -/
theorem vanEck_not_eventually_unitTwoExceptMod (M b : ℕ) (hM : 4 ≤ M) (hb2 : b % M ≠ 2)
    (h_cond : b % M = 0 ∨ b = 1 ∨ (b % M ≠ 1 ∧ (b + 1) % M ≠ 0 ∧ (b + 3) % M ≠ 0)) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ TwoExceptModSet M 1 b) := by {
  rintro ⟨N_0, h_pal⟩
  have h1_mod2 : 1 % M ≠ 2 := (Nat.mod_eq_of_lt (by { omega } : 1 < M)).symm ▸ (by { decide })
  by_cases hdeg : b % M = 0 ∨ b = 1
  · rcases hdeg with hb0 | rfl
    · exact vanEck_not_eventually_singleExceptMod M 1 (by { omega }) h1_mod2 ⟨N_0, fun m hm => by {
        rcases h_pal m hm with h | rfl | h
        · exact Or.inl h
        · exact Or.inr hb0
        · exact Or.inr h
      }⟩
    · exact vanEck_not_eventually_singleExceptMod M 1 (by { omega }) h1_mod2 ⟨N_0, fun m hm => by {
        rcases h_pal m hm with h | h | h
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      }⟩
  · push Not at hdeg
    rcases hdeg with ⟨hb0, hb_ne1⟩
    rcases h_cond with h0 | h1 | ⟨hb_mod1, hb_add1, hb_add3⟩
    · exact hb0 h0
    · exact hb_ne1 h1
    · have hb3 : 3 ≤ b := by {
        have hne0 : b ≠ 0 := fun h => hb0 (h ▸ Nat.zero_mod M)
        have hne2 : b ≠ 2 := fun h => hb2 (h ▸ Nat.mod_eq_of_lt (by { omega }))
        omega
      }
      rcases unitExcept_one_locked hM hb3 hb0 hb2 hb_add3 h_pal with ⟨T_0, hT0, r_0, hr0_lt, hr0⟩
      rcases unitExcept_b_locked hM hb_add1 h_pal hT0 hr0_lt hr0 with ⟨T_1, hT1, r_b, hrb_lt, hrb⟩
      have h10 : 1 % M ≠ 0 := (Nat.mod_eq_of_lt (by { omega } : 1 < M)).symm ▸ (by { decide })
      have h1b_2 : (1 + b) % M ≠ 2 := by {
        intro heq
        have h1 : (1 + b % M) % M = (1 + 1) % M := by {
          rw [Nat.add_mod_mod, heq]
          exact (Nat.mod_eq_of_lt (by { omega } : 1 + 1 < M)).symm
        }
        exact hb_mod1 (mod_cancel_left (Nat.mod_lt b (by { omega })) (by { omega }) h1)
      }
      exact vanEck_not_eventually_twoExceptMod_of_locked M 1 b N_0 T_1 r_0 r_b (by { omega })
        (by { omega }) h10 hb0 (Nat.add_comm 1 b ▸ hb_add1) h1_mod2 hb2 h1b_2 h_pal
        (by { omega }) hr0_lt hrb_lt (fun m hm => hr0 m (by { omega })) hrb
}

/-- **Two-Adjoined `{0, 1, 2, b} ∪ Mℕ` Exclusion Dichotomy**: staying inside
`{x | x = 2 ∨ x ∈ TwoExceptModSet M 1 b}` unconditionally forces `InfiniteTwos`. -/
theorem two_union_unitTwoExceptMod_forces_infinite_twos (M b N_0 : ℕ) (hM : 4 ≤ M)
    (hb2 : b % M ≠ 2)
    (h_cond : b % M = 0 ∨ b = 1 ∨ (b % M ≠ 1 ∧ (b + 1) % M ≠ 0 ∧ (b + 3) % M ≠ 0))
    (h_pal : ∀ m > N_0, vanEckNthTerm m = 2 ∨ vanEckNthTerm m ∈ TwoExceptModSet M 1 b) :
    InfiniteTwos := by {
  by_contra hfin
  unfold InfiniteTwos at hfin
  push Not at hfin
  rcases hfin with ⟨N_2, hno2⟩
  exact vanEck_not_eventually_unitTwoExceptMod M b hM hb2 h_cond ⟨max N_0 N_2, fun m hm =>
    (h_pal m (by { omega })).resolve_left (hno2 m (by { omega }))⟩
}

/-- **`{x | x ≤ 3 ∨ x % M = 0}` (`M ≥ 5, M ≠ 6`) Unconditionally Forces `InfiniteTwos`**. -/
theorem modLeThreeSet_forces_infinite_twos (M N_0 : ℕ) (hM : 5 ≤ M) (hne6 : M ≠ 6)
    (h_pal : ∀ m > N_0, vanEckNthTerm m ≤ 3 ∨ vanEckNthTerm m % M = 0) : InfiniteTwos := by {
  have h3_mod : 3 % M = 3 := Nat.mod_eq_of_lt (by { omega })
  have h4_mod : (3 + 1) % M = 4 := Nat.mod_eq_of_lt (by { omega })
  have h6_ne0 : (3 + 3) % M ≠ 0 := by {
    by_cases hlt : 6 < M
    · rw [(by { decide } : 3 + 3 = 6), Nat.mod_eq_of_lt hlt]
      decide
    · have hm5 : M = 5 := by { omega }
      subst hm5
      decide
  }
  refine two_union_unitTwoExceptMod_forces_infinite_twos M 3 N_0 (by { omega })
    (h3_mod.symm ▸ (by { decide }))
    (Or.inr (Or.inr ⟨h3_mod.symm ▸ (by { decide }), h4_mod.symm ▸ (by { decide }), h6_ne0⟩))
    (fun m hm => ?_)
  rcases h_pal m hm with hle | hdiv
  · rcases (by { omega } : vanEckNthTerm m = 0 ∨ vanEckNthTerm m = 1 ∨
        vanEckNthTerm m = 2 ∨ vanEckNthTerm m = 3) with h0 | h1 | h2 | h3
    · exact Or.inr (Or.inr (Or.inr (h0 ▸ Nat.zero_mod M)))
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr hdiv))
}

end R05Sub02
