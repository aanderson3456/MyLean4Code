/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B02 / Apex Crown F8: Search-Free Purely Algebraic Periodic Rigidity (`1 ≤ P ≤ 7`). -/
import Crystals.B02.F6
import Crystals.B02.F7
open R10Sub02 Finset

/-- **All-`P` Non-Constant Floor (`8 ≤ P`) & Energy Crown** (`1 ≤ P`, purely algebraic). -/
theorem b02_f8_nonconst_period_ge_eight_and_energy (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (h_nonconst : ∃ t, f (k + t) ≠ 1) :
    let S := periodAlphabet f k P
    let m := periodMult f k P
    8 ≤ P ∧ 3 ≤ S.card ∧ S.min' hS < S.card ∧ S.card < S.max' hS ∧
      ∑ v ∈ S, v * m v = S.card * P ∧ P + 1 ≤ m (S.max' hS) * S.max' hS ∧ 2 * m P < P := by {
  have h7 := b02_f7_nonconst_period_ge_seven_and_energy f M_0 k P h_rec hk hP h_per hS h_nonconst
  exact ⟨(eq_or_lt_of_le h7.1).elim (fun h => let ⟨t, ht⟩ := h_nonconst
    False.elim (ht (b02_f6_algebraic_period_le_seven_const_one f M_0 k h_rec hk P hP h.ge
      h_per t))) id, h7.2⟩ }

/-- **Three-Symbol Period-`8` Anatomy** (`|S| = 3`, `1 ≤ P`): `8 ≤ P`, `min S ≤ 2`, oversat. -/
theorem b02_f8_card_three_period_ge_eight_anatomy (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hS : (periodAlphabet f k P).Nonempty)
    (hcard3 : (periodAlphabet f k P).card = 3) :
    let S := periodAlphabet f k P
    let m := periodMult f k P
    8 ≤ P ∧ P ∉ S ∧ singletonSymbols f k P = ∅ ∧ (∀ v ∈ S, 2 ≤ m v) ∧ S.min' hS ≤ 2 ∧
      4 ≤ S.max' hS ∧ S.max' hS ≤ P - 1 ∧ ∑ v ∈ S, v * m v = 3 * P ∧
      P + 1 ≤ m (S.max' hS) * S.max' hS := by {
  have h_nc : ∃ t, f (k + t) ≠ 1 := by_contra fun h => Nat.not_succ_le_self 1
    (Nat.le_trans ((Nat.le_succ 2).trans hcard3.symm.le) ((card_le_card (t := {1}) fun v hv =>
      let ⟨i, _, hi⟩ := mem_image.mp hv
      mem_singleton.mpr (hi ▸ by_contra fun h1 => h ⟨i, h1⟩)).trans (card_singleton 1).le))
  have h8 := b02_f8_nonconst_period_ge_eight_and_energy f M_0 k P h_rec hk hP h_per hS h_nc
  have h3 := b02_f7_card_three_all_period_anatomy f M_0 k P h_rec hk
    (Nat.le_trans (Nat.le_add_left 2 6) h8.1) h_per hS hcard3
  exact ⟨h8.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h8.2.2.1 hcard3),
    h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2, h8.2.2.2.2.2.1⟩ }

/-- **Period-Membership Spectral Crown** (`P ∈ S`, `2 ≤ P`): `8 ≤ P`, `4 ≤ |S|`, energy split. -/
theorem b02_f8_period_in_S_ge_eight_and_energy (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hP_mem : P ∈ periodAlphabet f k P) :
    let m := periodMult f k P
    let R := (repeatedSymbols f k P).erase P
    8 ≤ P ∧ 4 ≤ (periodAlphabet f k P).card ∧ R.Nonempty ∧ 2 ≤ m P ∧ 2 * m P < P ∧
      m P * P + ∑ v ∈ R, v * m v + ∑ s ∈ singletonSymbols f k P, s =
        (periodAlphabet f k P).card * P := by {
  rcases mem_image.mp hP_mem with ⟨i, _, hi⟩
  have h8 := b02_f8_nonconst_period_ge_eight_and_energy f M_0 k P h_rec hk (Nat.le_of_succ_le hP)
    h_per ⟨P, hP_mem⟩ ⟨i, fun h1 => Nat.not_succ_le_self 1 (Nat.le_trans hP (hi.symm.trans h1).le)⟩
  have hf4 := b02_f4_period_in_S_forces_extra_repeated f M_0 k P h_rec hk hP h_per hP_mem
  have hmP2 : 2 ≤ periodMult f k P P :=
    (isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP h_per).2.2.1 hP_mem
  exact ⟨h8.1, hf4.2.1, hf4.1, hmP2, h8.2.2.2.2.2.2, (b02_f7_weighted_sum_partition f k P
    (mem_filter.mpr ⟨hP_mem, hmP2⟩)).symm.trans h8.2.2.2.2.1⟩ }

/-- **Extremal `2 * |S| = P + 2` Crown** (`1 ≤ P`): `8 ≤ P` even, `5 ≤ |S|`, full energy split. -/
theorem b02_f8_extremal_half_plus_two_crown (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (hext : 2 * (periodAlphabet f k P).card = P + 2) :
    let m := periodMult f k P
    let R := (repeatedSymbols f k P).erase P
    P % 2 = 0 ∧ 8 ≤ P ∧ 5 ≤ (periodAlphabet f k P).card ∧ P ∈ periodAlphabet f k P ∧
      2 ≤ m P ∧ 2 * m P < P ∧ m P + R.card = P / 2 ∧ (∀ v ∈ R, m v = 2) ∧
      m P * P + 2 * ∑ v ∈ R, v + ∑ s ∈ singletonSymbols f k P, s = (P / 2 + 1) * P := by {
  have h_nc : ∃ t, f (k + t) ≠ 1 := by_contra fun h => Nat.not_succ_le_zero 0 (Nat.le_trans hP
    (Nat.le_of_add_le_add_right (hext ▸ Nat.mul_le_mul_left 2 ((card_le_card (t := {1})
      fun v hv => let ⟨i, _, hi⟩ := mem_image.mp hv
        mem_singleton.mpr (hi ▸ by_contra fun h1 => h ⟨i, h1⟩)).trans
      (card_singleton 1).le) : P + 2 ≤ 0 + 2)))
  have h8 : 8 ≤ P := Nat.lt_of_not_ge fun hle7 => let ⟨t, ht⟩ := h_nc
    ht (b02_f6_algebraic_period_le_seven_const_one f M_0 k h_rec hk P hP hle7 h_per t)
  have hf7 := b02_f7_extremal_half_plus_two_anatomy f M_0 k P h_rec hk
    (Nat.le_trans (Nat.le_add_left 2 6) h8) h_per hext
  have hcard5 : 5 ≤ (periodAlphabet f k P).card := Nat.le_of_mul_le_mul_left (hext.symm ▸
    Nat.add_le_add_right h8 2 : 2 * 5 ≤ 2 * (periodAlphabet f k P).card) (Nat.succ_pos 1)
  have hcard_eq : (periodAlphabet f k P).card = P / 2 + 1 := Nat.eq_of_mul_eq_mul_left
    (Nat.succ_pos 1) (hext.trans ((congrArg (· + 2) (Nat.mul_div_cancel'
      (Nat.dvd_of_mod_eq_zero hf7.1)).symm).trans (Nat.mul_succ 2 (P / 2)).symm))
  have hsum := (periodAlphabet_partition_and_sum_mult f k P).2.2.2.1.symm.trans hcard_eq
  have hP_rep : P ∈ repeatedSymbols f k P := mem_filter.mpr ⟨hf7.2.2.1, hf7.2.2.2.1⟩
  rw [(isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P h_rec hk hP h_per).1,
    ← card_erase_add_one hP_rep, ← Nat.add_assoc] at hsum
  exact ⟨hf7.1, h8, hcard5, hf7.2.2.1, hf7.2.2.2.1, hf7.2.2.2.2.1, Nat.add_right_cancel hsum,
    hf7.2.2.2.2.2.1, hf7.2.2.2.2.2.2⟩ }

/-- **`(1, 1)`-Free Algebraic Rigidity**: no `1 ≤ P ≤ 7` period, and `1 ≤ P` forces `8 ≤ P`. -/
theorem b02_f8_no_consec_ones_periodic_rigidity (f : ℕ → ℕ) (M_0 k : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (h_no11 : ¬ (f k = 1 ∧ f (k + 1) = 1)) :
    (∀ P, 1 ≤ P → P ≤ 7 → ¬ ∀ t, f (k + t) = f (k + P + t)) ∧
      ∀ P, 1 ≤ P → (∀ t, f (k + t) = f (k + P + t)) →
        let S := periodAlphabet f k P
        let m := periodMult f k P
        ∃ hS : S.Nonempty, 8 ≤ P ∧ 3 ≤ S.card ∧ S.min' hS < S.card ∧ S.card < S.max' hS ∧
          ∑ v ∈ S, v * m v = S.card * P ∧ P + 1 ≤ m (S.max' hS) * S.max' hS ∧ 2 * m P < P := by {
  have h_nc : ∃ t, f (k + t) ≠ 1 := by_contra fun h => h_no11 ⟨Nat.add_zero k ▸
    by_contra fun h0 => h ⟨0, h0⟩, by_contra fun h1 => h ⟨1, h1⟩⟩
  exact ⟨fun P hP1 hP7 h_per =>
      let hc := b02_f6_algebraic_period_le_seven_const_one f M_0 k h_rec hk P hP1 hP7 h_per
      h_no11 ⟨Nat.add_zero k ▸ hc 0, hc 1⟩,
    fun P hP h_per => ⟨⟨f (k + 0), mem_image_of_mem _ (mem_range.mpr hP)⟩,
      b02_f8_nonconst_period_ge_eight_and_energy f M_0 k P h_rec hk hP h_per _ h_nc⟩⟩ }

/-- **Search-Free Non-Periodicity of `vanEckNthTerm` (`1 ≤ P ≤ 7`)**. -/
theorem b02_f8_vanEck_not_eventually_periodic_le_seven (k P : ℕ) (hP1 : 1 ≤ P) (hP7 : P ≤ 7) :
    ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t) := by {
  exact (b02_f8_no_consec_ones_periodic_rigidity vanEckNthTerm 0 k
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k) (vanEck_no_consecutive_ones k)).1 P hP1 hP7 }

/-- **Branch 2 Apex Crown — 100% Search-Free Purely Algebraic Periodic Rigidity**. -/
theorem b02_f8_crown_algebraic_periodic_rigidity :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → (∀ t, f (k + t) = f (k + P + t)) →
      let S := periodAlphabet f k P
      let m := periodMult f k P
      let R := (repeatedSymbols f k P).erase P
      (P ≤ 7 → ∀ t, f (k + t) = 1) ∧
      (∀ hS : S.Nonempty, (∃ t, f (k + t) ≠ 1) → 8 ≤ P ∧ 3 ≤ S.card ∧ S.min' hS < S.card ∧
        S.card < S.max' hS ∧ ∑ v ∈ S, v * m v = S.card * P ∧
        P + 1 ≤ m (S.max' hS) * S.max' hS ∧ 2 * m P < P) ∧
      (∀ hS : S.Nonempty, S.card = 3 → 8 ≤ P ∧ P ∉ S ∧ singletonSymbols f k P = ∅ ∧
        (∀ v ∈ S, 2 ≤ m v) ∧ S.min' hS ≤ 2 ∧ 4 ≤ S.max' hS ∧ S.max' hS ≤ P - 1 ∧
        ∑ v ∈ S, v * m v = 3 * P ∧ P + 1 ≤ m (S.max' hS) * S.max' hS) ∧
      (2 ≤ P → P ∈ S → 8 ≤ P ∧ 4 ≤ S.card ∧ R.Nonempty ∧ 2 ≤ m P ∧ 2 * m P < P ∧
        m P * P + ∑ v ∈ R, v * m v + ∑ s ∈ singletonSymbols f k P, s = S.card * P) ∧
      (2 * S.card = P + 2 → P % 2 = 0 ∧ 8 ≤ P ∧ 5 ≤ S.card ∧ P ∈ S ∧ 2 ≤ m P ∧ 2 * m P < P ∧
        m P + R.card = P / 2 ∧ (∀ v ∈ R, m v = 2) ∧
        m P * P + 2 * ∑ v ∈ R, v + ∑ s ∈ singletonSymbols f k P, s = (P / 2 + 1) * P) ∧
      (¬ (f k = 1 ∧ f (k + 1) = 1) → 8 ≤ P)) ∧
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 7 →
      ¬ (f k = 1 ∧ f (k + 1) = 1) → ¬ ∀ t, f (k + t) = f (k + P + t)) ∧
    (∀ k P, 1 ≤ P → P ≤ 7 → ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) := by {
  refine ⟨fun f M_0 k P h_rec hk hP h_per =>
    ⟨fun hP7 => b02_f6_algebraic_period_le_seven_const_one f M_0 k h_rec hk P hP hP7 h_per,
      b02_f8_nonconst_period_ge_eight_and_energy f M_0 k P h_rec hk hP h_per,
      b02_f8_card_three_period_ge_eight_anatomy f M_0 k P h_rec hk hP h_per,
      fun hP2 => b02_f8_period_in_S_ge_eight_and_energy f M_0 k P h_rec hk hP2 h_per,
      b02_f8_extremal_half_plus_two_crown f M_0 k P h_rec hk hP h_per,
      fun h11 => ((b02_f8_no_consec_ones_periodic_rigidity f M_0 k h_rec hk h11).2 P hP h_per).elim
        fun _ h => h.1⟩,
    fun f M_0 k P h_rec hk hP1 hP7 h11 =>
      (b02_f8_no_consec_ones_periodic_rigidity f M_0 k h_rec hk h11).1 P hP1 hP7,
    b02_f8_vanEck_not_eventually_periodic_le_seven⟩ }
