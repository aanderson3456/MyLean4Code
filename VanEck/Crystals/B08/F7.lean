/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT. Crystal B08/F7 (`[D3]` Hub). -/
import Crystals.B08.F3
import Crystals.B08.F4
import Crystals.B08.F5
open R08Sub07 R10Sub02

/-- Unified `[D3]` rigidity (`1 ≤ P ≤ 14`) fusing `F3` & `F4`, plus `15 ≤ P` non-const floor. -/
theorem b08_f7_periodic_le_14_const_one (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hper : ∀ t, f (k + t) = f (k + P + t)) :
    (P ≤ 14 → ∀ t, f (k + t) = 1) ∧ ((∃ t, f (k + t) ≠ 1) → 15 ≤ P) ∧
      (¬ (f k = 1 ∧ f (k + 1) = 1) → 15 ≤ P) := by {
  have hle14 : P ≤ 14 → ∀ t, f (k + t) = 1 := fun hP14 => (Nat.eq_or_lt_of_le hP14).elim
    (fun h14 => b08_f4_periodic_14_const_one f M_0 k hrec hk (h14 ▸ hper))
    (fun hlt => b08_f3_periodic_le_13_const_one f M_0 k P hrec hk hP1 (Nat.le_of_lt_succ hlt) hper)
  exact ⟨hle14, fun ⟨t, ht⟩ => Nat.lt_of_not_ge fun hle => ht (hle14 hle t),
    fun h11 => Nat.lt_of_not_ge fun hle => h11 ⟨Nat.add_zero k ▸ hle14 hle 0, hle14 hle 1⟩⟩ }

/-- `2 * mult(P) = P` (`2 ≤ P`) collapses `repeatedSymbols` to `{P}` and gives singleton sum `P`. -/
lemma b08_f7_periodic_singleton_sum_eq (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (hper : ∀ t, f (k + t) = f (k + P + t))
    (heq : 2 * periodMult f k P P = P) : ∑ v ∈ singletonSymbols f k P, v = P := by {
  have hP1 := Nat.le_trans (Nat.le_succ 1) hP
  have hb := (b08_f5_periodic_tail_zero_records f M_0 k P hrec hk hP hper).2.2
  have hu1 : 1 ≤ periodMult f k P P := Nat.pos_of_ne_zero fun h0 => Nat.not_le_of_lt
    (Nat.zero_lt_succ 1) ((Nat.mul_zero 2 ▸ (h0 ▸ heq)) ▸ hP)
  have hpart := periodAlphabet_partition_and_sum_mult f k P
  have hsing := (isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P hrec hk hP1 hper).1
  have hPr : P ∈ repeatedSymbols f k P := Finset.mem_filter.mpr ⟨(hpart.1 P).mpr hu1,
    Nat.lt_of_le_of_ne hu1 hb.2.2.2.symm⟩
  have hE0 : (repeatedSymbols f k P).erase P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left (a := P + 2) ((congrArg (· + 2 + 2 * _)
      heq.symm).trans_le (((by { ring } : 2 * periodMult f k P P + 2 + 2 * ((repeatedSymbols f k
        P).erase P).card = 2 * (periodMult f k P P + (((repeatedSymbols f k P).erase P).card +
        1))).trans (congrArg (2 * ·) (by { rw [← hsing, Finset.card_erase_add_one hPr,
        ← hpart.2.2.2.1] }))).trans_le ((Nat.add_zero (P + 2)).symm ▸ hb.1))))
      (Nat.zero_lt_succ 1)))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range P) (t := periodAlphabet f k P)
    (g := fun i => f (k + i)) (fun i hi => Finset.mem_image_of_mem _ hi) (fun i => f (k + i))
  rw [isVanEckFrom_periodic_sum_eq_card_mul_period f M_0 k P hrec hk hP1 hper, Finset.sum_congr rfl
    fun v _ => (Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2).trans
      ((Finset.sum_const v).trans (smul_eq_mul _ v))] at hfib
  change ∑ v ∈ _, periodMult f k P v * v = (periodAlphabet f k P).card * P at hfib
  rw [hpart.2.2.2.1, hpart.2.1, Finset.sum_union hpart.2.2.1, Finset.sum_congr (s₁ :=
    singletonSymbols f k P) rfl (fun v hv => (congrArg (· * v) (Finset.mem_filter.mp hv).2).trans
    (one_mul v)), ← Finset.add_sum_erase _ _ hPr, hE0, Finset.sum_empty, add_zero, hsing, ←
    Finset.card_erase_add_one hPr, hE0, Finset.card_empty, Nat.zero_add, Nat.add_mul, one_mul,
    Nat.add_comm (periodMult f k P P * P) P] at hfib
  exact Nat.add_right_cancel hfib }

/-- Strict half-period multiplicity cap `2 * mult(P) < P` for every periodic tail (`2 ≤ P`). -/
theorem b08_f7_periodic_mult_period_strict_half (f : ℕ → ℕ) (M_0 k P : ℕ)
    (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (hper : ∀ t, f (k + t) = f (k + P + t)) : 2 * periodMult f k P P < P := by {
  have hP1 := Nat.le_trans (Nat.le_succ 1) hP
  rcases le_or_gt P 14 with h14 | h15
  · have h0 : periodMult f k P P = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun i _ h => Nat.ne_of_lt hP (((b08_f7_periodic_le_14_const_one f M_0 k P hrec hk hP1 hper).1
        h14 i).symm.trans h))
    exact h0 ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hP
  · refine (Nat.lt_or_eq_of_le (b08_f5_periodic_tail_zero_records f M_0 k P hrec hk hP
      hper).2.2.2.2.1).elim id fun heq => False.elim ?_
    let S1 := singletonSymbols f k P
    have hlt4 : (S1.filter (· < 4)).card ≤ 3 := (Finset.card_le_card fun v hv =>
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      Finset.mem_Ico.mpr ⟨hi ▸ (isVanEckFrom_periodic_pos_and_le f M_0 k P hrec hk hP1 hper i).1,
        (Finset.mem_filter.mp hv).2⟩).trans_eq (Nat.card_Ico 1 4)
    have hge4 : 4 * (S1.filter (fun v => ¬ v < 4)).card ≤ ∑ v ∈ S1, v := (((Nat.mul_comm 4 _).trans
      (smul_eq_mul _ 4).symm).trans (Finset.sum_const 4).symm).trans_le ((Finset.sum_le_sum (s :=
      S1.filter (fun v => ¬ v < 4)) (f := fun _ => 4) (g := id) fun v hv => Nat.le_of_not_lt
      (Finset.mem_filter.mp hv).2).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
    exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) (Nat.le_of_add_le_add_left
      (a := 2 * periodMult f k P P) ((((by { ring } : 2 * _ + 16 = 2 * _ + 2 * 8) ▸
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.lt_of_not_ge fun h7 => Nat.not_le_of_lt h15
      (heq ▸ Nat.mul_le_mul_left 2 h7))) _).trans_eq (by { ring })).trans_eq (congrArg (4 * ·)
      ((isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P hrec hk hP1 hper).1.symm.trans
      (Finset.card_filter_add_card_filter_not (s := S1) (· < 4)).symm))).trans (((Nat.mul_add 4 _ _
      ).trans_le (Nat.add_le_add (Nat.mul_le_mul_left 4 hlt4) hge4)).trans_eq ((congrArg (12 + ·)
      ((b08_f7_periodic_singleton_sum_eq f M_0 k P hrec hk hP hper heq).trans heq.symm)).trans
      (Nat.add_comm 12 _))))) }

/-- **Periodic vs. `PostCutTwoFree` `4 / 15` Record-Jump Dichotomy** (`F3` × `F4` × `F5`). -/
theorem b08_f7_periodic_vs_twoFree_record_dichotomy :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 2 ≤ P → (∀ t, f (k + t) = f (k + P + t)) →
      (∀ m, k + P ≤ m → ¬ IsStrictRecordAt f m) ∧ (∀ a L, k + P ≤ a → strictRecordIdx f a (a + L) =
        ∅ ∧ ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt f m)).card = L) ∧
      ((∃ t, f (k + t) ≠ 1) → 15 ≤ P)) ∧
    (∀ g M_0 A a L, PostCutTwoFree g M_0 A → A ≤ a → (∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) →
      (∀ k P, M_0 ≤ k → 1 ≤ P → P ≤ 14 → ¬ ∀ t, g (k + t) = g (k + P + t)) ∧ 15 * (strictRecordIdx
        g a (a + L)).card ≤ 4 * L + 20 ∧ 11 * L ≤ 15 * ((Finset.Ico a (a + L)).filter
        (fun m => ¬ IsStrictRecordAt g m)).card + 20 ∧ 3 * ((strictRecordIdx g a (a + L)).card +
        ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) ≤ L + 8 ∧
      31 * L ≤ 15 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 100) := by {
  refine ⟨fun f M_0 k P h1 h2 h3 h4 => (fun h5 => ⟨h5.1, h5.2.1, (b08_f7_periodic_le_14_const_one f
      M_0 k P h1 h2 (Nat.le_trans (Nat.le_succ 1) h3) h4).2.1⟩) (b08_f5_periodic_tail_zero_records
      f M_0 k P h1 h2 h3 h4), fun g M_0 A a L hT ha hp =>
    let hnr := b08_f5_nonRecord_eleven_fifteenths g M_0 a L hT.rec_from (Nat.le_trans (Nat.le_trans
      (Nat.le_add_right M_0 2) hT.cut_le) ha) (fun j hj _ => hT.no_two j (Nat.le_trans ha hj)) hp
    ⟨fun k P hk hP1 hP14 hper =>
      let h1 n (h : k ≤ n) := Nat.add_sub_of_le h ▸ (b08_f7_periodic_le_14_const_one g M_0 k P
        hT.rec_from hk hP1 hper).1 hP14 (n - k)
      b08_f4_postCutTwoFree_no_periodic_14.1 g M_0 A (max A k) hT (Nat.le_max_left A k) fun t =>
        (h1 _ (Nat.le_trans (Nat.le_max_right A k) (Nat.le_add_right _ t))).trans (h1 _
        (Nat.le_trans (Nat.le_max_right A k) (Nat.le_trans (Nat.le_add_right _ 14) (Nat.le_add_right
        _ t)))).symm, Nat.le_of_add_le_add_right (b := 15 * ((Finset.Ico a (a + L)).filter (fun m =>
      ¬ IsStrictRecordAt g m)).card) (((Nat.mul_add 15 _ _).symm.trans (congrArg (15 * ·)
      (b08_f5_strictRecord_add_nonRecord_card g a L))).trans_le (((by { ring } : 15 * L = 4 * L +
      11 * L).trans_le (Nat.add_le_add_left hnr (4 * L))).trans_eq (by { ring }))), hnr,
      b08_f5_records_plus_ones_third_cap hT a L ha hp, (b08_f5_postCut_record_stutter_gap_bundle
      hT a L ha hp).2.2.2⟩⟩ }

/-- Transparent `[D3]` goal: every `P`-periodic tail (`1 ≤ P`) of `IsVanEckFrom` is `const 1`. -/
abbrev b08_f7_D3_Goal : Prop := ∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P →
  (∀ t, f (k + t) = f (k + P + t)) → ∀ t, f (k + t) = 1

/-- Transparent `[D3]` reduced-tail predicate above period floor `Q`. -/
abbrev b08_f7_NonConstTailFrom (Q : ℕ) : Prop := ∃ f M_0 k P, IsVanEckFrom f M_0 ∧ M_0 ≤ k ∧
  Q ≤ P ∧ (∀ t, f (k + t) = f (k + P + t)) ∧ 3 ≤ (periodAlphabet f k P).card ∧
  2 * (periodAlphabet f k P).card ≤ P + 2 ∧ 2 * periodMult f k P P < P

/-- **`[D3]` Reduction Hub (`15 ≤ P` & `P = 15 → 16 ≤ P` Upgrade Hook)** for Layer 4 `F8`. -/
theorem b08_f7_round2_D3_reduction_hub :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → (∀ t, f (k + t) = f (k + P + t)) →
      (∃ t, f (k + t) ≠ 1) → 15 ≤ P ∧ 3 ≤ (periodAlphabet f k P).card ∧ 2 * (periodAlphabet f k
      P).card ≤ P + 2 ∧ 2 * periodMult f k P P < P ∧ periodMult f k P P ≠ 1) ∧
    (¬ b08_f7_NonConstTailFrom 15 ↔ b08_f7_D3_Goal) ∧ ((∀ f M_0 k, IsVanEckFrom f M_0 → M_0 ≤ k →
      (∀ t, f (k + t) = f (k + 15 + t)) → ∀ t, f (k + t) = 1) → (∀ f M_0 k P, IsVanEckFrom f M_0 →
      M_0 ≤ k → 1 ≤ P → (∀ t, f (k + t) = f (k + P + t)) → (∃ t, f (k + t) ≠ 1) → 16 ≤ P) ∧
      (¬ b08_f7_NonConstTailFrom 16 ↔ b08_f7_D3_Goal)) := by {
  let h15f f M_0 k P h1 h2 h3 h4 := (b08_f7_periodic_le_14_const_one f M_0 k P h1 h2 h3 h4).2.1
  let ha Q (hQ2 : 2 ≤ Q) (hQ : ∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → (∀ t, f (k + t)
      = f (k + P + t)) → (∃ t, f (k + t) ≠ 1) → Q ≤ P) f M_0 k P h1 h2 h3 h4 hnc :=
    let hPQ := hQ f M_0 k P h1 h2 h3 h4 hnc
    let hP2 := Nat.le_trans hQ2 hPQ
    let hc := isVanEckFrom_periodic_nonconst_half_period_cap f M_0 k P h1 h2 hP2 h4 hnc
    And.intro hPQ (And.intro hc.1 (And.intro hc.2.1 (And.intro
      (b08_f7_periodic_mult_period_strict_half f M_0 k P h1 h2 hP2 h4) hc.2.2.2.2.2)))
  let hiff Q (hQ2 : 2 ≤ Q) hQ : ¬ b08_f7_NonConstTailFrom Q ↔ b08_f7_D3_Goal :=
    ⟨fun hno f M_0 k P h1 h2 h3 h4 t => Classical.byContradiction fun ht =>
      let h := ha Q hQ2 hQ f M_0 k P h1 h2 h3 h4 ⟨t, ht⟩
      hno ⟨f, M_0, k, P, h1, h2, h.1, h4, h.2.1, h.2.2.1, h.2.2.2.1⟩,
     fun hD3 ⟨f, M_0, k, P, h1, h2, hPQ, h4, h3, _, _⟩ => Nat.not_lt_of_ge (Finset.card_singleton 1
      ▸ Finset.card_le_card (s := periodAlphabet f k P) (t := {1}) fun v hv =>
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hv
        Finset.mem_singleton.mpr (hi.symm.trans (hD3 f M_0 k P h1 h2
          (Nat.le_trans (Nat.le_of_succ_le hQ2) hPQ) h4 i)))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h3)⟩
  exact ⟨ha 15 (Nat.le_add_left 2 13) h15f, hiff 15 (Nat.le_add_left 2 13) h15f, fun h15 =>
    let h16f f M_0 k P h1 h2 h3 h4 := fun ⟨t, ht⟩ => (Nat.eq_or_lt_of_le (h15f f M_0 k P h1 h2 h3 h4
      ⟨t, ht⟩)).elim (fun e => False.elim (ht (h15 f M_0 k h1 h2 (e ▸ h4) t))) id
    ⟨h16f, hiff 16 (Nat.le_add_left 2 14) h16f⟩⟩ }
