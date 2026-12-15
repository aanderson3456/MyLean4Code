/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT. Crystal B08/F8 (Apex Crown). -/
import Crystals.B08.F6
import Crystals.B08.F7
open R08Sub07 R10Sub02

/-- Exact `q`-period tiling count for symbol `v` along any `P`-periodic tail. -/
lemma b08_f8_periodic_filter_mul_card (g : ℕ → ℕ) (k P r q v : ℕ)
    (hper : ∀ t, g (k + t) = g (k + P + t)) :
    ((Finset.Ico (k + r * P) (k + r * P + q * P)).filter (fun n => g n = v)).card =
      q * periodMult g k P v := by {
  induction q with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
  | succ q ih =>
    set b := k + r * P
    have hsh : ∀ t, g (b + q * P + t) = g (k + t) := fun t => (congrArg g (congrArg (· + t)
      ((Nat.add_assoc k (r * P) (q * P)).trans (congrArg (k + ·) (Nat.add_mul r q P).symm)))).trans
      (isVanEckFrom_periodic_shift_mul g k P hper (r + q) t).symm
    have hblk : ((Finset.Ico (b + q * P) (b + q * P + P)).filter (fun n => g n = v)).card =
        periodMult g k P v := (Finset.card_bij (fun i _ => b + q * P + i) (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ i, Nat.add_lt_add_left
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) _⟩, (hsh i).trans (Finset.mem_filter.mp
        hi).2⟩) (fun _ _ _ _ h => Nat.add_left_cancel h) (fun n hn => (fun ⟨hlo, hhi⟩ =>
      ⟨n - (b + q * P), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt_left_of_lt_add hlo
        hhi), ((hsh _).symm.trans (congrArg g (Nat.add_sub_cancel' hlo))).trans
        (Finset.mem_filter.mp hn).2⟩, Nat.add_sub_cancel' hlo⟩)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1))).symm
    rw [Nat.succ_mul q P, ← Nat.add_assoc b (q * P) P, ← Finset.Ico_union_Ico_eq_Ico
      (Nat.le_add_right _ _) (Nat.le_add_right _ _), Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive b (b + q * P) _)), ih, hblk, Nat.succ_mul] }

/-- **Exact Error-Free `PostCutTwoFree` Periodic-Orbit Laws (`F6 × F7`)**: eliminates `+ 8` slack
via `9`-period tiling and fuses `F6`'s `16 ≤ P` floor with `F7`'s strict half-period cap. -/
theorem b08_f8_postCut_periodic_exact_laws {g : ℕ → ℕ} {M_0 A k P : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hk : M_0 ≤ k) (hP1 : 1 ≤ P)
    (hper : ∀ t, g (k + t) = g (k + P + t)) :
    16 ≤ P ∧ (∀ t, g (k + t) ≠ 2) ∧ 3 * periodMult g k P 1 ≤ P ∧
      2 * P ≤ 3 * ((Finset.range P).filter (fun i => 3 ≤ g (k + i))).card ∧
      2 * periodMult g k P P < P := by {
  have hpub := b08_f6_no_periodic_le_15_postCut_vanEck_hub.2.2.2.1 g M_0 A k P hT hk hP1 hper
  have hno2 : ∀ t, g (k + t) ≠ 2 := fun t h2 => hT.no_two (k + A * P + t) (Nat.le_trans
    (Nat.le_mul_of_pos_right A hP1) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_add_right _ t)))
    ((isVanEckFrom_periodic_shift_mul g k P hper A t).symm.trans h2)
  let a := k + (A + 1) * P + (P - 1)
  have ha1 : a + 1 = k + (A + 2) * P := ((Nat.add_assoc _ _ 1).trans (congrArg
    (k + (A + 1) * P + ·) (Nat.sub_add_cancel hP1))).trans ((Nat.add_assoc k _ P).trans
    (congrArg (k + ·) (Nat.succ_mul (A + 1) P).symm))
  have hcap := (hpub.2 a (9 * P) (max_le (Nat.le_trans (Nat.le_succ A) (Nat.le_trans
    (Nat.le_mul_of_pos_right (A + 1) hP1) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_add_right _
    _)))) (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left P (Nat.succ_pos A)) k)
    (Nat.le_add_right _ _)))).2.1
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Nat.add_right_comm a (9 * P) 1, ha1,
    b08_f8_periodic_filter_mul_card g k P (A + 2) 9 1 hper, Nat.mul_left_comm] at hcap
  have hm1 : 3 * periodMult g k P 1 ≤ P := Nat.le_of_not_lt fun hlt => Nat.not_succ_le_self 8
    (Nat.le_of_add_le_add_left (a := 9 * P) ((Nat.mul_succ 9 P).symm.trans_le
      ((Nat.mul_le_mul_left 9 hlt).trans hcap)))
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.range P) (fun i => g (k + i) = 1)
  rw [Finset.card_range, Finset.filter_congr (q := fun i => 3 ≤ g (k + i)) fun i _ =>
    ⟨fun hne1 => Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne (isVanEckFrom_periodic_pos_and_le g M_0 k P
      hT.rec_from hk hP1 hper i).1 (Ne.symm hne1)) (Ne.symm (hno2 i)), fun h3 h1 =>
      Nat.not_lt_of_ge (h3.trans_eq h1) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))⟩] at hp
  exact ⟨hpub.1, hno2, hm1, Nat.le_of_add_le_add_left (a := P) (((Nat.add_comm P (2 * P)).trans
    (Nat.succ_mul 2 P).symm).trans_le (((congrArg (3 * ·) hp.symm).trans
    (Nat.mul_add 3 _ _)).trans_le (Nat.add_le_add_right hm1 _))),
    b08_f7_periodic_mult_period_strict_half g M_0 k P hT.rec_from hk
      (Nat.le_trans (Nat.le_add_left 2 14) hpub.1) hper⟩ }

/-- **`[D3]` `16 ≤ P` Reduction Equivalence (`F6 → F7` Upgrade Hook)**: plugs `F6`'s `P = 15`
rigidity into `F7`'s hook for `¬ b08_f7_NonConstTailFrom 16 ↔ b08_f7_D3_Goal` & full anatomy. -/
theorem b08_f8_round2_D3_ge_16_equivalence :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → (∀ t, f (k + t) = f (k + P + t)) →
      (∃ t, f (k + t) ≠ 1) → 16 ≤ P ∧ 3 ≤ (periodAlphabet f k P).card ∧
        2 * (periodAlphabet f k P).card ≤ P + 2 ∧ 2 * periodMult f k P P < P ∧
        periodMult f k P P ≠ 1 ∧ (∀ m, k + P ≤ m → ¬ IsStrictRecordAt f m) ∧
        (∀ a L, k + P ≤ a → strictRecordIdx f a (a + L) = ∅ ∧
          ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt f m)).card = L)) ∧
    (¬ b08_f7_NonConstTailFrom 16 ↔ b08_f7_D3_Goal) := by {
  have hup := b08_f7_round2_D3_reduction_hub.2.2 b08_f6_periodic_15_const_one
  exact ⟨fun f M_0 k P hrec hk hP1 hper hnc => (fun h16 hf6 =>
    ⟨h16, hf6.2.2.2.1, hf6.2.2.2.2.1, b08_f7_periodic_mult_period_strict_half f M_0 k P hrec hk
      (Nat.le_trans (Nat.le_add_left 2 14) h16) hper, hf6.2.2.2.2.2.2.2, hf6.2.1, hf6.2.2.1⟩)
    (hup.1 f M_0 k P hrec hk hP1 hper hnc)
    (b08_f6_nonconst_periodic_ge_16_and_zero_records f M_0 k P hrec hk hP1 hper hnc), hup.2⟩ }

/-- **Periodic vs. `PostCutTwoFree` `16 ≤ P` & `4 / 15` Record-Jump Dichotomy** (`F6 × F7`). -/
theorem b08_f8_periodic_vs_postCut_dichotomy_ge_16 :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 2 ≤ P → (∀ t, f (k + t) = f (k + P + t)) →
      (∀ m, k + P ≤ m → ¬ IsStrictRecordAt f m) ∧ (∀ a L, k + P ≤ a →
        strictRecordIdx f a (a + L) = ∅ ∧ ((Finset.Ico a (a + L)).filter
          (fun m => ¬ IsStrictRecordAt f m)).card = L) ∧ 2 * periodMult f k P P < P ∧
        ((∃ t, f (k + t) ≠ 1) → 16 ≤ P) ∧ (¬ (f k = 1 ∧ f (k + 1) = 1) → 16 ≤ P)) ∧
    (∀ g M_0 A k P, PostCutTwoFree g M_0 A → M_0 ≤ k → 1 ≤ P → P ≤ 15 →
      ¬ ∀ t, g (k + t) = g (k + P + t)) ∧ (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P →
      P ≤ 15 → ¬ (f k = 1 ∧ f (k + 1) = 1) → ¬ ∀ t, f (k + t) = f (k + P + t)) ∧
    (∀ P k, 1 ≤ P → P ≤ 15 → ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) ∧
    (∀ g M_0 A a L, PostCutTwoFree g M_0 A → A ≤ a → (∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) →
      15 * (strictRecordIdx g a (a + L)).card ≤ 4 * L + 20 ∧ 11 * L ≤ 15 * ((Finset.Ico a
        (a + L)).filter (fun m => ¬ IsStrictRecordAt g m)).card + 20 ∧ 3 * ((strictRecordIdx g a
        (a + L)).card + ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) ≤ L + 8 ∧
      31 * L ≤ 15 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 100) := by {
  exact ⟨fun f M_0 k P hrec hk hP2 hper => (fun h1 hge =>
    ⟨h1.1, h1.2.1, b08_f7_periodic_mult_period_strict_half f M_0 k P hrec hk hP2 hper, hge,
      fun h11 => hge (Classical.not_forall.mp fun hc => h11 ⟨Nat.add_zero k ▸ hc 0, hc 1⟩)⟩)
    (b08_f7_periodic_vs_twoFree_record_dichotomy.1 f M_0 k P hrec hk hP2 hper)
    (fun hnc => (b08_f8_round2_D3_ge_16_equivalence.1 f M_0 k P hrec hk (Nat.le_of_succ_le hP2)
      hper hnc).1), b08_f6_no_periodic_le_15_postCut_vanEck_hub.1,
    b08_f6_no_periodic_le_15_postCut_vanEck_hub.2.1,
    b08_f6_no_periodic_le_15_postCut_vanEck_hub.2.2.1, fun g M_0 A a L hT ha hp =>
      (b08_f7_periodic_vs_twoFree_record_dichotomy.2 g M_0 A a L hT ha hp).2⟩ }

/-- **`vanEckNthTerm` `16 ≤ P` Periodic Floor & Error-Free Stutter `InfiniteTwos` Trigger**. -/
theorem b08_f8_vanEck_periodic_floor_and_stutter_trigger :
    (∀ P k, 1 ≤ P → (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) → 16 ≤ P ∧ 2 *
      periodMult vanEckNthTerm k P P < P ∧ ∀ a L, k + P ≤ a → strictRecordIdx vanEckNthTerm a
      (a + L) = ∅) ∧ ((∃ k P, 1 ≤ P ∧ (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) ∧
      P < 3 * periodMult vanEckNthTerm k P 1) → InfiniteTwos) := by {
  exact ⟨fun P k hP1 hper => (fun h => ⟨h.1, b08_f7_periodic_mult_period_strict_half vanEckNthTerm
    0 k P (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k) (Nat.le_trans (Nat.le_add_left 2 14) h.1)
    hper, h.2⟩) (b08_f6_no_periodic_le_15_postCut_vanEck_hub.2.2.2.2 P k hP1 hper),
    fun ⟨k, P, hP1, hper, hlt⟩ N => Classical.byContradiction fun h_none => Nat.not_le_of_gt hlt
      (b08_f8_postCut_periodic_exact_laws (vanEck_postCutTwoFree N fun m hm h2 => h_none ⟨m, hm,
      h2⟩) (Nat.zero_le k) hP1 hper).2.2.1⟩ }

/-- **Apex Crown (`B08/F8`)**: `[D3]` `P ≤ 15` rigidity, `16 ≤ P` reduction & `4 / 15` triggers. -/
theorem b08_f8_crown_periodic_15_and_record_squeeze :
    (∀ f M_0 k P, IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 15 →
      (∀ t, f (k + t) = f (k + P + t)) → ∀ t, f (k + t) = 1) ∧
    (¬ b08_f7_NonConstTailFrom 16 ↔ b08_f7_D3_Goal) ∧
    (∀ g M_0 A k P, PostCutTwoFree g M_0 A → M_0 ≤ k → 1 ≤ P → (∀ t, g (k + t) = g (k + P + t)) →
      16 ≤ P ∧ (∀ t, g (k + t) ≠ 2) ∧ 3 * periodMult g k P 1 ≤ P ∧ 2 * P ≤ 3 *
        ((Finset.range P).filter (fun i => 3 ≤ g (k + i))).card ∧ 2 * periodMult g k P P < P) ∧
    (∀ P k, 1 ≤ P → P ≤ 15 → ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) ∧
    (∀ P k, 1 ≤ P → (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) → 16 ≤ P ∧ 2 *
      periodMult vanEckNthTerm k P P < P ∧ ∀ a L, k + P ≤ a → strictRecordIdx vanEckNthTerm a
      (a + L) = ∅) ∧ (((∃ k P, 1 ≤ P ∧ (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) ∧
        P < 3 * periodMult vanEckNthTerm k P 1) → InfiniteTwos) ∧
      ((∀ N, ∃ a > N, ∃ L, 4 * L + 20 < 15 * (strictRecordIdx vanEckNthTerm a (a + L)).card) →
        InfiniteTwos) ∧ ((∀ N, ∃ a > N, ∃ L, 15 * ((Finset.Ico a (a + L)).filter
        (fun m => ¬ IsStrictRecordAt vanEckNthTerm m)).card + 20 < 11 * L) → InfiniteTwos) ∧
      ((∀ N, ∃ a > N, ∃ L, L + 8 < 3 * ((strictRecordIdx vanEckNthTerm a (a + L)).card +
        ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 1)).card)) →
        InfiniteTwos) ∧ ((∀ N, ∃ a > N, ∃ L, 15 * (∑ m ∈ Finset.Ico a (a + L),
        vanEckNthTerm (m + 1)) + 100 < 31 * L) → InfiniteTwos)) := by {
  exact ⟨b08_f6_periodic_le_15_const_one, b08_f8_round2_D3_ge_16_equivalence.2,
    fun _ _ _ _ _ hT hk hP1 hper => b08_f8_postCut_periodic_exact_laws hT hk hP1 hper,
    b08_f8_periodic_vs_postCut_dichotomy_ge_16.2.2.2.1,
    b08_f8_vanEck_periodic_floor_and_stutter_trigger.1,
    b08_f8_vanEck_periodic_floor_and_stutter_trigger.2, b08_f5_record_and_mean_gap_triggers⟩ }
