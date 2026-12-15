/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B08 / Facet F5: `4 / 15` Record Deficit, `11 / 15` Non-Record Floor & Spectral Triggers.
-/
import Crystals.B08.F1
import Crystals.B08.F2

open R08Sub07 R10Sub02

/-- Computable decidability of `IsStrictRecordAt g m` via bounded `ℕ` quantification. -/
instance b08_f5_decidable_isStrictRecordAt (g : ℕ → ℕ) (m : ℕ) :
    Decidable (IsStrictRecordAt g m) :=
  inferInstanceAs (Decidable (∀ i < m, g i < g m))

/-- Exact partition of `[a, a + L)` into strict records and non-records. -/
lemma b08_f5_strictRecord_add_nonRecord_card (g : ℕ → ℕ) (a L : ℕ) :
    (strictRecordIdx g a (a + L)).card +
      ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt g m)).card = L := by {
  have h_eq : strictRecordIdx g a (a + L) =
      (Finset.Ico a (a + L)).filter (fun m => IsStrictRecordAt g m) :=
    Finset.filter_congr (fun r _ =>
      ⟨fun h i hi => h i (Finset.mem_range.mpr hi),
       fun h i hi => h i (Finset.mem_range.mp hi)⟩)
  rw [h_eq, Finset.card_filter_add_card_filter_not, Nat.card_Ico, Nat.add_sub_cancel_left] }

/-- Periodic tails (`2 ≤ P`) emit `0` strict records past `k + P` (`L` non-records per window)
and satisfy the `B08/F1` partial-assignment alphabet and `P`-multiplicity caps. -/
theorem b08_f5_periodic_tail_zero_records (f : ℕ → ℕ) (M_0 k P : ℕ)
    (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (hper : ∀ t, f (k + t) = f (k + P + t)) :
    (∀ m, k + P ≤ m → ¬ IsStrictRecordAt f m) ∧
      (∀ a L, k + P ≤ a → strictRecordIdx f a (a + L) = ∅ ∧
        ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt f m)).card = L) ∧
      (2 * (periodAlphabet f k P).card ≤ P + 2 ∧ (periodAlphabet f k P).card ≤ P / 2 + 1 ∧
        2 * periodMult f k P P ≤ P ∧ periodMult f k P P ≠ 1) := by {
  have hP0 : 0 < P := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hP
  have hno : ∀ m, k + P ≤ m → ¬ IsStrictRecordAt f m := fun m hm hst =>
    Nat.ne_of_lt (hst (k + (m - (k + P))) (by {
      calc k + (m - (k + P)) < k + (m - (k + P)) + P := Nat.lt_add_of_pos_right hP0
        _ = k + P + (m - (k + P)) := Nat.add_right_comm k _ P
        _ = m := Nat.add_sub_cancel' hm }))
      ((hper (m - (k + P))).trans (congrArg f (Nat.add_sub_cancel' hm)))
  have hv : b08_f1_ValidPartial P P (fun t => f (k + t))
      (periodAlphabet f k P).toList (periodMult f k P P) :=
    ⟨Finset.nodup_toList _, fun v hv => by {
      rcases Finset.mem_image.mp (Finset.mem_toList.mp hv) with ⟨i, hi, heq⟩
      exact ⟨i, Finset.mem_range.mp hi, heq⟩ }, rfl⟩
  have hb := b08_f1_periodic_partial_bounds f M_0 k P P hrec hk hP (Nat.le_refl P) hper _ _ hv
  rw [Finset.length_toList] at hb
  refine ⟨hno, fun a L ha => ?_, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2 rfl⟩
  have hemp : strictRecordIdx f a (a + L) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun r hr =>
      let ⟨har, _, hst⟩ := ((mem_posStrictRecordIdx_and_strictRecordIdx f a (a + L)).1 r).mp hr
      hno r (Nat.le_trans ha har) hst)
  have hnr := b08_f5_strictRecord_add_nonRecord_card f a L
  rw [hemp, Finset.card_empty, Nat.zero_add] at hnr
  exact ⟨hemp, hnr⟩ }

/-- Non-record `11 / 15` window lower bound on post-birth (`≤ 7`) `2`-free `IsVanEckFrom` blocks. -/
theorem b08_f5_nonRecord_eleven_fifteenths (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a)
    (hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → g j ≠ 2)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    11 * L ≤ 15 * ((Finset.Ico a (a + L)).filter
      (fun m => ¬ IsStrictRecordAt g m)).card + 20 := by {
  have h_ub := (b08_f2_strictRecords_sub_fromZeroIdx_and_four_fifteenths g M_0 a L
    h_rec ha hno2 hpost).2.1
  have h_part := b08_f5_strictRecord_add_nonRecord_card g a L
  set r := (strictRecordIdx g a (a + L)).card
  set nr := ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt g m)).card
  exact Nat.le_of_add_le_add_left (a := 4 * L) (by {
    calc 4 * L + 11 * L = 15 * L := by { ring }
      _ = 15 * (r + nr) := congrArg (15 * ·) h_part.symm
      _ = 15 * r + 15 * nr := Nat.mul_add 15 r nr
      _ ≤ (4 * L + 20) + 15 * nr := Nat.add_le_add_right h_ub (15 * nr)
      _ = 4 * L + (15 * nr + 20) := by { ring } }) }

/-- Combined `1 / 3` cap on strict records plus `1`s on any `PostCutTwoFree` post-birth window. -/
theorem b08_f5_records_plus_ones_third_cap {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    3 * ((strictRecordIdx g a (a + L)).card +
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) ≤ L + 8 := by {
  have h_sr := b08_f2_strictRecords_sub_fromZeroIdx_and_four_fifteenths g M_0 a L hT.rec_from
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right M_0 2) hT.cut_le) ha)
    (fun j hj _ => hT.no_two j (Nat.le_trans ha hj)) hpost
  have h_le0 : (strictRecordIdx g a (a + L)).card ≤
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card :=
    b08_f2_ico_succ_filter_card_eq_icc (fun n => g n = 0) a L ▸ Finset.card_le_card h_sr.1
  exact Nat.le_trans (Nat.mul_le_mul_left 3
    ((Nat.add_comm _ _).trans_le (Nat.add_le_add_left h_le0 _)))
    (b08_f2_stutter_and_zero_joint_slack hT a L ha hpost).1 }

/-- Coupled `PostCutTwoFree` post-birth inequalities: `11 / 15` non-record floor, `1 / 3`
records-plus-`1`s cap, `14 / 15` weighted record-stutter cap, and `31 / 15` gap-sum floor. -/
theorem b08_f5_postCut_record_stutter_gap_bundle {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    11 * L ≤ 15 * ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt g m)).card + 20 ∧
      3 * ((strictRecordIdx g a (a + L)).card +
        ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card) ≤ L + 8 ∧
      15 * (2 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card +
        3 * (strictRecordIdx g a (a + L)).card) ≤ 14 * L + 100 ∧
      31 * L ≤ 15 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 100 := by {
  have hM := Nat.le_trans (Nat.le_trans (Nat.le_add_right M_0 2) hT.cut_le) ha
  have hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → g j ≠ 2 := fun j hj _ => hT.no_two j (Nat.le_trans ha hj)
  have h_sr := b08_f2_strictRecords_sub_fromZeroIdx_and_four_fifteenths g M_0 a L hT.rec_from hM
    hno2 hpost
  have h_le0 : (strictRecordIdx g a (a + L)).card ≤
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card :=
    b08_f2_ico_succ_filter_card_eq_icc (fun n => g n = 0) a L ▸ Finset.card_le_card h_sr.1
  have h_w := (b08_f2_stutter_and_zero_joint_slack hT a L ha hpost).2.2.1
  exact ⟨b08_f5_nonRecord_eleven_fifteenths g M_0 a L hT.rec_from hM hno2 hpost,
    b08_f5_records_plus_ones_third_cap hT a L ha hpost,
    Nat.le_trans (Nat.mul_le_mul_left 15 (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h_le0) _)) h_w,
    b08_f2_postCut_gap_sum_thirty_one_fifteenths hT a L ha hpost⟩ }

/-- Unified `vanEckNthTerm` `InfiniteTwos` spectral triggers from record density `> 4 / 15`,
non-record deficit `< 11 / 15`, `(records + ones)` density `> 1 / 3`, and mean-gap `< 31 / 15`. -/
theorem b08_f5_record_and_mean_gap_triggers :
    ((∀ N, ∃ a > N, ∃ L,
        4 * L + 20 < 15 * (strictRecordIdx vanEckNthTerm a (a + L)).card) → InfiniteTwos) ∧
    ((∀ N, ∃ a > N, ∃ L,
        15 * ((Finset.Ico a (a + L)).filter
          (fun m => ¬ IsStrictRecordAt vanEckNthTerm m)).card + 20 < 11 * L) → InfiniteTwos) ∧
    ((∀ N, ∃ a > N, ∃ L,
        L + 8 < 3 * ((strictRecordIdx vanEckNthTerm a (a + L)).card +
          ((Finset.Icc (a + 1) (a + L)).filter (fun n => vanEckNthTerm n = 1)).card)) →
      InfiniteTwos) ∧
    ((∀ N, ∃ a > N, ∃ L,
        15 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 100 < 31 * L) →
      InfiniteTwos) := by {
  let hb (N a L : ℕ) (h_no2 : ∀ m > N, vanEckNthTerm m ≠ 2) (ha : max N 66 < a) :=
    b08_f5_postCut_record_stutter_gap_bundle (vanEck_postCutTwoFree N h_no2) a L
      (Nat.le_trans (Nat.add_le_add_right (max_le_max_left N (Nat.le_add_right 3 63)) 1) ha)
      (fun t _ hle => Road09.vanEckNthTerm_post_small_births_le_eight (a + t)
        (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right N 66) ha))
          (Nat.le_add_right a t)) (Nat.le_succ_of_le hle))
  let trig (P : ℕ → ℕ → Prop)
      (hP : ∀ N a L, (∀ m > N, vanEckNthTerm m ≠ 2) → max N 66 < a → ¬ P a L)
      (h : ∀ N, ∃ a > N, ∃ L, P a L) (N : ℕ) : ∃ m > N, vanEckNthTerm m = 2 := by {
    rcases h (max N 66) with ⟨a, ha, L, hp⟩
    by_contra h_none
    push Not at h_none
    exact hP N a L h_none ha hp }
  exact ⟨b08_f2_vanEck_record_density_and_slack_hub.2.1,
    trig _ (fun N a L hn ha hlt => Nat.not_le_of_gt hlt (hb N a L hn ha).1),
    trig _ (fun N a L hn ha hlt => Nat.not_le_of_gt hlt (hb N a L hn ha).2.1),
    trig _ (fun N a L hn ha hlt =>
      Nat.not_le_of_gt hlt (b08_f2_vanEck_record_density_and_slack_hub.2.2 N a L hn ha).2)⟩ }
