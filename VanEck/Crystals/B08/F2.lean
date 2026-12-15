/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B08 / Facet F2: Strict-Record `4 / 15` Ceiling & Joint `{0, 1}` / `{0}` Window Slack.
-/
import InfiniteTwos
import Roads.R08.Sub07
import Roads.R09.Sub02
import Roads.R09.Sub03

open R08Sub07 R09Sub02 R09Sub03

/-- Reindexes successor-filtered counts on `Ico a (a + L)` onto `Icc (a + 1) (a + L)`. -/
lemma b08_f2_ico_succ_filter_card_eq_icc (P : ℕ → Prop) [DecidablePred P] (a L : ℕ) :
    ((Finset.Ico a (a + L)).filter (fun m => P (m + 1))).card =
      ((Finset.Icc (a + 1) (a + L)).filter P).card := by {
  have h := ico_succ_filter_card_eq_icc_card P a (a + L) (Nat.le_add_right a L)
  rwa [Nat.add_sub_cancel_left] at h }

/-- Exact `{0} ⊔ {1} ⊔ {≥ 3}` cardinality partition of a `2`-free window `[a + 1, a + L]`. -/
lemma b08_f2_two_free_window_tripartition (g : ℕ → ℕ) (a L : ℕ)
    (hno2 : ∀ n ∈ Finset.Icc (a + 1) (a + L), g n ≠ 2) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card +
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card =
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card ∧
    ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card +
      ((Finset.Icc (a + 1) (a + L)).filter (fun n => 3 ≤ g n)).card = L := by {
  let W := Finset.Icc (a + 1) (a + L)
  have h01 := Finset.card_filter_add_card_filter_not (s := W.filter (g · ≤ 1)) (g · = 0)
  rw [Finset.filter_filter, Finset.filter_filter,
    Finset.filter_congr (p := fun n => g n ≤ 1 ∧ g n = 0) (q := (g · = 0))
      (fun _ _ => ⟨And.right, fun h => ⟨h ▸ Nat.zero_le 1, h⟩⟩),
    Finset.filter_congr (p := fun n => g n ≤ 1 ∧ ¬ g n = 0) (q := (g · = 1))
      (fun _ _ => ⟨fun h => Nat.le_antisymm h.1 (Nat.pos_of_ne_zero h.2),
        fun h => ⟨h ▸ Nat.le_refl 1, h ▸ Nat.one_ne_zero⟩⟩)] at h01
  have h_all := Finset.card_filter_add_card_filter_not (s := W) (g · ≤ 1)
  rw [Finset.filter_congr (p := fun n => ¬ g n ≤ 1) (q := (3 ≤ g ·)) (fun n hn =>
      ⟨fun hgt => Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (hno2 n hn).symm,
        fun h3 h1 => Nat.not_lt.mpr (Nat.le_trans h1 (Nat.le_succ 1)) h3⟩),
    Nat.card_Icc, Nat.add_right_comm, Nat.add_sub_cancel_left] at h_all
  exact ⟨h01, h_all⟩ }

/-- Strict-record injection into `fromZeroIdx` & `4 / 15` record-jump ceiling (`≤ 7` born). -/
theorem b08_f2_strictRecords_sub_fromZeroIdx_and_four_fifteenths (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a)
    (hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → g j ≠ 2)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    strictRecordIdx g a (a + L) ⊆ fromZeroIdx g a (a + L) ∧
      15 * (strictRecordIdx g a (a + L)).card ≤ 4 * L + 20 ∧
      15 * (posStrictRecordIdx g a (a + L)).card ≤ 4 * L + 20 := by {
  have h_sz := (isVanEckFrom_succ_zero_and_min_spacing_two g M_0 h_rec).2.2 a (a + L) ha
  have h_st := Nat.le_trans (Nat.mul_le_mul_left 15 (Finset.card_le_card h_sz))
    (post_birth_zeros_four_fifteenths_window_bound g M_0 a L h_rec ha hno2 hpost)
  exact ⟨h_sz, h_st, Nat.le_trans (Nat.mul_le_mul_left 15
    (Finset.card_le_card (mem_posStrictRecordIdx_and_strictRecordIdx g a (a + L)).2.2.1)) h_st⟩ }

/-- Joint `{0, 1}` / `{0}` slack & `(2 / 3) * L - O(1)` large-term floor on `PostCutTwoFree`. -/
theorem b08_f2_stutter_and_zero_joint_slack {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    3 * (((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card +
        ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card) ≤ L + 8 ∧
      15 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card ≤ 4 * L + 20 ∧
      15 * (2 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card +
        3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card) ≤ 14 * L + 100 ∧
      2 * L ≤ 3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => 3 ≤ g n)).card + 8 := by {
  have hpart := b08_f2_two_free_window_tripartition g a L (fun n hn =>
    hT.no_two n (Nat.le_trans ha (Nat.le_trans (Nat.le_succ a) (Finset.mem_Icc.mp hn).1)))
  have h01 := (postCut_small_linear_and_queue_bound hT a L ha).2.1
  have h0 := post_birth_zeros_four_fifteenths_window_bound g M_0 a L hT.rec_from
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right M_0 2) hT.cut_le) ha)
    (fun j hj _ => hT.no_two j (Nat.le_trans ha hj)) hpost
  rw [b08_f2_ico_succ_filter_card_eq_icc (fun n => g n = 0) a L] at h0
  set c1 := ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card
  set c0 := ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card
  set c3 := ((Finset.Icc (a + 1) (a + L)).filter (fun n => 3 ≤ g n)).card
  have hsum01 : 3 * (c1 + c0) ≤ L + 8 := ((Nat.add_comm c1 c0).trans hpart.1).symm ▸ h01
  refine ⟨hsum01, h0, ?_, Nat.le_of_add_le_add_left (a := L) ?_⟩
  · calc 15 * (2 * c1 + 3 * c0) = 10 * (3 * (c1 + c0)) + 15 * c0 := by { ring }
      _ ≤ 10 * (L + 8) + (4 * L + 20) := Nat.add_le_add (Nat.mul_le_mul_left 10 hsum01) h0
      _ = 14 * L + 100 := by { ring }
  · calc L + 2 * L = 3 * L := by { ring }
      _ = 3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1)).card + 3 * c3 :=
        (congrArg (3 * ·) hpart.2.symm).trans (Nat.mul_add 3 _ c3)
      _ ≤ (L + 8) + 3 * c3 := Nat.add_le_add_right h01 (3 * c3)
      _ = L + (3 * c3 + 8) := by { ring } }

/-- Upgraded `31 / 15` window gap-sum floor tightening `R09Sub03`'s `61 / 30` floor. -/
theorem b08_f2_postCut_gap_sum_thirty_one_fifteenths {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a)
    (hpost : ∀ t < L, g (a + t) ≤ 7 → g (a + t + 1) ≠ 0) :
    31 * L ≤ 15 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 100 := by {
  have h_sum := Finset.sum_le_sum (s := Finset.Ico a (a + L)) (f := fun _ => 3)
    (g := fun m => g (m + 1) + (if g (m + 1) = 1 then 2 else 0) + (if g (m + 1) = 0 then 3 else 0))
    (fun m hm => by {
    dsimp only
    match hgm : g (m + 1) with
    | 0 | 1 => exact Nat.le_refl 3
    | 2 => exact absurd hgm (hT.no_two (m + 1)
        (Nat.le_trans ha (Nat.le_trans (Finset.mem_Ico.mp hm).1 (Nat.le_succ m))))
    | k + 3 => exact Nat.le_trans (Nat.le_add_left 3 k) (Nat.le_add_right _ _) })
  simp only [Finset.sum_const, smul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left,
    Finset.sum_add_distrib, Finset.sum_ite] at h_sum
  rw [b08_f2_ico_succ_filter_card_eq_icc (fun n => g n = 1) a L,
    b08_f2_ico_succ_filter_card_eq_icc (fun n => g n = 0) a L] at h_sum
  have h_j := (b08_f2_stutter_and_zero_joint_slack hT a L ha hpost).2.2.1
  set S := ∑ m ∈ Finset.Ico a (a + L), g (m + 1)
  set c1 := ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card
  set c0 := ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 0)).card
  exact Nat.le_of_add_le_add_left (a := 14 * L) (by {
    calc 14 * L + 31 * L = 15 * (L * 3) := by { ring }
      _ ≤ 15 * (S + c1 * 2 + c0 * 3) := Nat.mul_le_mul_left 15 h_sum
      _ = 15 * S + 15 * (2 * c1 + 3 * c0) := by { ring }
      _ ≤ 15 * S + (14 * L + 100) := Nat.add_le_add_left h_j (15 * S)
      _ = 14 * L + (15 * S + 100) := by { ring } }) }

/-- Unified `vanEckNthTerm` `4 / 15` strict-record & joint-slack hub for Layer 2 (`F3..F5`). -/
theorem b08_f2_vanEck_record_density_and_slack_hub :
    (∀ a L, 66 ≤ a → (∀ j, a ≤ j → j ≤ a + L + 1 → vanEckNthTerm j ≠ 2) →
      15 * (strictRecordIdx vanEckNthTerm a (a + L)).card ≤ 4 * L + 20) ∧
    ((∀ N, ∃ a > N, ∃ L,
        4 * L + 20 < 15 * (strictRecordIdx vanEckNthTerm a (a + L)).card) → InfiniteTwos) ∧
    (∀ N_0 a L, (∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 66 + 1 ≤ a →
      2 * L ≤ 3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => 3 ≤ vanEckNthTerm n)).card + 8 ∧
      31 * L ≤ 15 * (∑ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1)) + 100) := by {
  let hp (a L : ℕ) (h66 : 66 ≤ a) (t : ℕ) (_ : t < L) (hle : vanEckNthTerm (a + t) ≤ 7) :=
    Road09.vanEckNthTerm_post_small_births_le_eight (a + t)
      (Nat.le_trans h66 (Nat.le_add_right a t)) (Nat.le_succ_of_le hle)
  let hl (a L : ℕ) (h66 : 66 ≤ a) (hno2 : ∀ j, a ≤ j → j ≤ a + L + 1 → vanEckNthTerm j ≠ 2) :=
    (b08_f2_strictRecords_sub_fromZeroIdx_and_four_fifteenths vanEckNthTerm 0 a L
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le a) hno2 (hp a L h66)).2.1
  refine ⟨hl, fun h_exc N => ?_, fun N_0 a L h_no2 ha => ?_⟩
  · rcases h_exc (max N 66) with ⟨a, ha_gt, L, h_gt⟩
    by_contra h_none
    push Not at h_none
    exact Nat.not_le_of_gt h_gt (hl a L
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right N 66) ha_gt))
      (fun j hj _ => h_none j (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.le_max_left N 66) ha_gt) hj)))
  · let hT := vanEck_postCutTwoFree N_0 h_no2
    have h66 := Nat.le_trans (Nat.le_trans (Nat.le_max_right N_0 66) (Nat.le_succ _)) ha
    have ha3 := Nat.le_trans
      (Nat.add_le_add_right (max_le_max_left N_0 (Nat.le_add_right 3 63)) 1) ha
    exact ⟨(b08_f2_stutter_and_zero_joint_slack hT a L ha3 (hp a L h66)).2.2.2,
      b08_f2_postCut_gap_sum_thirty_one_fifteenths hT a L ha3 (hp a L h66)⟩ }
