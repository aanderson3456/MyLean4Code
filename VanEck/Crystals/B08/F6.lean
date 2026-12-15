/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B08 / Facet F6: Kernel-Certified `[D3]` `P = 15` Rigidity & `1 ≤ P ≤ 15` Unified Frontier.
-/
import Crystals.B08.F3
import Crystals.B08.F4
import Crystals.B08.F5

open R08Sub07 R10Sub01 R10Sub02

/-- Kernel-verified `15 ∉ S` half-gap split CSP certificate for period `P = 15`. -/
lemma b08_f6_checkSplitCSP_15_not_mem :
    allRangePrim (fun mV => allRangePrim (fun d => b08_f4_cspShard 15 mV mV d (.cons 0 15 .nil))
      mV (Nat.sub 8 mV)) 1 7 = true := by {
  decide +kernel }

/-- Kernel-verified `15 ∈ S` half-gap split CSP certificate for period `P = 15`. -/
lemma b08_f6_checkSplitCSP_15_mem :
    allRangePrim (fun d => b08_f4_cspShard 15 1 15 d .nil) 1 7 = true := by {
  decide +kernel }

/-- **Kernel-Certified `[D3]` Period-`15` Rigidity**: every `15`-periodic tail of
`IsVanEckFrom f M_0` (`M_0 ≤ k`) is identically `1`. -/
theorem b08_f6_periodic_15_const_one (f : ℕ → ℕ) (M_0 k : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hper : ∀ t, f (k + t) = f (k + 15 + t)) : ∀ t, f (k + t) = 1 := by {
  have hcert : b08_f4_checkSplitCSP 15 = true :=
    Bool.and_eq_true_iff.mpr ⟨b08_f6_checkSplitCSP_15_not_mem, b08_f6_checkSplitCSP_15_mem⟩
  exact b08_f4_periodic_const_one_of_split_cert f M_0 k 15 hrec hk (by { decide }) hper hcert }

/-- **Unified Certified `[D3]` Periodic-Tail Rigidity (`1 ≤ P ≤ 15`)**: fuses `F3` (`P ≤ 13`),
`F4` (`P = 14`), and `F6` (`P = 15`) so every `P`-periodic tail (`1 ≤ P ≤ 15`) is `1`. -/
theorem b08_f6_periodic_le_15_const_one (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP15 : P ≤ 15) (hper : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  rcases Nat.eq_or_lt_of_le hP15 with rfl | hlt15
  · exact b08_f6_periodic_15_const_one f M_0 k hrec hk hper
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt15) with rfl | hlt14
    · exact b08_f4_periodic_14_const_one f M_0 k hrec hk hper
    · exact b08_f3_periodic_le_13_const_one f M_0 k P hrec hk hP1 (Nat.le_of_lt_succ hlt14) hper }

/-- **`[D3]` Frontier `16 ≤ P` & `F5` Zero-Records Bridge**: every non-constant `P`-periodic tail
(`1 ≤ P`, `M_0 ≤ k`) forces `16 ≤ P`, zero strict records past `k + P`, and alphabet/period caps. -/
theorem b08_f6_nonconst_periodic_ge_16_and_zero_records (f : ℕ → ℕ) (M_0 k P : ℕ)
    (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P)
    (hper : ∀ t, f (k + t) = f (k + P + t)) (hnc : ∃ t, f (k + t) ≠ 1) :
    16 ≤ P ∧
      (∀ m, k + P ≤ m → ¬ IsStrictRecordAt f m) ∧
      (∀ a L, k + P ≤ a → strictRecordIdx f a (a + L) = ∅ ∧
        ((Finset.Ico a (a + L)).filter (fun m => ¬ IsStrictRecordAt f m)).card = L) ∧
      (3 ≤ (periodAlphabet f k P).card ∧ 2 * (periodAlphabet f k P).card ≤ P + 2 ∧
        (periodAlphabet f k P).card ≤ P / 2 + 1 ∧
        2 * periodMult f k P P ≤ P ∧ periodMult f k P P ≠ 1) := by {
  have h16 : 16 ≤ P := Nat.lt_of_not_ge fun hle =>
    let ⟨t, ht⟩ := hnc
    ht (b08_f6_periodic_le_15_const_one f M_0 k P hrec hk hP1 hle hper t)
  have hP2 : 2 ≤ P := Nat.le_trans (by { decide }) h16
  have hzr := b08_f5_periodic_tail_zero_records f M_0 k P hrec hk hP2 hper
  have h3 : 3 ≤ (periodAlphabet f k P).card :=
    (isVanEckFrom_periodic_nonconst_half_period_cap f M_0 k P hrec hk hP2 hper hnc).1
  exact ⟨h16, hzr.1, hzr.2.1, h3, hzr.2.2⟩ }

/-- No `PostCutTwoFree` sequence can be eventually constant `1` (via `F5`'s `1 / 3` cap). -/
lemma b08_f6_postCutTwoFree_not_const_one {g : ℕ → ℕ} {M_0 A : ℕ} (hT : PostCutTwoFree g M_0 A)
    (k : ℕ) : ¬ (∀ t, g (k + t) = 1) := by {
  intro hc
  let a := max A k
  have hge1 : ∀ n, k ≤ n → g n = 1 := fun n hkn => Nat.add_sub_of_le hkn ▸ hc (n - k)
  have hka : k ≤ a := Nat.le_max_right A k
  have hcap := b08_f5_records_plus_ones_third_cap hT a 5 (Nat.le_max_left A k) (fun t _ _ =>
    (hge1 (a + t + 1) (Nat.le_trans hka (Nat.le_trans (Nat.le_add_right a t) (Nat.le_succ _))))
      |>.trans_ne Nat.one_ne_zero)
  have hflt : (Finset.Icc (a + 1) (a + 5)).filter (fun n => g n = 1) =
      Finset.Icc (a + 1) (a + 5) := Finset.filter_true_of_mem (fun n hn =>
    hge1 n (Nat.le_trans hka (Nat.le_trans (Nat.le_succ a) (Finset.mem_Icc.mp hn).1)))
  rw [hflt, Nat.card_Icc, Nat.add_right_comm a 5 1, Nat.add_sub_cancel_left] at hcap
  exact absurd (Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_add_left 5 _)) hcap) (by { decide }) }

/-- **`F3 × F4 × F5 → F6` Unified Non-Periodicity (`1 ≤ P ≤ 15`) & `16 ≤ P` Record-Gap Hub**:
rules out `1 ≤ P ≤ 15` periodic tails on `PostCutTwoFree`, `(1, 1)`-free `IsVanEckFrom`, and
`vanEckNthTerm`, and forces `16 ≤ P`, zero strict records, and `F5` window bounds on any tail. -/
theorem b08_f6_no_periodic_le_15_postCut_vanEck_hub :
    (∀ (g : ℕ → ℕ) (M_0 A k P : ℕ), PostCutTwoFree g M_0 A → M_0 ≤ k → 1 ≤ P → P ≤ 15 →
      ¬ (∀ t, g (k + t) = g (k + P + t))) ∧
    (∀ (f : ℕ → ℕ) (M_0 k P : ℕ), IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 15 →
      ¬ (f k = 1 ∧ f (k + 1) = 1) → ¬ (∀ t, f (k + t) = f (k + P + t))) ∧
    (∀ P k : ℕ, 1 ≤ P → P ≤ 15 →
      ¬ (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t))) ∧
    (∀ (g : ℕ → ℕ) (M_0 A k P : ℕ), PostCutTwoFree g M_0 A → M_0 ≤ k → 1 ≤ P →
      (∀ t, g (k + t) = g (k + P + t)) → 16 ≤ P ∧
        ∀ a L, max A (k + P) ≤ a → strictRecordIdx g a (a + L) = ∅ ∧
          3 * ((Finset.Icc (a + 1) (a + L)).filter (fun n => g n = 1)).card ≤ L + 8 ∧
          31 * L ≤ 15 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 100) ∧
    (∀ P k : ℕ, 1 ≤ P → (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) →
      16 ≤ P ∧ ∀ a L, k + P ≤ a → strictRecordIdx vanEckNthTerm a (a + L) = ∅) := by {
  let hno11 (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P)
      (hP15 : P ≤ 15) (h11 : ¬ (f k = 1 ∧ f (k + 1) = 1))
      (hper : ∀ t, f (k + t) = f (k + P + t)) : False :=
    let hc := b08_f6_periodic_le_15_const_one f M_0 k P hrec hk hP1 hP15 hper
    h11 ⟨Nat.add_zero k ▸ hc 0, hc 1⟩
  refine ⟨fun g M_0 A k P hT hk hP1 hP15 hper => b08_f6_postCutTwoFree_not_const_one hT k
      (b08_f6_periodic_le_15_const_one g M_0 k P hT.rec_from hk hP1 hP15 hper), hno11,
    fun P k hP1 hP15 => hno11 vanEckNthTerm 0 k P (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k)
      hP1 hP15 (vanEck_no_consecutive_ones k),
    fun g M_0 A k P hT hk hP1 hper => ?_, fun P k hP1 hper => ?_⟩
  · have hge := b08_f6_nonconst_periodic_ge_16_and_zero_records g M_0 k P hT.rec_from hk hP1 hper
      (Classical.not_forall.mp (b08_f6_postCutTwoFree_not_const_one hT k))
    refine ⟨hge.1, fun a L ha => ?_⟩
    have hakP : k + P ≤ a := Nat.le_trans (Nat.le_max_right A (k + P)) ha
    have hemp : strictRecordIdx g a (a + L) = ∅ := (hge.2.2.1 a L hakP).1
    have hb := b08_f5_postCut_record_stutter_gap_bundle hT a L
      (Nat.le_trans (Nat.le_max_left A (k + P)) ha) (fun t _ _ => Nat.ne_of_gt
        (Nat.lt_of_lt_of_eq (isVanEckFrom_periodic_pos_and_le g M_0 k P hT.rec_from hk hP1 hper
          (a + t + 1 - k)).1 (congrArg g (Nat.add_sub_of_le (Nat.le_trans (Nat.le_trans
          (Nat.le_add_right k P) hakP) (Nat.le_trans (Nat.le_add_right a t)
          (Nat.le_add_right _ 1)))))))
    have hc1 := hb.2.1
    rw [hemp, Finset.card_empty, Nat.zero_add] at hc1
    exact ⟨hemp, hc1, hb.2.2.2⟩
  · have hge := b08_f6_nonconst_periodic_ge_16_and_zero_records vanEckNthTerm 0 k P
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k) hP1 hper
      (Classical.not_forall.mp fun hc =>
        vanEck_no_consecutive_ones k ⟨Nat.add_zero k ▸ hc 0, hc 1⟩)
    exact ⟨hge.1, fun a L ha => (hge.2.2.1 a L ha).1⟩ }
