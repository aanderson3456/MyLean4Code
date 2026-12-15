/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT. Crystal B02 / F5. -/
import Crystals.B02.F1
import Crystals.B02.F2
open R10Sub02 Finset
variable (f : ℕ → ℕ) (M_0 k : ℕ) (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k)
  (h_per : ∀ t, f (k + t) = f (k + 6 + t))
include h_rec hk h_per

/-- Period wrap, `d ≤ 6` lookback link, `1/2/3`-step gaps, and `5 ∉ S` for period `6`. -/
lemma b02_f5_six_helpers : (∀ a, f (k + (a + 6)) = f (k + a)) ∧ (∀ a d, 0 < d → d ≤ 6 →
    f (k + (a + 1)) = d → f (k + (a + (6 - d))) = f (k + a) ∧ ∀ j, 6 - d < j → j < 6 →
    f (k + (a + j)) ≠ f (k + a)) ∧ (∀ a, f (k + a) = f (k + (a + 1)) → f (k + (a + 2)) = 1) ∧
    (∀ a, f (k + a) = f (k + (a + 2)) → f (k + (a + 1)) ≠ f (k + (a + 2)) → f (k + (a + 3)) = 2) ∧
    (∀ a, f (k + a) = f (k + (a + 3)) → f (k + (a + 1)) ≠ f (k + (a + 3)) →
      f (k + (a + 2)) ≠ f (k + (a + 3)) → f (k + (a + 4)) = 3) ∧ 5 ∉ periodAlphabet f k 6 := by {
  let hm a := (Nat.add_assoc k 6 a).trans (congrArg (k + ·) (Nat.add_comm 6 a))
  let hw a := (congrArg f (hm a)).symm.trans (h_per a).symm
  let hlk a d (hd : 0 < d) (hle : d ≤ 6) (hfa : f (k + (a + 1)) = d) :=
    let hf1 := (h_per (a + 1)).symm.trans hfa
    let hl := isVanEckFrom_pos_link f M_0 (k + 6 + a) h_rec (le_trans hk (le_trans
      (Nat.le_add_right k 6) (Nat.le_add_right _ a))) (hf1.symm ▸ hd)
    let hs : _ = k + (a + (6 - d)) := (congrArg (· - _) (hm a)).trans (hf1.symm ▸ (Nat.add_sub_assoc
      (Nat.le_add_left_of_le hle) k).trans (congrArg (k + ·) (Nat.add_sub_assoc hle a)))
    And.intro ((congrArg f hs).symm.trans (hl.2.1.trans (h_per a).symm)) (fun j h1 h2 => (h_per a) ▸
      hl.2.2 (k + (a + j)) (hs.symm ▸ Nat.add_lt_add_left (Nat.add_lt_add_left h1 a) k)
        ((hm a).symm ▸ Nat.add_lt_add_left (Nat.add_lt_add_left h2 a) k))
  let hg a d (hd : 0 < d) he hno := (isVanEckFrom_eq_gap_of_consec f M_0 (k + a) (k + a + d) h_rec
    (le_trans hk (le_trans (Nat.le_add_right k a) (Nat.le_add_right _ d))) (Nat.lt_add_of_pos_right
      hd) he hno).trans (Nat.add_sub_cancel_left (k + a) d)
  let hg1 a he := hg a 1 Nat.zero_lt_one he fun _ h1 h2 => absurd h2 (not_lt.mpr h1)
  exact ⟨hw, hlk, hg1, fun a he h1 => hg a 2 Nat.zero_lt_two he (fun _ ha hb => (le_antisymm
    (Nat.le_of_lt_succ hb) ha).symm ▸ h1), fun a he h1 h2 => hg a 3 (Nat.succ_pos 2) he (fun _ ha hb
    => (Nat.eq_or_lt_of_le ha).elim (fun h => h ▸ h1) (fun h => (le_antisymm (Nat.le_of_lt_succ hb)
    h).symm ▸ h2)), fun h5 => let ⟨i, _, hi⟩ := mem_image.mp h5
    let st t ht := (hlk t 5 (Nat.succ_pos 4) (Nat.le_succ 5) ht).1.symm.trans ht
    let h5' := st (i + 5) ((hw i).trans hi)
    by { cases ((hw i).trans hi).symm.trans (hg1 (i + 4) ((st (i + 4) h5').trans h5'.symm)) }⟩ }

/-- Gap `3` or `4` immediately after `6` in a `6`-periodic tail is impossible. -/
lemma b02_f5_gap34_absurd (h0 : f (k + 0) = 6) (h1 : f (k + 1) = 3 ∨ f (k + 1) = 4) : False := by {
  have hst := b02_f5_six_helpers f M_0 k h_rec hk h_per
  let hsing i hi hn := ((periodic_mod_and_mult_one_iff f k 6 (Nat.succ_pos 5) h_per).2.2.2 i hi).mp
    (((isVanEckFrom_periodic_next_eq_period_iff_mult_one f M_0 k 6 h_rec hk (Nat.succ_pos 5)
      h_per).1 ⟨i, hi⟩).mp hn)
  have hm5 := hsing 5 (Nat.lt_succ_self 5) h0
  rcases h1 with h1 | h1
  · have h3 := (hst.2.1 0 3 (Nat.succ_pos 2) (Nat.le_add_left 3 3) h1).1.trans h0
    have h4 := hst.2.2.2.2.1 0 (h0.trans h3.symm) (fun e => by { cases h1.symm.trans (e.trans h3) })
      (h3.symm ▸ fun h2 => b02_f2_period_occ_not_adjacent f M_0 k 6 h_rec hk (Nat.le_add_left 2 4)
        h_per ⟨2, Nat.le_add_left 3 3⟩ h2 h3)
    cases hm5 1 (Nat.le_add_left 2 4) (h1.trans (hst.2.2.2.2.1 1 (h1.trans h4.symm) (h4.symm ▸ fun
      h2 => by { cases hsing 2 (Nat.le_add_left 3 3) h3 1 (Nat.le_add_left 2 4) (h1.trans h2.symm)
      }) (fun e => by { cases h3.symm.trans (e.trans h4) })).symm)
  · have hl := hst.2.1 0 4 (Nat.succ_pos 3) (Nat.le_add_left 4 2) h1
    have h3 := b02_f2_emit_two_of_step_two_period f M_0 k 6 h_rec hk (Nat.le_add_left 2 4) h_per
      ⟨0, Nat.succ_pos 5⟩ h0 (hl.1.trans h0)
    have hb := isVanEckFrom_periodic_pos_and_le f M_0 k 6 h_rec hk (Nat.succ_pos 5) h_per 4
    have h9 : f (k + (3 + (6 - f (k + 4)))) = 2 := (hst.2.1 3 _ hb.1 hb.2 rfl).1.trans h3
    exact match hd : f (k + 4) with
      | 0 => Nat.ne_of_gt hb.1 hd
      | 1 => by { cases (hl.1.trans h0).symm.trans ((h_per 2).trans (hd ▸ h9)) }
      | 2 => by { cases h1.symm.trans ((h_per 1).trans (hd ▸ h9)) }
      | 3 => by { cases h0.symm.trans ((h_per 0).trans (hd ▸ h9)) }
      | 4 => by { cases hm5 3 (Nat.le_add_left 4 2) (h3.trans (hd ▸ h9).symm) }
      | 5 => by { cases hd.symm.trans (hd ▸ h9) }
      | 6 => hl.2 4 (Nat.le_add_left 3 1) (Nat.le_add_left 5 1) (hd.trans h0.symm)
      | m + 7 => not_le_of_gt (Nat.le_add_left 7 m) (Eq.mp (congrArg (· ≤ 6) hd) hb.2) }

/-- **No `6` in a `6`-Periodic Tail**: `mult(6) = 2` and gaps after `6` in `[2, 5]` sum to `6`. -/
theorem b02_f5_period_six_with_six_impossible (h6 : 6 ∈ periodAlphabet f k 6) : False := by {
  let h26 : 2 ≤ 6 := Nat.le_add_left 2 4
  have hm2 : periodMult f k 6 6 = 2 := le_antisymm (le_of_not_gt (fun h3 => not_lt.mpr
    (Nat.mul_le_mul_left 2 h3) (b02_f2_two_mul_mult_period_lt f M_0 k 6 h_rec hk h26 h_per)))
    ((isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k 6 h_rec hk h26 h_per).2.2.1 h6)
  rcases card_eq_two.mp ((b02_f1_fiber_card_eq_periodMult f k 6 6).trans hm2) with ⟨i, j, hij, hF⟩
  let hfi u hu := (mem_filter.mp (Eq.mp (congrArg (u ∈ ·) hF.symm) hu)).2
  have hi := hfi i (mem_insert_self i {j})
  have hj := hfi j (mem_insert_of_mem (mem_singleton_self j))
  have hsum := b02_f1_fiber_next_gap_sum_eq_period f M_0 k 6 6 h_rec hk (Nat.succ_pos 5) h_per h6
  rw [hF, sum_pair hij] at hsum
  let hbd s hs := (b02_f2_gap_after_period_bounds f M_0 k 6 h_rec hk h26 h_per s hs).1
  let hm s := (periodic_mod_and_mult_one_iff f k 6 (Nat.succ_pos 5) h_per).1 (s + 1)
  let hcall (s : Fin 6) hs (h : _ = 3 ∨ _ = 4) := b02_f5_gap34_absurd f M_0 (k + s.val) h_rec
    (le_trans hk (Nat.le_add_right k s.val)) (fun t => by { rw [Nat.add_assoc, h_per,
      ← Nat.add_assoc (k + 6), Nat.add_right_comm k 6] }) hs (h.imp (hm _).trans (hm _).trans)
  exact (Nat.eq_or_lt_of_le (hbd i hi)).elim (fun ha2 => hcall j hj (Or.inr (Nat.add_left_cancel
    (ha2.symm ▸ hsum)))) (fun ha3 => (Nat.eq_or_lt_of_le ha3).elim (fun ha3 => hcall i hi (Or.inl
    ha3.symm)) (fun ha4 => (Nat.eq_or_lt_of_le ha4).elim (fun ha4 => hcall i hi (Or.inr ha4.symm))
    (fun ha5 => Nat.not_succ_le_self 6 (le_trans (add_le_add ha5 (hbd j hj)) (le_of_eq hsum))))) }

/-- Any `6`-periodic tail valued in `[2, 4]` containing `4` forces `3 = 2`. -/
lemma b02_f5_234_absurd (h24 : ∀ v ∈ periodAlphabet f k 6, 2 ≤ v ∧ v ≤ 4)
    (h4 : 4 ∈ periodAlphabet f k 6) : False := by {
  have hst := b02_f5_six_helpers f M_0 k h_rec hk h_per
  rcases mem_image.mp h4 with ⟨i, _, hi⟩
  let a := i + 5
  let h24t t := h24 (f (k + t)) ((periodic_mod_and_mult_one_iff f k 6 (Nat.succ_pos 5) h_per).1 t
    ▸ mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt t (Nat.succ_pos 5))))
  let hnad t he := Nat.ne_of_gt (h24t (t + 2)).1 (hst.2.2.1 t he)
  let hmem t := (Nat.eq_or_lt_of_le (h24t t).1).imp Eq.symm (fun h3 => (Nat.eq_or_lt_of_le h3).imp
    Eq.symm (le_antisymm (h24t t).2))
  have hl := hst.2.1 a 4 (Nat.succ_pos 3) (Nat.le_add_left 4 2) ((hst.1 i).trans hi)
  have hf3 := hst.2.2.2.1 a hl.1.symm (hnad (a + 1))
  have hf0 : f (k + a) = 3 := ((hmem a).resolve_left (fun h => hnad (a + 2) ((hl.1.trans h).trans
    hf3.symm))).resolve_right (fun h => hnad a (h.trans ((hst.1 i).trans hi).symm))
  have hf4 : f (k + (a + 4)) = 4 := ((hmem (a + 4)).resolve_left (fun h => hnad (a + 3) (hf3.trans
    h.symm))).resolve_left (hf0 ▸ hl.2 4 (Nat.le_add_left 3 1) (Nat.le_add_left 5 1))
  have hf5 := (hst.2.1 (a + 3) 4 (Nat.succ_pos 3) (Nat.le_add_left 4 2) hf4).1.trans hf3
  cases hf0.symm.trans ((hst.1 a).symm.trans (hst.2.2.2.1 (a + 3) (hf3.trans hf5.symm) (hnad _))) }

/-- **No Non-Constant `6`-Periodic Tail Avoiding `6`**: forces `S = {2, 3, 4}`, impossible. -/
theorem b02_f5_period_six_without_six_impossible (h_nonconst : ∃ t, f (k + t) ≠ 1)
    (h6 : 6 ∉ periodAlphabet f k 6) : False := by {
  let S := periodAlphabet f k 6
  let h16 : 1 ≤ 6 := Nat.succ_pos 5
  have hcard : S.card = 3 := (fun h => le_antisymm (h.2.2.2.2.1 h6).2.1 h.1)
    (isVanEckFrom_periodic_nonconst_half_period_cap f M_0 k 6 h_rec hk (Nat.le_add_left 2 4)
      h_per h_nonconst)
  have hm2 : ∀ v ∈ S, periodMult f k 6 v = 2 := fun v hv => ((sum_eq_sum_iff_of_le
    ((isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k 6 h_rec hk h16 h_per).2.2.mp
      h6)).mp (by { rw [sum_const, hcard, smul_eq_mul,
        (periodAlphabet_partition_and_sum_mult f k 6).2.2.2.2.2] }) v hv).symm
  have hne : ∀ {v w}, v ∈ S → w ∉ S → v ≠ w := fun hv hw h => hw (h ▸ hv)
  have hbnd : ∀ v ∈ S, 1 ≤ v ∧ v ≤ 4 := fun v hv => let ⟨i, _, hi⟩ := mem_image.mp hv
    let hb := isVanEckFrom_periodic_pos_and_le f M_0 k 6 h_rec hk h16 h_per i
    ⟨hi ▸ hb.1, Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ (lt_of_le_of_ne (hi ▸ hb.2)
      (hne hv h6))) (hne hv (b02_f5_six_helpers f M_0 k h_rec hk h_per).2.2.2.2.2))⟩
  have h1not : 1 ∉ S := fun h1 =>
    let hle : ∀ i ∈ range 6, f (k + i) + (if f (k + i) = 1 then 3 else 0) ≤ 4 := fun i hi =>
      if h : f (k + i) = 1 then le_of_eq (by { rw [h, if_pos rfl] })
      else (congrArg (f (k + i) + ·) (if_neg h)).symm ▸ (hbnd _ (mem_image_of_mem _ hi)).2
    let q := (sum_eq_sum_iff_of_le hle).mp (by { rw [sum_add_distrib, sum_ite, sum_const,
      sum_const_zero, add_zero, smul_eq_mul, ← periodMult, hm2 1 h1, sum_const, card_range,
      smul_eq_mul, (isVanEckFrom_periodic_sum_eq_card_mul_period f M_0 k 6 h_rec hk h16 h_per).trans
        (congrArg (· * 6) hcard)] })
    Nat.not_succ_le_self 2 (hcard.symm.le.trans ((card_le_card fun _ hv => (mem_image.mp hv).elim
      fun i ⟨r, e⟩ => e ▸ mem_insert.mpr (if h : f (k + i) = 1 then Or.inl h else Or.inr
      (mem_singleton.mpr (by { rw [← q i r, if_neg h, add_zero] })))).trans (card_insert_le 1 {4})))
  have hS : S.Nonempty := card_pos.mp (hcard.symm ▸ Nat.succ_pos 2)
  exact b02_f5_234_absurd f M_0 k h_rec hk h_per (fun v hv => ⟨lt_of_le_of_ne (hbnd v hv).1
    (hne hv h1not).symm, (hbnd v hv).2⟩) ((le_antisymm (hbnd _ (max'_mem _ hS)).2 (Nat.lt_of_not_ge
    (fun h3 => not_le_of_gt (Nat.lt_succ_self 6) (le_trans (hm2 _ (max'_mem S hS) ▸
      b02_f1_nonconst_strict_max_oversaturation f M_0 k 6 h_rec hk h16 h_per hS (hcard.symm ▸
        Nat.le_succ 2)) (Nat.mul_le_mul_left 2 h3))))) ▸ max'_mem S hS) }

/-- **Search-Free Period-`6` Rigidity**: every `6`-periodic tail of `IsVanEckFrom` is `≡ 1`. -/
theorem b02_f5_period_six_const_one_algebraic : ∀ t, f (k + t) = 1 := by {
  exact fun t => by_contra (fun ht => if h6 : 6 ∈ periodAlphabet f k 6 then
    b02_f5_period_six_with_six_impossible f M_0 k h_rec hk h_per h6
  else b02_f5_period_six_without_six_impossible f M_0 k h_rec hk h_per ⟨t, ht⟩ h6) }
