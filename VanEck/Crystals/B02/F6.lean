/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT. Crystal B02 / F6. -/
import Crystals.B02.F3
import Crystals.B02.F4
import Crystals.B02.F5
open R10Sub02 Finset
open Nat (succ_pos le_add_left le_of_lt_succ not_succ_le_self lt_succ_self mod_lt ModEq)
variable (f M_0 k) (hR : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : ∀ t, f (k + t) = f (k + 7 + t))
include hR hk hP
/-- Period-`7` wrap, lookback link, `1/2`-step gaps, `6 ∉ S`, mod-`7` shift, and 2-fiber rule. -/
lemma b02_f6_helpers : (∀ a, f (k + (a + 7)) = f (k + a)) ∧ (∀ a d, d ≤ 7 → f (k + (a + 1)) = d →
    f (k + (a + (7 - d))) = f (k + a) ∧ ∀ j, 7 - d < j → j < 7 → f (k + (a + j)) ≠ f (k + a)) ∧
    (∀ a, f (k + a) = f (k + (a + 1)) → f (k + (a + 2)) = 1) ∧ (∀ a, f (k + a) = f (k + (a + 2)) →
      f (k + (a + 1)) ≠ f (k + (a + 2)) → f (k + (a + 3)) = 2) ∧ 6 ∉ periodAlphabet f k 7 ∧ (∀ t,
    f (k + t) = f (k + t % 7)) ∧ ∀ v, periodMult f k 7 v = 2 → ∀ u : Fin 7, f (k + u.val) = v → ∀ s,
    s % 7 ≠ 0 → f (k + (u.val + s)) = v → ∀ d, s % 7 < d % 7 → f (k + (u.val + d)) ≠ v := by {
  let hw a : f (k + (a + 7)) = f (k + a) := by { rw [add_comm a 7, ← add_assoc, ← hP] }
  let hlk a d (hle : d ≤ 7) (hfa : f (k + (a + 1)) = d) := (shifted_periodic_step_spec _ _ _ 7 0 hR
    hk (succ_pos 6) hP (a + 7) (le_add_left 7 a)).elim fun _ ⟨_, _, hfd, heq, hno⟩ =>
    let hs := (congrArg (a + 7 - ·) (hfd.symm.trans ((congrArg (f <| k + ·) (add_right_comm a 7 1)
      ).trans ((hw (a + 1)).trans hfa)))).trans (Nat.add_sub_assoc hle a)
    And.intro ((congrArg (f <| k + ·) hs).symm.trans (heq.trans (hw a))) (fun j h1 h2 => hw a ▸
      hno (a + j) (hs.symm ▸ Nat.add_lt_add_left h1 a) (Nat.add_lt_add_left h2 a))
  let hg a d (hd : 0 < d) he hno := (isVanEckFrom_eq_gap_of_consec _ _ (k + a) (k + a + d) hR
    (le_trans hk (le_trans (Nat.le_add_right k a) (Nat.le_add_right _ d)))
      (Nat.lt_add_of_pos_right hd) he hno).trans (Nat.add_sub_cancel_left (k + a) d)
  let hg1 a he := hg a 1 zero_lt_one he fun _ h1 h2 => absurd h2 (not_lt.mpr h1)
  have hm := (periodic_mod_and_mult_one_iff f k 7 (succ_pos 6) hP).1
  exact ⟨hw, hlk, hg1, fun a he h1 => hg a 2 zero_lt_two he (fun _ ha hb => (le_antisymm
    (le_of_lt_succ hb) ha).symm ▸ h1), fun h6 => (mem_image.mp h6).elim fun i ⟨_, hi⟩ =>
    let st t ht := (hlk t 6 (Nat.le_succ 6) ht).1.symm.trans ht
    by { cases (((hw i).trans hi).symm.trans (hg1 (i + 5) ((st (i + 5) (st (i + 6) ((hw i).trans
      hi))).trans (st (i + 6) ((hw i).trans hi)).symm))) }, hm, fun v hmv u hu s hs hus d hlt hd =>
    let p c : Fin 7 := ⟨(u.val + c) % 7, mod_lt _ (succ_pos 6)⟩
    let h0 {c} (e : p c = u) := ModEq.add_left_cancel' (b := 0) u.val
      ((congrArg Fin.val e).trans (Nat.mod_eq_of_lt u.isLt).symm)
    let hU : {u, p s} = univ.filter (fun x : Fin 7 => f (k + x.val) = v) := eq_of_subset_of_card_le
      (insert_subset (mem_filter.mpr ⟨mem_univ _, hu⟩) (singleton_subset_iff.mpr (mem_filter.mpr
        ⟨mem_univ _, hm _ ▸ hus⟩))) (by { rw [b02_f1_fiber_card_eq_periodMult, hmv, card_pair fun e
          => hs (h0 e.symm)] })
    (mem_insert.mp (hU ▸ mem_filter.mpr ⟨mem_univ (p d), hm _ ▸ hd⟩)).elim (fun e => ne_of_gt
      (Nat.zero_lt_of_lt hlt) (h0 e)) fun e => ne_of_gt hlt (ModEq.add_left_cancel' u.val
        (congrArg Fin.val (mem_singleton.mp e : p d = p s)))⟩ }

/-- In any `7`-periodic tail with `|S| = 3` and `7 ∉ S`, every symbol satisfies `v ≤ 4`. -/
lemma b02_f6_card3_le4 (hc3 : (periodAlphabet f k 7).card = 3) (h7 : 7 ∉ periodAlphabet f k 7) :
    ∀ v ∈ periodAlphabet f k 7, v ≤ 4 := by {
  rcases b02_f6_helpers _ _ _ hR hk hP with ⟨hw, hlk, g1, g2, h6, hm, _⟩
  let S := periodAlphabet f k 7
  let hmem t : f (k + t) ∈ S := hm t ▸ mem_image_of_mem _ (mem_range.mpr (mod_lt t (succ_pos 6)))
  let h5p a (h5 : f (k + (a + 1)) = 5) := let hl := hlk a 5 (le_add_left 5 2) h5
    let n5 : f (k + a) ≠ 5 := fun e => by { cases (e ▸ hl.1).symm.trans (g1 a (e.trans h5.symm)) }
    let hf3 := g2 a hl.1.symm fun e => n5 (hl.1.symm.trans (e.symm.trans h5))
    And.intro hf3 (And.intro n5 (And.intro (fun e : f (k + a) = 2 => hl.2 3 (lt_succ_self 2)
      (le_add_left 4 3) (hf3.trans e.symm)) hl.2))
  exact fun v hv => (mem_image.mp hv).elim fun j ⟨_, hj⟩ =>
    let st {n : ℕ} h (q : n.succ ∉ S) := le_of_lt_succ (lt_of_le_of_ne h fun e => q (e ▸ hv))
    st (st (st (hj ▸ (isVanEckFrom_periodic_pos_and_le _ _ _ _ hR hk (succ_pos 6) hP j).2) h7) h6)
      fun h5 => (mem_image.mp h5).elim fun i ⟨_, hi⟩ =>
    let hp := h5p (i + 6) ((hw i).trans hi)
    let h25 t (ht : f (k + t) ≠ f (k + (i + 6))) := (mem_insert.mp ((mem_insert.mp
      ((eq_of_subset_of_card_le (insert_subset (hmem _) (insert_subset (hp.1 ▸ hmem _)
        (singleton_subset_iff.mpr h5))) (by { rw [hc3, card_insert_of_notMem fun h => (mem_insert.mp
          h).elim hp.2.2.1 fun e => hp.2.1 (mem_singleton.mp e), card_pair fun e => by { cases e }]
        }) : {f (k + (i + 6)), 2, 5} = S) ▸ hmem t)).resolve_left ht)).imp_right mem_singleton.mp
    ((g1 (i + 9) (hp.1.trans ((h25 (i + 10) (hp.2.2.2 4 (le_add_left 3 1) (le_add_left 5 2)))
      |>.resolve_right fun q => (h5p (i + 9) q).2.2.1 hp.1).symm)) ▸ h25 (i + 11) (hp.2.2.2 5
      (le_add_left 3 2) (le_add_left 6 1))).elim (fun e => by { cases e }) fun e => by { cases e } }

/-- **No `7` in a `7`-Periodic Tail**: `mult(7) = 2`, step-`2` yields `2 = 1`, else `2 * r = 7`. -/
theorem b02_f6_period_seven_with_seven_impossible (h7 : 7 ∈ periodAlphabet f k 7) : False := by {
  rcases b02_f6_helpers _ _ _ hR hk hP with ⟨_, _, g1, g2, _, hm, hfib2⟩
  let ⟨h17, h27⟩ := And.intro (succ_pos 6) (le_add_left 2 5)
  have hf4 := b02_f4_period_in_S_forces_extra_repeated _ _ _ _ hR hk h27 hP h7
  have h72 : 7 ∈ repeatedSymbols f k 7 := mem_filter.mpr ⟨h7,
    (isVanEckFrom_periodic_mult_period_ne_one_and_le_half _ _ _ _ hR hk h27 hP).2.2.1 h7⟩
  have h7e := card_erase_add_one h72
  have hs4 := (isVanEckFrom_periodic_singleton_card_eq_mult_period _ _ _ _ hR hk h17 hP).1.symm ▸
    (periodAlphabet_partition_and_sum_mult f k 7).2.2.2.1.symm.trans (le_antisymm
      (le_of_mul_le_mul_left (isVanEckFrom_periodic_odd_extremal _ _ _ _ hR hk h27 rfl hP).1
        zero_lt_two) hf4.2.1)
  have hm7 := le_antisymm (le_of_add_le_add_right ((Nat.add_le_add_left (h7e ▸ Nat.succ_le_succ
    (card_pos.mpr hf4.1)) _).trans_eq hs4 : _ ≤ 2 + 2)) (mem_filter.mp h72).2
  rcases card_eq_one.mp (Nat.succ.inj (h7e.trans (add_left_cancel (hm7 ▸ hs4)))) with ⟨r, hr⟩
  let hrep t ht (ht1 : f (k + (t + 1)) ≠ 7) := mem_singleton.mp (hr ▸ mem_erase.mpr ⟨ht,
    (mem_union.mp ((periodAlphabet_partition_and_sum_mult f k 7).2.1 ▸ (hm t ▸ mem_image_of_mem _
      (mem_range.mpr (mod_lt t h17)) : f (k + t) ∈ periodAlphabet f k 7))).resolve_left fun hs1 =>
      ht1 ((hm _).trans ((congrArg (f <| k + ·) (Nat.mod_add_mod t 7 1)).symm.trans
        (((isVanEckFrom_periodic_next_eq_period_iff_mult_one _ _ _ _ hR hk h17 hP).1
          ⟨t % 7, mod_lt t h17⟩).mpr (hm t ▸ (mem_filter.mp hs1).2))))⟩)
  let hna u h e := b02_f2_period_occ_not_adjacent _ _ _ _ hR hk h27 hP u h (hm _ ▸ e)
  let h7g (u : Fin 7) (hu : f (k + u.val) = 7) := hrep (u.val + 1) (hna u hu) fun hu2 =>
    let h3 := g2 u.val (hu.trans hu2.symm) (hu2.symm ▸ hna u hu)
    let n := hfib2 7 hm7 u hu 2 (fun e => by { cases e }) hu2
    let ⟨n4, n5⟩ := And.intro (n 4 (le_add_left 3 1)) (n 5 (le_add_left 3 2))
    let hr2 := (hrep (u.val + 3) (fun e => by { cases h3.symm.trans e }) n4).symm.trans h3
    by { cases (((hrep (u.val + 5) n5 (n 6 (le_add_left 3 3))).trans hr2).symm.trans
      (g1 (u.val + 3) (h3.trans ((hrep (u.val + 4) n4 n5).trans hr2).symm))) }
  have hs := (b02_f1_fiber_next_gap_sum_eq_period _ _ _ _ 7 hR hk h17 hP h7).symm.trans
    (sum_eq_card_nsmul fun u hu' => (hm _).symm.trans (h7g u ((mem_filter (a := u)).mp hu').2))
  rw [b02_f1_fiber_card_eq_periodMult, hm7, smul_eq_mul] at hs
  cases (congrArg (· % 2) hs).trans (Nat.mul_mod_right 2 r) }

/-- **No Non-Constant `7`-Periodic Tail Avoiding `7`**: `F3` forces `m(4) = 2` and `4, 4`. -/
theorem b02_f6_period_seven_without_seven_impossible (hnc : ∃ t, f (k + t) ≠ 1)
    (h7 : 7 ∉ periodAlphabet f k 7) : False := by {
  let S := periodAlphabet f k 7
  rcases b02_f6_helpers _ _ _ hR hk hP with ⟨_, hlk, _, _, _, hm, hfib2⟩
  have hc3 : S.card = 3 := (fun h => le_antisymm (h.2.2.2.2.1 h7).2.1 h.1)
    (isVanEckFrom_periodic_nonconst_half_period_cap _ _ _ _ hR hk (le_add_left 2 5) hP hnc)
  have hS : S.Nonempty := card_pos.mp (hc3.symm ▸ succ_pos 2)
  have hf4 := b02_f4_card_three_singleton_free _ _ _ _ hR hk (le_add_left 2 5) hP hS hc3
  have hle4 := b02_f6_card3_le4 _ _ _ hR hk hP hc3 h7
  have h4 : 4 ∈ S := (le_antisymm (hle4 _ (max'_mem S hS)) hf4.2.2.2.2) ▸ max'_mem S hS
  have hm4 : periodMult f k 7 4 = 2 := le_antisymm (le_of_not_gt fun h3 => by {
    have he := b02_f3_weighted_mult_sum_eq_card_mul_period _ _ _ _ hR hk (succ_pos 6) hP
    have hs := (periodAlphabet_partition_and_sum_mult f k 7).2.2.2.2.2
    rw [← add_sum_erase _ _ h4] at he hs
    have q : 4 = ∑ _ ∈ S.erase 4, 2 := by { rw [sum_const, card_erase_of_mem h4, hc3, smul_eq_mul] }
    let hge v (hv : v ∈ S.erase 4) := hf4.2.2.1 v (mem_of_mem_erase hv)
    have h4s : ∑ v ∈ S.erase 4, periodMult f k 7 v = 4 := le_antisymm (le_of_add_le_add_left
      ((Nat.add_le_add_right h3 _).trans_eq hs : 3 + _ ≤ 3 + 4)) (q.trans_le (sum_le_sum hge))
    rw [hc3, add_right_cancel (c := 3) ((congrArg (_ + ·) h4s.symm).trans hs), sum_congr rfl fun v
      h => congrArg (v * ·) ((sum_eq_sum_iff_of_le hge).mp (q.symm.trans h4s.symm) v h).symm,
      ← sum_mul] at he
    cases ((Nat.mul_mod_right 2 _).symm.trans (congrArg (· % 2) ((mul_comm 2 _).trans
      ((add_mul 6 _ 2).trans he)))) }) (hf4.2.2.1 4 h4)
  have hs := (b02_f1_fiber_next_gap_sum_eq_period _ _ _ _ 4 hR hk (succ_pos 6) hP h4).symm.trans_le
    (sum_le_sum fun u hu' => let hu := ((mem_filter (a := u)).mp hu').2
      le_of_lt_succ (lt_of_le_of_ne (hle4 _ (mem_image_of_mem _ (mem_range.mpr (mod_lt (u.val + 1)
        (succ_pos 6))))) fun hu1 => hfib2 4 hm4 u hu 1 (fun e => by { cases e }) ((hm _).trans hu1)
          3 (le_add_left 2 1) ((hlk u.val 4 (le_add_left 4 3) ((hm _).trans hu1)).1.trans hu)))
  rw [sum_const, b02_f1_fiber_card_eq_periodMult, hm4, smul_eq_mul] at hs
  exact not_succ_le_self 6 hs }

/-- **Search-Free Purely Algebraic Period-`7` Rigidity**: every `7`-periodic tail is `≡ 1`. -/
theorem b02_f6_period_seven_const_one_algebraic : ∀ t, f (k + t) = 1 := by {
  exact fun t => by_contra fun ht => if h7 : 7 ∈ periodAlphabet f k 7 then
    b02_f6_period_seven_with_seven_impossible _ _ _ hR hk hP h7
  else b02_f6_period_seven_without_seven_impossible _ _ _ hR hk hP ⟨t, ht⟩ h7 }

omit hP in
/-- **Purely Algebraic `1 ≤ P ≤ 7` Rigidity**: every `P`-periodic tail (`1 ≤ P ≤ 7`) is `≡ 1`. -/
theorem b02_f6_algebraic_period_le_seven_const_one (P : ℕ) (hP1 : 1 ≤ P) (hP7 : P ≤ 7)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) : ∀ t, f (k + t) = 1 := by {
  exact (Nat.eq_or_lt_of_le hP7).elim (fun h => b02_f6_period_seven_const_one_algebraic _ _ _ hR hk
    (h ▸ h_per)) fun h => (Nat.eq_or_lt_of_le (le_of_lt_succ h)).elim (fun h =>
      b02_f5_period_six_const_one_algebraic _ _ _ hR hk (h ▸ h_per)) fun h =>
    b02_f4_period_le_five_const_one _ _ _ P hR hk hP1 (le_of_lt_succ h) h_per }
