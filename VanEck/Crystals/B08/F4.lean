/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT. Crystal B08/F4 (`P = 14`). -/
import Crystals.B08.F1
import Crystals.B08.F2
open R10Sub01 R10Sub02

/-- Single `(mV, g0, d)` first-step shard of `b08_f1_cspSearchPruned` from `g 0 = g0, g 1 = d`. -/
def b08_f4_cspShard (P mV g0 d : ℕ) (bn : PairList) : Bool :=
  forceNatPrim (Nat.mod (Nat.sub (Nat.add (Nat.sub P 1) P) g0) P) fun u0 => tryUnseenCSP
    (b08_f1_pruneStep P mV 1 (b08_f1_cspSearchPruned P mV (Nat.sub P 2)) [g0]
      (cond (Nat.beq g0 P) 1 0)) P mV 1 0 g0 d [g0] (.cons 0 g0 .nil) bn [u0]

/-- Half-gap `P ∉ S` / `P ∈ S` split cyclic CSP refuter built on `b08_f4_cspShard`. -/
def b08_f4_checkSplitCSP (P : ℕ) : Bool :=
  allRangePrim (fun mV => allRangePrim (fun d => b08_f4_cspShard P mV mV d (.cons 0 P .nil)) mV
    (Nat.sub (Nat.add (Nat.div P 2) 1) mV)) 1 (Nat.div P 2) &&
    allRangePrim (fun d => b08_f4_cspShard P 1 P d .nil) 1 (Nat.div P 2)

/-- Shift periodicity, cyclic-min rotation (`mV ∈ [1, P]`, `≤ P / 2` non-const) & half-gap. -/
theorem b08_f4_periodic_rotate_to_min (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 1 ≤ P) (hper : ∀ t, f (k + t) = f (k + P + t)) :
    (∀ i t, f (k + i + t) = f (k + i + P + t)) ∧ (∃ i < P, 1 ≤ f (k + i) ∧ f (k + i) ≤ P ∧
      (∀ t, f (k + i) ≤ f (k + t)) ∧ ((∃ t, f (k + t) ≠ 1) → f (k + i) ≤ P / 2)) ∧
    (∀ v, 2 ≤ periodMult f k P v → ∃ i < P, f (k + i) = v ∧ 1 ≤ f (k + i + 1) ∧
      f (k + i + 1) ≤ P / 2) := by {
  have hS := (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hP)).image (fun i => f (k + i))
  rcases Finset.mem_image.mp (Finset.min'_mem _ hS) with ⟨im, him, himeq⟩
  have ⟨h1, h2⟩ := isVanEckFrom_periodic_pos_and_le f M_0 k P hrec hk hP hper im
  refine ⟨fun i t => (Nat.add_assoc k i t).symm ▸ (by { ring } : k + P + (i + t) = k + i + P + t) ▸
    hper (i + t), ⟨im, Finset.mem_range.mp him, h1, h2, himeq.symm ▸ shifted_periodic_min_bound _ k
    P 0 hP hper hS, fun ⟨t, ht⟩ => himeq.symm ▸ (isVanEckFrom_periodic_two_mul_min_le_period _ _ k
    P hrec hk hP hper hS (Nat.lt_of_not_ge fun h => ht
      (isVanEckFrom_periodic_card_le_one_is_const_one _ _ k P hrec hk hP hper h t))).2⟩,
    fun v hv2 => ?_⟩
  suffices h : ∃ i j, i < P ∧ f (k + i) = v ∧ j < P + i ∧ f (k + j) = f (k + (P + i)) ∧
      P + i - j ≤ P / 2 from let ⟨i, j, hi, hfv, hjm, heq, hdh⟩ := h
    let ⟨d, hd1, hdP, hgd, _, hgn⟩ := shifted_periodic_step_spec f M_0 k P 0 hrec hk hP hper (P + i)
      (Nat.le_add_right P i)
    have hfi : f (k + i + 1) = d := ((by { ring } : k + (P + i + 1) = k + P + (i + 1)) ▸
      (Nat.add_assoc k i 1).symm ▸ hper (i + 1)).trans hgd
    ⟨i, hi, hfv, hfi.symm ▸ hd1, Nat.le_trans (hfi.symm ▸ Nat.le_of_not_lt fun hgt => hgn j
      ((Nat.sub_lt_iff_lt_add (Nat.le_trans hdP (Nat.le_add_right P i))).mpr (lt_of_eq_of_lt
        (Nat.add_sub_of_le (Nat.le_of_lt hjm)).symm (Nat.add_lt_add_left hgt j))) hjm heq) hdh⟩
  rcases Finset.one_lt_card.mp hv2 with ⟨a, ha, b, hb, hne⟩
  wlog hab : a < b generalizing a b
  · exact this b hb a ha hne.symm ((lt_or_gt_of_ne hne).resolve_left hab)
  have ⟨hbP, hfb⟩ := (Finset.mem_filter.mp hb).imp Finset.mem_range.mp id
  rcases le_or_gt (b - a) (P / 2) with hh | hh
  · exact ⟨b, P + a, hbP, hfb, Nat.add_lt_add_left hab P, (Nat.add_assoc k P a ▸ (hper a).symm
      ).trans ((Finset.mem_filter.mp ha).2.trans (hfb.symm.trans (Nat.add_assoc k P b ▸ hper b))),
      (Nat.add_sub_add_left P b a).symm ▸ hh⟩
  · exact ⟨a, b, Nat.lt_trans hab hbP, (Finset.mem_filter.mp ha).2, Nat.lt_of_lt_of_le hbP
      (Nat.le_add_right _ _), hfb.trans ((Finset.mem_filter.mp ha).2.symm.trans (Nat.add_assoc k P a
      ▸ hper a)), Nat.le_of_not_lt fun h => Nat.not_lt_of_ge ((Nat.sub_add_sub_cancel (Nat.le_trans
      (Nat.le_of_lt hbP) (Nat.le_add_right _ _)) (Nat.le_of_lt hab)).trans (Nat.add_sub_cancel P a)
      ▸ Nat.add_le_add h hh) (Nat.two_mul _ ▸ Nat.lt_mul_div_succ P (by { decide }))⟩ }

/-- `(mV, g0, d)`-sharded soundness wrapper on top of `b08_f1_cspSearchPruned_step`. -/
theorem b08_f4_cspSearchFromMin_sound (f : ℕ → ℕ) (M_0 k P mV : ℕ) (bn : PairList)
    (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 4 ≤ P) (hm1 : 1 ≤ mV)
    (hper0 : ∀ t, f (k + t) = f (k + P + t)) (hmin : ∀ t, mV ≤ f (k + t))
    (hnc : ∃ i < P, f (k + i) ≠ 1) (hbn : ValidBanned P (fun t => f (k + t)) bn)
    (hok : b08_f4_cspShard P mV (f k) (f (k + 1)) bn = true) : False := by {
  set g : ℕ → ℕ := fun t => f (k + t)
  have hP2 : 2 ≤ P := Nat.le_trans (by { decide }) hP
  have hP1 : 1 ≤ P := Nat.le_of_succ_le hP2
  have hper : ∀ t, g t = g (P + t) := fun t => (hper0 t).trans (congrArg f (Nat.add_assoc k P t))
  have hg := shifted_periodic_step_spec f M_0 k P 0 hrec hk hP1 hper0
  have hc := periodic_cyclic_neighbor_eq P g hP hper hg
  have hgP0 : g P = g 0 := Nat.add_zero P ▸ (hper 0).symm
  have hd0 := shifted_periodic_disp_inj f M_0 k P 0 hrec hk hper0
  simp only [b08_f4_cspShard, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq, nat_mod_eq] at hok
  rcases hg P (Nat.le_refl P) with ⟨d', _, _, hgd, hgp, hgn⟩
  let q := Nat.sub_lt hP1 Nat.zero_lt_one
  rcases tryUnseenCSP_sound _ P mV 1 g hP hm1 (Nat.le_refl 1) hP2 (Nat.le_trans hm1 (hmin 1))
      (fun t => ⟨hmin t, (hc.1 t).2⟩) hc.2 hd0 ((congrArg (fun x => g (x - g 1)) (Nat.zero_add P)
        ).trans (((hper 1).trans hgd).symm ▸ (hgp : g (P - d') = g P).trans hgP0)) (fun j hj1 hj2 =>
      hgP0 ▸ (hgn : ∀ j, P - d' < j → j < P → g j ≠ g P) j (Nat.zero_add P ▸ ((hper 1).trans hgd) ▸
      (hj1 : 0 + P - g 1 < j)) hj2) (.cons 0 (g 0) .nil) bn [_] ⟨⟨hP1, Nat.le_trans hm1 (hmin 0),
      rfl⟩, trivial⟩ hbn (fun u hu i _ hi e => Nat.ne_of_lt hi (hd0 i (Nat.lt_trans hi q) (P - 1) q
  ((e.trans (List.mem_singleton.mp hu)).trans (congrArg (fun x => (P - 1 + P - x) % P) ((congrArg g
      (Nat.sub_add_cancel hP1)).trans hgP0).symm)))) hok with ⟨nf, nb, nu, hnf, hnb, hnu, hp⟩
  rcases b08_f1_pruneStep_sound P mV 1 g hP hm1 hP2 (fun t => ⟨hmin t, (hc.1 t).2⟩) hc.2
      (b08_f1_periodic_partial_bounds f M_0 k P 2 hrec hk hP2 hP2 hper0) hnf hnb
      ⟨List.nodup_singleton _, fun _ hv => ⟨0, Nat.zero_lt_one, (List.mem_singleton.mp hv).symm⟩,
      (by { simp only [Bool.cond_eq_ite, Nat.beq_eq, Finset.card_filter, Finset.sum_range_one, g,
        Nat.add_zero] } : cond (Nat.beq (f k) P) 1 0 = _)⟩ hp with ⟨a', b', c', ha, hb, hr⟩
  let hs := (Nat.sub_sub_self hP2).symm
  exact (Nat.rec (motive := fun r => r < P → (∃ a b c d e, ValidForced P g a ∧ ValidBanned P g b ∧
      ValidUsed P (P - r - 1) g c ∧ b08_f1_ValidPartial P (P - r) g d e ∧ b08_f1_cspSearchPruned P
  mV r (revInit (P - r) g) a b c d e = true) → False) (fun _ ⟨_, _, _, d, e, _, _, _, v, h⟩ => by {
      simp only [Nat.sub_zero, b08_f1_cspSearchPruned, nat_blt_beq_helpers.2.1 e 1
        ((b08_f1_periodic_partial_bounds f M_0 k P P hrec hk hP2 (Nat.le_refl P) hper0 d e
          v).2.2.2 rfl), cond_false] at h
      exact noCycleSearch_base_contra P g hP hper hg hnc h }) (fun r ih hr ⟨a, b, c, d, e, ha,
      hb, hc', hd, h1⟩ => ih (Nat.lt_of_succ_lt hr) (b08_f1_cspSearchPruned_step f M_0 k P mV r hrec
      hk hP hm1 hr hper0 hmin a b c d e ha hb hc' hd h1)) (P - 2)) (Nat.sub_lt hP1 Nat.zero_lt_two)
    ⟨a', nb, nu, b', c', ha, hnb, congrArg (· - 1) hs ▸ hnu, hs ▸ hb, hs ▸ hr⟩ }

/-- Soundness of `b08_f4_checkSplitCSP P`: certifies every `P`-periodic tail (`4 ≤ P`) is `1`. -/
theorem b08_f4_periodic_const_one_of_split_cert (f : ℕ → ℕ) (M_0 k P : ℕ)
    (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 4 ≤ P) (hper : ∀ t, f (k + t) = f (k + P + t))
    (hcert : b08_f4_checkSplitCSP P = true) : ∀ t, f (k + t) = 1 := by {
  refine fun t => Classical.byContradiction fun ht => ?_
  have hP1 : 1 ≤ P := Nat.le_trans (by { decide }) hP
  have hmod := (periodic_mod_and_mult_one_iff f k P hP1 hper).1
  have hrot := b08_f4_periodic_rotate_to_min f M_0 k P hrec hk hP1 hper
  let hR := memNatPrim_and_allRangePrim_spec.2
  let hk' i₀ := Nat.le_trans hk (Nat.le_add_right k i₀)
  let hlt1 {x : ℕ} (h : x ≤ P / 2) : x < 1 + P / 2 := Nat.add_comm (P / 2) 1 ▸ Nat.lt_succ_of_le h
  let hn i h := shifted_periodic_exists_ne_one _ _ _ i _ hP1 hper h (Nat.mod_lt _ hP1) (hmod t ▸ ht)
  rcases Bool.and_eq_true_iff.mp hcert with ⟨hcNo, hcIn⟩
  by_cases hPin : P ∈ periodAlphabet f k P
  · rcases hrot.2.2 P ((isVanEckFrom_periodic_mult_period_ne_one_and_le_half _ _ _ _ hrec hk
      (Nat.le_trans (by { decide }) hP) hper).2.2.1 hPin) with ⟨i, hi, hf0, hf1lo, hf1hi⟩
    exact b08_f4_cspSearchFromMin_sound f M_0 (k + i) P 1 .nil hrec (hk' i) hP (Nat.le_refl 1)
      (hrot.1 i) (fun u => (isVanEckFrom_periodic_pos_and_le _ _ _ _ hrec (hk' i) hP1 (hrot.1 i)
      u).1) (hn i hi) trivial (hf0.symm ▸ hR _ 1 (P / 2) (f (k + i + 1)) hf1lo (hlt1 hf1hi) hcIn)
  · rcases hrot.2.1 with ⟨j0, hj0, hmV1, _, hmin0, hmVh⟩
    set mV := f (k + j0)
    rcases hrot.2.2 mV ((isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P hrec hk hP1
      hper).2.2.mp hPin mV (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj0))) with
      ⟨i₀, hi₀, hf0, _, hf1hi⟩
    exact b08_f4_cspSearchFromMin_sound f M_0 (k + i₀) P mV (.cons 0 P .nil) hrec (hk' i₀) hP hmV1
      (hrot.1 i₀) (fun u => Nat.add_assoc k i₀ u ▸ hmin0 (i₀ + u)) (hn i₀ hi₀) ⟨fun j _ _ hfj =>
      hPin (Finset.mem_image.mpr ⟨(i₀ + j) % P, Finset.mem_range.mpr (Nat.mod_lt _ hP1),
        ((Nat.add_assoc k i₀ j).symm ▸ hmod (i₀ + j)).symm.trans hfj⟩), trivial⟩ (hf0.symm ▸ hR _
      mV (P / 2 + 1 - mV) (f (k + i₀ + 1)) (Nat.add_assoc k i₀ 1 ▸ hmin0 (i₀ + 1))
      ((Nat.add_sub_of_le (Nat.le_succ_of_le (hmVh ⟨t, ht⟩))).symm ▸ Nat.lt_succ_of_le hf1hi)
      (hR _ 1 (P / 2) mV hmV1 (hlt1 (hmVh ⟨t, ht⟩)) hcNo)) }

/-- Full kernel-certified period-`14` rigidity (`[D3]`): every `14`-periodic tail is `1`. -/
theorem b08_f4_periodic_14_const_one (f : ℕ → ℕ) (M_0 k : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hper : ∀ t, f (k + t) = f (k + 14 + t)) : ∀ t, f (k + t) = 1 :=
  b08_f4_periodic_const_one_of_split_cert f M_0 k 14 hrec hk (by { decide }) hper
    (by { decide +kernel })

/-- No `PostCutTwoFree` sequence (`F2`) or `vanEckNthTerm` admits a `14`-periodic tail. -/
theorem b08_f4_postCutTwoFree_no_periodic_14 :
    (∀ g M A k, PostCutTwoFree g M A → A ≤ k → ¬ ∀ t, g (k + t) = g (k + 14 + t)) ∧
    (∀ k, ¬ ∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + 14 + t)) := by {
  refine ⟨fun g M A k hT hk hper => ?_, fun k hper => (fun h1 => vanEck_no_consecutive_ones k
    ⟨Nat.add_zero k ▸ h1 0, h1 1⟩) (b08_f4_periodic_14_const_one _ 0 k
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k) hper)⟩
  have h1 := b08_f4_periodic_14_const_one g M k hT.rec_from (Nat.le_trans (Nat.le_trans
    (Nat.le_add_right M 2) hT.cut_le) hk) hper
  exact Nat.not_le_of_lt (by { decide } : 3 * 0 + 8 < 2 * 5) ((Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun n h (h3 : 3 ≤ g n) => Nat.not_lt_of_ge ((Nat.add_sub_of_le
      (Nat.le_trans (Nat.le_succ _) (Finset.mem_Icc.mp h).1) ▸ h1 (n - k)) ▸ h3) (by { decide })))
    ▸ (b08_f2_stutter_and_zero_joint_slack hT k 5 hk (fun t _ _ => (Nat.add_assoc k t 1 ▸
      h1 (t + 1)).symm ▸ Nat.one_ne_zero)).2.2.2) }
