/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B08 / Facet F3: Pruned Cyclic CSP Soundness & Kernel-Certified `P = 13` Rigidity (`[D3]`).
-/
import Crystals.B08.F1
import Crystals.B08.F2

open R10Sub01

/-- Certify that every `P`-periodic Van Eck tail (`P ≥ 4`) with `minV ≤ P / 2` equals `const 1`. -/
def b08_f3_checkCyclePruned (P : ℕ) : Bool :=
  allRangePrim (fun minV =>
    forceNatPrim (Nat.sub (Nat.sub P 1) minV) (fun u0 =>
      b08_f1_cspSearchPruned P minV (Nat.sub P 1) [minV] (.cons 0 minV .nil) .nil [u0] [minV] 0))
    1 (Nat.div P 2)

/-- Inductive soundness of `b08_f1_cspSearchPruned` on remaining depth `rem < P`. -/
lemma b08_f3_cspSearchPruned_loop_sound (f : ℕ → ℕ) (M_0 k P mV rem : ℕ)
    (hrec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 4 ≤ P) (hm1 : 1 ≤ mV) (hrem : rem < P)
    (hper0 : ∀ t, f (k + t) = f (k + P + t)) (hmin : ∀ t, mV ≤ f (k + t))
    (hnc : ∃ i < P, f (k + i) ≠ 1) (fc bn : PairList) (u sv : List ℕ) (pc : ℕ)
    (hf : ValidForced P (fun t => f (k + t)) fc) (hb : ValidBanned P (fun t => f (k + t)) bn)
    (hu : ValidUsed P (P - rem - 1) (fun t => f (k + t)) u)
    (hv : b08_f1_ValidPartial P (P - rem) (fun t => f (k + t)) sv pc)
    (hok : b08_f1_cspSearchPruned P mV rem (revInit (P - rem) (fun t => f (k + t)))
      fc bn u sv pc = true) : False := by {
  have hP2 : 2 ≤ P := Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hP)
  have hP1 : 1 ≤ P := Nat.le_trans (Nat.le_succ 1) hP2
  induction rem generalizing fc bn u sv pc with
  | zero =>
    simp only [Nat.sub_zero, b08_f1_cspSearchPruned] at hok
    have hpc := (b08_f1_periodic_partial_bounds f M_0 k P P hrec hk hP2 (Nat.le_refl P) hper0
      sv pc (Nat.sub_zero P ▸ hv)).2.2.2 rfl
    rw [nat_blt_beq_helpers.2.1 pc 1 hpc, cond_false] at hok
    exact noCycleSearch_base_contra P (fun t => f (k + t)) hP
      (fun t => (hper0 t).trans (congrArg f (Nat.add_assoc k P t)))
      (shifted_periodic_step_spec f M_0 k P 0 hrec hk hP1 hper0) hnc hok
  | succ r ih =>
    rcases b08_f1_cspSearchPruned_step f M_0 k P mV r hrec hk hP hm1 hrem hper0 hmin fc bn u sv pc
      hf hb hu hv hok with ⟨nf, nb, nu, ns, np, hnf, hnb, hnu, hnv, hnext⟩
    exact ih (Nat.lt_of_succ_lt hrem) nf nb nu ns np hnf hnb hnu hnv hnext }

/-- **Full Soundness of `b08_f3_checkCyclePruned`**: if `b08_f3_checkCyclePruned P = true`
(`4 ≤ P`), then every `P`-periodic tail of `IsVanEckFrom f M_0` (`M_0 ≤ k`) is identically `1`. -/
theorem b08_f3_cspSearchPruned_sound (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 4 ≤ P) (hper : ∀ t, f (k + t) = f (k + P + t))
    (hcert : b08_f3_checkCyclePruned P = true) : ∀ t, f (k + t) = 1 := by {
  have hP1 : 1 ≤ P := Nat.le_trans (by { decide }) hP
  let S := (Finset.range P).image (fun i => f (k + i))
  by_cases hcard : S.card ≤ 1
  · exact isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P hrec hk hP1 hper hcard
  · exfalso
    have h2 : 2 ≤ S.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hcard)
    have hS : S.Nonempty := ⟨f (k + 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hP1)⟩
    have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P hrec hk hP1 hper hS h2
    have hmh := (isVanEckFrom_periodic_two_mul_min_le_period f M_0 k P hrec hk hP1 hper hS h2).2
    rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨im, him_m, him_eq⟩
    rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨ix, hix_m, hix_eq⟩
    let m := S.min' hS
    let g : ℕ → ℕ := fun t => f (k + im + t)
    have hm1 := Eq.subst him_eq (isVanEckFrom_periodic_pos_and_le f M_0 k P hrec hk hP1 hper im).1
    have hps : ∀ t, f (k + im + t) = f (k + im + P + t) := fun t =>
      (congrArg f (Nat.add_assoc k im t)).trans ((hper (im + t)).trans (congrArg f
        ((Nat.add_assoc (k + P) im t).symm.trans (congrArg (· + t) (Nat.add_right_comm k P im)))))
    have hall := memNatPrim_and_allRangePrim_spec.2 _ 1 (P / 2) m hm1
      (Nat.add_comm (P / 2) 1 ▸ Nat.lt_succ_of_le hmh) hcert
    simp only [forceNatPrim_eq, Nat.sub_eq] at hall
    have hp1 : P - (P - 1) = 1 := Nat.sub_sub_self hP1
    have hneP : g 0 ≠ P := him_eq.trans_ne (Nat.ne_of_lt
      (Nat.lt_of_le_of_lt hmh (Nat.div_lt_self hP1 (Nat.le_refl 2))))
    have hv1 : b08_f1_ValidPartial P 1 g [m] 0 := ⟨List.nodup_singleton _, fun v hv =>
      ⟨0, Nat.zero_lt_one, him_eq.trans (List.mem_singleton.mp hv).symm⟩, by {
        simp only [Finset.range_one, Finset.filter_singleton, if_neg hneP, Finset.card_empty] }⟩
    exact b08_f3_cspSearchPruned_loop_sound f M_0 (k + im) P m (P - 1) hrec
      (Nat.le_trans hk (Nat.le_add_right k im)) hP hm1 (Nat.sub_lt hP1 Nat.zero_lt_one) hps
      (shifted_periodic_min_bound f k P im hP1 hper hS)
      (shifted_periodic_exists_ne_one f k P im ix hP1 hper (Finset.mem_range.mp him_m)
        (Finset.mem_range.mp hix_m) (Nat.ne_of_gt
          (hix_eq.symm ▸ Nat.lt_trans (Nat.lt_of_le_of_lt hm1 hsw.1) hsw.2.1)))
      (.cons 0 m .nil) .nil [P - 1 - m] [m] 0 ⟨⟨hP1, hm1, him_eq⟩, trivial⟩ trivial
      (init_validUsed_last P m g hP hmh
        (fun t => (hps t).trans (congrArg f (Nat.add_assoc (k + im) P t))) him_eq
        (shifted_periodic_disp_inj f M_0 k P im hrec hk hper))
      ((congrArg (fun n => b08_f1_ValidPartial P n g [m] 0) hp1).mpr hv1)
      ((congrArg (fun rp => b08_f1_cspSearchPruned P m (P - 1) rp (.cons 0 m .nil) .nil
        [P - 1 - m] [m] 0) (hp1.symm ▸ congrArg (· :: []) him_eq)).trans hall) }

/-- Kernel-verified pruned cyclic CSP certificate for period `P = 13`. -/
lemma b08_f3_checkCyclePruned_13 : b08_f3_checkCyclePruned 13 = true := by {
  decide +kernel }

/-- **Kernel-Certified Period-`13` Rigidity (`[D3]` Frontier Push)**: every `13`-periodic tail of
`IsVanEckFrom f M_0` (`M_0 ≤ k`) is identically `1`. -/
theorem b08_f3_periodic_13_const_one (f : ℕ → ℕ) (M_0 k : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hper : ∀ t, f (k + t) = f (k + 13 + t)) : ∀ t, f (k + t) = 1 := by {
  exact b08_f3_cspSearchPruned_sound f M_0 k 13 hrec hk (by { decide }) hper
    b08_f3_checkCyclePruned_13 }

/-- **Certified Periodic-Tail Rigidity for `1 ≤ P ≤ 13`**: combines `R10Sub01` (`P ≤ 12`) with the
kernel-certified `P = 13` theorem so every `P`-periodic tail (`1 ≤ P ≤ 13`) is identically `1`. -/
theorem b08_f3_periodic_le_13_const_one (f : ℕ → ℕ) (M_0 k P : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP13 : P ≤ 13) (hper : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  rcases Nat.eq_or_lt_of_le hP13 with rfl | hlt13
  · exact b08_f3_periodic_13_const_one f M_0 k hrec hk hper
  · exact isVanEckFrom_periodic_le_twelve_is_const_one f M_0 k P hrec hk hP1
      (Nat.le_of_lt_succ hlt13) hper }

/-- **`F1 × F2` Unified Non-Periodicity Through `P ≤ 13`**: no `PostCutTwoFree` sequence (via
`b08_f2_stutter_and_zero_joint_slack`) and no `(1, 1)`-free `IsVanEckFrom` (including
`vanEckNthTerm`) can enter a `P`-periodic tail for any `1 ≤ P ≤ 13`. -/
theorem b08_f3_no_periodic_le_13_postCut_and_vanEck :
    (∀ (g : ℕ → ℕ) (M_0 A k P : ℕ), PostCutTwoFree g M_0 A → M_0 ≤ k → 1 ≤ P → P ≤ 13 →
      ¬ (∀ t, g (k + t) = g (k + P + t))) ∧
    (∀ (f : ℕ → ℕ) (M_0 k P : ℕ), IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 13 →
      ¬ (f k = 1 ∧ f (k + 1) = 1) → ¬ (∀ t, f (k + t) = f (k + P + t))) ∧
    (∀ P k : ℕ, 1 ≤ P → P ≤ 13 →
      ¬ (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t))) := by {
  have hno11 : ∀ (f : ℕ → ℕ) (M_0 k P : ℕ), IsVanEckFrom f M_0 → M_0 ≤ k → 1 ≤ P → P ≤ 13 →
      ¬ (f k = 1 ∧ f (k + 1) = 1) → ¬ (∀ t, f (k + t) = f (k + P + t)) :=
    fun f M_0 k P hrec hk hP1 hP13 h11 hper =>
      let hc := b08_f3_periodic_le_13_const_one f M_0 k P hrec hk hP1 hP13 hper
      h11 ⟨Nat.add_zero k ▸ hc 0, hc 1⟩
  refine ⟨fun g M_0 A k P hT hk hP1 hP13 hper => ?_, hno11, fun P k hP1 hP13 =>
    hno11 vanEckNthTerm 0 k P (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k) hP1 hP13
      (vanEck_no_consecutive_ones k)⟩
  have hc := b08_f3_periodic_le_13_const_one g M_0 k P hT.rec_from hk hP1 hP13 hper
  let a := max A k
  have hge1 : ∀ n, k ≤ n → g n = 1 := fun n hkn => Nat.add_sub_of_le hkn ▸ hc (n - k)
  have hka : k ≤ a := Nat.le_max_right A k
  have hslack := (b08_f2_stutter_and_zero_joint_slack hT a 5 (Nat.le_max_left A k)
    (fun t _ _ => (hge1 (a + t + 1) (Nat.le_trans hka
      (Nat.le_trans (Nat.le_add_right a t) (Nat.le_succ _)))).trans_ne Nat.one_ne_zero)).1
  have hflt : (Finset.Icc (a + 1) (a + 5)).filter (fun n => g n = 1) = Finset.Icc (a + 1) (a + 5) :=
    Finset.filter_true_of_mem (fun n hn => hge1 n (Nat.le_trans hka
      (Nat.le_trans (Nat.le_succ a) (Finset.mem_Icc.mp hn).1)))
  rw [hflt, Nat.card_Icc, Nat.add_right_comm a 5 1, Nat.add_sub_cancel_left] at hslack
  exact absurd (Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_add_right 5 _)) hslack)
    (by { decide }) }
