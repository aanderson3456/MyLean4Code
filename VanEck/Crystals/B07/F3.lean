import Crystals.B07.F1
import Crystals.B07.F2

/-! # Crystal B07 / Facet F3 — Unified Parametric Pre-Cut Unwinder Driver & Master Soundness -/

/-- Backward pre-cut unwinder filtering `bad` values and delegating leaves to `predTrieDFS`. -/
def b07_f3_unwindBadPreCut (bad : ℕ → Bool) (useTwoMUC : Bool) (d fuel z_0 zPrev : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | 0, k, kn, _, fb => forceNat (z_0 - zPrev) fun g0 =>
      let t0 := R07Sub01.seedKnown d kn k (z_0 - k) (trieSet d .empty 0 z_0)
      let free := (List.range k).filter fun p => Nat.ble 2 p &&
        !(match lookupHead p kn with | some 0 => true | _ => false) && !fb.any (Nat.beq p)
      forceNat (z_0 + 1) fun m0 => forceNat (fuel - 1) fun fl =>
        b07_f1_predTrieDFS bad useTwoMUC d fl m0 g0 t0 free
  | rem + 1, k, kn, nb, fb => match lookupHead k kn with
    | none => true
    | some v => forceNat (k - 1) fun m =>
        let rf := fun m' (_ : ℕ) => b07_f3_unwindBadPreCut bad useTwoMUC d fuel z_0 zPrev rem m'
        match lookupHead m kn with
        | some kv => if bad kv then true else R07Sub01.checkUnwindStep rf m v kv kn nb fb
        | none => (List.range m).all fun u =>
            if bad u then true else R07Sub01.checkUnwindStep rf m v u kn nb fb

/-- Parametric pre-cut verifier over `zPrev ∈ [1, z_0 - 1]` with `bad (z_0 - zPrev) = false`. -/
def b07_f3_unifiedPreCutCheck (bad : ℕ → Bool) (useTwoMUC : Bool) (d fuel steps z_0 : ℕ) : Bool :=
  (List.range z_0).all fun zPrev => if Nat.ble 1 zPrev && !bad (z_0 - zPrev) then
    let nb0 := if useTwoMUC && bad 2 && Nat.ble 2 fuel then
      [(z_0 - 1, z_0, z_0 - zPrev), (zPrev + 1, z_0, 0)] else [(zPrev + 1, z_0, 0)]
    b07_f3_unwindBadPreCut bad useTwoMUC d fuel z_0 zPrev steps z_0
      [(z_0, 0), (zPrev, 0), (1, 0), (0, 0)] nb0 [] else true

/-- **Backward Unwinder Soundness**: `b07_f3_unwindBadPreCut = true` refutes every valid state. -/
theorem b07_f3_unwindBadPreCut_sound {bad useTwoMUC f d fuel steps z_0 zPrev}
    (h_le : steps + 2 ≤ z_0) (hfl1 : 1 ≤ fuel) (hbnd : z_0 + fuel ≤ 2 ^ d) (hf0 : f 0 = 0)
    (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f (z_0 - (steps + 1)))
    (hno11 : ∀ j, z_0 ≤ j → j < z_0 + fuel → ¬ (f j = 1 ∧ f (j + 1) = 1))
    (hzp : 1 ≤ zPrev ∧ zPrev < z_0 ∧ lastOccBeforeFn f z_0 0 = some zPrev)
    (hba : ∀ r, z_0 - (steps + 1) ≤ r → r ≤ z_0 + fuel → bad (f r) = false) (rem : ℕ) :
    ∀ k kn nb fb, (z_0 - steps) + rem = k →
      b07_f3_unwindBadPreCut bad useTwoMUC d fuel z_0 zPrev rem k kn nb fb = true →
      b07_f2_ValidBadPreCut bad f d z_0 k kn nb fb → False := by {
  have h2b : 2 ≤ z_0 - steps := Nat.le_sub_of_add_le (Nat.add_comm steps 2 ▸ h_le)
  have hMs : (z_0 - (steps + 1)) + 1 = z_0 - steps := (congrArg (· + 1)
    (Nat.sub_add_eq z_0 steps 1)).trans (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) h2b))
  have hbw j h1 h2 := hba j h1 (Nat.le_trans h2 (Nat.add_le_add_left hfl1 z_0))
  induction rem with
  | zero =>
    intro k kn nb fb hk hu hv
    have hadd : (z_0 + 1) + (fuel - 1) = z_0 + fuel := (Nat.add_assoc z_0 1 (fuel - 1)).trans
      (congrArg (z_0 + ·) ((Nat.add_comm 1 (fuel - 1)).trans (Nat.sub_add_cancel hfl1)))
    simp only [b07_f3_unwindBadPreCut, forceNat_eq] at hu
    exact (b07_f1_predTrieDFS_sound_no_stutter bad useTwoMUC f d z_0 (fuel - 1) (z_0 + 1) _ _ _
      (fun m hm => h_rec m (Nat.le_trans (Nat.sub_le z_0 _) hm)) (hadd.symm ▸ hbnd)
      (fun j h1 h2 => hno11 j (Nat.le_of_succ_le h1) (hadd ▸ h2)) hu
      (R07Sub01.validOddTrie_of_preCut f d _ z_0 k (f k) zPrev kn nb fb hf0 hf1 hfz0 hv.hz0_lt
        h_rec (((Nat.add_zero _).symm.trans hk) ▸ hMs ▸ Nat.lt_succ_self _)
        (b07_f2_validBadPreCut_to_validPreCut hv hzp))).elim fun r hr => Bool.noConfusion ((hba r
      (Nat.le_trans (Nat.sub_le z_0 _) (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self z_0) hr.1)))
      (hadd ▸ hr.2.1)).symm.trans hr.2.2)
  | succ r ih =>
    intro k kn nb fb hk hu hv
    set m := (z_0 - steps) + r
    change m + 1 = k at hk
    subst hk
    have hm2 : 2 ≤ m := Nat.le_trans h2b (Nat.le_add_right _ r)
    have hmg := Nat.le_trans (Nat.le_trans (Nat.le_succ _) hMs.le) (Nat.le_add_right _ r)
    have hbm := hbw m hmg (Nat.le_trans (Nat.le_succ m) (Nat.le_trans hv.hrem_le (Nat.le_succ z_0)))
    simp only [b07_f3_unwindBadPreCut, hv.htail (m + 1) le_rfl hv.hrem_le, forceNat_eq,
      Nat.add_sub_cancel m 1] at hu
    refine b07_f2_checkUnwindStep_sound (fun m' (_ : ℕ) => b07_f3_unwindBadPreCut bad useTwoMUC d
      fuel z_0 zPrev r m') hf0 h_rec hmg hm2 hbw hf1 hv rfl (fun _ _ _ _ => ih m _ _ _ rfl) ?_
    cases hlk : lookupHead m kn with
    | some kv => simpa only [hlk, ← (R07Sub01.lookupHead_and_guards hv.hkn hv.hnb).1 m kv hlk, hbm,
        Bool.false_eq_true, ↓reduceIte] using hu
    | none =>
      simp only [hlk] at hu
      have hm1 := Nat.le_trans (Nat.le_succ 1) hm2
      exact (if_neg fun h => Bool.noConfusion (hbm.symm.trans h)).symm.trans (List.all_eq_true.mp hu
        (f m) (List.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_add_cancel hm1 ▸ isVanEckFrom_succ_le
          f _ (m - 1) h_rec (Nat.le_sub_of_add_le (hMs.symm ▸ Nat.le_add_right _ r)))
          (Nat.sub_lt hm1 Nat.zero_lt_one))))
}

/-- **Master Unified Pre-Cut Soundness**: every `IsVanEckFrom f (z_0 - (steps + 1))` with
`f 0 = f 1 = f z_0 = 0` and no `(1, 1)` stutter in `[z_0, z_0 + fuel)` hits `bad (f k) = true`. -/
theorem b07_f3_unifiedPreCutCheck_sound (bad : ℕ → Bool) (useTwoMUC : Bool) (f : ℕ → ℕ)
    (d fuel steps z_0 : ℕ) (h_le : steps + 2 ≤ z_0) (hfl1 : 1 ≤ fuel) (hbnd : z_0 + fuel ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f (z_0 - (steps + 1)))
    (hno11 : ∀ j, z_0 ≤ j → j < z_0 + fuel → ¬ (f j = 1 ∧ f (j + 1) = 1))
    (h_cert : b07_f3_unifiedPreCutCheck bad useTwoMUC d fuel steps z_0 = true) :
    ∃ k, z_0 - (steps + 1) ≤ k ∧ k ≤ z_0 + fuel ∧ bad (f k) = true := by {
  by_contra h_none
  have hba : ∀ k, z_0 - (steps + 1) ≤ k → k ≤ z_0 + fuel → bad (f k) = false :=
    fun k h1 h2 => Bool.eq_false_iff.mpr fun hb => h_none ⟨k, h1, h2, hb⟩
  have hz2 : 2 ≤ z_0 := Nat.le_trans (Nat.le_add_left 2 steps) h_le
  have hz1 : 1 ≤ z_0 := Nat.le_trans (Nat.le_succ 1) hz2
  cases hocc : lastOccBeforeFn f z_0 0 with
  | none => exact (lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc 1 hz2 hf1
  | some zPrev =>
    have hsp := lastOccBeforeFn_eq_some_spec f z_0 0 zPrev hocc
    have hzp1 : 1 ≤ zPrev := Nat.pos_of_ne_zero fun h0 => hsp.2.2 1 (h0 ▸ Nat.zero_lt_one) hz2 hf1
    have hgap : bad (z_0 - zPrev) = false := ((h_rec z_0 (Nat.sub_le z_0 _)).trans
      (by { rw [hfz0, hocc] }) : f (z_0 + 1) = z_0 - zPrev) ▸ hba (z_0 + 1)
      (Nat.le_trans (Nat.sub_le z_0 _) (Nat.le_succ z_0)) (Nat.add_le_add_left hfl1 z_0)
    have hall := List.all_eq_true.mp h_cert zPrev (List.mem_range.mpr hsp.1)
    rw [Nat.ble_eq.mpr hzp1, hgap, Bool.not_false, Bool.and_self, if_pos rfl] at hall
    have hv0 := b07_f2_validBadPreCut_init (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hfl1) hbnd)
      hf0 hf1 hfz0 hocc (fun k h1 h2 => hba k h1 (Nat.le_trans h2 (Nat.add_le_add_left hfl1 z_0)))
    refine b07_f3_unwindBadPreCut_sound h_le hfl1 hbnd hf0 hf1 hfz0 h_rec hno11
      ⟨hzp1, hsp.1, hocc⟩ hba steps z_0 _ _ []
      (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right steps 2) h_le)) hall ?_
    split_ifs with hmuc
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hmuc
      exact ⟨hv0.hz0_lt, hv0.hrem_le, hv0.hbad, hv0.hkn, hv0.htail, fun x hx =>
        (List.mem_cons.mp hx).elim (fun hx0 => hx0 ▸ fun j h1 h2 hbirth => Bool.noConfusion
          ((hba (z_0 + 2) (Nat.le_trans (Nat.sub_le z_0 _) (Nat.le_add_right z_0 2))
            (Nat.add_le_add_left hmuc.2 z_0)).symm.trans ((isVanEckFrom_muc_birth_eq_zero_gap f _
              zPrev z_0 h_rec hz1 (Nat.sub_le z_0 _) hfz0 hocc ((Nat.le_antisymm (Nat.le_of_lt_succ
                ((Nat.sub_add_cancel hz1).symm ▸ h2)) h1) ▸ hbirth)).2.symm ▸ hmuc.1.2)))
          (hv0.hnb x), hv0.hforb⟩
    · exact hv0
}

/-- Direct `vanEckNthTerm` hub specializing `b07_f3_unifiedPreCutCheck_sound`. -/
theorem b07_f3_unifiedPreCutCheck_sound_vanEck (bad : ℕ → Bool) (useTwoMUC : Bool)
    (d fuel steps z_0 : ℕ) (h_le : steps + 2 ≤ z_0) (hfl1 : 1 ≤ fuel) (hbnd : z_0 + fuel ≤ 2 ^ d)
    (hfz0 : vanEckNthTerm z_0 = 0)
    (h_cert : b07_f3_unifiedPreCutCheck bad useTwoMUC d fuel steps z_0 = true) :
    ∃ k, z_0 - (steps + 1) ≤ k ∧ k ≤ z_0 + fuel ∧ bad (vanEckNthTerm k) = true :=
  b07_f3_unifiedPreCutCheck_sound bad useTwoMUC vanEckNthTerm d fuel steps z_0 h_le hfl1 hbnd
    rfl rfl hfz0 (vanEckNthTerm_isVanEckFrom _) (fun j _ _ => vanEck_no_stutter_one j) h_cert

/-- **Infinite-Tail Bridge**: certifying all zeros `z_0 ≥ Z_0` forces infinite `bad` hits. -/
theorem b07_f3_infinite_bad_of_preCut_family (bad : ℕ → Bool) (useTwoMUC : Bool) (steps Z_0 : ℕ)
    (h_cut : ∀ z_0, Z_0 ≤ z_0 → steps + 2 ≤ z_0 → vanEckNthTerm z_0 = 0 → ∃ d fuel, 1 ≤ fuel ∧
      z_0 + fuel ≤ 2 ^ d ∧ b07_f3_unifiedPreCutCheck bad useTwoMUC d fuel steps z_0 = true) :
    ∀ N, ∃ k > N, bad (vanEckNthTerm k) = true := by {
  intro N
  rcases infinite_zeros_vanEck (max (N + 1 + (steps + 1)) Z_0) with ⟨z_0, hgt, hz0⟩
  have hgeN := Nat.le_of_lt (Nat.lt_of_le_of_lt (le_max_left _ _) hgt)
  have h_le := Nat.le_trans ((Nat.add_comm 1 (steps + 1)).symm ▸
    Nat.add_le_add_right (Nat.le_add_left 1 N) (steps + 1)) hgeN
  rcases h_cut z_0 (Nat.le_of_lt (Nat.lt_of_le_of_lt (le_max_right _ _) hgt)) h_le hz0
    with ⟨d, fuel, hfl1, hbnd, hcert⟩
  exact (b07_f3_unifiedPreCutCheck_sound_vanEck bad useTwoMUC d fuel steps z_0 h_le hfl1 hbnd
    hz0 hcert).imp fun _ hk => ⟨Nat.lt_of_lt_of_le (Nat.le_sub_of_add_le hgeN) hk.1, hk.2.2⟩
}
