import Crystals.B07.F1
import Crystals.B07.F2

/-! # Crystal B07 / Facet F5 — Kernel-Certified `OnlyOddsAndZeros` Zero Cuts (`z_0 = 16, 17`) -/

/-- Backward pre-cut unwinder handing off into `b07_f1_predTrieDFS` (`useTwoMUC := true`). -/
def b07_f5_unwindOnlyOdds (d z0 fuel : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | 0, k, zp, kn, _, up => forceNat (z0 - zp) fun g0 =>
    let t0 := R07Sub01.seedKnown d kn k (z0 - k) (trieSet d .empty 0 z0)
    let free := (List.range k).filter fun p => Nat.ble 2 p &&
      !(match lookupHead p kn with | some 0 => true | _ => false) && !up.any (Nat.beq p)
    forceNat (z0 + 1) fun m0 => b07_f1_predTrieDFS
      (fun v => !Nat.beq v 0 && Nat.beq (v % 2) 0) true d fuel m0 g0 t0 free
  | s + 1, k, zp, kn, nb, up => match lookupHead k kn with
    | none => true
    | some v => forceNat (k - 1) fun m =>
      let st := fun u => R07Sub01.checkUnwindStep (fun m' _ =>
        b07_f5_unwindOnlyOdds d z0 fuel s m' zp) m v u kn nb up
      match lookupHead m kn with
      | some kv => st kv
      | none => st 0 && (List.range (m / 2)).all fun j => forceNat (2 * j + 1) st

/-- Universal `OnlyOddsAndZeros` pre-cut certificate checker at zero `z0`. -/
def b07_f5_refuteOnlyOdds (d steps z0 fuel : ℕ) : Bool :=
  (List.range z0).all fun zp => if Nat.ble 1 zp && Nat.beq ((z0 - zp) % 2) 1 then
    b07_f5_unwindOnlyOdds d z0 fuel steps z0 zp [(z0, 0), (zp, 0), (1, 0), (0, 0)]
      [(zp + 1, z0, 0)] [] else true

/-- Post-zero `(1, 1)` stutter exclusion and odd-value half-index bound for `IsVanEckFrom`. -/
lemma b07_f5_stutter_and_odd_bound {f M z} (hfz : f z = 0) (hr : IsVanEckFrom f M) (hMz : M ≤ z) :
    (∀ n, ¬ (f (z + n) = 1 ∧ f (z + n + 1) = 1)) ∧
      (∀ x, x ≠ 0 → (!Nat.beq x 0 && Nat.beq (x % 2) 0) = false → x % 2 = 1) ∧
      (∀ q, M ≤ q → f (q + 1) ≠ 0 → (!Nat.beq (f (q + 1)) 0 && Nat.beq (f (q + 1) % 2) 0) = false →
        2 * (f (q + 1) / 2) + 1 = f (q + 1) ∧ f (q + 1) / 2 < (q + 1) / 2) := by {
  have hodd : ∀ x, x ≠ 0 → (!Nat.beq x 0 && Nat.beq (x % 2) 0) = false → x % 2 = 1 := fun x hz hb =>
    (Nat.mod_two_eq_zero_or_one x).resolve_left fun h0 => Bool.noConfusion (hb.symm.trans
      (congrArg₂ (fun a b => !a && b) (nat_beq_false_of_ne _ 0 hz) (Nat.beq_eq.mpr h0)))
  refine ⟨fun n => ?_, hodd, fun q hMq hz hb => ?_⟩
  · induction n with
    | zero => exact fun ⟨h0, _⟩ => Nat.noConfusion (hfz.symm.trans h0)
    | succ k ih => exact fun ⟨h1, h2⟩ =>
      match ho : lastOccBeforeFn f (z + k + 1) (f (z + k + 1)), (hr (z + k + 1)
        (Nat.le_trans hMz (Nat.le_trans (Nat.le_add_right z k) (Nat.le_succ _)))).symm.trans h2 with
      | none, h0 => Nat.noConfusion h0
      | some p, hp1 => let hp := lastOccBeforeFn_eq_some_spec f (z + k + 1) _ p ho
        ih ⟨((Nat.succ.inj ((Nat.add_comm p 1).trans ((congrArg (· + p) (hp1 : z + k + 1 - p = 1)
          ).symm.trans (Nat.sub_add_cancel (Nat.le_of_lt hp.1))))) ▸ hp.2.1).trans h1, h1⟩
  · have hd := (congrArg (2 * (f (q + 1) / 2) + ·) (hodd _ hz hb).symm).trans (Nat.div_add_mod _ 2)
    refine ⟨hd, (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr ?_⟩
    rw [Nat.succ_mul, Nat.mul_comm _ 2, Nat.add_succ, hd]
    exact Nat.succ_le_succ (isVanEckFrom_succ_le f M q hr hMq)
}

/-- Inductive soundness of `b07_f5_unwindOnlyOdds` bridging `F2` unwinding to `F1` trie DFS. -/
lemma b07_f5_unwindOnlyOdds_sound {f d M z fl s0 zp} (hM1 : 1 ≤ M) (hbnd : z + 1 + fl ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz : f z = 0) (hr : IsVanEckFrom f M) (hMz : M ≤ z)
    (hsub : z - (s0 + 1) = M + 1)
    (hbad : ∀ r, M < r → r ≤ z + 1 + fl → (!Nat.beq (f r) 0 && Nat.beq (f r % 2) 0) = false)
    (hzp : 1 ≤ zp ∧ zp < z ∧ lastOccBeforeFn f z 0 = some zp) (s : ℕ) : ∀ kn nb fb,
      b07_f5_unwindOnlyOdds d z fl s (M + 1 + s) zp kn nb fb = true → b07_f2_ValidBadPreCut
        (fun v => !Nat.beq v 0 && Nat.beq (v % 2) 0) f d z (M + 1 + s) kn nb fb → False := by {
  have haux := b07_f5_stutter_and_odd_bound hfz hr hMz
  induction s with
  | zero =>
    intro kn nb fb hu hv
    simp only [b07_f5_unwindOnlyOdds, forceNat_eq] at hu
    exact (b07_f1_predTrieDFS_sound _ true f d z (fun n hn => hr n (Nat.le_trans hMz hn)) fl (z + 1)
      (z - zp) _ _ hbnd hu (R07Sub01.validOddTrie_of_preCut f d M z (M + 1) (f (M + 1)) zp kn nb fb
        hf0 hf1 hfz hv.hz0_lt hr (Nat.lt_succ_self M) (b07_f2_validBadPreCut_to_validPreCut hv
          hzp))).elim (fun ⟨r, h1, h2, hb⟩ => Bool.noConfusion ((hbad r (Nat.lt_of_le_of_lt hMz
            (Nat.lt_trans (Nat.lt_succ_self z) h1)) h2).symm.trans hb)) (fun ⟨j, h1, _, h11⟩ =>
        haux.1 (j - z) ((congrArg (fun x => f x = 1 ∧ f (x + 1) = 1)
          (Nat.add_sub_of_le (Nat.le_of_succ_le h1))).mpr h11))
  | succ s ih =>
    intro kn nb fb hu hv
    set m := M + 1 + s
    change b07_f5_unwindOnlyOdds d z fl (s + 1) (m + 1) zp kn nb fb = true at hu
    have hstep := b07_f2_checkUnwindStep_sound (fun m' _ => b07_f5_unwindOnlyOdds d z fl s m' zp)
      hf0 (fun n hn => hr n (Nat.le_trans (Nat.le_succ M) ((congrArg (· ≤ n) hsub).mp hn)))
      ((congrArg (· ≤ m) hsub).mpr (Nat.le_add_right _ s)) (Nat.le_trans (Nat.succ_le_succ hM1)
        (Nat.le_add_right _ s)) (fun r h1 h2 => hbad r (Nat.lt_of_succ_le ((congrArg (· ≤ r)
          hsub).mp h1)) (Nat.le_trans h2 (Nat.le_add_right _ _))) hf1 hv rfl (fun _ => ih)
    simp only [b07_f5_unwindOnlyOdds, hv.htail (m + 1) le_rfl hv.hrem_le, forceNat_eq,
      Nat.add_sub_cancel] at hu
    match h' : lookupHead m kn, hu with
    | some k, h => exact hstep (((R07Sub01.lookupHead_and_guards hv.hkn hv.hnb).1 m k h').symm ▸ h)
    | none, h => exact (if hm0 : f m = 0 then hstep (hm0.symm ▸ (Bool.and_eq_true _ _ |>.mp h).1)
      else (((Nat.add_right_comm M 1 s).symm ▸ haux.2.2 (M + s) (Nat.le_add_right _ s)
        ((Nat.add_right_comm M 1 s) ▸ hm0) ((Nat.add_right_comm M 1 s) ▸ hbad m (Nat.lt_of_succ_le
          (Nat.le_add_right (M + 1) s)) (Nat.le_trans (Nat.le_of_succ_le hv.hrem_le)
            (Nat.le_trans (Nat.le_succ z) (Nat.le_add_right _ _))))) |> fun ⟨hd, hl⟩ =>
      hstep (hd ▸ List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 _ (List.mem_range.mpr hl))))
}

/-- **Soundness of `b07_f5_refuteOnlyOdds`**: forces a positive even in `(M, z_0 + 1 + fuel]`. -/
theorem b07_f5_onlyOddsPreCut_sound (f : ℕ → ℕ) (d st z fl : ℕ) (h_st : 1 ≤ st) (h_le : st + 2 ≤ z)
    (hbnd : z + 1 + fl ≤ 2 ^ d) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz : f z = 0)
    (hr : IsVanEckFrom f (z - (st + 1))) (hc : b07_f5_refuteOnlyOdds d st z fl = true) :
    (∃ k, z - (st + 1) < k ∧ k ≤ z + 1 + fl ∧ 0 < f k ∧ f k % 2 = 0) ∧
      ¬ OnlyOddsAndZerosFrom f (z - (st + 1)) := by {
  set M := z - (st + 1)
  have hex : ∃ k, M < k ∧ k ≤ z + 1 + fl ∧ 0 < f k ∧ f k % 2 = 0 := by {
    by_contra hn
    have hbad : ∀ r, M < r → r ≤ z + 1 + fl → (!Nat.beq (f r) 0 && Nat.beq (f r % 2) 0) = false :=
      fun r h1 h2 => Bool.eq_false_iff.mpr fun hb => let ⟨h0, he⟩ := (Bool.and_eq_true _ _).mp hb
        hn ⟨r, h1, h2, Nat.pos_of_ne_zero fun hz =>
          Bool.noConfusion ((Nat.beq_eq.mpr hz ▸ h0 : (!true) = true)), Nat.beq_eq.mp he⟩
    have hs : M + 1 + st = z := (Nat.add_right_comm M 1 st).trans
      ((Nat.add_assoc M st 1).trans (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ _) h_le)))
    have h1z := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.le_add_left 2 _) h_le)
    cases ho : lastOccBeforeFn f z 0 with
    | none => exact ((lastOccBeforeFn_eq_none_iff f z 0).mp ho) 1 h1z hf1
    | some zp =>
      have hsp := lastOccBeforeFn_eq_some_spec f z 0 zp ho
      have hp1 : 1 ≤ zp := Nat.pos_of_ne_zero fun h0 => hsp.2.2 1 (h0 ▸ Nat.zero_lt_one) h1z hf1
      have hodd := (b07_f5_stutter_and_odd_bound hfz hr (Nat.sub_le z _)).2.1 (z - zp) (Nat.ne_of_gt
        (Nat.sub_pos_of_lt hsp.1)) (((by { rw [hr z (Nat.sub_le z _), hfz, ho] } : f (z + 1) =
          z - zp)) ▸ hbad (z + 1) (Nat.lt_succ_of_le (Nat.sub_le z _)) (Nat.le_add_right _ fl))
      have ha := List.all_eq_true.mp hc zp (List.mem_range.mpr hsp.1)
      rw [Nat.ble_eq.mpr hp1, Nat.beq_eq.mpr hodd, Bool.and_self, if_pos rfl] at ha
      have hsub : z - (st - 1 + 1) = M + 1 :=
        ((Nat.sub_add_cancel h_st).symm ▸ hs) ▸ Nat.add_sub_cancel (M + 1) _
      exact b07_f5_unwindOnlyOdds_sound (Nat.le_sub_of_add_le ((Nat.add_comm 1 _).trans_le h_le))
        hbnd hf0 hf1 hfz hr (Nat.sub_le z _) hsub hbad ⟨hp1, hsp.1, ho⟩ st _ _ []
        ((congrArg (fun k => b07_f5_unwindOnlyOdds d z fl st k zp _ _ []) hs).trans ha)
        ((congrArg (fun k => b07_f2_ValidBadPreCut _ f d z k _ _ []) hs).mpr
          (b07_f2_validBadPreCut_init (steps := st - 1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
            (Nat.lt_succ_self z) (Nat.le_add_right _ fl)) hbnd) hf0 hf1 hfz ho fun r h1 h2 =>
            hbad r (Nat.lt_of_succ_le ((congrArg (· ≤ r) hsub).mp h1))
              (Nat.le_trans h2 (Nat.le_add_right _ _))))
  }
  exact ⟨hex, fun ho => hex.elim fun k ⟨h1, _, hp, he⟩ =>
    (ho k h1).elim (Nat.ne_of_gt hp) fun h => Nat.noConfusion (he.symm.trans h)⟩
}

/-- **Universal `OnlyOddsAndZeros` Zero Cut at `z_0 = 16`** (`R07Sub01` `z_0 ≤ 15` break). -/
theorem b07_f5_universal_onlyOdds_z0_eq_16 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf16 : f 16 = 0) (h_rec : IsVanEckFrom f 6) :
    (∃ k, 6 < k ∧ k ≤ 22 ∧ 0 < f k ∧ f k % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 6 :=
  b07_f5_onlyOddsPreCut_sound f 5 9 16 5 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf16 h_rec (by { decide +kernel })

/-- **Universal `OnlyOddsAndZeros` Zero Cut at `z_0 = 17`** (extends zero cuts to `z_0 = 17`). -/
theorem b07_f5_universal_onlyOdds_z0_eq_17 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf17 : f 17 = 0) (h_rec : IsVanEckFrom f 7) :
    (∃ k, 7 < k ∧ k ≤ 26 ∧ 0 < f k ∧ f k % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 7 :=
  b07_f5_onlyOddsPreCut_sound f 5 9 17 8 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf17 h_rec (by { decide +kernel })
