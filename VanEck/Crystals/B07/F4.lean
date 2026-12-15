import Crystals.B07.F1
import Crystals.B07.F2

/-! # Crystal B07 / Facet F4 — Universal `2`-Free Zero-Cut Frontier (`z_0 = 9, 10`) -/

/-- Recursive `2`-free pre-cut unwinder bridging `checkUnwindStep` to `b07_f1_predTrieDFS`. -/
def b07_f4_unwindTwoFree (d z0 fl : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | 0, k, zp, kn, _, up => (lookupHead k kn).elim true (fun v =>
    forceNat (z0 - zp) (fun g0 => forceNat (k - 1) (fun m =>
      if !Nat.beq v 0 && Nat.ble 3 k && (!Nat.ble (v + 1) m || up.any (Nat.beq (m - v))) then true
      else forceNat (z0 + 1) (fun m0 => b07_f1_predTrieDFS (Nat.beq · 2) true d fl m0 g0
        (R07Sub01.seedKnown d kn k (z0 - k) (trieSet d .empty 0 z0)) ((List.range k).filter
          (fun p => Nat.ble 2 p && !(match lookupHead p kn with | some 0 => true | _ => false) &&
            !up.any (Nat.beq p)))))))
  | s + 1, k, zp, kn, nb, up => (lookupHead k kn).elim true (fun v => forceNat (k - 1) (fun m =>
      let tryU u := if Nat.beq u 2 || (Nat.beq v 1 && Nat.beq u 1) ||
          (Nat.beq k z0 && Nat.beq u (z0 - zp)) then true else R07Sub01.checkUnwindStep
          (fun m' _ => b07_f4_unwindTwoFree d z0 fl s m' zp) m v u kn nb up
      match lookupHead m kn with | some kv => tryU kv | none => (List.range m).all tryU))

/-- Universal `2`-free pre-cut certificate checker at zero `z0`. -/
def b07_f4_refuteTwoFreePreCut (d steps z0 fl : ℕ) : Bool :=
  (List.range z0).all (fun zp => if Nat.ble 1 zp && !Nat.beq (z0 - zp) 2 then b07_f4_unwindTwoFree
    d z0 fl steps z0 zp [(z0, 0), (zp, 0), (1, 0), (0, 0)] [(zp + 1, z0, 0)] [] else true)

lemma b07_f4_unwindTwoFree_base_sound {f d S z fl k zp kn nb up} (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hfz : f z = 0) (hbnd : z + 1 + fl ≤ 2 ^ d) (hrec : IsVanEckFrom f (z - (S + 1)))
    (hk : z - (S + 1) + 1 = k) (hno2 : ∀ j, z - (S + 1) ≤ j → j ≤ z + 1 + fl → f j ≠ 2)
    (hbw : ∀ j, z - (S + 1) ≤ j → j ≤ z + 1 → Nat.beq (f j) 2 = false)
    (hno11 : ∀ j, z - (S + 1) ≤ j → j < z + 1 + fl → ¬ (f j = 1 ∧ f (j + 1) = 1))
    (hzp : 1 ≤ zp ∧ zp < z ∧ lastOccBeforeFn f z 0 = some zp)
    (hv : b07_f2_ValidBadPreCut (Nat.beq · 2) f d z k kn nb up)
    (hu : b07_f4_unwindTwoFree d z fl 0 k zp kn nb up = true) : False := by {
  simp only [b07_f4_unwindTwoFree, hv.htail k le_rfl hv.hrem_le, Option.elim, forceNat_eq] at hu
  split_ifs at hu with hgd
  · rcases Bool.and_eq_true_iff.mp hgd with ⟨h1, h2⟩
    rcases Bool.and_eq_true_iff.mp h1 with ⟨hv0, hk3⟩
    have hme : k - 1 + 1 = k :=
      Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.ble_eq.mp hk3))
    have hpos := b07_f2_validBadPreCut_step_pos hrec
      (Nat.le_of_eq (Nat.add_right_cancel (hk.trans hme.symm))) hbw (Nat.pos_of_ne_zero fun h =>
        Bool.noConfusion ((congrArg (!·) (Nat.beq_eq.mpr h)).symm.trans hv0))
      (hme.symm ▸ hv) (congrArg f hme)
    have hpg := b07_f2_pos_anchor_guards hf0 hf1
      (Nat.le_sub_of_add_le (Nat.ble_eq.mp hk3)) hpos.2.1 (hme.symm ▸ hv)
    have h1l : 1 ≤ k - 1 - f k := Nat.le_trans (by {
      split_ifs
      · exact le_rfl
      · exact Nat.le_succ 1 }) (Nat.ble_eq.mp hpg.2)
    simp only [Nat.ble_eq.mpr (Nat.add_comm 1 (f k) ▸ Nat.add_le_of_le_sub hpos.1 h1l), hpg.1,
      Bool.not_true, Bool.or_self, Bool.false_eq_true] at h2
  · have hMl : z - (S + 1) ≤ z + 1 := Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ z)
    rcases b07_f1_predTrieDFS_sound_no_stutter (Nat.beq · 2) true f d z fl (z + 1) (z - zp) _ _
      (fun m hm => hrec m (Nat.le_trans (Nat.sub_le _ _) hm)) hbnd
      (fun j hj1 => hno11 j (Nat.le_trans hMl hj1)) hu (R07Sub01.validOddTrie_of_preCut f d _ z k
        (f k) zp kn nb up hf0 hf1 hfz hv.hz0_lt hrec (hk ▸ Nat.lt_succ_self _)
        (b07_f2_validBadPreCut_to_validPreCut hv hzp)) with ⟨r, hr1, hr2, hbr⟩
    exact hno2 r (Nat.le_trans hMl (Nat.le_of_lt hr1)) hr2 (Nat.beq_eq.mp hbr)
}

lemma b07_f4_unwindTwoFree_sound {f d S z fl zp} (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz : f z = 0)
    (hfl1 : 1 ≤ fl) (hbnd : z + 1 + fl ≤ 2 ^ d) (hrec : IsVanEckFrom f (z - (S + 1)))
    (hM1 : 1 ≤ z - (S + 1)) (hno2 : ∀ j, z - (S + 1) ≤ j → j ≤ z + 1 + fl → f j ≠ 2)
    (hbw : ∀ j, z - (S + 1) ≤ j → j ≤ z + 1 → Nat.beq (f j) 2 = false)
    (hno11 : ∀ j, z - (S + 1) ≤ j → j < z + 1 + fl → ¬ (f j = 1 ∧ f (j + 1) = 1))
    (hzp : 1 ≤ zp ∧ zp < z ∧ lastOccBeforeFn f z 0 = some zp) (s : ℕ) :
    ∀ k kn nb up, z - (S + 1) + s + 1 = k → b07_f4_unwindTwoFree d z fl s k zp kn nb up = true →
      b07_f2_ValidBadPreCut (Nat.beq · 2) f d z k kn nb up → False := by {
  induction s with
  | zero => exact fun _ _ _ _ h1 h2 h3 =>
      b07_f4_unwindTwoFree_base_sound hf0 hf1 hfz hbnd hrec h1 hno2 hbw hno11 hzp h3 h2
  | succ s ih =>
    intro k kn nb up hk hu hv
    set M := z - (S + 1)
    have hme : M + s + 1 = k - 1 := by { rw [← hk, Nat.add_sub_cancel, Nat.add_assoc] }
    have hm1 : k - 1 + 1 = k := by { rw [← hme, Nat.add_assoc M s 1, hk] }
    have hmge : M ≤ k - 1 := hme ▸ Nat.le_trans (Nat.le_add_right M s) (Nat.le_succ _)
    have hmlt : k - 1 < z + 1 + fl := Nat.lt_trans (Nat.lt_of_lt_of_le (hm1 ▸ Nat.lt_succ_self _)
      hv.hrem_le) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
    simp only [b07_f4_unwindTwoFree, hv.htail k le_rfl hv.hrem_le, Option.elim, forceNat_eq] at hu
    have htry : (if Nat.beq (f (k - 1)) 2 || (Nat.beq (f k) 1 && Nat.beq (f (k - 1)) 1) ||
        (Nat.beq k z && Nat.beq (f (k - 1)) (z - zp)) then true
        else R07Sub01.checkUnwindStep _ (k - 1) (f k) (f (k - 1)) kn nb up) = true :=
      match hlk : lookupHead (k - 1) kn with
      | some _ => ((R07Sub01.lookupHead_and_guards hv.hkn hv.hnb).1 _ _ hlk).symm ▸ (hlk ▸ hu)
      | none => List.all_eq_true.mp (hlk ▸ hu) (f (k - 1)) (List.mem_range.mpr (hme ▸
          Nat.lt_succ_of_le (isVanEckFrom_succ_le f M (M + s) hrec (Nat.le_add_right M s))))
    split_ifs at htry with hpr
    · rcases Bool.or_eq_true_iff.mp hpr with h12 | h3
      · exact (Bool.or_eq_true_iff.mp h12).elim (fun h1 => hno2 _ hmge (Nat.le_of_lt hmlt)
          (Nat.beq_eq.mp h1)) (fun h2 => hno11 _ hmge hmlt ⟨Nat.beq_eq.mp
            (Bool.and_eq_true_iff.mp h2).2, (congrArg f hm1).trans
            (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h2).1)⟩)
      · exact hno2 (z + 2) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right z 2))
          (Nat.add_le_add_left hfl1 (z + 1)) (isVanEckFrom_muc_birth_eq_zero_gap f M zp z hrec
          (Nat.le_trans hzp.1 (Nat.le_of_lt hzp.2.1)) (Nat.sub_le _ _) hfz hzp.2.2
          ((congrArg (fun x => f (x - 1)) (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h3).1).symm).trans
            (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h3).2))).2
    · exact b07_f2_checkUnwindStep_sound _ hf0 hrec hmge
        (hme ▸ Nat.succ_le_succ (Nat.le_trans hM1 (Nat.le_add_right M s))) hbw hf1
        (hm1.symm ▸ hv) (congrArg f hm1) (fun _ kn' nb' fb' => ih _ kn' nb' fb' hme) htry
}

/-- Soundness of `b07_f4_refuteTwoFreePreCut`: any stutter-free `IsVanEckFrom f (z_0 - (steps + 1))`
with `f 0 = f 1 = f z_0 = 0` emits `2` in `[z_0 - (steps + 1), z_0 + 1 + fuel]`. -/
theorem b07_f4_twoFreePreCut_sound (f : ℕ → ℕ) (d steps z_0 fuel : ℕ) (h_le : steps + 2 ≤ z_0)
    (hfl1 : 1 ≤ fuel) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f (z_0 - (steps + 1)))
    (hno11 : ∀ j, z_0 - (steps + 1) ≤ j → j < z_0 + 1 + fuel → ¬ (f j = 1 ∧ f (j + 1) = 1))
    (h_cert : b07_f4_refuteTwoFreePreCut d steps z_0 fuel = true) :
    ∃ k, z_0 - (steps + 1) ≤ k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  by_contra h_none
  have hno2 : ∀ j, z_0 - (steps + 1) ≤ j → j ≤ z_0 + 1 + fuel → f j ≠ 2 :=
    fun j h1 h2 h => h_none ⟨j, h1, h2, h⟩
  have hbw : ∀ j, z_0 - (steps + 1) ≤ j → j ≤ z_0 + 1 → Nat.beq (f j) 2 = false :=
    fun j h1 h2 => nat_beq_false_of_ne _ 2 (hno2 j h1 (Nat.le_trans h2 (Nat.le_add_right _ _)))
  have h1z : 1 < z_0 := Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_trans (Nat.le_add_left _ _) h_le)
  cases hocc0 : lastOccBeforeFn f z_0 0 with
  | none => exact ((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 h1z hf1
  | some zp =>
    have hzp := lastOccBeforeFn_eq_some_spec f z_0 0 zp hocc0
    have hzp1 : 1 ≤ zp := match zp, hzp with
      | 0, h => False.elim (h.2.2 1 Nat.zero_lt_one h1z hf1) | _ + 1, _ => Nat.succ_pos _
    have hne2 : z_0 - zp ≠ 2 := fun h => hno2 (z_0 + 1) (Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_succ _)) (Nat.le_add_right _ _)
      (((h_rec z_0 (Nat.sub_le _ _)).trans (by { rw [hfz0, hocc0] })).trans h)
    have hall := List.all_eq_true.mp h_cert zp (List.mem_range.mpr hzp.1)
    rw [Nat.ble_eq.mpr hzp1, nat_beq_false_of_ne _ 2 hne2, Bool.not_false, Bool.and_self,
      if_pos rfl] at hall
    exact b07_f4_unwindTwoFree_sound hf0 hf1 hfz0 hfl1 hbnd h_rec
      (Nat.le_sub_of_add_le (Nat.add_comm (steps + 1) 1 ▸ h_le)) hno2 hbw hno11 ⟨hzp1, hzp.1, hocc0⟩
      steps z_0 _ _ [] ((Nat.add_assoc _ steps 1).trans (Nat.sub_add_cancel
        (Nat.le_trans (Nat.le_succ _) h_le))) hall (b07_f2_validBadPreCut_init (Nat.lt_of_lt_of_le
        (Nat.lt_succ_self z_0) (Nat.le_trans (Nat.le_add_right _ _) hbnd)) hf0 hf1 hfz0 hocc0 hbw)
}

/-- Universal `2`-Free Zero Cut at `z_0 = 9` (`M_0 = 4`, breaking `Road01`'s `z_0 ≤ 8` frontier). -/
theorem b07_f4_universal_twoFree_z0_eq_9 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf9 : f 9 = 0)
    (h_rec : IsVanEckFrom f 4) (hno11 : ∀ j, 4 ≤ j → j < 75 → ¬ (f j = 1 ∧ f (j + 1) = 1)) :
    ∃ k, 4 ≤ k ∧ k ≤ 75 ∧ f k = 2 :=
  b07_f4_twoFreePreCut_sound f 7 4 9 65 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf9 h_rec hno11 (by { decide +kernel })

/-- Universal `2`-Free Zero Cut at `z_0 = 10` (`M_0 = 4`, `< 5s` kernel certification). -/
theorem b07_f4_universal_twoFree_z0_eq_10 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf10 : f 10 = 0) (h_rec : IsVanEckFrom f 4) (hno11 : ∀ j, 4 ≤ j → j < 192 →
      ¬ (f j = 1 ∧ f (j + 1) = 1)) : ∃ k, 4 ≤ k ∧ k ≤ 192 ∧ f k = 2 :=
  b07_f4_twoFreePreCut_sound f 8 5 10 181 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf10 h_rec hno11 (by { decide +kernel })
