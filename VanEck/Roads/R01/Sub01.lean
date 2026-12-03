import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.01 — `W = 3` & `W = 4` Pre-Cut Window Pruning (`IsVanEckFrom f (z_0 - W)`)

Extends Road 01's `W = 2` pre-cut pruning (`isVanEckFrom_pre_cut_w2_pruning`, `trieRefuteW2Z0`) to
general nonzero pre-cut steps, universal `W = 3` certificates (`z_0 ≤ 8`), and `W = 4` pruning.
Measured `trieRefuteBase` step counts (`W = 2 → W = 3 → W = 4`): `z_0 = 6`: `65 → 0 → 0`,
`z_0 = 7`: `7,133 → 19 → 0` (`375.4x`), `z_0 = 8`: `7,062,118 → 1,130 → 8` (`6,250x` / `882,765x`).
-/

namespace R01Sub01

/-- Unified boolean pre-cut generator-anchor guard at index `m` (`zPrev ≤ m < z_0`). -/
def validGenAnchor (m zPrev p : ℕ) : Bool :=
  if Nat.beq zPrev m then Nat.ble 1 p || Nat.ble m 1 else Nat.ble 2 p && !Nat.beq p zPrev

lemma validGenAnchor_of_occ (f : ℕ → ℕ) (z_0 z_prev m p : ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hm_lt : m < z_0) (hzp_le : z_prev ≤ m)
    (hp_occ : lastOccBeforeFn f m (f m) = some p) : validGenAnchor m z_prev p = true := by {
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hp_sp := lastOccBeforeFn_eq_some_spec f m (f m) p hp_occ
  unfold validGenAnchor
  cases hb : Nat.beq z_prev m with
  | true =>
    rw [if_pos rfl, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact (le_or_gt m 1).symm.imp_left (fun hm1 => by_contra fun hp0 =>
      hp_sp.2.2 1 (by { omega }) hm1
        (hf1.trans ((congrArg f (Nat.beq_eq.mp hb).symm).trans hzp_sp.2.1).symm))
  | false =>
    rw [if_neg (by { decide }), Bool.and_eq_true, Nat.ble_eq]
    have hzm_ne : z_prev ≠ m := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
    have hfp_nz : f p ≠ 0 := fun h0 => hzp_sp.2.2 m (by { omega }) hm_lt (hp_sp.2.1.symm.trans h0)
    rw [nat_beq_false_of_ne p z_prev (fun heq => hfp_nz ((congrArg f heq).trans hzp_sp.2.1))]
    exact ⟨by_contra fun hlt => if hp0 : p = 0 then hfp_nz ((congrArg f hp0).trans hf0)
      else hfp_nz ((congrArg f (by { omega } : p = 1)).trans hf1), rfl⟩
}

/-- General Pre-Cut Nonzero Step Extraction (`M_0 ≤ m`, `m + 1 < z_0`, `f (m + 1) ≠ 0`). -/
lemma isVanEckFrom_nonzero_gen_step (f : ℕ → ℕ) (M_0 z_0 z_prev m : ℕ) (hf0 : f 0 = 0)
    (hf1 : f 1 = 0) (h_rec : IsVanEckFrom f M_0) (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev)
    (hMm : M_0 ≤ m) (hm_lt : m + 1 < z_0) (hzp_le : z_prev ≤ m) (hnz : f (m + 1) ≠ 0) :
    0 < f (m + 1) ∧ f (m + 1) ≤ m ∧ lastOccBeforeFn f m (f m) = some (m - f (m + 1)) ∧
      validGenAnchor m z_prev (m - f (m + 1)) = true ∧
      (∀ w, lastOccBeforeFn f z_0 w ≠ some (m - f (m + 1))) ∧
      (∀ q u r, m < q → lastOccBeforeFn f q u = some r → m - f (m + 1) ≠ r) := by {
  have hr := h_rec m hMm
  cases hg : lastOccBeforeFn f m (f m) with
  | none =>
    rw [hg] at hr
    exact False.elim (hnz hr)
  | some p0 =>
    rw [hg] at hr
    change f (m + 1) = m - p0 at hr
    have hp0_sp := lastOccBeforeFn_eq_some_spec f m (f m) p0 hg
    rw [(by { omega } : m - f (m + 1) = p0)]
    exact ⟨by { omega }, by { omega }, rfl,
      validGenAnchor_of_occ f z_0 z_prev m p0 hf0 hf1 hocc0 (by { omega }) hzp_le hg,
      fun w hw => (lastOccBeforeFn_eq_some_spec f z_0 w p0 hw).2.2 m hp0_sp.1 (by { omega })
        (hp0_sp.2.1.symm.trans (lastOccBeforeFn_eq_some_spec f z_0 w p0 hw).2.1),
      fun q u r hmq hr_occ hpr => (lastOccBeforeFn_eq_some_spec f q u r hr_occ).2.2 m
        (by { omega }) hmq (hp0_sp.2.1.symm.trans ((congrArg f hpr).trans
          (lastOccBeforeFn_eq_some_spec f q u r hr_occ).2.1))⟩
}

/-- Pre-Cut Window `W = 3` Quadruple-Anchor Elimination Theorem (`IsVanEckFrom f (z_0 - 3)`). -/
theorem isVanEckFrom_pre_cut_w3_pruning (f : ℕ → ℕ) (z_0 z_prev : ℕ) (hz0 : 4 ≤ z_0)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f (z_0 - 3))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hne2 : z_0 - z_prev ≠ 2) :
    let p3 := z_0 - 3 - f (z_0 - 2)
    0 < f (z_0 - 2) ∧ f (z_0 - 2) ≤ z_0 - 3 ∧ f (z_0 - 2) ≠ f (z_0 - 1) ∧
      lastOccBeforeFn f (z_0 + 1) (f (z_0 - 2)) = some (z_0 - 2) ∧
      lastOccBeforeFn f (z_0 - 3) (f (z_0 - 3)) = some p3 ∧ p3 ≠ z_0 - 2 - f (z_0 - 1) ∧
      validGenAnchor (z_0 - 3) z_prev p3 = true ∧ ∀ w, lastOccBeforeFn f z_0 w ≠ some p3 := by {
  intro p3
  have hrec2 : IsVanEckFrom f (z_0 - 2) := fun m hm => h_rec m (by { omega })
  have hbg := isVanEckFrom_w2_birth_and_gen f z_0 (by { omega }) hf0 hfz0 hrec2
  have hzp_le := (isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev (by { omega }) hf0 hf1 hfz0
    hrec2 hocc0 hne2).1
  have hv2_nz := (lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0).2.2 (z_0 - 2)
    (by { omega }) (by { omega })
  have hidx3 : z_0 - 3 + 1 = z_0 - 2 := by { omega }
  have hst := isVanEckFrom_nonzero_gen_step f (z_0 - 3) z_0 z_prev (z_0 - 3) hf0 hf1 h_rec
    hocc0 le_rfl (by { omega }) hzp_le (fun h0 => hv2_nz ((congrArg f hidx3).symm.trans h0))
  rw [hidx3] at hst
  have hv2_ne1 : f (z_0 - 2) ≠ f (z_0 - 1) := ((isVanEckFrom_zero_iff_first_occ f (z_0 - 3)
    (z_0 - 1) h_rec (by { omega })).mp ((congrArg f (by { omega } : z_0 - 1 + 1 = z_0)).trans
      hfz0)) (z_0 - 2) (by { omega })
  have hocc_v2 : lastOccBeforeFn f (z_0 + 1) (f (z_0 - 2)) = some (z_0 - 2) :=
    lastOccBeforeFn_eq_some_of_prev f (z_0 + 1) (z_0 - 2) (f (z_0 - 2)) (by { omega }) rfl
      (fun k hk1 hk2 hfk => if hkz : k = z_0
        then hv2_nz (hfk.symm.trans ((congrArg f hkz).trans hfz0))
        else hv2_ne1 (hfk.symm.trans (congrArg f (by { omega } : k = z_0 - 1))))
  exact ⟨hst.1, hst.2.1, hv2_ne1, hocc_v2, hst.2.2.1,
    hst.2.2.2.2.2 (z_0 - 2) _ _ (by { omega }) hbg.2.2.2, hst.2.2.2.1, hst.2.2.2.2.1⟩
}

lemma validTrieBaseState_seed_and_shrink (f : ℕ → ℕ) (d z_0 cur v m p_sh : ℕ) (P : ℕ → Bool)
    (t : VanEckTrie) (hs : ValidTrieBaseState f d 2 z_0 (z_0 + 1) cur .empty t
      ((List.range (m + 1)).filter P)) (hv_pos : 0 < v) (hv_lt : v < 2 ^ d) (hm_lt : m < z_0)
    (hfm : f m = v) (hocc1 : lastOccBeforeFn f (z_0 + 1) v = some m)
    (hsh : ∀ w, lastOccBeforeFn f z_0 w ≠ some p_sh) :
    ValidTrieBaseState f d 2 z_0 (z_0 + 1) cur .empty (trieSet d t v m)
      ((List.range m).filter (fun q => P q && !Nat.beq q p_sh)) := by {
  refine ⟨hs.hk_le, hs.hm, hs.hcur, hs.hcur_lt, ?_, ?_, ?_, hs.hbase, ?_⟩
  · exact hs.hzero.imp fun qz hqz =>
      (trieGet_trieSet d t v m 0 hv_lt (by { omega })).trans ((if_neg (by { omega })).trans hqz)
  · intro w hw r hget
    rw [trieGet_trieSet d t v m w hv_lt hw] at hget
    split_ifs at hget with hwv
    · injection hget with hrm
      subst hrm
      subst hwv
      exact ⟨by { omega }, hocc1⟩
    · exact hs.ht_some w hw r hget
  · intro w hw hget j hj1 hj2
    rw [trieGet_trieSet d t v m w hv_lt hw] at hget
    split_ifs at hget
    exact hs.ht_none w hw hget j hj1 hj2
  · intro w hw p hw0 hget hp2 hp_occ
    rw [trieGet_trieSet d t v m w hv_lt hw] at hget
    split_ifs at hget with hwv
    rcases List.mem_filter.mp (hs.hfree w hw p hw0 hget hp2 hp_occ) with ⟨hr, hP⟩
    have hp_lt1 : p < m + 1 := List.mem_range.mp hr
    have hp_nem : p ≠ m := fun heq =>
      hwv ((lastOccBeforeFn_eq_some_spec f z_0 w p hp_occ).2.1.symm.trans
        ((congrArg f heq).trans hfm))
    have hpsh : p ≠ p_sh := fun heq => hsh w (hp_occ.trans (congrArg Option.some heq))
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by { omega }), ?_⟩
    rw [Bool.and_eq_true, hP, nat_beq_false_of_ne p p_sh hpsh]
    exact ⟨rfl, rfl⟩
}

/-- Pre-Cut Window `W = 3` Zero-Cut Certificate Checker (`IsVanEckFrom f (z_0 - 3)`). -/
def trieRefuteW3Z0 (d z_0 fuel : ℕ) : Bool :=
  (List.range (z_0 - 2)).all (fun zPrev =>
    if Nat.ble 1 zPrev && !Nat.beq (z_0 - zPrev) 2 then
      (List.range (z_0 - 2)).all (fun p2 =>
        if Nat.ble 2 p2 && !Nat.beq p2 zPrev then
          let v1 := (z_0 - 2) - p2
          if Nat.beq v1 2 || Nat.beq v1 0 then true else
            (List.range (z_0 - 3)).all (fun p3 =>
              if !Nat.beq p3 p2 && validGenAnchor (z_0 - 3) zPrev p3 then
                let v2 := (z_0 - 3) - p3
                if Nat.beq v2 2 || Nat.beq v2 0 || Nat.beq v2 v1 then true else
                  trieRefuteBase d .empty fuel (z_0 + 1) (z_0 - zPrev)
                    (trieSet d (trieSet d (trieSet d .empty 0 z_0) v1 (z_0 - 1)) v2 (z_0 - 2))
                    ((List.range (z_0 - 2)).filter (fun p =>
                      Nat.ble 2 p && !Nat.beq p zPrev && !Nat.beq p p2 && !Nat.beq p p3))
              else true)
        else true)
    else true)

lemma trieRefuteW3Z0_extract (d z_0 fuel z_prev v1 v2 : ℕ) (hc : trieRefuteW3Z0 d z_0 fuel = true)
    (hzp1 : 1 ≤ z_prev) (hzp_le : z_prev ≤ z_0 - 3) (hne2 : z_0 - z_prev ≠ 2)
    (hv1_pos : 0 < v1) (hv1_ne2 : v1 ≠ 2) (hp2_ge : 2 ≤ z_0 - 2 - v1)
    (hp2_lt : z_0 - 2 - v1 < z_0 - 2) (hp2_ne : z_0 - 2 - v1 ≠ z_prev)
    (hv2_pos : 0 < v2) (hv2_le : v2 ≤ z_0 - 3) (hv2_ne2 : v2 ≠ 2) (hv2_nev1 : v2 ≠ v1)
    (hp3_lt : z_0 - 3 - v2 < z_0 - 3) (hp3_ne2 : z_0 - 3 - v2 ≠ z_0 - 2 - v1)
    (hvga : validGenAnchor (z_0 - 3) z_prev (z_0 - 3 - v2) = true) :
    trieRefuteBase d .empty fuel (z_0 + 1) (z_0 - z_prev)
      (trieSet d (trieSet d (trieSet d .empty 0 z_0) v1 (z_0 - 1)) v2 (z_0 - 2))
      ((List.range (z_0 - 2)).filter (fun p => Nat.ble 2 p && !Nat.beq p z_prev &&
        !Nat.beq p (z_0 - 2 - v1) && !Nat.beq p (z_0 - 3 - v2))) = true := by {
  have h1 := (List.all_eq_true.mp hc) z_prev (List.mem_range.mpr (by { omega }))
  simp only [Nat.ble_eq.mpr hzp1, nat_beq_false_of_ne _ _ hne2,
    Bool.true_and, Bool.not_false, ↓reduceIte] at h1
  have h2 := (List.all_eq_true.mp h1) (z_0 - 2 - v1) (List.mem_range.mpr hp2_lt)
  simp only [Nat.ble_eq.mpr hp2_ge, nat_beq_false_of_ne _ _ hp2_ne, Bool.true_and, Bool.not_false,
    ↓reduceIte, (by { omega } : (z_0 - 2) - (z_0 - 2 - v1) = v1), nat_beq_false_of_ne v1 2 hv1_ne2,
    nat_beq_false_of_ne v1 0 (by { omega }), Bool.or_self, Bool.false_eq_true] at h2
  have h3 := (List.all_eq_true.mp h2) (z_0 - 3 - v2) (List.mem_range.mpr hp3_lt)
  simp only [nat_beq_false_of_ne _ _ hp3_ne2, hvga, Bool.not_false, Bool.true_and, ↓reduceIte,
    (by { omega } : (z_0 - 3) - (z_0 - 3 - v2) = v2), nat_beq_false_of_ne v2 2 hv2_ne2,
    nat_beq_false_of_ne v2 0 (by { omega }), nat_beq_false_of_ne v2 v1 hv2_nev1,
    Bool.or_self, Bool.false_eq_true] at h3
  exact h3
}

/-- Soundness of `trieRefuteW3Z0` (unconditional): emits `2` in `(z_0 - 3, z_0 + 1 + fuel]`. -/
theorem trieRefuteW3Z0_sound (f : ℕ → ℕ) (d z_0 fuel : ℕ) (hz0 : 4 ≤ z_0)
    (hbnd : z_0 + 1 + fuel ≤ 2 ^ d) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 3)) (h_cert : trieRefuteW3Z0 d z_0 fuel = true) :
    ∃ k, z_0 - 3 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  by_cases hfb1 : f (z_0 - 1) = 2
  · exact ⟨z_0 - 1, by { omega }, by { omega }, hfb1⟩
  · by_cases hfb2 : f (z_0 - 2) = 2
    · exact ⟨z_0 - 2, by { omega }, by { omega }, hfb2⟩
    · cases hocc0 : lastOccBeforeFn f z_0 0 with
      | none =>
        exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
      | some z_prev =>
        have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
        have hzp_ge1 : 1 ≤ z_prev :=
          by_contra fun hc => hzp_sp.2.2 1 (by { omega }) (by { omega }) hf1
        have hrec_z0 : IsVanEckFrom f z_0 := fun m hm => h_rec m (by { omega })
        have hf1_z0 : f (z_0 + 1) = z_0 - z_prev :=
          (hrec_z0 z_0 le_rfl).trans (by { rw [hfz0, hocc0] })
        by_cases heq2 : z_0 - z_prev = 2
        · exact ⟨z_0 + 1, by { omega }, by { omega }, hf1_z0.trans heq2⟩
        · have hrec2 : IsVanEckFrom f (z_0 - 2) := fun m hm => h_rec m (by { omega })
          have hbg := isVanEckFrom_w2_birth_and_gen f z_0 (by { omega }) hf0 hfz0 hrec2
          have hpr2 := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev (by { omega })
            hf0 hf1 hfz0 hrec2 hocc0 heq2
          have hpr3 := isVanEckFrom_pre_cut_w3_pruning f z_0 z_prev hz0
            hf0 hf1 hfz0 h_rec hocc0 heq2
          have hv2_le : f (z_0 - 2) ≤ z_0 - 3 := hpr3.2.1
          have hp3_lt := (lastOccBeforeFn_eq_some_spec _ _ _ _ hpr3.2.2.2.2.1).1
          have hleaf := trieRefuteW3Z0_extract d z_0 fuel z_prev (f (z_0 - 1)) (f (z_0 - 2))
            h_cert hzp_ge1 hpr2.1 heq2 hbg.1 hfb1 hpr2.2.2.1 hpr2.2.2.2.1 hpr2.2.2.2.2.1
            hpr3.1 hv2_le hfb2 hpr3.2.2.1 hp3_lt hpr3.2.2.2.2.2.1 hpr3.2.2.2.2.2.2.1
          have hs2 := validTrieBaseState_init_w2 f d z_0 z_prev (by { omega }) (by { omega })
            hf0 hf1 hfz0 hrec2 hocc0 heq2 hf1_z0
          dsimp only at hs2
          rw [(by { omega } : z_0 - 1 = (z_0 - 2) + 1)] at hs2
          have hs3 := validTrieBaseState_seed_and_shrink f d z_0 (z_0 - z_prev) (f (z_0 - 2))
            (z_0 - 2) (z_0 - 3 - f (z_0 - 2)) _ _ hs2 hpr3.1 (by { omega }) (by { omega }) rfl
            hpr3.2.2.2.1 hpr3.2.2.2.2.2.2.2
          rw [(by { omega } : z_0 - 2 + 1 = z_0 - 1)] at hs3
          rcases trieRefuteBase_sound f d 2 z_0 .empty hrec_z0 fuel (z_0 + 1) (z_0 - z_prev)
            _ _ hbnd hleaf hs3 with ⟨k, _hk1, hk2, hk⟩
          exact ⟨k, by { omega }, hk2, hk⟩
}

/-- Pre-Cut Window `W = 3` Bridge to `InfiniteTwos` (`trieRefuteW3Z0` for `z_0 ≥ 6`). -/
theorem infinite_twos_of_w3_zero_cut_refuted
    (h_cut : ∀ z_0 ≥ 6, ∃ d fuel, z_0 + 1 + fuel ≤ 2 ^ d ∧ trieRefuteW3Z0 d z_0 fuel = true) :
    InfiniteTwos := by {
  intro N
  rcases infinite_zeros_vanEck (max (N + 3) 5) with ⟨z_0, hz0_gt, hz0_zero⟩
  rcases h_cut z_0 (by { omega }) with ⟨d, fuel, hbnd, h_cert⟩
  rcases trieRefuteW3Z0_sound vanEckNthTerm d z_0 fuel (by { omega }) hbnd rfl rfl hz0_zero
    (vanEckNthTerm_isVanEckFrom (z_0 - 3)) h_cert with ⟨k, hk_gt, _, hk2⟩
  exact ⟨k, by { omega }, hk2⟩
}

lemma trieRefuteW3Z0_eight_cert : trieRefuteW3Z0 9 8 294 = true := by { decide +kernel }

/-- Uniform Kernel-Checked Universal `W = 3` Zero-Cut Certificates (`4 ≤ z_0 ≤ 8`). -/
theorem no_twos_w3_zero_cut_refuted_le_eight (z_0 : ℕ) (hge : 4 ≤ z_0) (hle : z_0 ≤ 8) :
    ∃ fuel, z_0 + 1 + fuel ≤ 2 ^ 9 ∧ trieRefuteW3Z0 9 z_0 fuel = true := by {
  interval_cases z_0
  · exact ⟨1, by { decide }, by { decide +kernel }⟩
  · exact ⟨1, by { decide }, by { decide +kernel }⟩
  · exact ⟨1, by { decide }, by { decide +kernel }⟩
  · exact ⟨17, by { decide }, by { decide +kernel }⟩
  · exact ⟨294, by { decide }, trieRefuteW3Z0_eight_cert⟩
}

/-- Sharp Kernel-Checked `z_0 = 8` Universal `W = 3` Zero-Cut Obstruction (`6,249.7x` speedup). -/
theorem z0_eight_w3_universal_no_twos_obstruction (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf8 : f 8 = 0) (h_rec : IsVanEckFrom f 5) :
    ∃ k, 5 < k ∧ k ≤ 303 ∧ f k = 2 := by {
  exact trieRefuteW3Z0_sound f 9 8 294 (by { omega }) (by { decide }) hf0 hf1 hf8 h_rec
    trieRefuteW3Z0_eight_cert
}

/-- Pre-Cut Window `W = 4` Sextuple-Anchor Dichotomy (`IsVanEckFrom f (z_0 - 4)`, `5 ≤ z_0`). -/
theorem isVanEckFrom_pre_cut_w4_pruning (f : ℕ → ℕ) (z_0 z_prev : ℕ) (hz0 : 5 ≤ z_0)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f (z_0 - 4))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hne2 : z_0 - z_prev ≠ 2) :
    let p3 := z_0 - 3 - f (z_0 - 2)
    let p4 := z_0 - 4 - f (z_0 - 3)
    (z_prev = z_0 - 3 → 6 ≤ z_0 ∧ 0 < f (z_0 - 4) ∧ p3 < z_0 - 4) ∧
      (z_prev ≠ z_0 - 3 → 0 < f (z_0 - 3) ∧ f (z_0 - 3) ≤ z_0 - 4 ∧
        validGenAnchor (z_0 - 4) z_prev p4 = true ∧ p4 ≠ p3 ∧ p4 ≠ z_0 - 2 - f (z_0 - 1) ∧
        ∀ w, lastOccBeforeFn f z_0 w ≠ some p4) := by {
  intro p3 p4
  have hrec3 : IsVanEckFrom f (z_0 - 3) := fun m hm => h_rec m (by { omega })
  have hrec2 : IsVanEckFrom f (z_0 - 2) := fun m hm => h_rec m (by { omega })
  have hbg := isVanEckFrom_w2_birth_and_gen f z_0 (by { omega }) hf0 hfz0 hrec2
  have hpr3 := isVanEckFrom_pre_cut_w3_pruning f z_0 z_prev (by { omega })
    hf0 hf1 hfz0 hrec3 hocc0 hne2
  have hzp_le3 := (isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev (by { omega }) hf0 hf1 hfz0
    hrec2 hocc0 hne2).1
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hidx4 : z_0 - 4 + 1 = z_0 - 3 := by { omega }
  refine ⟨fun hzp_eq => ?_, fun hzp_ne => ?_⟩
  · have hfz3 : f (z_0 - 3) = 0 := (congrArg f hzp_eq.symm).trans hzp_sp.2.1
    have hpos4 : 0 < f (z_0 - 4) := Nat.pos_of_ne_zero fun hz =>
      ((isVanEckFrom_zero_iff_first_occ f (z_0 - 4) (z_0 - 4) h_rec le_rfl).mp
        ((congrArg f hidx4).trans hfz3)) 0 (by { omega }) (hf0.trans hz.symm)
    have hz6 : 6 ≤ z_0 := by_contra fun hlt =>
      Nat.ne_of_gt hpos4 ((congrArg f (by { omega } : z_0 - 4 = 1)).trans hf1)
    have hp3_sp := lastOccBeforeFn_eq_some_spec _ _ _ _ hpr3.2.2.2.2.1
    have hp3_lt3 : p3 < z_0 - 3 := hp3_sp.1
    have hp3_ne4 : p3 ≠ z_0 - 4 := fun heq =>
      Nat.ne_of_gt hpos4 (((congrArg f heq.symm).trans hp3_sp.2.1).trans hfz3)
    exact ⟨hz6, hpos4, by { omega }⟩
  · have hv3_nz : f (z_0 - 3) ≠ 0 := hzp_sp.2.2 (z_0 - 3) (by { omega }) (by { omega })
    have hst4 := isVanEckFrom_nonzero_gen_step f (z_0 - 4) z_0 z_prev (z_0 - 4) hf0 hf1 h_rec
      hocc0 le_rfl (by { omega }) (by { omega })
      (fun h0 => hv3_nz ((congrArg f hidx4).symm.trans h0))
    rw [hidx4] at hst4
    exact ⟨hst4.1, hst4.2.1, hst4.2.2.2.1,
      hst4.2.2.2.2.2 (z_0 - 3) _ p3 (by { omega }) hpr3.2.2.2.2.1,
      hst4.2.2.2.2.2 (z_0 - 2) _ _ (by { omega }) hbg.2.2.2, hst4.2.2.2.2.1⟩
}

end R01Sub01
