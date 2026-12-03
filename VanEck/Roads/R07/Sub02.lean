/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 07.02 — Pre-Cut Window Pruning (`W = 1, 2`) for `OnlyOddsAndZeros` Cuts (`z_0 ≤ 22`).
-/
import Roads.Road07_ParityCascadeAndEvens
import Roads.Road01_ZeroCutCertificates

namespace R07Sub02

/-- **Pre-Cut Window `W = 1` Pruning**: under `IsVanEckFrom f (z_0 - 1)`, `f (z_0 - 1) > 0` is new,
eliminating the adjacent-zero `z_prev = z_0 - 1` branch (`1 ≤ z_prev ≤ z_0 - 3`). -/
theorem isVanEckFrom_odd_w1_pruning (f : ℕ → ℕ) (z_0 : ℕ)
    (hz0 : 2 ≤ z_0) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 1)) :
    0 < f (z_0 - 1) ∧ lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1) ∧
      ((f (z_0 + 1) ≠ 0 ∧ f (z_0 + 1) % 2 = 0) ∨
        ∃ z_prev, 1 ≤ z_prev ∧ z_prev ≤ z_0 - 3 ∧ (z_0 - z_prev) % 2 = 1 ∧
          lastOccBeforeFn f z_0 0 = some z_prev ∧ f (z_0 + 1) = z_0 - z_prev) := by {
  have h_new := (isVanEckFrom_zero_iff_first_occ f (z_0 - 1) (z_0 - 1) h_rec le_rfl).mp
    ((Nat.sub_add_cancel (by { omega } : 1 ≤ z_0)).symm ▸ hfz0)
  have hpos := Nat.pos_of_ne_zero (fun h0 => h_new 0 (by { omega }) (hf0.trans h0.symm))
  refine ⟨hpos, lastOccBeforeFn_eq_some_of_prev f z_0 (z_0 - 1) _ (by { omega }) rfl
    (fun _ hk1 hk2 => by { omega }), ?_⟩
  cases hocc0 : lastOccBeforeFn f z_0 0 with
  | none => exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
  | some z_prev =>
    have hzp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
    have hzp1 : 1 ≤ z_prev := by_contra (fun hc => hzp.2.2 1 (by { omega }) (by { omega }) hf1)
    have hzp_ne : z_prev ≠ z_0 - 1 := fun heq => Nat.ne_of_gt hpos (heq ▸ hzp.2.1)
    have hr0 := h_rec z_0 (by { omega })
    rw [hfz0, hocc0] at hr0
    change f (z_0 + 1) = z_0 - z_prev at hr0
    by_cases hev : (z_0 - z_prev) % 2 = 0
    · exact Or.inl ⟨by { omega }, hr0.symm ▸ hev⟩
    · exact Or.inr ⟨z_prev, hzp1, by { omega }, by { omega }, rfl, hr0⟩
}

/-- **Pre-Cut Window `W = 2` Odd-Birth & Double-Anchor Pruning**: either `f` emits a positive even
in `(z_0 - 2, z_0 + 1]`, or `f (z_0 - 1)` and `z_0 - z_prev` are odd and `p_gen` is shadowed. -/
theorem isVanEckFrom_odd_w2_pruning (f : ℕ → ℕ) (z_0 z_prev : ℕ)
    (hz0 : 3 ≤ z_0) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) :
    (∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 1 ∧ f k ≠ 0 ∧ f k % 2 = 0) ∨
      (z_prev ≤ z_0 - 3 ∧ (z_0 - z_prev) % 2 = 1 ∧ f (z_0 - 1) % 2 = 1 ∧
        (∀ i < z_0 - 1, f i ≠ f (z_0 - 1)) ∧
        lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1) ∧
        2 ≤ z_0 - 2 - f (z_0 - 1) ∧ z_0 - 2 - f (z_0 - 1) < z_0 - 2 ∧
        z_0 - 2 - f (z_0 - 1) ≠ z_prev ∧
        ∀ w, lastOccBeforeFn f z_0 w ≠ some (z_0 - 2 - f (z_0 - 1))) := by {
  have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hz0 hf0 hfz0 h_rec
  have hzp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hr0 := h_rec z_0 (by { omega })
  rw [hfz0, hocc0] at hr0
  change f (z_0 + 1) = z_0 - z_prev at hr0
  by_cases hvb_ev : f (z_0 - 1) % 2 = 0
  · exact Or.inl ⟨z_0 - 1, by { omega }, by { omega }, by { omega }, hvb_ev⟩
  · by_cases hzp_ev : (z_0 - z_prev) % 2 = 0
    · exact Or.inl ⟨z_0 + 1, by { omega }, le_rfl, by { omega }, hr0.symm ▸ hzp_ev⟩
    · have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hz0 hf0 hf1 hfz0 h_rec hocc0
        (by { omega })
      have h_new := (isVanEckFrom_zero_iff_first_occ f (z_0 - 2) (z_0 - 1) h_rec (by { omega })).mp
        ((Nat.sub_add_cancel (by { omega } : 1 ≤ z_0)).symm ▸ hfz0)
      exact Or.inr ⟨hpr.1, by { omega }, by { omega }, h_new, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1,
        hpr.2.2.2.2.1, hpr.2.2.2.2.2⟩
}

/-- Pre-Cut Window `W = 1` Universal `OnlyOddsAndZeros` Refuter (`z_prev ≤ z_0 - 3`). -/
def refuteOddW1 (z_0 fuel : ℕ) : Bool :=
  (List.range (z_0 - 1)).all (fun zPrev =>
    if Nat.ble 1 zPrev && Nat.beq ((z_0 - zPrev) % 2) 1 then
      refuteFast fuel (z_0 + 1) (z_0 - zPrev) [(0, z_0)]
        ((List.range z_0).filter (fun p => Nat.ble 2 p && !Nat.beq p zPrev))
    else true)

/-- **Soundness of `refuteOddW1`** for `IsVanEckFrom f (z_0 - 1)`. -/
theorem refuteOddW1_sound (f : ℕ → ℕ) (z_0 fuel : ℕ)
    (hz0 : 2 ≤ z_0) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 1)) (h_cert : refuteOddW1 z_0 fuel = true) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
  rcases (isVanEckFrom_odd_w1_pruning f z_0 hz0 hf0 hf1 hfz0 h_rec).2.2 with
    ⟨hfnz, hfev⟩ | ⟨z_prev, hzp1, hzp_le, hodd, hocc0, hf1_z0⟩
  · exact ⟨z_0 + 1, Nat.lt_succ_self z_0, by { omega }, hfnz, hfev⟩
  · have hall := (List.all_eq_true.mp h_cert) z_prev (List.mem_range.mpr (by { omega }))
    rw [(Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq.mpr hzp1, Nat.beq_eq.mpr hodd⟩, if_pos rfl] at hall
    have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
    rcases refuteFast_sound f z_0 (fun m hm => h_rec m (by { omega })) fuel (z_0 + 1)
      (z_0 - z_prev) [(0, z_0)] _ hall (validDFSState_init_z0 f z_0 z_prev hf0 hf1 hfz0 hf1_z0
        hzp_sp.2.1) with ⟨k, hk1, hk2, hnz, hev⟩
    exact ⟨k, by { omega }, hk2, hnz, hev⟩
}

/-- Unified `VanEckTrie` `OnlyOddsAndZeros` DFS refuter with `base` prefix-oracle fallback. -/
def oddTrieRefuteBase (d : ℕ) (base : VanEckTrie) : ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, cur, t, free =>
    match trieGet d t cur with
    | some q =>
      if Nat.beq ((m - q) % 2) 0 then true
      else oddTrieRefuteBase d base fuel (m + 1) (m - q) (trieSet d t cur m) free
    | none =>
      let t' := trieSet d t cur m
      let okFb := match trieGet d base cur with
        | none => oddTrieRefuteBase d base fuel (m + 1) 0 t' free
        | some p =>
          if Nat.beq ((m - p) % 2) 0 then true
          else oddTrieRefuteBase d base fuel (m + 1) (m - p) t' free
      okFb && allFreeOdd (fun p =>
        oddTrieRefuteBase d base fuel (m + 1) (m - p) t' (removeFirst p free)) m free

/-- Single-`zPrev` slice of the `W = 2` `K`-Prefix-Anchored `OnlyOddsAndZeros` Refuter. -/
def oddTrieRefuteW2At (d K z_0 fuel zPrev : ℕ) (base : VanEckTrie) : Bool :=
  if Nat.ble zPrev (z_0 - 3) && Nat.beq ((z_0 - zPrev) % 2) 1 then
    (List.range (z_0 - 2)).all (fun pGen =>
      if Nat.ble 2 pGen && !Nat.beq pGen zPrev then
        let vB := (z_0 - 2) - pGen
        if Nat.beq vB 0 || Nat.beq (vB % 2) 0 || (trieGet d base vB).isSome then true
        else
          let t0 := trieSet d (trieSet d .empty 0 z_0) vB (z_0 - 1)
          let free := (List.range (z_0 - 1)).filter (fun p =>
            Nat.ble (K + 1) p && !Nat.beq p zPrev && !Nat.beq p pGen)
          oddTrieRefuteBase d base fuel (z_0 + 1) (z_0 - zPrev) t0 free
      else true)
  else true

/-- Unified Pre-Cut Window `W = 2` `OnlyOddsAndZeros` Refuter (`K = 1` or `K`-anchored). -/
def oddTrieRefuteW2 (d K z_0 fuel : ℕ) : Bool :=
  let base := (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1
  (match trieGet d base 0 with
    | none => false
    | some zp0 => oddTrieRefuteW2At d K z_0 fuel zp0 base) &&
    (List.range (z_0 - 2)).all (fun zPrev =>
      if Nat.ble (K + 1) zPrev then oddTrieRefuteW2At d K z_0 fuel zPrev base else true)

lemma oddTrieRefuteBase_fb (f : ℕ → ℕ) (d K z_0 fl m cur : ℕ) (base t : VanEckTrie)
    (free : List ℕ) (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d)
    (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' c' t' fr', m' + fl ≤ 2 ^ d → oddTrieRefuteBase d base fl m' c' t' fr' = true →
      ValidTrieBaseState f d K z_0 m' c' base t' fr' →
      ∃ k, m' < k ∧ k ≤ m' + fl ∧ f k ≠ 0 ∧ f k % 2 = 0)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free) (hcur_nz : cur ≠ 0)
    (hocc_fb : lastOccBeforeFn f m cur = trieGet d base cur)
    (h_fb : (match trieGet d base cur with
      | none => oddTrieRefuteBase d base fl (m + 1) 0 (trieSet d t cur m) free
      | some p => if Nat.beq ((m - p) % 2) 0 then true
        else oddTrieRefuteBase d base fl (m + 1) (m - p) (trieSet d t cur m) free) = true) :
    ∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  rw [hs.hcur, hocc_fb] at hr
  have hfr := trieBase_preserve_free f d K z_0 m cur t free hc_lt hs.hfree
  cases hgb : trieGet d base cur with
  | none =>
    rw [hgb] at hr h_fb
    rcases ih (m + 1) 0 _ free (by { omega }) h_fb
      (validTrieBaseState_step f d K z_0 m cur 0 base t free free h_rec hm_lt hs hr hfr) with
      ⟨k, hk1, hk2, hnz, hev⟩
    exact ⟨k, by { omega }, by { omega }, hnz, hev⟩
  | some p =>
    rw [hgb] at hr h_fb
    dsimp only at h_fb
    change f (m + 1) = m - p at hr
    have hlob_p := (hs.hbase cur hc_lt hcur_nz).symm.trans hgb
    have hp_lt := (lastOccBeforeFn_eq_some_spec f K cur p hlob_p).1
    have hk_le := hs.hk_le
    have hm_gt := hs.hm
    cases hb : Nat.beq ((m - p) % 2) 0 with
    | true =>
      exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, by { omega }, hr.symm ▸ Nat.beq_eq.mp hb⟩
    | false =>
      rw [hb, if_neg (by { decide })] at h_fb
      rcases ih (m + 1) (m - p) _ free (by { omega }) h_fb
        (validTrieBaseState_step f d K z_0 m cur (m - p) base t free free h_rec hm_lt hs hr hfr)
        with ⟨k, hk1, hk2, hnz, hev⟩
      exact ⟨k, by { omega }, by { omega }, hnz, hev⟩
}

lemma oddTrieRefuteBase_none (f : ℕ → ℕ) (d K z_0 fl m cur : ℕ) (base t : VanEckTrie)
    (free : List ℕ) (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d)
    (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' c' t' fr', m' + fl ≤ 2 ^ d → oddTrieRefuteBase d base fl m' c' t' fr' = true →
      ValidTrieBaseState f d K z_0 m' c' base t' fr' →
      ∃ k, m' < k ∧ k ≤ m' + fl ∧ f k ≠ 0 ∧ f k % 2 = 0)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free) (hgt : trieGet d t cur = none)
    (h_fb : (match trieGet d base cur with
      | none => oddTrieRefuteBase d base fl (m + 1) 0 (trieSet d t cur m) free
      | some p => if Nat.beq ((m - p) % 2) 0 then true
        else oddTrieRefuteBase d base fl (m + 1) (m - p) (trieSet d t cur m) free) = true)
    (h_fr : allFreeOdd (fun p =>
      oddTrieRefuteBase d base fl (m + 1) (m - p) (trieSet d t cur m) (removeFirst p free))
      m free = true) :
    ∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
  have hcur_nz : cur ≠ 0 := fun hc0 => by {
    rcases hs.hzero with ⟨qz, hqz⟩
    nomatch (hc0 ▸ hgt : trieGet d t 0 = none).symm.trans hqz
  }
  have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
    (hs.ht_none cur hc_lt hgt)
  by_cases hex : ∃ p, K ≤ p ∧ lastOccBeforeFn f z_0 cur = some p
  · rcases hex with ⟨p, hkp, ho⟩
    have hr := h_rec m (Nat.le_of_lt hs.hm)
    rw [hs.hcur, hocc_m, ho] at hr
    change f (m + 1) = m - p at hr
    have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 cur p ho
    have hp_lt := hp_sp.1
    have hm_gt := hs.hm
    by_cases hev : (m - p) % 2 = 0
    · exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, by { omega }, hr.symm ▸ hev⟩
    · have href := allFreeOdd_spec _ m free h_fr p (hs.hfree cur hc_lt p hcur_nz hgt hkp ho)
        (by { omega })
      rcases ih (m + 1) (m - p) _ _ (by { omega }) href
        (validTrieBaseState_step f d K z_0 m cur (m - p) base t free _ h_rec hm_lt hs hr
          (fun v hv p' hpv hgv hkp' hp' => by {
            rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
            split_ifs at hgv with hvc
            have hne : p' ≠ p := fun heq => hvc
              ((lastOccBeforeFn_eq_some_spec f z_0 v p' hp').2.1.symm.trans (heq ▸ hp_sp.2.1))
            exact mem_removeFirst_of_ne p p' free (hs.hfree v hv p' hpv hgv hkp' hp') hne
          })) with ⟨k, hk1, hk2, hnz, hev'⟩
      exact ⟨k, by { omega }, by { omega }, hnz, hev'⟩
  · have hocc_k := lastOccBeforeFn_eq_of_lt_bound f K z_0 cur hs.hk_le
      (fun p hp => by_contra (fun hge => hex ⟨p, by { omega }, hp⟩))
    exact oddTrieRefuteBase_fb f d K z_0 fl m cur base t free h_rec hm_lt hc_lt h_bnd ih hs
      hcur_nz (hocc_m.trans (hocc_k.trans (hs.hbase cur hc_lt hcur_nz).symm)) h_fb
}

/-- **Soundness of `oddTrieRefuteBase`** (`m + fuel ≤ 2 ^ d`). -/
theorem oddTrieRefuteBase_sound (f : ℕ → ℕ) (d K z_0 : ℕ) (base : VanEckTrie)
    (h_rec : IsVanEckFrom f z_0) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie) (free : List ℕ),
      m + fuel ≤ 2 ^ d → oddTrieRefuteBase d base fuel m cur t free = true →
      ValidTrieBaseState f d K z_0 m cur base t free →
      ∃ k, m < k ∧ k ≤ m + fuel ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ h
    simp [oddTrieRefuteBase] at h
  | succ fl ih =>
    intro m cur t free h_bnd h hs
    have hm_lt : m < 2 ^ d := by { omega }
    have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
    simp only [oddTrieRefuteBase] at h
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hgt] at h
      dsimp only at h
      have hq_sp := hs.ht_some cur hc_lt q hgt
      have hq_lt := hq_sp.1
      have hr := h_rec m (Nat.le_of_lt hs.hm)
      rw [hs.hcur, hq_sp.2] at hr
      change f (m + 1) = m - q at hr
      cases hb : Nat.beq ((m - q) % 2) 0 with
      | true =>
        exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, by { omega }, hr.symm ▸ Nat.beq_eq.mp hb⟩
      | false =>
        rw [hb, if_neg (by { decide })] at h
        have hfr := trieBase_preserve_free f d K z_0 m cur t free hc_lt hs.hfree
        rcases ih (m + 1) (m - q) _ free (by { omega }) h
          (validTrieBaseState_step f d K z_0 m cur (m - q) base t free free h_rec hm_lt hs hr hfr)
          with ⟨k, hk1, hk2, hnz, hev⟩
        exact ⟨k, by { omega }, by { omega }, hnz, hev⟩
    | none =>
      rw [hgt] at h
      simp only [Bool.and_eq_true] at h
      exact oddTrieRefuteBase_none f d K z_0 fl m cur base t free h_rec hm_lt hc_lt h_bnd ih hs hgt
        h.1 h.2
}

lemma validTrieBaseState_init_oddW2 (f : ℕ → ℕ) (d K z_0 z_prev : ℕ) (base : VanEckTrie)
    (hKz : K + 3 ≤ z_0) (hz0_lt : z_0 < 2 ^ d) (hfz0 : f z_0 = 0)
    (hvB_pos : 0 < f (z_0 - 1)) (hvB_lt : f (z_0 - 1) < 2 ^ d)
    (hoccV : lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev)
    (hsh : ∀ w, lastOccBeforeFn f z_0 w ≠ some (z_0 - 2 - f (z_0 - 1)))
    (hbase : ∀ v < 2 ^ d, trieGet d base v = lastOccBeforeFn f (K + 1) v)
    (hr0 : f (z_0 + 1) = z_0 - z_prev) :
    ValidTrieBaseState f d (K + 1) z_0 (z_0 + 1) (z_0 - z_prev) base
      (trieSet d (trieSet d .empty 0 z_0) (f (z_0 - 1)) (z_0 - 1))
      ((List.range (z_0 - 1)).filter (fun p =>
        Nat.ble (K + 1) p && !Nat.beq p z_prev && !Nat.beq p (z_0 - 2 - f (z_0 - 1)))) := by {
  have h0_lt : 0 < 2 ^ d := by { omega }
  refine ⟨by { omega }, Nat.lt_succ_self z_0, hr0, by { omega }, ⟨z_0, by {
    rw [trieGet_trieSet d _ _ _ 0 hvB_lt h0_lt, if_neg (by { omega }),
      trieGet_trieSet d .empty 0 z_0 0 h0_lt h0_lt, if_pos rfl] }⟩,
    fun v hv q hg => w2_t0_some_spec f d z_0 v q hvB_lt h0_lt hv (by { omega }) hfz0 hvB_pos
      hoccV hg, ?_, fun v hv _ => hbase v hv, ?_⟩
  · intro v hv hget j hj1 hj2
    rw [trieGet_trieSet d _ _ _ v hvB_lt hv] at hget
    split_ifs at hget
    rw [trieGet_trieSet d .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0
    exact (by { omega } : j = z_0) ▸ hfz0 ▸ Ne.symm hv0
  · intro v hv p hv0 hget hkp hp_occ
    rw [trieGet_trieSet d _ _ _ v hvB_lt hv] at hget
    split_ifs at hget with hvvB
    have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 v p hp_occ
    have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
    have h1 : p ≠ z_0 - 1 := fun heq => hvvB (hp_sp.2.1.symm.trans (heq ▸ rfl))
    have h2 : (!Nat.beq p z_prev) = true := by {
      rw [nat_beq_false_of_ne p z_prev (fun heq => hv0 (hp_sp.2.1.symm.trans (by {
        rw [heq]
        exact hzp_sp.2.1 })))]
      rfl
    }
    have h3 : (!Nat.beq p (z_0 - 2 - f (z_0 - 1))) = true := by {
      rw [nat_beq_false_of_ne p _ (fun heq => hsh v (by {
        rw [← heq]
        exact hp_occ }))]
      rfl
    }
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by { omega }),
      (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq.mpr hkp, h2⟩, h3⟩⟩
}

lemma oddTrieRefuteW2At_sound (f : ℕ → ℕ) (d K z_0 fuel z_prev : ℕ) (base : VanEckTrie)
    (hKz : K + 3 ≤ z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (hbase : ∀ v < 2 ^ d, trieGet d base v = lastOccBeforeFn f (K + 1) v)
    (h_rec : IsVanEckFrom f (z_0 - 2)) (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev)
    (h_at : oddTrieRefuteW2At d K z_0 fuel z_prev base = true) :
    ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
  rcases isVanEckFrom_odd_w2_pruning f z_0 z_prev (by { omega }) hf0 hf1 hfz0 h_rec hocc0 with
    ⟨k, hk1, hk2, hnz, hev⟩ | ⟨hzp_le, hzp_odd, hvB_odd, hvB_new, hoccV, hpG2, hpG_lt, hpG_ne, hsh⟩
  · exact ⟨k, hk1, by { omega }, hnz, hev⟩
  · have hvB_lt : f (z_0 - 1) < 2 ^ d := by { omega }
    have hvB_none := (hbase _ hvB_lt).trans
      ((lastOccBeforeFn_eq_none_iff f (K + 1) _).mpr (fun i hi => hvB_new i (by { omega })))
    dsimp only [oddTrieRefuteW2At] at h_at
    rw [(Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq.mpr hzp_le, Nat.beq_eq.mpr hzp_odd⟩,
      if_pos rfl] at h_at
    have hpG_ok := (List.all_eq_true.mp h_at) (z_0 - 2 - f (z_0 - 1)) (List.mem_range.mpr hpG_lt)
    have hnb_pg : (!Nat.beq (z_0 - 2 - f (z_0 - 1)) z_prev) = true := by {
      rw [nat_beq_false_of_ne _ _ hpG_ne]
      rfl
    }
    rw [(Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq.mpr hpG2, hnb_pg⟩, if_pos rfl] at hpG_ok
    rw [(by { omega } : (z_0 - 2) - (z_0 - 2 - f (z_0 - 1)) = f (z_0 - 1)),
      nat_beq_false_of_ne _ 0 (by { omega }), nat_beq_false_of_ne _ 0 (by { omega }), hvB_none,
      if_neg (by { decide })] at hpG_ok
    have hr0 := h_rec z_0 (by { omega })
    rw [hfz0, hocc0] at hr0
    have hs0 := validTrieBaseState_init_oddW2 f d K z_0 z_prev base hKz (by { omega }) hfz0
      (by { omega }) hvB_lt hoccV hocc0 hsh hbase hr0
    rcases oddTrieRefuteBase_sound f d (K + 1) z_0 base (fun m hm => h_rec m (by { omega }))
      fuel (z_0 + 1) (z_0 - z_prev) _ _ hbnd hpG_ok hs0 with ⟨k, hk1, hk2, hnz, hev⟩
    exact ⟨k, by { omega }, hk2, hnz, hev⟩
}

/-- **Master Soundness of `oddTrieRefuteW2`**: any `f` agreeing with `vanEckNthTerm` on `[0, K]`
(`1 ≤ K`, `K + 3 ≤ z_0`), with `f z_0 = 0` and `IsVanEckFrom f (z_0 - 2)`, emits a positive even. -/
theorem oddTrieRefuteW2_sound (f : ℕ → ℕ) (d K z_0 fuel : ℕ)
    (hK1 : 1 ≤ K) (hKz : K + 3 ≤ z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (h_ag : ∀ i ≤ K, f i = vanEckNthTerm i) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) (h_cert : oddTrieRefuteW2 d K z_0 fuel = true) :
    ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
  have hf0 : f 0 = 0 := h_ag 0 (by { omega })
  have hf1 : f 1 = 0 := h_ag 1 hK1
  have hrun := fastTwosRun_valid d (K + 1) (0, 0, .empty, 0) (by { omega })
    ⟨rfl, fun v _ => trieGet_empty d v, rfl⟩
  have hbase : ∀ v < 2 ^ d, trieGet d (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1 v =
      lastOccBeforeFn f (K + 1) v := fun v hv =>
    (hrun.1.trans (Nat.zero_add _) ▸ hrun.2.2.1 v hv).trans
      (lastOccBeforeFn_eq_lastOccBefore f (K + 1) v (fun i hi => h_ag i (by { omega }))).symm
  cases hocc0 : lastOccBeforeFn f z_0 0 with
  | none => exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
  | some z_prev =>
    have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
    rcases isVanEckFrom_odd_w2_pruning f z_0 z_prev (by { omega }) hf0 hf1 hfz0 h_rec hocc0 with
      ⟨k, hk1, hk2, hnz, hev⟩ | _
    · exact ⟨k, hk1, by { omega }, hnz, hev⟩
    · have hc := (Bool.and_eq_true _ _).mp h_cert
      by_cases hzp_K : K + 1 ≤ z_prev
      · have hall := (List.all_eq_true.mp hc.2) z_prev (List.mem_range.mpr (by { omega }))
        rw [Nat.ble_eq.mpr hzp_K, if_pos rfl] at hall
        exact oddTrieRefuteW2At_sound f d K z_0 fuel z_prev _ hKz hbnd hf0 hf1 hfz0 hbase
          h_rec hocc0 hall
      · have hb0 := (hbase 0 (by { omega })).trans ((lastOccBeforeFn_split_cut f (K + 1) z_0 0
          (by { omega }) (fun j _ hj2 => hzp_sp.2.2 j (by { omega }) hj2)).symm.trans hocc0)
        have hok0 := hc.1
        rw [hb0] at hok0
        exact oddTrieRefuteW2At_sound f d K z_0 fuel z_prev _ hKz hbnd hf0 hf1 hfz0 hbase
          h_rec hocc0 hok0
}

/-- **Unconditional Pre-Cut `W = 2` Bridge to `InfinitePosEvens` (`[C1]`)**: refuting
`oddTrieRefuteW2` for all `z_0 ≥ K + 3` at ANY fixed anchor `K ≥ 1` implies `InfinitePosEvens`. -/
theorem infinitePosEvens_of_w2_zero_cut_refuted (K : ℕ) (hK1 : 1 ≤ K)
    (h_cut : ∀ z_0 ≥ K + 3, ∃ d fuel, z_0 + 1 + fuel ≤ 2 ^ d ∧
      oddTrieRefuteW2 d K z_0 fuel = true) :
    InfinitePosEvens := by {
  intro N
  rcases infinite_zeros_vanEck (max (N + 2) (K + 2)) with ⟨z_0, hz0_gt, hz0_zero⟩
  rcases h_cut z_0 (by { omega }) with ⟨d, fuel, hbnd, h_cert⟩
  rcases oddTrieRefuteW2_sound vanEckNthTerm d K z_0 fuel hK1 (by { omega }) hbnd
    (fun _ _ => rfl) hz0_zero (vanEckNthTerm_isVanEckFrom (z_0 - 2)) h_cert with
    ⟨k, hk_gt, _, hknz, hkev⟩
  exact ⟨k, by { omega }, Nat.pos_of_ne_zero hknz, hkev⟩
}

lemma pre_cut_zero_cut_certs :
    ((List.range 9).all (fun z => if Nat.ble 3 z then refuteOddW1 z 21 else true) &&
     (List.range 10).all (fun z => if Nat.ble 4 z then oddTrieRefuteW2 6 1 z 13 else true) &&
     (List.range 15).all (fun z => if Nat.ble 13 z then oddTrieRefuteW2 6 8 z 14 else true) &&
     (List.range 20).all (fun z => if Nat.ble 15 z then oddTrieRefuteW2 6 12 z 19 else true) &&
     (List.range 23).all (fun z => if Nat.ble 20 z then oddTrieRefuteW2 6 15 z 24 else true)) =
      true := by {
  decide +kernel
}

/-- **Universal `W = 1, 2` Zero-Cut Certificates (`3 ≤ z_0 ≤ 12`)**: certifies universal `W = 1`
and `W = 2` cuts (`f 0 = f 1 = f z_0 = 0` only, arbitrary wildcards) across `3 ≤ z_0 ≤ 12`. -/
theorem universal_pre_cut_zero_cuts_refuted :
    (∀ (f : ℕ → ℕ) (z_0 : ℕ), 3 ≤ z_0 → z_0 ≤ 12 → f 0 = 0 → f 1 = 0 → f z_0 = 0 →
      IsVanEckFrom f (z_0 - 1) → ∃ k, z_0 < k ∧ k ≤ z_0 + 46 ∧ f k ≠ 0 ∧ f k % 2 = 0) ∧
    (∀ (f : ℕ → ℕ) (z_0 : ℕ), 3 ≤ z_0 → z_0 ≤ 12 → f 0 = 0 → f 1 = 0 → f z_0 = 0 →
      IsVanEckFrom f (z_0 - 2) → ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 46 ∧ f k ≠ 0 ∧ f k % 2 = 0) := by {
  have hc1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp pre_cut_zero_cut_certs).1).1).1
  have h_u12 : ∀ (f : ℕ → ℕ) (z_0 : ℕ), 3 ≤ z_0 → z_0 ≤ 12 → f 0 = 0 → f 1 = 0 → f z_0 = 0 →
      IsVanEckFrom f z_0 → ∃ k, z_0 < k ∧ k ≤ z_0 + 46 ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
    intro f z_0 hge hle hf0 hf1 hfz0 h_rec
    rcases only_odds_zero_cut_refuted_le_twelve z_0 hge hle with ⟨fl, hfl, hc⟩
    rcases refuteZ0Fast_sound f z_0 fl (by { omega }) hf0 hf1 hfz0 h_rec hc with
      ⟨k, hk1, hk2, hnz, hev⟩
    exact ⟨k, hk1, by { omega }, hnz, hev⟩
  }
  refine ⟨fun f z_0 hge hle hf0 hf1 hfz0 h_rec => ?_, fun f z_0 hge hle hf0 hf1 hfz0 h_rec => ?_⟩
  · by_cases h8 : z_0 ≤ 8
    · have hc := (List.all_eq_true.mp hc1.1) z_0 (List.mem_range.mpr (by { omega }))
      rw [Nat.ble_eq.mpr hge, if_pos rfl] at hc
      rcases refuteOddW1_sound f z_0 21 (by { omega }) hf0 hf1 hfz0 h_rec hc with
        ⟨k, hk1, hk2, hnz, hev⟩
      exact ⟨k, hk1, by { omega }, hnz, hev⟩
    · exact h_u12 f z_0 hge hle hf0 hf1 hfz0 (fun m hm => h_rec m (by { omega }))
  · by_cases h49 : 4 ≤ z_0 ∧ z_0 ≤ 9
    · have hc := (List.all_eq_true.mp hc1.2) z_0 (List.mem_range.mpr (by { omega }))
      rw [Nat.ble_eq.mpr h49.1, if_pos rfl] at hc
      have hag1 : ∀ i ≤ 1, f i = vanEckNthTerm i := fun i hi => by {
        interval_cases i
        · exact hf0
        · exact hf1
      }
      rcases oddTrieRefuteW2_sound f 6 1 z_0 13 le_rfl (by { omega }) (by { omega }) hag1 hfz0
        h_rec hc with ⟨k, hk1, hk2, hnz, hev⟩
      exact ⟨k, hk1, by { omega }, hnz, hev⟩
    · rcases h_u12 f z_0 hge hle hf0 hf1 hfz0 (fun m hm => h_rec m (by { omega })) with
        ⟨k, hk1, hk2, hnz, hev⟩
      exact ⟨k, by { omega }, hk2, hnz, hev⟩
}

/-- **Prefix-Anchored `W = 2` Zero-Cut Frontier (`z_0 ≤ 19` at `K = 12`, `z_0 ≤ 22` at `K = 15`)**:
kernel-certifies `OnlyOddsAndZeros` pre-cut refutation past `z_0 = 18` to `z_0 ≤ 22`. -/
theorem anchored_w2_zero_cuts_refuted_le_twentytwo :
    (∀ (f : ℕ → ℕ) (z_0 : ℕ), 3 ≤ z_0 → z_0 ≤ 19 → (∀ i ≤ 12, f i = vanEckNthTerm i) →
      f z_0 = 0 → IsVanEckFrom f (z_0 - 2) →
      ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 46 ∧ f k ≠ 0 ∧ f k % 2 = 0) ∧
    (∀ (f : ℕ → ℕ) (z_0 : ℕ), 3 ≤ z_0 → z_0 ≤ 22 → (∀ i ≤ 15, f i = vanEckNthTerm i) →
      f z_0 = 0 → IsVanEckFrom f (z_0 - 2) →
      ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 46 ∧ f k ≠ 0 ∧ f k % 2 = 0) := by {
  have hc4 := (Bool.and_eq_true _ _).mp pre_cut_zero_cut_certs
  have hc3 := (Bool.and_eq_true _ _).mp hc4.1
  have hc2 := (Bool.and_eq_true _ _).mp hc3.1
  have h_k12 : ∀ (f : ℕ → ℕ) (z_0 : ℕ), 3 ≤ z_0 → z_0 ≤ 19 → (∀ i ≤ 12, f i = vanEckNthTerm i) →
      f z_0 = 0 → IsVanEckFrom f (z_0 - 2) →
      ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 46 ∧ f k ≠ 0 ∧ f k % 2 = 0 := by {
    intro f z_0 hge hle hag hfz0 h_rec
    by_cases h12 : z_0 ≤ 12
    · exact universal_pre_cut_zero_cuts_refuted.2 f z_0 hge h12 (hag 0 (by { omega }))
        (hag 1 (by { omega })) hfz0 h_rec
    · by_cases h14 : z_0 ≤ 14
      · have hc := (List.all_eq_true.mp hc2.2) z_0 (List.mem_range.mpr (by { omega }))
        rw [Nat.ble_eq.mpr (by { omega }), if_pos rfl] at hc
        rcases oddTrieRefuteW2_sound f 6 8 z_0 14 (by { omega }) (by { omega }) (by { omega })
          (fun i hi => hag i (by { omega })) hfz0 h_rec hc with ⟨k, hk1, hk2, hnz, hev⟩
        exact ⟨k, hk1, by { omega }, hnz, hev⟩
      · have hc := (List.all_eq_true.mp hc3.2) z_0 (List.mem_range.mpr (by { omega }))
        rw [Nat.ble_eq.mpr (by { omega }), if_pos rfl] at hc
        rcases oddTrieRefuteW2_sound f 6 12 z_0 19 (by { omega }) (by { omega }) (by { omega })
          hag hfz0 h_rec hc with ⟨k, hk1, hk2, hnz, hev⟩
        exact ⟨k, hk1, by { omega }, hnz, hev⟩
  }
  refine ⟨h_k12, fun f z_0 hge hle hag hfz0 h_rec => ?_⟩
  by_cases h19 : z_0 ≤ 19
  · exact h_k12 f z_0 hge h19 (fun i hi => hag i (by { omega })) hfz0 h_rec
  · have hc := (List.all_eq_true.mp hc4.2) z_0 (List.mem_range.mpr (by { omega }))
    rw [Nat.ble_eq.mpr (by { omega }), if_pos rfl] at hc
    rcases oddTrieRefuteW2_sound f 6 15 z_0 24 (by { omega }) (by { omega }) (by { omega })
      hag hfz0 h_rec hc with ⟨k, hk1, hk2, hnz, hev⟩
    exact ⟨k, hk1, by { omega }, hnz, hev⟩
}

end R07Sub02
