import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.05 — Zero-Sandwich, Stutter-Step & 3-Hop Minimal Unsatisfiable Cores (MUCs)

Symbolic `IsVanEckFrom` MUC theorems (zero-sandwich, stutter-step, 3-hop & 4-hop chain resonance)
and a verified `O(1)` boolean `mucLookahead` pruning oracle for `2`-free `ValidTrieBaseState`s.
-/

namespace R01Sub05

/-- Post-Cut Fresh-Birth Zero-Sandwich MUC (`(X, 0, X) → 2`). -/
theorem isVanEckFrom_muc_zero_sandwich (g : ℕ → ℕ) (M_0 m z_prev : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m) (hnz : g m ≠ 0)
    (hfresh : lastOccBeforeFn g m (g m) = none)
    (hocc0 : lastOccBeforeFn g m 0 = some z_prev) (hgap : m + 1 - z_prev = g m) :
    g (m + 1) = 0 ∧ g (m + 2) = g m ∧ g (m + 3) = 2 := by {
  have hr0 := h_rec m hm_M
  rw [hfresh] at hr0
  change g (m + 1) = 0 at hr0
  have hocc0' : lastOccBeforeFn g (m + 1) 0 = some z_prev := by {
    simp only [lastOccBeforeFn, if_neg hnz, hocc0] }
  have hb := isVanEckFrom_muc_birth_eq_zero_gap g M_0 z_prev (m + 1) h_rec
    (by { omega }) (by { omega }) hr0 hocc0' hgap.symm
  exact ⟨hr0, hb.1.trans hgap, hb.2⟩
}

/-- Exact Symbolic Characterization of the Zero-Sandwich `(X, 0, X)` (`M_0 ≤ m`). -/
theorem isVanEckFrom_zero_sandwich_iff (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m) (hex0 : ∃ i < m, g i = 0) :
    (g (m + 1) = 0 ∧ g (m + 2) = g m) ↔
      (g m ≠ 0 ∧ lastOccBeforeFn g m (g m) = none ∧
        ∃ z_prev, lastOccBeforeFn g m 0 = some z_prev ∧ m + 1 - z_prev = g m) := by {
  constructor
  · rintro ⟨hm1, hm2⟩
    rcases hex0 with ⟨i0, hi0_lt, hi0_0⟩
    have hnz : g m ≠ 0 := fun hz => by {
      have hpos := (isVanEckFrom_pos_iff_seen g M_0 m h_rec hm_M).mpr
        ⟨i0, hi0_lt, hi0_0.trans hz.symm⟩
      omega
    }
    have hfresh := (lastOccBeforeFn_eq_none_iff g m (g m)).mpr
      ((isVanEckFrom_zero_iff_first_occ g M_0 m h_rec hm_M).mp hm1)
    cases hocc0 : lastOccBeforeFn g m 0 with
    | none => exact False.elim (((lastOccBeforeFn_eq_none_iff g m 0).mp hocc0) i0 hi0_lt hi0_0)
    | some z_prev =>
      have hr1 := h_rec (m + 1) (Nat.le_succ_of_le hm_M)
      have hocc0' : lastOccBeforeFn g (m + 1) 0 = some z_prev := by {
        simp only [lastOccBeforeFn, if_neg hnz, hocc0] }
      rw [hm1, hocc0'] at hr1
      exact ⟨hnz, hfresh, z_prev, rfl, hr1.symm.trans hm2⟩
  · rintro ⟨hnz, hfresh, z_prev, hocc0, hgap⟩
    have h := isVanEckFrom_muc_zero_sandwich g M_0 m z_prev h_rec hm_M hnz hfresh hocc0 hgap
    exact ⟨h.1, h.2.1⟩
}

/-- Stutter-Step MUC (`(X, X, 1, X) → 2`). -/
theorem isVanEckFrom_muc_stutter_step (g : ℕ → ℕ) (M_0 m q_1 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m + 1) (hstut : g m = g (m + 1)) (hne1 : g m ≠ 1)
    (hocc1 : lastOccBeforeFn g m 1 = some q_1) (hgap1 : m + 2 - q_1 = g m) :
    g (m + 2) = 1 ∧ g (m + 3) = g m ∧ g (m + 4) = 2 := by {
  have hocc_stut : lastOccBeforeFn g (m + 1) (g (m + 1)) = some m := by {
    simp only [lastOccBeforeFn, hstut, ↓reduceIte] }
  have hr1 := h_rec (m + 1) hm_M
  rw [hocc_stut] at hr1
  have hm2 : g (m + 2) = 1 := by {
    change g (m + 2) = m + 1 - m at hr1
    omega
  }
  have hne1' : g (m + 1) ≠ 1 := hstut ▸ hne1
  have hocc1_m2 : lastOccBeforeFn g (m + 2) (g (m + 2)) = some q_1 := by {
    simp only [hm2, lastOccBeforeFn, if_neg hne1', if_neg hne1, hocc1] }
  have htwo := isVanEckFrom_muc_two_hop_resonance g M_0 (m + 1) q_1 h_rec (by { omega })
    (hm2.symm ▸ hne1') hocc1_m2 (hgap1.trans hstut)
  exact ⟨hm2, htwo.1.trans hstut.symm, htwo.2⟩
}

/-- Single-State Pre-Stutter MUC (`(X, X, 1, X) → 2` from index `m`). -/
theorem isVanEckFrom_muc_pre_stutter_step (g : ℕ → ℕ) (M_0 m q_x q_1 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m) (hne1 : g m ≠ 1)
    (hoccx : lastOccBeforeFn g m (g m) = some q_x) (hgapx : m - q_x = g m)
    (hocc1 : lastOccBeforeFn g m 1 = some q_1) (hgap1 : m + 2 - q_1 = g m) :
    g (m + 1) = g m ∧ g (m + 2) = 1 ∧ g (m + 3) = g m ∧ g (m + 4) = 2 := by {
  have hr0 := h_rec m hm_M
  rw [hoccx] at hr0
  have hm1 : g (m + 1) = g m := hr0.trans hgapx
  have hst := isVanEckFrom_muc_stutter_step g M_0 m q_1 h_rec (by { omega })
    hm1.symm hne1 hocc1 hgap1
  exact ⟨hm1, hst.1, hst.2.1, hst.2.2⟩
}

/-- Universal 3-Hop Chain Resonance MUC (`m → m + 1 → m + 2 → m + 3`). -/
theorem isVanEckFrom_muc_three_hop_chain (g : ℕ → ℕ) (M_0 m q_1 q_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m)
    (hocc1 : lastOccBeforeFn g m (g m) = some q_1) (hne : m - q_1 ≠ g m)
    (hocc2 : lastOccBeforeFn g m (m - q_1) = some q_2) (hgap2 : m + 1 - q_2 = g m) :
    g (m + 1) = m - q_1 ∧ g (m + 2) = g m ∧ g (m + 3) = 2 := by {
  have hr0 := h_rec m hm_M
  rw [hocc1] at hr0
  have hne_m : g m ≠ g (m + 1) := fun heq => hne (hr0.symm.trans heq.symm)
  have hocc2' : lastOccBeforeFn g (m + 1) (g (m + 1)) = some q_2 := by {
    simp only [hr0, lastOccBeforeFn, if_neg hne.symm, hocc2]
  }
  have htwo := isVanEckFrom_muc_two_hop_resonance g M_0 m q_2 h_rec (by { omega })
    hne_m hocc2' hgap2
  exact ⟨hr0, htwo.1, htwo.2⟩
}

/-- Universal 3-Lookback (4-Hop) Chain Resonance MUC (`m → m + 1 → m + 2 → m + 3 → m + 4`). -/
theorem isVanEckFrom_muc_four_hop_chain (g : ℕ → ℕ) (M_0 m q_1 q_2 q_3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m)
    (hocc1 : lastOccBeforeFn g m (g m) = some q_1) (hne_yx : m - q_1 ≠ g m)
    (hocc2 : lastOccBeforeFn g m (m - q_1) = some q_2)
    (hne_zy : m + 1 - q_2 ≠ m - q_1) (hne_zx : m + 1 - q_2 ≠ g m)
    (hocc3 : lastOccBeforeFn g m (m + 1 - q_2) = some q_3) (hgap3 : m + 2 - q_3 = m - q_1) :
    g (m + 1) = m - q_1 ∧ g (m + 2) = m + 1 - q_2 ∧ g (m + 3) = m - q_1 ∧ g (m + 4) = 2 := by {
  have hr0 := h_rec m hm_M
  rw [hocc1] at hr0
  have hocc2' : lastOccBeforeFn g (m + 1) (g (m + 1)) = some q_2 := by {
    simp only [hr0, lastOccBeforeFn, if_neg hne_yx.symm, hocc2]
  }
  have hocc3' : lastOccBeforeFn g (m + 1) (m + 1 - q_2) = some q_3 := by {
    simp only [lastOccBeforeFn, if_neg hne_zx.symm, hocc3]
  }
  have h3 := isVanEckFrom_muc_three_hop_chain g M_0 (m + 1) q_2 q_3 h_rec (by { omega })
    hocc2' (hr0.symm ▸ hne_zy) hocc3' (hr0.symm ▸ hgap3)
  exact ⟨hr0, h3.1, h3.2.1.trans hr0, h3.2.2⟩
}

/-- `O(1)` trie lookahead from a known prior anchor `q1` of `cur` at index `m`. -/
def mucHitLookahead (d m cur : ℕ) (t : VanEckTrie) (q1 : ℕ) : Bool :=
  let y := m - q1
  if y = 2 then true
  else if y = cur then
    if cur ≠ 1 then
      match trieGet d t 1 with
      | some qOne => decide (m + 2 - qOne = cur)
      | none => false
    else false
  else
    match trieGet d t y with
    | none => false
    | some q2 => decide (m + 1 - q2 = 2 ∨ m + 1 - q2 = cur)

/-- `O(1)` trie lookahead for a fresh-birth branch (`lastOccBeforeFn f m cur = none`). -/
def mucZeroSandwichCheck (d m cur : ℕ) (t : VanEckTrie) : Bool :=
  decide (cur ≠ 0) &&
    match trieGet d t 0 with
    | none => false
    | some qz => decide (m + 1 - qz = 2 ∨ m + 1 - qz = cur)

/-- Combined `O(1)` boolean MUC pruning oracle for `ValidTrieBaseState` search states. -/
def mucLookahead (d m cur : ℕ) (base t : VanEckTrie) (free : List ℕ) : Bool :=
  match trieGet d t cur with
  | some q1 => mucHitLookahead d m cur t q1
  | none =>
    match free with
    | _ :: _ => false
    | [] =>
      match trieGet d base cur with
      | some q1 => mucHitLookahead d m cur t q1
      | none => mucZeroSandwichCheck d m cur t

/-- Soundness of `mucHitLookahead` for any known prior anchor `q1` of `cur` at index `m`. -/
lemma mucHitLookahead_sound (f : ℕ → ℕ) (d K z_0 m cur q1 : ℕ) (base t : VanEckTrie)
    (free : List ℕ) (h_rec : IsVanEckFrom f z_0) (hbnd : m + 2 ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free)
    (hq1 : lastOccBeforeFn f m cur = some q1) (h_hit : mucHitLookahead d m cur t q1 = true) :
    ∃ k, m < k ∧ k ≤ m + 4 ∧ f k = 2 := by {
  have hq1_lt := (lastOccBeforeFn_eq_some_spec f m cur q1 hq1).1
  have hcur_occ : lastOccBeforeFn f m (f m) = some q1 := hs.hcur.symm ▸ hq1
  have hr0 := h_rec m (Nat.le_of_lt hs.hm)
  rw [hcur_occ] at hr0
  change f (m + 1) = m - q1 at hr0
  dsimp only [mucHitLookahead] at h_hit
  split_ifs at h_hit with hy2 hyc hc1
  · exact ⟨m + 1, by { omega }, by { omega }, hr0.trans hy2⟩
  · cases hg1 : trieGet d t 1 with
    | none => nomatch (hg1 ▸ h_hit)
    | some qOne =>
      rw [hg1, decide_eq_true_eq] at h_hit
      have hst := isVanEckFrom_muc_pre_stutter_step f z_0 m q1 qOne h_rec (Nat.le_of_lt hs.hm)
        (hs.hcur ▸ hc1) hcur_occ (hyc.trans hs.hcur.symm)
        (hs.ht_some 1 (by { omega }) qOne hg1).2 (h_hit.trans hs.hcur.symm)
      exact ⟨m + 4, by { omega }, le_rfl, hst.2.2.2⟩
  · cases hgy : trieGet d t (m - q1) with
    | none => nomatch (hgy ▸ h_hit)
    | some q2 =>
      rw [hgy, decide_eq_true_eq] at h_hit
      have hq2_occ := (hs.ht_some (m - q1) (by { omega }) q2 hgy).2
      rcases h_hit with hz2 | hzc
      · have hr1 := h_rec (m + 1) (Nat.le_succ_of_le (Nat.le_of_lt hs.hm))
        have hocc2' : lastOccBeforeFn f (m + 1) (f (m + 1)) = some q2 := by {
          simp only [hr0, lastOccBeforeFn, hs.hcur, if_neg (Ne.symm hyc), hq2_occ]
        }
        rw [hocc2'] at hr1
        exact ⟨m + 2, by { omega }, by { omega }, hr1.trans hz2⟩
      · have h3 := isVanEckFrom_muc_three_hop_chain f z_0 m q1 q2 h_rec (Nat.le_of_lt hs.hm)
          hcur_occ (hs.hcur ▸ hyc) hq2_occ (hzc.trans hs.hcur.symm)
        exact ⟨m + 3, by { omega }, by { omega }, h3.2.2⟩
}

/-- Soundness of `mucZeroSandwichCheck` on any fresh-birth branch, even when `free ≠ []`. -/
theorem mucZeroSandwichCheck_sound (f : ℕ → ℕ) (d K z_0 m cur : ℕ) (base t : VanEckTrie)
    (free : List ℕ) (h_rec : IsVanEckFrom f z_0) (hbnd : m + 2 ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free)
    (hfresh : lastOccBeforeFn f m cur = none) (h_zs : mucZeroSandwichCheck d m cur t = true) :
    ∃ k, m < k ∧ k ≤ m + 3 ∧ f k = 2 := by {
  rcases hs.hzero with ⟨qz, hqz⟩
  dsimp only [mucZeroSandwichCheck] at h_zs
  rw [hqz] at h_zs
  rcases Bool.and_eq_true _ _ |>.mp h_zs with ⟨hc0, hdisj⟩
  have hcur_nz : cur ≠ 0 := decide_eq_true_eq.mp hc0
  have hqz_occ := (hs.ht_some 0 (by { omega }) qz hqz).2
  rcases decide_eq_true_eq.mp hdisj with hb2 | hbc
  · have hr0 := h_rec m (Nat.le_of_lt hs.hm)
    rw [hs.hcur, hfresh] at hr0
    change f (m + 1) = 0 at hr0
    have hr1 := h_rec (m + 1) (Nat.le_succ_of_le (Nat.le_of_lt hs.hm))
    have hocc0' : lastOccBeforeFn f (m + 1) 0 = some qz := by {
      simp only [lastOccBeforeFn, hs.hcur, if_neg hcur_nz, hqz_occ]
    }
    rw [hr0, hocc0'] at hr1
    exact ⟨m + 2, by { omega }, by { omega }, hr1.trans hb2⟩
  · have hzs := isVanEckFrom_muc_zero_sandwich f z_0 m qz h_rec (Nat.le_of_lt hs.hm)
      (hs.hcur.trans_ne hcur_nz) (hs.hcur.symm ▸ hfresh) hqz_occ (hbc.trans hs.hcur.symm)
    exact ⟨m + 3, by { omega }, le_rfl, hzs.2.2⟩
}

/-- Soundness of `mucLookahead`: guarantees `f k = 2` within `4` steps (`m < k ≤ m + 4`). -/
theorem mucLookahead_sound (f : ℕ → ℕ) (d K z_0 m cur : ℕ) (base t : VanEckTrie)
    (free : List ℕ) (h_rec : IsVanEckFrom f z_0) (hbnd : m + 2 ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free)
    (h_muc : mucLookahead d m cur base t free = true) :
    ∃ k, m < k ∧ k ≤ m + 4 ∧ f k = 2 := by {
  have hc_lt : cur < 2 ^ d := Nat.lt_of_lt_of_le hs.hcur_lt (by { omega })
  simp only [mucLookahead] at h_muc
  cases hgt : trieGet d t cur with
  | some q1 =>
    rw [hgt] at h_muc
    exact mucHitLookahead_sound f d K z_0 m cur q1 base t free h_rec hbnd hs
      (hs.ht_some cur hc_lt q1 hgt).2 h_muc
  | none =>
    rw [hgt] at h_muc
    cases free with
    | cons _ _ => nomatch h_muc
    | nil =>
      have hcur_nz : cur ≠ 0 := fun hc0 => by {
        rcases hs.hzero with ⟨qz, hqz⟩
        rw [← hc0, hgt] at hqz
        nomatch hqz
      }
      have hocc_m := (lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
        (hs.ht_none cur hc_lt hgt)).trans
        ((lastOccBeforeFn_eq_of_lt_bound f K z_0 cur hs.hk_le (fun p hp => by {
          by_contra hge
          nomatch hs.hfree cur hc_lt p hcur_nz hgt (by { omega }) hp
        })).trans (hs.hbase cur hc_lt hcur_nz).symm)
      cases hgb : trieGet d base cur with
      | some q1 =>
        rw [hgb] at h_muc hocc_m
        exact mucHitLookahead_sound f d K z_0 m cur q1 base t [] h_rec hbnd hs hocc_m h_muc
      | none =>
        rw [hgb] at h_muc hocc_m
        rcases mucZeroSandwichCheck_sound f d K z_0 m cur base t [] h_rec hbnd hs hocc_m h_muc with
          ⟨k, hk1, hk2, hk⟩
        exact ⟨k, hk1, by { omega }, hk⟩
}

/-- Sound `2`-Free Search-State, Fresh-Birth & Free-Pool Pruning Lemma. -/
theorem mucLookahead_prunes_two_free (f : ℕ → ℕ) (d K z_0 m cur : ℕ) (base t : VanEckTrie)
    (free : List ℕ) (h_rec : IsVanEckFrom f z_0) (h_no2 : ∀ k > z_0, f k ≠ 2)
    (hbnd : m + 2 ≤ 2 ^ d) (hs : ValidTrieBaseState f d K z_0 m cur base t free) :
    mucLookahead d m cur base t free = false ∧
      (lastOccBeforeFn f m cur = none → mucZeroSandwichCheck d m cur t = false) ∧
      ∀ p ∈ free, lastOccBeforeFn f m cur = some p → mucHitLookahead d m cur t p = false := by {
  refine ⟨?_, ?_, ?_⟩
  · cases hm : mucLookahead d m cur base t free with
    | false => rfl
    | true =>
      rcases mucLookahead_sound f d K z_0 m cur base t free h_rec hbnd hs hm with ⟨k, hk1, _, hk2⟩
      exact False.elim (h_no2 k (Nat.lt_trans hs.hm hk1) hk2)
  · intro hfresh
    cases hz : mucZeroSandwichCheck d m cur t with
    | false => rfl
    | true =>
      rcases mucZeroSandwichCheck_sound f d K z_0 m cur base t free h_rec hbnd hs hfresh hz with
        ⟨k, hk1, _, hk2⟩
      exact False.elim (h_no2 k (Nat.lt_trans hs.hm hk1) hk2)
  · intro p _hp hp_occ
    cases hh : mucHitLookahead d m cur t p with
    | false => rfl
    | true =>
      rcases mucHitLookahead_sound f d K z_0 m cur p base t free h_rec hbnd hs hp_occ hh with
        ⟨k, hk1, _, hk2⟩
      exact False.elim (h_no2 k (Nat.lt_trans hs.hm hk1) hk2)
}

end R01Sub05
