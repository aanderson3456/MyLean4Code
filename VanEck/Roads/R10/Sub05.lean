/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.05 — Window Palette Lower Bounds (`|image g| ≥ 4, 5`) & `liminf` Zero-Density Bridges.
-/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road02_SwapEchoDynamics
import Roads.Road03_NonlinearForestPotentials
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road08_DormancyAndGrowthJump

namespace R10Sub05

/-! ## Section 1. In-Window Return-Forest Span Cap `(Z + P) * (W - Z - P)` & `PostCutTwoFree` -/

/-- In-window positive return indices: `m ∈ [a, N)` with `0 < g (m + 1)` and `a ≤ m - g (m + 1)`. -/
def inWinPosIdx (g : ℕ → ℕ) (a N : ℕ) : Finset ℕ :=
  (fromPosIdx g a N).filter (fun m => a ≤ m - g (m + 1))

/-- `m ↦ m - g (m + 1)` bijects `inWinPosIdx g a N` onto `Ico a N \ fromLastIdx g a N`. -/
lemma inWinPosIdx_bij_and_sum (g : ℕ → ℕ) (M_0 a N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 ≤ a) :
    (inWinPosIdx g a N).card = (Finset.Ico a N \ fromLastIdx g a N).card ∧
      ∑ m ∈ inWinPosIdx g a N, g (m + 1) + ∑ q ∈ Finset.Ico a N \ inWinPosIdx g a N, q =
        ∑ p ∈ fromLastIdx g a N, p := by {
  let T : Finset ℕ := Finset.Ico a N \ fromLastIdx g a N
  have hmaps : ∀ m ∈ inWinPosIdx g a N, m - g (m + 1) ∈ T := fun m hm => by {
    have hf := Finset.mem_filter.mp hm
    rcases Finset.mem_union.mp (isVanEckFrom_backPtr_mem g M_0 a N m h_rec ha hf.1) with h1 | h2
    · exact h1
    · exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp h2).1) (not_lt_of_ge hf.2)
  }
  have hinj : Set.InjOn (fun m => m - g (m + 1)) (inWinPosIdx g a N) := fun m1 h1 m2 h2 heq => by {
    have p1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
    have p2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
    have i1 := Finset.mem_Ico.mp p1.1
    have i2 := Finset.mem_Ico.mp p2.1
    exact isVanEckFrom_backPtr_inj g M_0 m1 m2 h_rec (by { omega }) (by { omega }) p1.2 p2.2 heq
  }
  have hsurj : Set.SurjOn (fun m => m - g (m + 1)) (inWinPosIdx g a N) (T : Set ℕ) :=
    fun p hp => by {
      have hpm : p ∈ T := Finset.mem_coe.mp hp
      have hpa := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hpm).1).1
      rcases isVanEckFrom_backPtr_surj g M_0 a N p h_rec ha (Finset.mem_union_left _ hpm) with
        ⟨m, hm, hm_eq⟩
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, hm_eq ▸ hpa⟩), hm_eq⟩
    }
  have hc := Finset.card_nbij (fun m => m - g (m + 1)) hmaps hinj hsurj
  have hs : ∑ m ∈ inWinPosIdx g a N, (m - g (m + 1)) = ∑ p ∈ T, p :=
    Finset.sum_nbij (fun m => m - g (m + 1)) hmaps hinj hsurj (fun _ _ => rfl)
  have hadd : ∑ m ∈ inWinPosIdx g a N, g (m + 1) + ∑ m ∈ inWinPosIdx g a N, (m - g (m + 1)) =
      ∑ m ∈ inWinPosIdx g a N, m := by {
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    omega
  }
  have hL_sub : fromLastIdx g a N ⊆ Finset.Ico a N := Finset.filter_subset _ _
  have hP_sub : inWinPosIdx g a N ⊆ Finset.Ico a N :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hs1 := Finset.sum_sdiff (f := fun x => x) hP_sub
  have hs2 := Finset.sum_sdiff (f := fun x => x) hL_sub
  exact ⟨hc, by { linarith }⟩
}

/-- Lower bound on `2 * ∑_{S} q` for any subset `S ⊆ Ico a N` via shift to `0 .. N - a - 1`. -/
lemma sub_Ico_two_mul_sum_ge {a N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ico a N) :
    S.card * (S.card - 1) + 2 * (S.card * a) ≤ 2 * ∑ q ∈ S, q := by {
  have hinj : Set.InjOn (fun q => q - a) (S : Set ℕ) := fun x hx y hy e => by {
    have xa := (Finset.mem_Ico.mp (hS (Finset.mem_coe.mp hx))).1
    have ya := (Finset.mem_Ico.mp (hS (Finset.mem_coe.mp hy))).1
    change x - a = y - a at e
    omega
  }
  have hlo := card_mul_pred_le_two_mul_sum (S.image (fun q => q - a))
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hlo
  have hsh : ∑ q ∈ S, (q - a) + S.card * a = ∑ q ∈ S, q := by {
    rw [(by { simp } : S.card * a = ∑ _q ∈ S, a), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q hq => Nat.sub_add_cancel (Finset.mem_Ico.mp (hS hq)).1)
  }
  omega
}

/-- **In-Window `(Z + P) * (W - Z - P)` Return-Forest Upper Bound**: on `[a, a + W)` (`M_0 ≤ a`),
the `W - Z - P` internal return links sum to at most `(Z + P) * (W - Z - P)`. -/
theorem isVanEckFrom_inWindow_sum_cap (g : ℕ → ℕ) (M_0 a W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (haM : M_0 ≤ a) :
    let Z := (fromZeroIdx g a (a + W)).card
    let P := (fromPreAnchorIdx g a (a + W)).card
    (inWinPosIdx g a (a + W)).card = W - ((Finset.Ico a (a + W)).image g).card ∧
      ∑ m ∈ inWinPosIdx g a (a + W), g (m + 1) ≤ (Z + P) * (W - Z - P) ∧
      ∑ m ∈ Finset.Ico a (a + W), g (m + 1) ≤
        (Z + P) * (W - Z - P) +
          ∑ m ∈ Finset.Ico a (a + W) \ inWinPosIdx g a (a + W), g (m + 1) := by {
  dsimp only
  let L := ((Finset.Ico a (a + W)).image g).card
  have hbij := inWinPosIdx_bij_and_sum g M_0 a (a + W) h_rec haM
  have hL_sub : fromLastIdx g a (a + W) ⊆ Finset.Ico a (a + W) := Finset.filter_subset _ _
  have hR_sub : inWinPosIdx g a (a + W) ⊆ Finset.Ico a (a + W) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset (fun m => 0 < g (m + 1)) _)
  have hL_last : (fromLastIdx g a (a + W)).card = L := fromLastIdx_card_eq_image_card g a (a + W)
  have hLZP : L = (fromZeroIdx g a (a + W)).card + (fromPreAnchorIdx g a (a + W)).card :=
    hL_last ▸ isVanEckFrom_lastIdx_card_eq g M_0 a (a + W) h_rec haM
  have hc1 := Finset.card_sdiff_add_card_eq_card hL_sub
  have hc2 := Finset.card_sdiff_add_card_eq_card hR_sub
  rw [Nat.card_Ico, hL_last] at hc1
  rw [Nat.card_Ico, hbij.1] at hc2
  have hO_lo := sub_Ico_two_mul_sum_ge (Finset.sdiff_subset :
    Finset.Ico a (a + W) \ inWinPosIdx g a (a + W) ⊆ Finset.Ico a (a + W))
  have hL_hi := hL_last ▸ fromLastIdx_two_mul_sum_sub_le g a (a + W)
  have hL_sh : ∑ p ∈ fromLastIdx g a (a + W), (p - a) + L * a = ∑ p ∈ fromLastIdx g a (a + W), p :=
    by {
      rw [(by { simp [hL_last] } : L * a = ∑ _p ∈ fromLastIdx g a (a + W), a),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p hp =>
        Nat.sub_add_cancel (Finset.mem_Ico.mp (hL_sub hp)).1)
    }
  have hcap : ∑ m ∈ inWinPosIdx g a (a + W), g (m + 1) ≤ L * (W - L) := by {
    by_cases hL0 : L = 0
    · have hb2 := hbij.2
      rw [Finset.card_eq_zero.mp (hL_last.trans hL0), Finset.sum_empty] at hb2
      omega
    · rw [(by { omega } : a + W - a - 1 = (W - L) + (L - 1)), mul_add] at hL_hi
      rw [(by { omega } : (Finset.Ico a (a + W) \ inWinPosIdx g a (a + W)).card = L)] at hO_lo
      linarith [hbij.2]
  }
  have hfull := Finset.sum_sdiff (f := fun m => g (m + 1)) hR_sub
  have hsub : W - (fromZeroIdx g a (a + W)).card - (fromPreAnchorIdx g a (a + W)).card = W - L :=
    by { omega }
  exact ⟨by { omega }, hLZP ▸ hsub.symm ▸ hcap, by { linarith [hLZP ▸ hsub.symm ▸ hcap] }⟩
}

/-- **Coupling `(Z + P) * (W - Z - P)` with `PostCutTwoFree`**: on `[a, a + W)` (`A ≤ a`),
`3 * (W - L) ≤ L * (W - L) + 2 * #1s` and `33 * (W - L) ≤ 11 * L * (W - L) + 6 * W + 20`. -/
theorem postCut_inWindow_forest_ones_squeeze {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W : ℕ) (ha : A ≤ a) :
    let L := ((Finset.Ico a (a + W)).image g).card
    let O := ((Finset.Icc (a + 1) (a + W)).filter (fun n => g n = 1)).card
    3 * (W - L) ≤ L * (W - L) + 2 * O ∧
      33 * (W - L) ≤ 11 * L * (W - L) + 6 * W + 20 := by {
  dsimp only
  have hcut := hT.cut_le
  have hcap := isVanEckFrom_inWindow_sum_cap g M_0 a W hT.rec_from (by { omega })
  have hLZP : ((Finset.Ico a (a + W)).image g).card =
      (fromZeroIdx g a (a + W)).card + (fromPreAnchorIdx g a (a + W)).card :=
    (fromLastIdx_card_eq_image_card g a (a + W)).symm.trans
      (isVanEckFrom_lastIdx_card_eq g M_0 a (a + W) hT.rec_from (by { omega }))
  let R := inWinPosIdx g a (a + W)
  have hR1 : (R.filter (fun m => g (m + 1) = 1)).card ≤
      ((Finset.Icc (a + 1) (a + W)).filter (fun n => g n = 1)).card := by {
    rw [← Finset.card_image_of_injOn (fun x _ y _ e => Nat.succ.inj e)]
    refine Finset.card_le_card (fun n hn => ?_)
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    have hf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hf.2⟩
  }
  have hlo : ∑ _m ∈ R, 3 ≤ ∑ m ∈ R, (g (m + 1) + 2 * (if g (m + 1) = 1 then 1 else 0)) :=
    Finset.sum_le_sum (fun m hm => by {
      have hp := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have hmi := Finset.mem_Ico.mp hp.1
      have hne2 := hT.no_two (m + 1) (by { omega })
      split_ifs with h1
      · omega
      · omega
    })
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Nat.cast_id] at hlo
  have h11 := postCut_ones_eleven_window_bound hT a W ha
  have hsub_eq : W - (fromZeroIdx g a (a + W)).card - (fromPreAnchorIdx g a (a + W)).card =
      W - ((Finset.Ico a (a + W)).image g).card := by { omega }
  have hcap' := hLZP.symm ▸ hsub_eq ▸ hcap.2.1
  have hRc : R.card = W - ((Finset.Ico a (a + W)).image g).card := hcap.1
  exact ⟨by { nlinarith }, by { nlinarith }⟩
}

/-! ## Section 2. Certified Window Palette Engine (`{0, 1, 3, 4}` Cap & `W_4 = 9, W_5 = 11`) -/

/-- Pure `Bool` back-pointer non-collision check along `prev = revInit m h`. -/
def noPtrColl (C v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | off, d :: xs =>
    (!(Nat.ble 1 d && Nat.ble (d + 1) C) || (off + d != v)) && noPtrColl C v (off + 1) xs

/-- Allocation-free bounded `Bool` quantifier over `[v, v + cnt)`. -/
def allFrom : ℕ → ℕ → (ℕ → Bool) → Bool
  | _, 0, _ => true
  | v, cnt + 1, f => f v && allFrom (v + 1) cnt f

/-- Skip-two and positive-triple `Bool` check on `(u, w, v)`. -/
def winTripleOk (C : ℕ) (tri : Bool) (u w v : ℕ) : Bool :=
  (u != v) && (!(u == 1) || (v != 3)) &&
  (!(Nat.ble 1 u && Nat.ble (u + 1) C && Nat.ble (v + 1) C) || (v != u + 2)) &&
  (!(tri && Nat.ble 1 u && Nat.ble (u + 1) C && Nat.ble 1 w && Nat.ble (w + 1) C &&
    Nat.ble (v + 1) C) || ((v != u + 1) && (v != u + w + 2)))

/-- Pure `Bool` local transition filter (two-free + `Road02` pair/skip/triple/stutter checks). -/
def winLocalOk (C : ℕ) (stut3 tri : Bool) (v : ℕ) (rev : List ℕ) : Bool :=
  (v != 2) &&
  match rev with
  | [] => true
  | w :: prev =>
    (!(Nat.ble w 1) || Nat.ble 3 v) &&
    (!(Nat.ble 1 w && Nat.ble (w + 1) C && Nat.ble (v + 1) C) || (v != w + 1)) &&
    match prev with
    | [] => true
    | u :: rest =>
      winTripleOk C tri u w v &&
      match rest with
      | t :: _ => !(stut3 && (t == 3) && (u == 3) && (w == 1)) || (Nat.ble 8 v && (v != 9))
      | [] => true

/-- Candidate quantifier on the `findDist = none` branch of `winPalSearch`. -/
def chkNewBranch (C k pRem top w : ℕ) (prev pal : List ℕ) (next : ℕ → Bool) : Bool :=
  let chk (v : ℕ) : Bool :=
    cond (v == 0) (cond (Nat.ble 3 w) (next 0) true)
      (cond (Nat.ble k v && (!(Nat.ble (v + 1) C) || noPtrColl C v 2 prev)) (next v) true)
  cond (pRem == 0) (pal.all chk) (chk 0 && allFrom k (top - k) chk)

/-- Canonical-big, single-`findDist`, zero-allocation DFS refuter over bounded proxy traces. -/
def winPalSearch (U C : ℕ) (stut3 tri : Bool) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | rem + 1, pRem, nb, k, rev, pal =>
    let top := Nat.min U (nb + 1)
    let next (v : ℕ) : Bool :=
      cond (winLocalOk C stut3 tri v rev)
        (cond (pal.contains v)
          (winPalSearch U C stut3 tri rem pRem nb (k + 1) (v :: rev) pal)
          (winPalSearch U C stut3 tri rem (pRem - 1)
            (cond (Nat.ble C v) (nb + 1) nb) (k + 1) (v :: rev) (v :: pal)))
        true
    match rev with
    | [] => cond (pRem == 0) (pal.all next) (allFrom 0 top next)
    | w :: prev =>
      match findDist w prev with
      | some d => cond (pRem == 0 && !(pal.contains d)) true (next d)
      | none => chkNewBranch C k pRem top w prev pal next

/-- Distinct-symbol accumulator along `h 0, ..., h (k - 1)`. -/
def buildPal (h : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => cond ((buildPal h k).contains (h k)) (buildPal h k) (h k :: buildPal h k)

/-- Canonical next-big-code accumulator along `h 0, ..., h (k - 1)`. -/
def buildNb (C : ℕ) (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => C
  | k + 1 => cond ((buildPal h k).contains (h k)) (buildNb C h k)
      (cond (Nat.ble C (h k)) (buildNb C h k + 1) (buildNb C h k))

/-- Helper converting `(p = true → q = true)` into `(!p || q) = true`. -/
lemma bool_imp_true {p q : Bool} (h : p = true → q = true) : (!p || q) = true := by {
  cases p
  · rfl
  · exact Bool.or_inr (h rfl)
}

/-- Specification of `allFrom lo cnt f = true`. -/
lemma allFrom_eq_true {lo cnt : ℕ} {f : ℕ → Bool} (h : allFrom lo cnt f = true)
    {v : ℕ} (hlo : lo ≤ v) (hhi : v < lo + cnt) : f v = true := by {
  induction cnt generalizing lo with
  | zero => omega
  | succ c ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact h.1
    · exact ih h.2 (by { omega }) (by { omega })
}

/-- Exact membership and length bound for `buildPal h k`. -/
lemma buildPal_spec (h : ℕ → ℕ) (k : ℕ) :
    (∀ x, x ∈ buildPal h k ↔ ∃ i < k, h i = x) ∧
      (buildPal h k).length ≤ ((Finset.range k).image h).card := by {
  induction k with
  | zero => simp [buildPal]
  | succ k ih =>
    simp only [buildPal, Finset.range_add_one, Finset.image_insert]
    cases hc : (buildPal h k).contains (h k)
    · have hnp : h k ∉ buildPal h k := fun hm =>
        Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr hm))
      have hni : h k ∉ (Finset.range k).image h := fun him => by {
        rcases Finset.mem_image.mp him with ⟨i, hi, heq⟩
        exact hnp ((ih.1 (h k)).mpr ⟨i, Finset.mem_range.mp hi, heq⟩)
      }
      rw [cond_false, Finset.card_insert_of_notMem hni, List.length_cons]
      refine ⟨fun x => ⟨fun hx => ?_, fun ⟨i, hi, heq⟩ => ?_⟩, Nat.add_le_add_right ih.2 1⟩
      · rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · rcases (ih.1 x).mp hxt with ⟨i, hi, rfl⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact List.mem_cons_of_mem _ ((ih.1 x).mpr ⟨i, hlt, heq⟩)
        · exact heq ▸ List.mem_cons_self
    · rw [cond_true]
      refine ⟨fun x => ⟨fun hx => ?_, fun ⟨i, hi, heq⟩ => ?_⟩,
        le_trans ih.2 (Finset.card_le_card (Finset.subset_insert _ _))⟩
      · rcases (ih.1 x).mp hx with ⟨i, hi, rfl⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact (ih.1 x).mpr ⟨i, hlt, heq⟩
        · exact heq ▸ List.contains_iff_mem.mp hc
}

/-- `buildNb C h k` equals `C` plus the number of distinct values `≥ C` in `h 0, ..., h (k - 1)`. -/
lemma buildNb_eq (C : ℕ) (h : ℕ → ℕ) (k : ℕ) :
    buildNb C h k = C + (((Finset.range k).image h).filter (fun z => C ≤ z)).card := by {
  induction k with
  | zero => simp [buildNb]
  | succ m ih =>
    simp only [buildNb, Finset.range_add_one, Finset.image_insert]
    cases hc : (buildPal h m).contains (h m)
    · rw [cond_false, Finset.filter_insert]
      have hni : h m ∉ ((Finset.range m).image h).filter (fun z => C ≤ z) := fun hf => by {
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨i, hi, heq⟩
        have hm := ((buildPal_spec h m).1 (h m)).mpr ⟨i, Finset.mem_range.mp hi, heq⟩
        exact Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr hm))
      }
      cases hb : Nat.ble C (h m)
      · rw [cond_false,
          if_neg (fun hle => Bool.false_ne_true (hb.symm.trans (Nat.ble_eq.mpr hle))), ih]
      · rw [cond_true, if_pos (Nat.ble_eq.mp hb), Finset.card_insert_of_notMem hni, ih]
        omega
    · rw [cond_true]
      rcases ((buildPal_spec h m).1 (h m)).mp (List.contains_iff_mem.mp hc) with ⟨i, hi, heq⟩
      have him : h m ∈ (Finset.range m).image h :=
        heq ▸ Finset.mem_image_of_mem h (Finset.mem_range.mpr hi)
      rw [Finset.insert_eq_of_mem him, ih]
}

/-- Specification of `noPtrColl` on `revInit n h`. -/
lemma noPtrColl_revInit_true (h : ℕ → ℕ) (C v off n : ℕ)
    (hall : ∀ m < n, 0 < h m → h m < C → off + (n - 1 - m) + h m ≠ v) :
    noPtrColl C v off (revInit n h) = true := by {
  induction n generalizing off with
  | zero => rfl
  | succ m ih =>
    simp only [revInit, noPtrColl, Bool.and_eq_true]
    refine ⟨bool_imp_true (fun hb => ?_), ih (off + 1) (fun j hj hp hc =>
      (by { omega } : off + (m + 1 - 1 - j) = off + 1 + (m - 1 - j)) ▸
        hall j (Nat.lt_succ_of_lt hj) hp hc)⟩
    simp only [Bool.and_eq_true] at hb
    exact bne_iff_ne.mpr ((by { omega } : off + (m + 1 - 1 - m) = off) ▸
      hall m (Nat.lt_succ_self m) (Nat.ble_eq.mp hb.1) (Nat.ble_eq.mp hb.2))
}

/-- When `maxPal - (buildPal h k).length = 0`, `h k` must already lie in `buildPal h k`. -/
lemma buildPal_mem_of_sub_zero {W maxPal k : ℕ} {h : ℕ → ℕ} (hk : k < W)
    (hcard : ((Finset.range W).image h).card ≤ maxPal)
    (hz : maxPal - (buildPal h k).length = 0) : h k ∈ buildPal h k := by {
  by_contra hnot
  have hnc : (buildPal h k).contains (h k) = false :=
    Bool.eq_false_iff.mpr (fun hc => hnot (List.contains_iff_mem.mp hc))
  have hle := le_trans (buildPal_spec h (k + 1)).2 (le_trans (Finset.card_le_card
    (Finset.image_subset_image (Finset.range_mono (by { omega } : k + 1 ≤ W)))) hcard)
  simp only [buildPal, hnc, cond_false, List.length_cons] at hle
  omega
}

/-- Extraction of `next v = true` from `chkNewBranch = true`. -/
lemma chkNewBranch_eq_true (C k pRem top w : ℕ) (prev pal : List ℕ) (next : ℕ → Bool)
    (v : ℕ) (htop : v < top) (hmem0 : pRem = 0 → v ∈ pal) (hz3 : v = 0 → 3 ≤ w)
    (hpos : v ≠ 0 → k ≤ v ∧ (v < C → noPtrColl C v 2 prev = true))
    (hs : chkNewBranch C k pRem top w prev pal next = true) : next v = true := by {
  unfold chkNewBranch at hs
  have hchk : (cond (v == 0) (cond (Nat.ble 3 w) (next 0) true)
      (cond (Nat.ble k v && (!(Nat.ble (v + 1) C) || noPtrColl C v 2 prev))
        (next v) true)) = true := by {
    by_cases hp0 : pRem = 0
    · rw [beq_iff_eq.mpr hp0, cond_true] at hs
      exact List.all_eq_true.mp hs v (hmem0 hp0)
    · rw [Bool.eq_false_iff.mpr (fun e => hp0 (beq_iff_eq.mp e)), cond_false,
        Bool.and_eq_true] at hs
      by_cases he0 : v = 0
      · exact he0 ▸ hs.1
      · have hk_le : k ≤ v := (hpos he0).1
        exact allFrom_eq_true hs.2 hk_le (by { omega })
  }
  by_cases he0 : v = 0
  · rw [he0, beq_self_eq_true, cond_true, Nat.ble_eq.mpr (hz3 he0), cond_true] at hchk
    exact he0 ▸ hchk
  · rw [Bool.eq_false_iff.mpr (fun e => he0 (beq_iff_eq.mp e)), cond_false,
      Nat.ble_eq.mpr (hpos he0).1, bool_imp_true (fun hb => (hpos he0).2 (Nat.ble_eq.mp hb)),
      Bool.and_self, cond_true] at hchk
    exact hchk
}

/-- Advances `winPalSearch` state from `k` to `k + 1` once `next (h k) = true` is verified. -/
lemma winPalSearch_advance_state (maxPal U C r k : ℕ) (stut3 tri : Bool) (h : ℕ → ℕ)
    (hloc : winLocalOk C stut3 tri (h k) (revInit k h) = true)
    (hnx : cond (winLocalOk C stut3 tri (h k) (revInit k h))
      (cond ((buildPal h k).contains (h k))
        (winPalSearch U C stut3 tri r (maxPal - (buildPal h k).length) (buildNb C h k) (k + 1)
          (h k :: revInit k h) (buildPal h k))
        (winPalSearch U C stut3 tri r (maxPal - (buildPal h k).length - 1)
          (cond (Nat.ble C (h k)) (buildNb C h k + 1) (buildNb C h k)) (k + 1)
          (h k :: revInit k h) (h k :: buildPal h k))) true = true) :
    winPalSearch U C stut3 tri r (maxPal - (buildPal h (k + 1)).length) (buildNb C h (k + 1))
      (k + 1) (revInit (k + 1) h) (buildPal h (k + 1)) = true := by {
  rw [hloc, cond_true] at hnx
  simp only [buildPal, buildNb]
  cases hc : (buildPal h k).contains (h k)
  · rw [hc, cond_false] at hnx
    simp only [cond_false, List.length_cons]
    exact (Nat.sub_sub maxPal (buildPal h k).length 1) ▸ hnx
  · rw [hc, cond_true] at hnx
    simp only [cond_true]
    exact hnx
}

/-- Single-step reduction of `winPalSearch` along a valid canonical proxy sequence `h`. -/
lemma winPalSearch_step_sound (W maxPal U C r k : ℕ) (stut3 tri : Bool) (h : ℕ → ℕ)
    (hk : k < W) (htop : h k < Nat.min U (buildNb C h k + 1))
    (hcard : ((Finset.range W).image h).card ≤ maxPal)
    (hloc : winLocalOk C stut3 tri (h k) (revInit k h) = true)
    (hlb : ∀ m, k = m + 1 →
      (∃ d, findDist (h m) (revInit m h) = some d ∧ h k = d) ∨
        (findDist (h m) (revInit m h) = none ∧ (h k = 0 → 3 ≤ h m) ∧
          (h k ≠ 0 → k ≤ h k ∧ (h k < C → noPtrColl C (h k) 2 (revInit m h) = true))))
    (hs : winPalSearch U C stut3 tri (r + 1) (maxPal - (buildPal h k).length) (buildNb C h k) k
      (revInit k h) (buildPal h k) = true) :
    winPalSearch U C stut3 tri r (maxPal - (buildPal h (k + 1)).length) (buildNb C h (k + 1))
      (k + 1) (revInit (k + 1) h) (buildPal h (k + 1)) = true := by {
  have hmem0 := buildPal_mem_of_sub_zero (h := h) hk hcard
  refine winPalSearch_advance_state maxPal U C r k stut3 tri h hloc ?_
  unfold winPalSearch at hs
  cases hk_eq : k with
  | zero =>
    subst hk_eq
    simp only [revInit] at hs ⊢
    by_cases hp0 : maxPal - (buildPal h 0).length = 0
    · rw [beq_iff_eq.mpr hp0, cond_true] at hs
      exact List.all_eq_true.mp hs (h 0) (hmem0 hp0)
    · rw [Bool.eq_false_iff.mpr (fun e => hp0 (beq_iff_eq.mp e)), cond_false] at hs
      exact allFrom_eq_true hs (Nat.zero_le _) (by { omega })
  | succ m =>
    subst hk_eq
    simp only [revInit] at hs ⊢
    rcases hlb m rfl with ⟨d, hfd, hkd⟩ | ⟨hfd, hz3, hpos⟩
    · rw [hfd, ← hkd] at hs
      dsimp only at hs
      have hcf : ((maxPal - (buildPal h (m + 1)).length == 0) &&
          !(buildPal h (m + 1)).contains (h (m + 1))) = false :=
        Bool.eq_false_iff.mpr (fun ha => by {
          rw [Bool.and_eq_true] at ha
          have ht := List.contains_iff_mem.mpr (hmem0 (beq_iff_eq.mp ha.1))
          rw [ht] at ha
          nomatch ha.2
        })
      rw [hcf, cond_false] at hs
      exact hs
    · rw [hfd] at hs
      dsimp only at hs
      exact chkNewBranch_eq_true C (m + 1) _ _ (h m) (revInit m h) (buildPal h (m + 1)) _
        (h (m + 1)) htop hmem0 hz3 hpos hs
}

/-- Soundness of `winPalSearch` on any canonical `[0, U)`-valued sequence `h` (`≤ maxPal`). -/
lemma winPalSearch_sound (W maxPal U C : ℕ) (stut3 tri : Bool) (h : ℕ → ℕ)
    (htop : ∀ k < W, h k < Nat.min U (buildNb C h k + 1))
    (hcard : ((Finset.range W).image h).card ≤ maxPal)
    (hloc : ∀ k < W, winLocalOk C stut3 tri (h k) (revInit k h) = true)
    (hlb : ∀ m, m + 1 < W →
      (∃ d, findDist (h m) (revInit m h) = some d ∧ h (m + 1) = d) ∨
        (findDist (h m) (revInit m h) = none ∧ (h (m + 1) = 0 → 3 ≤ h m) ∧
          (h (m + 1) ≠ 0 → m + 1 ≤ h (m + 1) ∧
            (h (m + 1) < C → noPtrColl C (h (m + 1)) 2 (revInit m h) = true))))
    (hok : winPalSearch U C stut3 tri W maxPal C 0 [] [] = true) : False := by {
  have hgo : ∀ rem ≤ W, winPalSearch U C stut3 tri rem
      (maxPal - (buildPal h (W - rem)).length) (buildNb C h (W - rem)) (W - rem)
      (revInit (W - rem) h) (buildPal h (W - rem)) = true → False := by {
    intro rem
    induction rem with
    | zero =>
      intro _ h0
      nomatch h0
    | succ r ih =>
      intro hle hs
      have hk : W - (r + 1) < W := by { omega }
      have hstep := winPalSearch_step_sound W maxPal U C r (W - (r + 1)) stut3 tri h hk
        (htop _ hk) hcard (hloc _ hk) (fun m hm => hm ▸ hlb m (hm ▸ hk)) hs
      rw [(by { omega } : W - (r + 1) + 1 = W - r)] at hstep
      exact ih (by { omega }) hstep
  }
  exact hgo W le_rfl ((Nat.sub_self W).symm ▸ hok)
}

/-- Earliest index `j` where `g (a + j) = x` (`0` if absent). -/
noncomputable def firstOcc (g : ℕ → ℕ) (a x : ℕ) : ℕ := by {
  classical
  exact if h : ∃ j, g (a + j) = x then Nat.find h else 0
}

/-- Canonical first-appearance proxy mapping `(Ico a (a + W)).image g` into `[0, C + maxPal)`. -/
noncomputable def winProxy (g : ℕ → ℕ) (a C k : ℕ) : ℕ :=
  let x := g (a + k)
  if x < C then x else
    C + (((Finset.range (firstOcc g a x)).image (fun j => g (a + j))).filter (fun z => C ≤ z)).card

/-- Basic specification of `firstOcc g a (g (a + k))`. -/
lemma firstOcc_at_spec (g : ℕ → ℕ) (a k : ℕ) :
    firstOcc g a (g (a + k)) ≤ k ∧ g (a + firstOcc g a (g (a + k))) = g (a + k) ∧
      ∀ j < firstOcc g a (g (a + k)), g (a + j) ≠ g (a + k) := by {
  classical
  have hex : ∃ j, g (a + j) = g (a + k) := ⟨k, rfl⟩
  have heq : firstOcc g a (g (a + k)) = Nat.find hex := dif_pos hex
  exact ⟨heq ▸ Nat.find_min' hex rfl, heq ▸ Nat.find_spec hex,
    fun j hj => Nat.find_min hex (heq ▸ hj)⟩
}

/-- Exact injectivity of `winProxy g a C` across all indices `i, j : ℕ`. -/
lemma winProxy_inj (g : ℕ → ℕ) (a C i j : ℕ) :
    winProxy g a C i = winProxy g a C j ↔ g (a + i) = g (a + j) := by {
  refine ⟨fun heq => ?_, fun heq => by { simp only [winProxy, heq] }⟩
  let Big (m : ℕ) : Finset ℕ :=
    ((Finset.range m).image (fun r => g (a + r))).filter (fun z => C ≤ z)
  have hlt_imp : ∀ u v, ¬ g (a + u) < C → ¬ g (a + v) < C →
      firstOcc g a (g (a + u)) < firstOcc g a (g (a + v)) →
      winProxy g a C u < winProxy g a C v := fun u v huC hvC hfo => by {
    have hsu := firstOcc_at_spec g a u
    let u0 := firstOcc g a (g (a + u))
    let v0 := firstOcc g a (g (a + v))
    have hnot : g (a + u) ∉ Big u0 := fun hf => by {
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨r, hr, hr_eq⟩
      exact hsu.2.2 r (Finset.mem_range.mp hr) hr_eq
    }
    have hsub : insert (g (a + u)) (Big u0) ⊆ Big v0 := fun z hz => by {
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact Finset.mem_filter.mpr ⟨hsu.2.1 ▸ Finset.mem_image_of_mem _
          (Finset.mem_range.mpr hfo), by { omega }⟩
      · exact Finset.mem_filter.mpr ⟨Finset.image_subset_image
          (Finset.range_mono (le_of_lt hfo)) (Finset.mem_filter.mp hzb).1,
          (Finset.mem_filter.mp hzb).2⟩
    }
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    have eu : winProxy g a C u = C + (Big u0).card := if_neg huC
    have ev : winProxy g a C v = C + (Big v0).card := if_neg hvC
    omega
  }
  by_cases hiC : g (a + i) < C
  · by_cases hjC : g (a + j) < C
    · have ei : winProxy g a C i = g (a + i) := if_pos hiC
      have ej : winProxy g a C j = g (a + j) := if_pos hjC
      omega
    · have ei : winProxy g a C i = g (a + i) := if_pos hiC
      have ej : winProxy g a C j = C + (Big (firstOcc g a (g (a + j)))).card := if_neg hjC
      omega
  · by_cases hjC : g (a + j) < C
    · have ei : winProxy g a C i = C + (Big (firstOcc g a (g (a + i)))).card := if_neg hiC
      have ej : winProxy g a C j = g (a + j) := if_pos hjC
      omega
    · rcases lt_trichotomy (firstOcc g a (g (a + i))) (firstOcc g a (g (a + j))) with
        hlt | h0 | hgt
      · exact absurd heq (ne_of_lt (hlt_imp i j hiC hjC hlt))
      · exact (firstOcc_at_spec g a i).2.1.symm.trans
          ((congrArg (fun r => g (a + r)) h0).trans (firstOcc_at_spec g a j).2.1)
      · exact absurd heq.symm (ne_of_lt (hlt_imp j i hjC hiC hgt))
}

/-- Canonical step bound `winProxy g a C i < buildNb C (winProxy g a C) i + 1`. -/
lemma winProxy_lt_buildNb_succ (g : ℕ → ℕ) (a C i : ℕ) :
    winProxy g a C i < buildNb C (winProxy g a C) i + 1 := by {
  rw [buildNb_eq]
  by_cases hlt : g (a + i) < C
  · have e : winProxy g a C i = g (a + i) := if_pos hlt
    omega
  · have hi0 := (firstOcc_at_spec g a i).1
    let i0 := firstOcc g a (g (a + i))
    let Big0 := ((Finset.range i0).image (fun j => g (a + j))).filter (fun z => C ≤ z)
    let φ (x : ℕ) : ℕ := if x < C then x else
      C + (((Finset.range (firstOcc g a x)).image (fun j => g (a + j))).filter
        (fun z => C ≤ z)).card
    have hinj : Set.InjOn φ (Big0 : Set ℕ) := fun x hx y hy e => by {
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1 with ⟨rx, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 with ⟨ry, _, rfl⟩
      exact (winProxy_inj g a C rx ry).mp e
    }
    have hsub : Big0.image φ ⊆ ((Finset.range i).image (winProxy g a C)).filter (fun z => C ≤ z) :=
      fun v hv => by {
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxi, hxC⟩
        rcases Finset.mem_image.mp hxi with ⟨r, hr, rfl⟩
        have hri : r < i := lt_of_lt_of_le (Finset.mem_range.mp hr) hi0
        have hev : φ (g (a + r)) = winProxy g a C r := rfl
        have hge : C ≤ φ (g (a + r)) := by {
          dsimp only [φ]
          rw [if_neg (by { omega })]
          omega
        }
        exact Finset.mem_filter.mpr
          ⟨hev ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hri), hge⟩
      }
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hc
    have ei : winProxy g a C i = C + Big0.card := if_neg hlt
    omega
}

/-- Cardinality and threshold preservation of `winProxy g a C` on `[a, a + W)`. -/
lemma postCut_proxy_spec (g : ℕ → ℕ) (a W maxPal C : ℕ)
    (hcard : ((Finset.Ico a (a + W)).image g).card ≤ maxPal) :
    ((Finset.range W).image (winProxy g a C)).card ≤ maxPal ∧
      ∀ i < W, winProxy g a C i < C + maxPal ∧
        winProxy g a C i < buildNb C (winProxy g a C) i + 1 ∧
        (winProxy g a C i < C → winProxy g a C i = g (a + i)) ∧
        (∀ c < C, winProxy g a C i = c ↔ g (a + i) = c) ∧
        (∀ c ≤ C, c ≤ winProxy g a C i ↔ c ≤ g (a + i)) := by {
  let Im := (Finset.Ico a (a + W)).image g
  let φ (x : ℕ) : ℕ := if x < C then x else
    C + (((Finset.range (firstOcc g a x)).image (fun j => g (a + j))).filter (fun z => C ≤ z)).card
  have himg_sub : (Finset.range W).image (winProxy g a C) ⊆ Im.image φ := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hiW := Finset.mem_range.mp hi
    exact Finset.mem_image_of_mem φ
      (Finset.mem_image_of_mem g (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩))
  }
  refine ⟨le_trans (Finset.card_le_card himg_sub) (le_trans Finset.card_image_le hcard),
    fun i hi => ?_⟩
  have hnb := winProxy_lt_buildNb_succ g a C i
  by_cases hlt : g (a + i) < C
  · have e : winProxy g a C i = g (a + i) := if_pos hlt
    exact ⟨by { omega }, hnb, fun _ => e, fun _ _ => by { omega }, fun _ _ => by { omega }⟩
  · have hsi := firstOcc_at_spec g a i
    let Big0 := ((Finset.range (firstOcc g a (g (a + i)))).image (fun j => g (a + j))).filter
      (fun z => C ≤ z)
    have hnot : g (a + i) ∉ Big0 := fun hf => by {
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨r, hr, hr_eq⟩
      exact hsi.2.2 r (Finset.mem_range.mp hr) hr_eq
    }
    have hsub : insert (g (a + i)) Big0 ⊆ Im.filter (fun z => C ≤ z) := fun z hz => by {
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g
          (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩), by { omega }⟩
      · rcases Finset.mem_filter.mp hzb with ⟨hzr, hzC⟩
        rcases Finset.mem_image.mp hzr with ⟨r, hr, rfl⟩
        have hr_lt := Finset.mem_range.mp hr
        have hi0 := hsi.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g
          (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩), hzC⟩
    }
    have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_filter_le _ _) hcard)
    rw [Finset.card_insert_of_notMem hnot] at hc
    have e : winProxy g a C i = C + Big0.card := if_neg hlt
    exact ⟨by { omega }, hnb, fun h => by { omega }, fun _ _ => by { omega },
      fun _ _ => by { omega }⟩
}

/-- Lookback `findDist = some d` when `g (a + m)` already occurred inside `[a, a + m)`. -/
lemma postCut_winLookback_some {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W maxPal C m : ℕ) (ha : A ≤ a)
    (hWC : W ≤ C + 1) (hm : m + 1 < W) (hex : ∃ j < m, g (a + j) = g (a + m))
    (hcard : ((Finset.Ico a (a + W)).image g).card ≤ maxPal) :
    ∃ d, findDist (winProxy g a C m) (revInit m (winProxy g a C)) = some d ∧
      winProxy g a C (m + 1) = d := by {
  classical
  have hcut := hT.cut_le
  have hp := (postCut_proxy_spec g a W maxPal C hcard).2
  rcases hex with ⟨j0, hj0, heq0⟩
  let S := (Finset.range m).filter (fun j => g (a + j) = g (a + m))
  have hS : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0, heq0⟩⟩
  let p := S.max' hS
  have hpf := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hp_lt : p < m := Finset.mem_range.mp hpf.1
  have hno_g : ∀ j, p < j → j < m → g (a + j) ≠ g (a + m) := fun j h1 h2 e =>
    not_le_of_gt h1 (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, e⟩))
  have hpm_eq : winProxy g a C (m - (m - p)) = winProxy g a C m := by {
    rw [(by { omega } : m - (m - p) = p)]
    exact (winProxy_inj g a C p m).mpr hpf.2
  }
  have hfd := findDist_revInit_eq_some_of_consec m (winProxy g a C m) (m - p) (winProxy g a C)
    (by { omega }) (by { omega }) hpm_eq
    (fun j h1 h2 e => hno_g j (by { omega }) h2 ((winProxy_inj g a C j m).mp e))
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (a + p) (a + m) hT.rec_from (by { omega })
    (by { omega }) hpf.2 (fun r h1 h2 =>
      (congrArg g (by { omega } : r = a + (r - a))).symm ▸
        hno_g (r - a) (by { omega }) (by { omega }))
  have hg_eq : g (a + (m + 1)) = m - p := by {
    rw [(by { omega } : a + (m + 1) = a + m + 1), hgap]
    omega
  }
  exact ⟨m - p, hfd, ((hp (m + 1) hm).2.2.2.1 (m - p) (by { omega })).mpr hg_eq⟩
}

/-- Lookback `findDist = none` when `g (a + m)` has NOT yet occurred inside `[a, a + m)`. -/
lemma postCut_winLookback_none {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W maxPal C m : ℕ) (ha : A ≤ a)
    (hC4 : 4 ≤ C) (hWC : W ≤ C + 1) (hm : m + 1 < W) (hno : ¬ ∃ j < m, g (a + j) = g (a + m))
    (hcard : ((Finset.Ico a (a + W)).image g).card ≤ maxPal) :
    findDist (winProxy g a C m) (revInit m (winProxy g a C)) = none ∧
      (winProxy g a C (m + 1) = 0 → 3 ≤ winProxy g a C m) ∧
      (winProxy g a C (m + 1) ≠ 0 → m + 1 ≤ winProxy g a C (m + 1) ∧
        (winProxy g a C (m + 1) < C →
          noPtrColl C (winProxy g a C (m + 1)) 2 (revInit m (winProxy g a C)) = true)) := by {
  have hcut := hT.cut_le
  have hp := (postCut_proxy_spec g a W maxPal C hcard).2
  refine ⟨(findDist_revInit_none m (winProxy g a C m) (winProxy g a C)).mpr
    (fun j hj e => hno ⟨j, hj, (winProxy_inj g a C j m).mp e⟩), fun hz => ?_, fun hnz => ?_⟩
  · have hg0 : g (a + m + 1) = 0 := (by { omega } : a + (m + 1) = a + m + 1) ▸
      ((hp (m + 1) hm).2.2.2.1 0 (by { omega })).mp hz
    have hfirst := (isVanEckFrom_zero_iff_first_occ g M_0 (a + m) hT.rec_from (by { omega })).mp hg0
    rcases hT.zero_seen with ⟨z0, hz0_lt, hz0⟩
    have hnz0 : g (a + m) ≠ 0 := fun e => hfirst z0 (by { omega }) (hz0.trans e.symm)
    have hnz1 : ¬ g (a + m) ≤ 1 := fun hle =>
      absurd (hT.small_next_ge_three (a + m) (by { omega }) hle) (by { omega })
    have hnz2 := hT.no_two (a + m) (by { omega })
    exact ((hp m (by { omega })).2.2.2.2 3 (by { omega })).mpr (by { omega })
  · have hg_pos : 0 < g (a + m + 1) := Nat.pos_of_ne_zero (fun e => hnz
      (((hp (m + 1) hm).2.2.2.1 0 (by { omega })).mpr
        ((by { omega } : a + (m + 1) = a + m + 1).symm ▸ e)))
    have hl := isVanEckFrom_pos_link g M_0 (a + m) hT.rec_from (by { omega }) hg_pos
    have hlt_a : a + m - g (a + m + 1) < a := by_contra (fun hge => hno
      ⟨a + m - g (a + m + 1) - a, by { omega },
        (congrArg g (by { omega } : a + (a + m - g (a + m + 1) - a) = a + m - g (a + m + 1))).trans
          hl.2.1⟩)
    refine ⟨((hp (m + 1) hm).2.2.2.2 (m + 1) (by { omega })).mpr
      ((by { omega } : a + (m + 1) = a + m + 1).symm ▸ (by { omega } : m + 1 ≤ g (a + m + 1))),
      fun hbC => noPtrColl_revInit_true (winProxy g a C) C (winProxy g a C (m + 1)) 2 m
        (fun j hj hpj hcj hsum => ?_)⟩
    have hgj := (hp j (by { omega })).2.2.1 hcj
    have hgk := (by { omega } : a + (m + 1) = a + m + 1) ▸ (hp (m + 1) hm).2.2.1 hbC
    have hsj : (a + j - 1) + 1 = a + j := by { omega }
    have hle_j := hsj ▸ isVanEckFrom_succ_le g M_0 (a + j - 1) hT.rec_from (by { omega })
    have hle_m := hl.1
    have hptr : (a + j - 1) - g ((a + j - 1) + 1) = (a + m) - g ((a + m) + 1) := by {
      rw [hsj, (by { omega } : (a + m) + 1 = a + m + 1)]
      omega
    }
    have hinj_ptr := isVanEckFrom_backPtr_inj g M_0 (a + j - 1) (a + m) hT.rec_from
      (by { omega }) (by { omega }) (hsj.symm ▸ hgj ▸ hpj) hg_pos hptr
    omega
}

/-- Skip-two and positive-triple local checks on `(h n, h (n + 1), h (n + 2))`. -/
lemma postCut_winTriple_ok {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W maxPal C n : ℕ) (tri : Bool) (ha : A ≤ a)
    (hC4 : 4 ≤ C) (hn : n + 2 < W) (htr : tri = true → C ≤ 10 ∧ A + 8 ≤ a)
    (hcard : ((Finset.Ico a (a + W)).image g).card ≤ maxPal) :
    winTripleOk C tri (winProxy g a C n) (winProxy g a C (n + 1)) (winProxy g a C (n + 2)) =
      true := by {
  unfold winTripleOk
  have hcut := hT.cut_le
  have hp := (postCut_proxy_spec g a W maxPal C hcard).2
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨bne_iff_ne.mpr (fun e => postCut_no_step_two_repeat hT (by { omega })
    (((winProxy_inj g a C n (n + 2)).mp e).trans
      (congrArg g (by { omega } : a + (n + 2) = a + n + 2)))),
    bool_imp_true (fun hu1 => bne_iff_ne.mpr (fun hv3 =>
      isVanEckFrom_one_skip_three_impossible g M_0 (a + n) hT.rec_from (by { omega })
        (((hp n (by { omega })).2.2.2.1 1 (by { omega })).mp (beq_iff_eq.mp hu1))
        ((congrArg g (by { omega } : a + n + 2 = a + (n + 2))).trans
          (((hp (n + 2) hn).2.2.2.1 3 (by { omega })).mp hv3))))⟩,
    bool_imp_true (fun hb => ?_)⟩, bool_imp_true (fun hb => ?_)⟩
  · simp only [Bool.and_eq_true] at hb
    have eu := (hp n (by { omega })).2.2.1 (Nat.ble_eq.mp hb.1.2)
    have ev := (hp (n + 2) hn).2.2.1 (Nat.ble_eq.mp hb.2)
    exact bne_iff_ne.mpr (fun e => isVanEckFrom_no_skip_add_two g M_0 (a + n) hT.rec_from
      (by { omega }) (eu ▸ Nat.ble_eq.mp hb.1.1) ((congrArg g (by { omega } : a + n + 2 =
        a + (n + 2))).trans (ev.symm.trans (e.trans (congrArg (· + 2) eu)))))
  · simp only [Bool.and_eq_true] at hb
    rcases htr hb.1.1.1.1.1 with ⟨hC10, ha8⟩
    have hu := Nat.ble_eq.mp hb.1.1.1.2
    have hw := Nat.ble_eq.mp hb.1.2
    have eu := (hp n (by { omega })).2.2.1 hu
    have ew := (congrArg g (by { omega } : a + n + 1 = a + (n + 1))).trans
      ((hp (n + 1) (by { omega })).2.2.1 hw).symm
    have ev := (congrArg g (by { omega } : a + n + 2 = a + (n + 2))).trans
      ((hp (n + 2) hn).2.2.1 (Nat.ble_eq.mp hb.2)).symm
    have gu_lt : g (a + n) < C := eu ▸ hu
    have gw_lt : g (a + n + 1) < C := ew.symm ▸ hw
    have c1 := isVanEckFrom_no_crossed_add_one_triple g M_0 (a + n) hT.rec_from
      (eu ▸ Nat.ble_eq.mp hb.1.1.1.1.2) (ew.symm ▸ Nat.ble_eq.mp hb.1.1.2)
      (by { omega }) (by { omega })
    have c2 := isVanEckFrom_no_sum_add_two_triple g M_0 (a + n) hT.rec_from
      (eu ▸ Nat.ble_eq.mp hb.1.1.1.1.2) (ew.symm ▸ Nat.ble_eq.mp hb.1.1.2) (by { omega })
    rw [Bool.and_eq_true]
    exact ⟨bne_iff_ne.mpr (by { omega }), bne_iff_ne.mpr (by { omega })⟩
}

/-- `(3, 3, 1)` stutter check (`8 ≤ v ∧ v ≠ 9`) on `revInit n h`. -/
lemma postCut_winStut3_ok {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W maxPal C n : ℕ) (stut3 : Bool)
    (hn : n + 2 < W) (hst : stut3 = true → 10 ≤ C ∧ A + 6 ≤ a)
    (hcard : ((Finset.Ico a (a + W)).image g).card ≤ maxPal) :
    (match revInit n (winProxy g a C) with
    | t :: _ => !(stut3 && (t == 3) && (winProxy g a C n == 3) &&
        (winProxy g a C (n + 1) == 1)) ||
          (Nat.ble 8 (winProxy g a C (n + 2)) && (winProxy g a C (n + 2) != 9))
    | [] => true) = true := by {
  have hcut := hT.cut_le
  have hp := (postCut_proxy_spec g a W maxPal C hcard).2
  cases n with
  | zero => rfl
  | succ s =>
    simp only [revInit]
    refine bool_imp_true (fun hb => ?_)
    simp only [Bool.and_eq_true] at hb
    rcases hst hb.1.1.1 with ⟨hC10, ha6⟩
    have gt3 := ((hp s (by { omega })).2.2.2.1 3 (by { omega })).mp (beq_iff_eq.mp hb.1.1.2)
    have gu3 := (congrArg g (by { omega } : a + s + 1 = a + (s + 1))).trans
      (((hp (s + 1) (by { omega })).2.2.2.1 3 (by { omega })).mp (beq_iff_eq.mp hb.1.2))
    have gw1 := (congrArg g (by { omega } : a + s + 2 = a + (s + 2))).trans
      (((hp (s + 2) (by { omega })).2.2.2.1 1 (by { omega })).mp (beq_iff_eq.mp hb.2))
    have hpos_v := hT.small_next_ge_three (a + s + 2) (by { omega }) (by { omega })
    rcases (isVanEckFrom_pos_iff_seen g M_0 (a + s + 2) hT.rec_from (by { omega })).mp
      (by { omega }) with ⟨r, hr_lt, hr_eq⟩
    have h8 := isVanEckFrom_three_stutter_gap_ge_eight g M_0 (a + s) hT.rec_from
      (by { omega }) gt3 gu3 (hT.no_two (a + s + 3) (by { omega })) ⟨r, hr_lt, hr_eq.trans gw1⟩
    rw [(by { omega } : a + s + 3 = a + (s + 3))] at h8
    simp only [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr (((hp (s + 3) hn).2.2.2.2 8 (by { omega })).mpr h8.2.1),
      bne_iff_ne.mpr (fun e9 => h8.2.2 (((hp (s + 3) hn).2.2.2.1 9 (by { omega })).mp e9))⟩
}

/-- Full local soundness `winLocalOk = true` for `winProxy` on `PostCutTwoFree`. -/
lemma postCut_winLocalOk_true {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W maxPal C : ℕ) (stut3 tri : Bool) (ha : A ≤ a)
    (hC4 : 4 ≤ C) (hst : stut3 = true → 10 ≤ C ∧ A + 6 ≤ a)
    (htr : tri = true → C ≤ 10 ∧ A + 8 ≤ a)
    (hcard : ((Finset.Ico a (a + W)).image g).card ≤ maxPal) :
    ∀ k < W, winLocalOk C stut3 tri (winProxy g a C k)
      (revInit k (winProxy g a C)) = true := by {
  intro k hk
  have hcut := hT.cut_le
  have hp := (postCut_proxy_spec g a W maxPal C hcard).2
  have hne2 : (winProxy g a C k != 2) = true := bne_iff_ne.mpr (fun e =>
    hT.no_two (a + k) (by { omega }) (((hp k hk).2.2.2.1 2 (by { omega })).mp e))
  cases k with
  | zero =>
    unfold winLocalOk revInit
    rw [Bool.and_true]
    exact hne2
  | succ m =>
    unfold winLocalOk
    rw [revInit]
    dsimp only
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨hne2, ⟨⟨bool_imp_true (fun hm1 => ?_), bool_imp_true (fun hb => ?_)⟩, ?_⟩⟩
    · have hm_le : winProxy g a C m ≤ 1 := Nat.ble_eq.mp hm1
      have hgm1 : g (a + m) ≤ 1 := by_contra (fun hgt =>
        absurd (((hp m (by { omega })).2.2.2.2 2 (by { omega })).mpr (by { omega }))
          (by { omega }))
      have h3 := (by { omega } : a + m + 1 = a + (m + 1)) ▸
        hT.small_next_ge_three (a + m) (by { omega }) hgm1
      exact Nat.ble_eq.mpr (((hp (m + 1) hk).2.2.2.2 3 (by { omega })).mpr h3)
    · simp only [Bool.and_eq_true] at hb
      have em := (hp m (by { omega })).2.2.1 (Nat.ble_eq.mp hb.1.2)
      have ek := (hp (m + 1) hk).2.2.1 (Nat.ble_eq.mp hb.2)
      exact bne_iff_ne.mpr (fun e => isVanEckFrom_no_succ_pair g M_0 (a + m) hT.rec_from
        (by { omega }) (em ▸ Nat.ble_eq.mp hb.1.1)
        ((congrArg g (by { omega } : a + m + 1 = a + (m + 1))).trans
          (ek.symm.trans (e.trans (congrArg (· + 1) em)))))
    · cases m with
      | zero => rfl
      | succ n =>
        rw [revInit]
        dsimp only
        rw [Bool.and_eq_true]
        exact ⟨postCut_winTriple_ok hT a W maxPal C n tri ha hC4 hk htr hcard,
          postCut_winStut3_ok hT a W maxPal C n stut3 hk hst hcard⟩
}

set_option maxHeartbeats 400000 in
-- Canonical-big zero-allocation DFS evaluation for W = 8 ({0,1,3,4}), 3, 5, 9 (W_4), and 11 (W_5)
/-- Kernel-certified refutation of low-palette windows at `W = 8, 3, 5, 9, 11`. -/
lemma winPalCerts_ok :
    winPalSearch 5 10 true false 8 4 10 0 [] [] = true ∧
      winPalSearch 5 4 false false 3 1 4 0 [] [] = true ∧
      winPalSearch 7 5 false false 5 2 5 0 [] [] = true ∧
      winPalSearch 11 8 false false 9 3 8 0 [] [] = true ∧
      winPalSearch 14 10 true true 11 4 10 0 [] [] = true := by {
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
}

/-- **Sharp `{0, 1, 3, 4}` Window Cap (`Max Run = 7`)**: every `PostCutTwoFree` window `[a, a + W)`
with `A + 6 ≤ a` and `8 ≤ W` exits `{0, 1, 3, 4}` (`∃ k ∈ Ico a (a + W), 5 ≤ g k`). -/
theorem postCut_no_eight_in_zero_one_three_four {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a W : ℕ) (ha6 : A + 6 ≤ a) (hW8 : 8 ≤ W) :
    ∃ k ∈ Finset.Ico a (a + W), 5 ≤ g k := by {
  by_contra hnone
  push Not at hnone
  have hcut := hT.cut_le
  have hsub : (Finset.Ico a (a + 8)).image g ⊆ ({0, 1, 3, 4} : Finset ℕ) := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hki := Finset.mem_Ico.mp hk
    have hlt5 := hnone k (Finset.mem_Ico.mpr ⟨hki.1, by { omega }⟩)
    have hne2 := hT.no_two k (by { omega })
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  }
  have hle4 : ((Finset.Ico a (a + 8)).image g).card ≤ 4 :=
    le_trans (Finset.card_le_card hsub) (by { decide })
  have hp := postCut_proxy_spec g a 8 4 10 hle4
  exact winPalSearch_sound 8 4 5 10 true false (winProxy g a 10)
    (fun k hk => by {
      have hlt5 := hnone (a + k) (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩)
      have he : winProxy g a 10 k = g (a + k) := if_pos (by { omega })
      exact Nat.lt_min.mpr ⟨by { omega }, (hp.2 k hk).2.1⟩
    })
    hp.1
    (postCut_winLocalOk_true hT a 8 4 10 true false (by { omega }) (by { omega })
      (fun _ => ⟨le_rfl, ha6⟩) (fun h => by { nomatch h }) hle4)
    (fun m hm => (em (∃ j < m, g (a + j) = g (a + m))).imp
      (fun hex => postCut_winLookback_some hT a 8 4 10 m (by { omega }) (by { omega }) hm hex hle4)
      (fun hno => postCut_winLookback_none hT a 8 4 10 m (by { omega }) (by { omega })
        (by { omega }) hm hno hle4))
    winPalCerts_ok.1
}

/-- **Sharp Window Palette Lower Bounds (`W_2 = 3, W_3 = 5, W_4 = 9, W_5 = 11`)**:
in any `PostCutTwoFree g M_0 A` tail, `[a, a + W)` visits `≥ 2, 3, 4` distinct symbols for
`W ≥ 3, 5, 9` (all `A ≤ a`), and `≥ 5` distinct symbols for `W ≥ 11` (`A + 8 ≤ a`). -/
theorem postCut_window_palette_lower_bounds {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) :
    (∀ a W, A ≤ a → 3 ≤ W → 2 ≤ ((Finset.Ico a (a + W)).image g).card) ∧
      (∀ a W, A ≤ a → 5 ≤ W → 3 ≤ ((Finset.Ico a (a + W)).image g).card) ∧
      (∀ a W, A ≤ a → 9 ≤ W → 4 ≤ ((Finset.Ico a (a + W)).image g).card) ∧
      (∀ a W, A + 8 ≤ a → 11 ≤ W → 5 ≤ ((Finset.Ico a (a + W)).image g).card) := by {
  have hc := winPalCerts_ok
  have href : ∀ a W0 mp C (stut3 tri : Bool), A ≤ a → 4 ≤ C → W0 ≤ C + 1 →
      (stut3 = true → 10 ≤ C ∧ A + 6 ≤ a) → (tri = true → C ≤ 10 ∧ A + 8 ≤ a) →
      winPalSearch (C + mp) C stut3 tri W0 mp C 0 [] [] = true →
      mp + 1 ≤ ((Finset.Ico a (a + W0)).image g).card :=
    fun a W0 mp C stut3 tri ha hC4 hWC hst htr hok => by_contra (fun hlt => by {
      have hle : ((Finset.Ico a (a + W0)).image g).card ≤ mp := by { omega }
      have hp := postCut_proxy_spec g a W0 mp C hle
      exact winPalSearch_sound W0 mp (C + mp) C stut3 tri (winProxy g a C)
        (fun k hk => Nat.lt_min.mpr ⟨(hp.2 k hk).1, (hp.2 k hk).2.1⟩) hp.1
        (postCut_winLocalOk_true hT a W0 mp C stut3 tri ha hC4 hst htr hle)
        (fun m hm => (em (∃ j < m, g (a + j) = g (a + m))).imp
          (fun hex => postCut_winLookback_some hT a W0 mp C m ha hWC hm hex hle)
          (fun hno => postCut_winLookback_none hT a W0 mp C m ha hC4 hWC hm hno hle)) hok
    })
  have hm : ∀ a W0 W, W0 ≤ W →
      ((Finset.Ico a (a + W0)).image g).card ≤ ((Finset.Ico a (a + W)).image g).card :=
    fun a W0 W hle => Finset.card_le_card (Finset.image_subset_image
      (Finset.Ico_subset_Ico_right (by { omega })))
  exact ⟨fun a W ha hW => le_trans (href a 3 1 4 false false ha (by { omega }) (by { omega })
      (fun h => by { nomatch h }) (fun h => by { nomatch h }) hc.2.1) (hm a 3 W hW),
    fun a W ha hW => le_trans (href a 5 2 5 false false ha (by { omega }) (by { omega })
      (fun h => by { nomatch h }) (fun h => by { nomatch h }) hc.2.2.1) (hm a 5 W hW),
    fun a W ha hW => le_trans (href a 9 3 8 false false ha (by { omega }) (by { omega })
      (fun h => by { nomatch h }) (fun h => by { nomatch h }) hc.2.2.2.1) (hm a 9 W hW),
    fun a W ha8 hW => le_trans (href a 11 4 10 true true (by { omega }) (by { omega })
      (by { omega }) (fun _ => ⟨le_rfl, by { omega }⟩) (fun _ => ⟨le_rfl, ha8⟩) hc.2.2.2.2)
      (hm a 11 W hW)⟩
}

/-! ## Section 3. `liminf` Zero-Density Bridges & Pre-Anchor Wakeup Synthesis -/

/-- **Generalization of Road 10 to `liminf` Zero Density**: quantitative `(W + 1) * zeros(N) ≤ N`
infinitely often forces zero-free `(a, a + W]` windows beyond every `M`, and `liminf = 0`
(`∀ K N_0, ∃ N ≥ N_0, K * zeros(N) ≤ N`) forces unbounded zero-free windows. -/
theorem liminf_zero_density_implies_unbounded_zero_free_windows (g : ℕ → ℕ) :
    (∀ W M, (∀ N_0, ∃ N ≥ N_0,
      (W + 1) * ((Finset.Icc 1 N).filter (fun n => g n = 0)).card ≤ N) →
      ∃ a ≥ M, ∀ n, a < n → n ≤ a + W → g n ≠ 0) ∧
    ((∀ K N_0, ∃ N ≥ N_0, K * ((Finset.Icc 1 N).filter (fun n => g n = 0)).card ≤ N) →
      ∀ M W, ∃ a ≥ M, ∀ n, a < n → n ≤ a + W → g n ≠ 0) := by {
  have hquant : ∀ W M,
      (∀ N_0, ∃ N ≥ N_0, (W + 1) * ((Finset.Icc 1 N).filter (fun n => g n = 0)).card ≤ N) →
      ∃ a ≥ M, ∀ n, a < n → n ≤ a + W → g n ≠ 0 := fun W M h_lim => by {
    by_cases hW0 : W = 0
    · exact ⟨M, le_rfl, fun n h1 h2 => by { omega }⟩
    · by_contra h_none
      have h_hit : ∀ a ≥ M, ∃ n, a < n ∧ n ≤ a + W ∧ g n = 0 := fun a ha =>
        by_contra (fun hzf => h_none ⟨a, ha, fun n h1 h2 hz => hzf ⟨n, h1, h2, hz⟩⟩)
      rcases h_lim ((W + 1) * (M + W)) with ⟨N, hN_ge, hN_z⟩
      have hMN : M ≤ N := by { nlinarith }
      have hNM : (N - M) + M = N := Nat.sub_add_cancel hMN
      have hd := Nat.div_add_mod (N - M) W
      have hm := Nat.mod_lt (N - M) (by { omega } : 0 < W)
      have hqW : (N - M) / W * W ≤ N - M := Nat.div_mul_le_self (N - M) W
      have hsub : (Finset.Ioc M (M + (N - M) / W * W)).filter (fun n => g n = 0) ⊆
          (Finset.Icc 1 N).filter (fun n => g n = 0) := fun x hx => by {
        have hf := Finset.mem_filter.mp hx
        have hi := Finset.mem_Ioc.mp hf.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hf.2⟩
      }
      have hq_le := le_trans (bounded_zero_gaps_lower_bounds_zero_count g M W h_hit ((N - M) / W))
        (Finset.card_le_card hsub)
      have hmul := Nat.mul_le_mul_left W (le_trans (Nat.mul_le_mul_left (W + 1) hq_le) hN_z)
      nlinarith
  }
  exact ⟨hquant, fun h_lim M W => hquant W M (h_lim (W + 1))⟩
}

/-- **Master Synthesis (`liminf` Zero Density + Clamped-Age + `W_4 = 9, W_5 = 11` Palettes)**:
(1) `liminf` zero-density `= 0` plus one post-cut zero forces `g` unbounded and infinite zeros,
(2) under `PostCutTwoFree`, `10 * zeros ≤ N` i.o. forces zero-free `9`-windows with `≥ 4`
    pre-anchors, and `12 * zeros ≤ N` i.o. forces zero-free `11`-windows with `≥ 5` pre-anchors. -/
theorem liminf_zero_density_postCut_anchor_and_twos_bridge (g : ℕ → ℕ) (M_0 A : ℕ) :
    (∀ z_0, IsVanEckFrom g M_0 → M_0 < z_0 → g z_0 = 0 →
      (∀ K N_0, ∃ N ≥ N_0, K * ((Finset.Icc 1 N).filter (fun n => g n = 0)).card ≤ N) →
      (∀ B, ∃ m, B < g m) ∧ (∀ K, ∃ z > K, g z = 0)) ∧
    (PostCutTwoFree g M_0 A →
      (∀ N_0, ∃ N ≥ N_0, 10 * ((Finset.Icc 1 N).filter (fun n => g n = 0)).card ≤ N) →
      ∀ M ≥ A, ∃ a ≥ M, (∀ n, a < n → n ≤ a + 9 → g n ≠ 0) ∧
        4 ≤ (fromPreAnchorIdx g a (a + 9)).card) ∧
    (PostCutTwoFree g M_0 A →
      (∀ N_0, ∃ N ≥ N_0, 12 * ((Finset.Icc 1 N).filter (fun n => g n = 0)).card ≤ N) →
      ∀ M ≥ A + 8, ∃ a ≥ M, (∀ n, a < n → n ≤ a + 11 → g n ≠ 0) ∧
        5 ≤ (fromPreAnchorIdx g a (a + 11)).card) := by {
  have hzf_b := liminf_zero_density_implies_unbounded_zero_free_windows g
  have hpre : ∀ a W0, IsVanEckFrom g M_0 → M_0 ≤ a → (∀ n, a < n → n ≤ a + W0 → g n ≠ 0) →
      ((Finset.Ico a (a + W0)).image g).card = (fromPreAnchorIdx g a (a + W0)).card :=
    fun a W0 h_rec ha0 hzf => by {
      have hz0 : ((Finset.Ioc a (a + W0)).filter (fun n => g n = 0)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun n hn =>
          hzf n (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2 (Finset.mem_filter.mp hn).2))
      have hc := isVanEckFrom_seen_card_eq_zeros_add_anchors g M_0 a (a + W0) h_rec ha0
      omega
    }
  refine ⟨fun z_0 h_rec hz_gt hz0 h_lim => ?_, fun hT h10 M hMA => ?_, fun hT h12 M hMA => ?_⟩
  · have hunb : ∀ B, ∃ m, B < g m := fun B => by {
      by_contra h_bdd
      push Not at h_bdd
      rcases hzf_b.2 h_lim z_0 (2 * (B + 1) ^ (B + 2) + 2) with ⟨a, ha_ge, hzf⟩
      have hpm : prefixMaxFn g a ≤ B := (prefixMaxFn_le_iff g a B).mpr (fun k _ => h_bdd k)
      have hpow : (prefixMaxFn g a + 1) ^ (prefixMaxFn g a + 2) ≤ (B + 1) ^ (B + 2) :=
        le_trans (Nat.pow_le_pow_left (by { omega }) _)
          (Nat.pow_le_pow_right (by { omega }) (by { omega }))
      have hW := isVanEckFrom_zero_free_window_length_bound g M_0 z_0 a
        (2 * (B + 1) ^ (B + 2) + 2) h_rec hz_gt hz0 ha_ge hzf
      omega
    }
    exact ⟨hunb, isVanEckFrom_infinite_zeros_of_unbounded g M_0 h_rec hunb⟩
  · rcases hzf_b.1 9 M h10 with ⟨a, haM, hzf⟩
    have hcut := hT.cut_le
    exact ⟨a, haM, hzf, hpre a 9 hT.rec_from (by { omega }) hzf ▸
      (postCut_window_palette_lower_bounds hT).2.2.1 a 9 (by { omega }) le_rfl⟩
  · rcases hzf_b.1 11 M h12 with ⟨a, haM, hzf⟩
    have hcut := hT.cut_le
    exact ⟨a, haM, hzf, hpre a 11 hT.rec_from (by { omega }) hzf ▸
      (postCut_window_palette_lower_bounds hT).2.2.2 a 11 (by { omega }) le_rfl⟩
}

end R10Sub05
