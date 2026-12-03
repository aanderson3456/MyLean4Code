/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 09.01 — Removing the `a ≥ 66` Cutoff Across All 8 `H = 5` Automaton Bounds
(Birth-Splitting Extension to Arbitrary `PostCutTwoFree` & Unconditional `vanEckNthTerm` Windows).
-/
import Roads.Road09_SymbolicAutomataAndEntropy
import Roads.Road06_OnesZerosTwosTriad

namespace R09Sub01

open Road09

/-! ## Section 1: Small-Symbol Birth Cardinality (`≤ H - 2`) & Symmetric Birth-Splitting Engine -/

/-- Indices in `[a, N)` where a small symbol `g m ≤ H` is born (`g (m + 1) = 0`). -/
def smallBirthIdx (g : ℕ → ℕ) (H a N : ℕ) : Finset ℕ :=
  (Finset.Ico a N).filter (fun m => g m ≤ H ∧ g (m + 1) = 0)

/-- In `PostCutTwoFree g M_0 A` (`A ≤ a`), `smallBirthIdx g H a N` maps injectively into `Icc 3 H`,
bounding its size by `H - 2` (`0` at `H = 2`, `≤ 1` at `H = 3`, `≤ 2` at `H = 4`, `≤ 3` at `5`). -/
theorem postCut_smallBirthIdx_card_le {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (H a N : ℕ) (ha : A ≤ a) :
    (smallBirthIdx g H a N).image g ⊆ Finset.Icc 3 H ∧
      (smallBirthIdx g H a N).card ≤ H - 2 := by {
  have h_cut := hT.cut_le
  have h_sub : (smallBirthIdx g H a N).image g ⊆ Finset.Icc 3 H := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    have mf := Finset.mem_filter.mp hm
    have mi := Finset.mem_Ico.mp mf.1
    have hnot1 : ¬ (g m ≤ 1) := fun hle => by {
      have h3 := hT.small_next_ge_three m (by { omega }) hle
      omega }
    have hne2 := hT.no_two m (by { omega })
    exact Finset.mem_Icc.mpr ⟨by { omega }, mf.2.1⟩ }
  have h_inj : Set.InjOn g (smallBirthIdx g H a N) := fun m_1 hm1 m_2 hm2 heq => by {
    have f1 := Finset.mem_filter.mp hm1
    have f2 := Finset.mem_filter.mp hm2
    have i1 := Finset.mem_Ico.mp f1.1
    have i2 := Finset.mem_Ico.mp f2.1
    exact isVanEckFrom_birth_val_inj g M_0 m_1 m_2 hT.rec_from
      (by { omega }) (by { omega }) f1.2.2 f2.2.2 heq }
  have hc := Finset.card_le_card h_sub
  rw [Finset.card_image_of_injOn h_inj, Nat.card_Icc] at hc
  exact ⟨h_sub, by { omega }⟩
}

/-- Splitting `[a, N)` at `m_0 = (smallBirthIdx g H a N).min'` isolates a birth-free prefix
`[a, m_0)` and shrinks the remaining birth count on `[m_0 + 1, N)`. -/
lemma smallBirthIdx_split_min (g : ℕ → ℕ) (H a N : ℕ)
    (hne : (smallBirthIdx g H a N).Nonempty) :
    let m_0 := (smallBirthIdx g H a N).min' hne
    a ≤ m_0 ∧ m_0 < N ∧ m_0 ∈ smallBirthIdx g H a N ∧
      smallBirthIdx g H a m_0 = ∅ ∧
      smallBirthIdx g H (m_0 + 1) N ⊆ (smallBirthIdx g H a N).erase m_0 ∧
      (smallBirthIdx g H (m_0 + 1) N).card + 1 ≤ (smallBirthIdx g H a N).card ∧
      ∀ w : ℕ → ℕ, ∑ m ∈ Finset.Ico a N, w m =
        (∑ m ∈ Finset.Ico a m_0, w m) + w m_0 + ∑ m ∈ Finset.Ico (m_0 + 1) N, w m := by {
  dsimp only
  set B := smallBirthIdx g H a N
  set m_0 := B.min' hne
  have hm0_mem : m_0 ∈ B := Finset.min'_mem B hne
  have hm0_i := Finset.mem_Ico.mp (Finset.mem_filter.mp hm0_mem).1
  have h_emp : smallBirthIdx g H a m_0 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by {
      have xf := Finset.mem_filter.mp hx
      have xi := Finset.mem_Ico.mp xf.1
      have hle := Finset.min'_le B x
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨xi.1, by { omega }⟩, xf.2⟩)
      omega })
  have h_sub : smallBirthIdx g H (m_0 + 1) N ⊆ B.erase m_0 := fun x hx => by {
    have xf := Finset.mem_filter.mp hx
    have xi := Finset.mem_Ico.mp xf.1
    exact Finset.mem_erase.mpr
      ⟨by { omega }, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, xi.2⟩, xf.2⟩⟩ }
  have h_lt := (Finset.card_le_card h_sub).trans_lt (Finset.card_erase_lt_of_mem hm0_mem)
  refine ⟨hm0_i.1, hm0_i.2, hm0_mem, h_emp, h_sub, Nat.succ_le_of_lt h_lt, fun w => ?_⟩
  have h_s1 := (Finset.sum_Ico_consecutive w hm0_i.1 (Nat.le_of_lt hm0_i.2)).symm
  have h_s2 := (Finset.sum_Ico_consecutive w (by { omega } : m_0 ≤ m_0 + 1) hm0_i.2).symm
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h_s2
  omega
}

/-- **Symmetric Two-Weight Birth-Splitting Theorem**: unifies lower- and upper-bound potential
propagation across `k = #(smallBirthIdx g H a N)` births into `≤ k + 1` birth-free sub-windows. -/
theorem window_two_weight_birth_split (g : ℕ → ℕ) (H A a N M slack : ℕ) (lhs rhs : ℕ → ℕ)
    (ha : A ≤ a) (hN : a ≤ N)
    (h_post : ∀ u v, A ≤ u → u ≤ v → v ≤ N → smallBirthIdx g H u v = ∅ →
      ∑ m ∈ Finset.Ico u v, lhs m ≤ (∑ m ∈ Finset.Ico u v, rhs m) + M)
    (h_step : ∀ m ∈ smallBirthIdx g H a N, lhs m + M ≤ rhs m + slack) :
    ∑ m ∈ Finset.Ico a N, lhs m ≤
      (∑ m ∈ Finset.Ico a N, rhs m) + M + (smallBirthIdx g H a N).card * slack := by {
  induction hc : (smallBirthIdx g H a N).card using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases hne : (smallBirthIdx g H a N).Nonempty
    · have hsp := smallBirthIdx_split_min g H a N hne
      dsimp only at hsp
      set m_0 := (smallBirthIdx g H a N).min' hne
      rcases hsp with ⟨hm0_ge, hm0_lt, hm0_mem, h_emp, h_sub, h_card, h_sum⟩
      have h_l := h_post a m_0 ha hm0_ge (Nat.le_of_lt hm0_lt) h_emp
      have h_m := h_step m_0 hm0_mem
      have h_r := ih (smallBirthIdx g H (m_0 + 1) N).card (by { omega }) (m_0 + 1)
        (by { omega }) (by { omega })
        (fun x hx => h_step x (Finset.mem_of_mem_erase (h_sub hx))) rfl
      have hs_l := h_sum lhs
      have hs_r := h_sum rhs
      have hk_le := Nat.mul_le_mul_right slack (hc ▸ h_card)
      rw [Nat.succ_mul] at hk_le
      omega
    · have h0 := h_post a N ha hN le_rfl (Finset.not_nonempty_iff_eq_empty.mp hne)
      omega
}

/-- Specializes `window_two_weight_birth_split` to lower- and upper-bounded `[a, a + L)` sums. -/
lemma window_lb_ub_birth_split (g : ℕ → ℕ) (H A a L p q M slack : ℕ) (w : ℕ → ℕ) (ha : A ≤ a) :
    ((∀ u v, A ≤ u → u ≤ v → smallBirthIdx g H u v = ∅ →
        (v - u) * p ≤ q * (∑ m ∈ Finset.Ico u v, w m) + M) →
      (∀ m ∈ smallBirthIdx g H a (a + L), p + M ≤ q * w m + slack) →
      L * p ≤ q * (∑ m ∈ Finset.Ico a (a + L), w m) + M +
        (smallBirthIdx g H a (a + L)).card * slack) ∧
      ((∀ u v, A ≤ u → u ≤ v → smallBirthIdx g H u v = ∅ →
          q * (∑ m ∈ Finset.Ico u v, w m) ≤ (v - u) * p + M) →
        (∀ m ∈ smallBirthIdx g H a (a + L), q * w m + M ≤ p + slack) →
        q * (∑ m ∈ Finset.Ico a (a + L), w m) ≤ L * p + M +
          (smallBirthIdx g H a (a + L)).card * slack) := by {
  refine ⟨fun hp hs => ?_, fun hp hs => ?_⟩
  · simpa only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul,
      ← Finset.mul_sum] using window_two_weight_birth_split g H A a (a + L) M slack
      (fun _ => p) (fun m => q * w m) ha (Nat.le_add_right a L)
      (fun u v hu huv _ hemp => by {
        simpa only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, ← Finset.mul_sum] using
          hp u v hu huv hemp }) hs
  · simpa only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul,
      ← Finset.mul_sum] using window_two_weight_birth_split g H A a (a + L) M slack
      (fun m => q * w m) (fun _ => p) ha (Nat.le_add_right a L)
      (fun u v hu huv _ hemp => by {
        simpa only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, ← Finset.mul_sum] using
          hp u v hu huv hemp }) hs
}

/-! ## Section 2: Cutoff-Free `CertSpec` & `H = 5` Automaton Bounds on `PostCutTwoFree` -/

/-- Parametric lower-bound birth-splitting (`Esc`, `GtH`, `Eg`, `Eg2`) for any verified `H`. -/
theorem postCut_verified_horizon_lb4 {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (H d a L : ℕ) (sp : CertSpec) (root : MTree) (initIds : List ℕ)
    (hH : 1 ≤ H) (ha : A ≤ a) (hcert : verifyMCert H d sp root initIds = true) :
    let k := (smallBirthIdx g H a (a + L)).card
    L * sp.pEsc ≤
        sp.qEsc * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ H < g (m + 1))).card +
          sp.mEsc + k * (sp.pEsc + sp.mEsc - sp.qEsc) ∧
      L * sp.pGtH ≤
        sp.qGtH * ((Finset.Ico a (a + L)).filter (fun m => H < g (m + 1))).card +
          sp.mGtH + k * (sp.pGtH + sp.mGtH) ∧
      L * sp.pEg ≤ sp.qEg * (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) +
        sp.mEg + k * (sp.pEg + sp.mEg) ∧
      L * sp.pEg2 ≤ sp.qEg2 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) * g (m + 1)) +
        sp.mEg2 + k * (sp.pEg2 + sp.mEg2) := by {
  have h_cut := hT.cut_le
  have h_bf := fun u v (hu : A ≤ u) (huv : u ≤ v) (hemp : smallBirthIdx g H u v = ∅) => by {
    have hb := verified_horizon_all8_bounds g M_0 H d u (v - u) sp root initIds hH hT.rec_from
      (by { omega }) hcert (fun j hj1 _ => hT.no_two j (by { omega }))
      (fun j hj1 _ => hT.no_one_stutter j (by { omega })) (fun t ht hle hz =>
        Finset.eq_empty_iff_forall_notMem.mp hemp (u + t)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hle, hz⟩))
    rwa [(by { omega } : u + (v - u) = v)] at hb }
  have h_z : ∀ m ∈ smallBirthIdx g H a (a + L), g (m + 1) = 0 :=
    fun m hm => (Finset.mem_filter.mp hm).2.2
  simp only [Finset.card_filter] at h_bf ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (window_lb_ub_birth_split g H A a L sp.pEsc sp.qEsc sp.mEsc
      (sp.pEsc + sp.mEsc - sp.qEsc) _ ha).1 (fun u v hu huv he => (h_bf u v hu huv he).1)
      (fun m hm => by { rw [if_pos (Or.inl (h_z m hm))]
                        omega })
  · exact (window_lb_ub_birth_split g H A a L sp.pGtH sp.qGtH sp.mGtH (sp.pGtH + sp.mGtH) _ ha).1
      (fun u v hu huv he => (h_bf u v hu huv he).2.1)
      (fun m hm => by { rw [h_z m hm, if_neg (Nat.not_lt_zero H)]
                        omega })
  · exact (window_lb_ub_birth_split g H A a L sp.pEg sp.qEg sp.mEg (sp.pEg + sp.mEg) _ ha).1
      (fun u v hu huv he => (h_bf u v hu huv he).2.2.1)
      (fun m hm => by { rw [h_z m hm]
                        omega })
  · exact (window_lb_ub_birth_split g H A a L sp.pEg2 sp.qEg2 sp.mEg2 (sp.pEg2 + sp.mEg2) _ ha).1
      (fun u v hu huv he => (h_bf u v hu huv he).2.2.2.1)
      (fun m hm => by { rw [h_z m hm]
                        omega })
}

/-- Parametric upper-bound (`ub01`, `ub0`, `ub1`) & zero-loss `rk` splitting for verified `H`. -/
theorem postCut_verified_horizon_ub3_rk {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (H d a L : ℕ) (sp : CertSpec) (root : MTree) (initIds : List ℕ)
    (hH : 1 ≤ H) (ha : A ≤ a) (hcert : verifyMCert H d sp root initIds = true) :
    let k := (smallBirthIdx g H a (a + L)).card
    sp.q01 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤
        L * sp.p01 + sp.m01 + k * (sp.q01 + sp.m01 - sp.p01) ∧
      sp.q0 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0)).card ≤
        L * sp.p0 + sp.m0 + k * (sp.q0 + sp.m0 - sp.p0) ∧
      sp.q1 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 1)).card ≤
        L * sp.p1 + sp.m1 + k * (sp.m1 - sp.p1) ∧
      ((∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H) → L ≤ sp.mRk) := by {
  have h_cut := hT.cut_le
  have h_bf := fun u v (hu : A ≤ u) (huv : u ≤ v) (hemp : smallBirthIdx g H u v = ∅) => by {
    have hb := verified_horizon_all8_bounds g M_0 H d u (v - u) sp root initIds hH hT.rec_from
      (by { omega }) hcert (fun j hj1 _ => hT.no_two j (by { omega }))
      (fun j hj1 _ => hT.no_one_stutter j (by { omega })) (fun t ht hle hz =>
        Finset.eq_empty_iff_forall_notMem.mp hemp (u + t)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hle, hz⟩))
    rwa [(by { omega } : u + (v - u) = v)] at hb }
  have h_z : ∀ m ∈ smallBirthIdx g H a (a + L), g (m + 1) = 0 :=
    fun m hm => (Finset.mem_filter.mp hm).2.2
  simp only [Finset.card_filter] at h_bf ⊢
  refine ⟨?_, ?_, ?_, fun hloc => ?_⟩
  · exact (window_lb_ub_birth_split g H A a L sp.p01 sp.q01 sp.m01
      (sp.q01 + sp.m01 - sp.p01) _ ha).2 (fun u v hu huv he => (h_bf u v hu huv he).2.2.2.2.1)
      (fun m hm => by { rw [h_z m hm, if_pos (Nat.zero_le 1)]
                        omega })
  · exact (window_lb_ub_birth_split g H A a L sp.p0 sp.q0 sp.m0 (sp.q0 + sp.m0 - sp.p0) _ ha).2
      (fun u v hu huv he => (h_bf u v hu huv he).2.2.2.2.2.1)
      (fun m hm => by { rw [h_z m hm, if_pos rfl]
                        omega })
  · exact (window_lb_ub_birth_split g H A a L sp.p1 sp.q1 sp.m1 (sp.m1 - sp.p1) _ ha).2
      (fun u v hu huv he => (h_bf u v hu huv he).2.2.2.2.2.2.1)
      (fun m hm => by { rw [h_z m hm, if_neg (by { decide })]
                        omega })
  · exact (verified_horizon_all8_bounds g M_0 H d a L sp root initIds hH hT.rec_from (by { omega })
      hcert (fun j hj1 _ => hT.no_two j (by { omega }))
      (fun j hj1 _ => hT.no_one_stutter j (by { omega }))
      (fun t ht _ hz => absurd hz (Nat.ne_of_gt (hloc t ht).1))).2.2.2.2.2.2.2 hloc
}

/-- **Flagship Cutoff-Free `H = 5` All-8 Automaton & Return-Forest Theorem on `PostCutTwoFree`**:
holds on EVERY `PostCutTwoFree` window `[a, a + L)` (`A ≤ a`) with NO `a ≥ 66` hypothesis. -/
theorem postCut_H5_all8_and_forest_bounds {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    8 * L ≤
        27 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 5 < g (m + 1))).card + 499 ∧
      6 * L ≤ 23 * ((Finset.Ico a (a + L)).filter (fun m => 5 < g (m + 1))).card + 426 ∧
      3 * L ≤ (∑ m ∈ Finset.Ico a (a + L), g (m + 1)) + 57 ∧
      161 * L ≤ 11 * (∑ m ∈ Finset.Ico a (a + L), g (m + 1) * g (m + 1)) + 4607 ∧
      11 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) ≤ 1)).card ≤ 4 * L + 157 ∧
      7 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0)).card ≤ 2 * L + 29 ∧
      11 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 1)).card ≤ 3 * L + 30 ∧
      ((∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ 5) → L ≤ 11) ∧
      ((∀ t < L, g (a + t + 1) ≤ 5) → L ≤ 71) ∧
      3 * L + ∑ m ∈ fromZeroIdx g a (a + L), m + ∑ p ∈ fromPreAnchorIdx g a (a + L), p ≤
        (∑ p ∈ fromLastIdx g a (a + L), p) + 57 := by {
  have h_cut := hT.cut_le
  have h5l := postCut_verified_horizon_lb4 hT 5 12 a L spec_H5 mtree_H5 initIds_H5
    (by { omega }) ha cert_H5_all8_ok
  have h5u := postCut_verified_horizon_ub3_rk hT 5 12 a L spec_H5 mtree_H5 initIds_H5
    (by { omega }) ha cert_H5_all8_ok
  have h4u := postCut_verified_horizon_ub3_rk hT 4 10 a L spec_H4 mtree_H4 initIds_H4
    (by { omega }) ha cert_H4_all8_ok
  have h3u := postCut_verified_horizon_ub3_rk hT 3 7 a L spec_H3 mtree_H3 initIds_H3
    (by { omega }) ha cert_H3_all8_ok
  have hk5 := (postCut_smallBirthIdx_card_le hT 5 a (a + L) ha).2
  have hk4 := (postCut_smallBirthIdx_card_le hT 4 a (a + L) ha).2
  have hk3 := (postCut_smallBirthIdx_card_le hT 3 a (a + L) ha).2
  have hfor := isVanEckFrom_sum_succ_eq g M_0 a (a + L) hT.rec_from (by { omega })
  dsimp only [spec_H5, spec_H4, spec_H3] at h5l h5u h4u h3u
  refine ⟨by { omega }, by { omega }, by { omega }, by { omega }, by { omega }, by { omega },
    by { omega }, h5u.2.2.2, fun hle5 => ?_, by { omega }⟩
  have hemp : (Finset.Ico a (a + L)).filter (fun m => 5 < g (m + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun m hm => by {
      have mi := Finset.mem_Ico.mp hm
      have hb := hle5 (m - a) (by { omega })
      rw [(by { omega } : a + (m - a) + 1 = m + 1)] at hb
      omega })
  have hgt := h5l.2.1
  rw [hemp, Finset.card_empty] at hgt
  omega
}

/-- **Cutoff-Free Multi-Horizon (`H = 2, 3, 4`) Escape Hierarchy & Zero-Loss `H = 2` Bundle**:
at `H = 2` zero births occur (`k_2 = 0`), preserving exact uninflated constants on `[a, a + L)`. -/
theorem postCut_multi_horizon_escape_bounds {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a L : ℕ) (ha : A ≤ a) :
    2 * L ≤
        3 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 2 < g (m + 1))).card + 2 ∧
      3 * L ≤ 5 * ((Finset.Ico a (a + L)).filter (fun m => 2 < g (m + 1))).card + 5 ∧
      8 * L ≤
        15 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 3 < g (m + 1))).card + 95 ∧
      4 * L ≤ 11 * ((Finset.Ico a (a + L)).filter (fun m => 3 < g (m + 1))).card + 62 ∧
      4 * L ≤
        11 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card + 130 ∧
      4 * L ≤ 11 * ((Finset.Ico a (a + L)).filter (fun m => 4 < g (m + 1))).card + 152 := by {
  have h2 := postCut_verified_horizon_lb4 hT 2 5 a L spec_H2 mtree_H2 initIds_H2
    (by { omega }) ha cert_H2_all8_ok
  have h3 := postCut_verified_horizon_lb4 hT 3 7 a L spec_H3 mtree_H3 initIds_H3
    (by { omega }) ha cert_H3_all8_ok
  have h4 := postCut_verified_horizon_lb4 hT 4 10 a L spec_H4 mtree_H4 initIds_H4
    (by { omega }) ha cert_H4_all8_ok
  have hk2 := (postCut_smallBirthIdx_card_le hT 2 a (a + L) ha).2
  have hk3 := (postCut_smallBirthIdx_card_le hT 3 a (a + L) ha).2
  have hk4 := (postCut_smallBirthIdx_card_le hT 4 a (a + L) ha).2
  dsimp only [spec_H2, spec_H3, spec_H4] at h2 h3 h4
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-! ## Section 3: Complete Removal of `66 ≤ A` on `vanEckNthTerm` (`∀ A L : ℕ`) -/

/-- Short-window (`L ≤ 6`) uninflated `0`- and `1`-density caps on `vanEckNthTerm`. -/
lemma vanEck_short_window_zero_one_caps (A L : ℕ) (hL6 : L ≤ 6) :
    7 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤ 2 * L + 12 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 1)).card ≤
        3 * L + 12 := by {
  set Z := (Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)
  set O := (Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 1)
  have hz_gap : ∀ x ∈ Z, ∀ y ∈ Z, x < y → 2 ≤ y - x := fun x hx y hy hxy => by {
    have hp := isVanEckFrom_zero_next_pos vanEckNthTerm 0 (x + 1) (vanEckNthTerm_isVanEckFrom 0)
      rfl (by { omega }) (Finset.mem_filter.mp hx).2
    have hy0 := (Finset.mem_filter.mp hy).2
    by_contra hlt2
    rw [(by { omega } : y + 1 = x + 1 + 1)] at hy0
    omega }
  have hz_leL : Z.card ≤ L := by {
    have hc := Finset.card_filter_le (Finset.Ico A (A + L)) (fun m => vanEckNthTerm (m + 1) = 0)
    rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at hc }
  have hz3 : 2 < Z.card → 5 ≤ L := fun hgt => by {
    rcases finset_exists_three_of_two_lt_card Z hgt with ⟨x, hx, y, hy, z, hz, hxy, hyz⟩
    have d1 := hz_gap x hx y hy hxy
    have d2 := hz_gap y hy z hz hyz
    have hxi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
    have hzi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1).2
    omega }
  have hz4 : ¬ 3 < Z.card := fun hgt => by {
    rcases finset_exists_four_of_three_lt_card Z hgt with ⟨w, hw, x, hx, y, hy, z, hz, h1, h2, h3⟩
    have d1 := hz_gap w hw x hx h1
    have d2 := hz_gap x hx y hy h2
    have d3 := hz_gap y hy z hz h3
    have hwi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).1
    have hzi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1).2
    omega }
  have ho2 : 1 < O.card → 4 ≤ L := fun hgt => by {
    rcases finset_exists_two_of_one_lt_card O hgt with ⟨x, hx, y, hy, hxy⟩
    have hd := vanEck_one_gap_ge_three (Nat.add_lt_add_right hxy 1)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hxi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
    have hyi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).2
    omega }
  have ho3 : ¬ 2 < O.card := fun hgt => by {
    rcases finset_exists_three_of_two_lt_card O hgt with ⟨x, hx, y, hy, z, hz, hxy, hyz⟩
    have d1 := vanEck_one_gap_ge_three (Nat.add_lt_add_right hxy 1)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have d2 := vanEck_one_gap_ge_three (Nat.add_lt_add_right hyz 1)
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
    have hxi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
    have hzi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1).2
    omega }
  exact ⟨by { omega }, by { omega }⟩
}

/-- Every `v ≤ 5` occurs in `vanEckNthTerm` before index `20` (`m ≥ 20 → a(m) ≤ 5 → a(m+1) ≠ 0`). -/
lemma vanEck_post_births_le_five (m : ℕ) (hm : 20 ≤ m) (hle : vanEckNthTerm m ≤ 5) :
    vanEckNthTerm (m + 1) ≠ 0 := by {
  intro hz
  have hseen : ∃ i < 20, vanEckNthTerm i = vanEckNthTerm m := by {
    set v := vanEckNthTerm m
    interval_cases v
    · exact ⟨0, by { omega }, rfl⟩
    · exact ⟨2, by { omega }, vanEck_eval_via_trie 2 1 (by { omega }) rfl⟩
    · exact ⟨4, by { omega }, vanEck_eval_via_trie 4 2 (by { omega }) rfl⟩
    · exact ⟨19, by { omega }, vanEck_eval_via_trie 19 3 (by { omega }) rfl⟩
    · exact ⟨16, by { omega }, vanEck_eval_via_trie 16 4 (by { omega }) rfl⟩
    · exact ⟨11, by { omega }, vanEck_eval_via_trie 11 5 (by { omega }) rfl⟩ }
  rcases hseen with ⟨i, hi_lt, hi_eq⟩
  exact (isVanEckFrom_zero_iff_first_occ vanEckNthTerm 0 m (vanEckNthTerm_isVanEckFrom 0)
    (Nat.zero_le m)).mp hz i (by { omega }) hi_eq
}

/-- On `vanEckNthTerm`, `2`s at `{4, 7, 13, 22}` force `L ≤ 6` for any `2`-free `[A, A + L + 1]`
with `A < 20`, yielding `3 * L ≤ ∑ a(m+1) + 12` and `11 * #{≤ 1} ≤ 4 * L + 34`. -/
lemma vanEck_prefix_lt_twenty_gap_and_01 (A L : ℕ) (hA20 : A < 20)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) :
    L ≤ 6 ∧ 3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) + 12 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) ≤ 1)).card ≤
        4 * L + 34 := by {
  have h16 : vanEckNthTerm 16 = 4 := vanEck_eval_via_trie 16 4 (by { omega }) rfl
  have h18 : vanEckNthTerm 18 = 5 := vanEck_eval_via_trie 18 5 (by { omega }) rfl
  have hn4 : ¬ (A ≤ 4 ∧ 4 ≤ A + L + 1) :=
    fun h => hno2 4 h.1 h.2 (vanEck_eval_via_trie 4 2 (by { omega }) rfl)
  have hn7 : ¬ (A ≤ 7 ∧ 7 ≤ A + L + 1) :=
    fun h => hno2 7 h.1 h.2 (vanEck_eval_via_trie 7 2 (by { omega }) rfl)
  have hn13 : ¬ (A ≤ 13 ∧ 13 ≤ A + L + 1) :=
    fun h => hno2 13 h.1 h.2 (vanEck_eval_via_trie 13 2 (by { omega }) rfl)
  have hn22 : ¬ (A ≤ 22 ∧ 22 ≤ A + L + 1) :=
    fun h => hno2 22 h.1 h.2 (vanEck_eval_via_trie 22 2 (by { omega }) rfl)
  refine ⟨by { omega }, ?_⟩
  by_cases h5L : 5 ≤ L
  · have hm15 : 15 ∈ Finset.Ico A (A + L) := Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
    have hm17 : 17 ∈ Finset.Ico A (A + L) := Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
    have hsub_sum := Finset.sum_le_sum_of_subset (f := fun m => vanEckNthTerm (m + 1))
      (s := ({15, 17} : Finset ℕ)) (fun x hx => by {
        rcases Finset.mem_insert.mp hx with rfl | hx17
        · exact hm15
        · exact (Finset.mem_singleton.mp hx17) ▸ hm17 })
    rw [Finset.sum_pair (by { decide })] at hsub_sum
    dsimp only at hsub_sum
    rw [h16, h18] at hsub_sum
    have hce := Finset.card_le_card (s := (Finset.Ico A (A + L)).filter
      (fun m => vanEckNthTerm (m + 1) ≤ 1)) (t := (Finset.Ico A (A + L)).erase 15) (fun x hx =>
        Finset.mem_erase.mpr ⟨fun hx15 => by {
          have hf := (Finset.mem_filter.mp hx).2
          rw [hx15, h16] at hf
          omega }, (Finset.mem_filter.mp hx).1⟩)
    rw [Finset.card_erase_of_mem hm15, Nat.card_Ico, Nat.add_sub_cancel_left] at hce
    exact ⟨by { omega }, by { omega }⟩
  · have hc_all := Finset.card_le_card
      (Finset.filter_subset (fun m => vanEckNthTerm (m + 1) ≤ 1) (Finset.Ico A (A + L)))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc_all
    exact ⟨by { omega }, by { omega }⟩
}

/-- **Complete Removal of `66 ≤ A` on `vanEckNthTerm` (`∀ A L : ℕ`)**:
all 8 `H = 5` bounds hold with exact uninflated constants across EVERY `2`-free window `[A, A+L+1]`
of `vanEckNthTerm` (`0 ≤ A`), with NO `66 ≤ A` or `¬ InfiniteTwos` hypothesis. -/
theorem vanEck_two_free_window_all8_unconditional (A L : ℕ)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) :
    8 * L ≤ 27 * ((Finset.Ico A (A + L)).filter
        (fun m => vanEckNthTerm (m + 1) = 0 ∨ 5 < vanEckNthTerm (m + 1))).card + 139 ∧
      6 * L ≤ 23 * ((Finset.Ico A (A + L)).filter (fun m => 5 < vanEckNthTerm (m + 1))).card +
        102 ∧
      3 * L ≤ (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) + 12 ∧
      161 * L ≤ 11 * (∑ m ∈ Finset.Ico A (A + L),
        vanEckNthTerm (m + 1) * vanEckNthTerm (m + 1)) + 1031 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) ≤ 1)).card ≤
        4 * L + 34 ∧
      7 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤
        2 * L + 12 ∧
      11 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 1)).card ≤
        3 * L + 12 ∧
      ((∀ t < L, 1 ≤ vanEckNthTerm (A + t + 1) ∧ vanEckNthTerm (A + t + 1) ≤ 5) → L ≤ 11) := by {
  by_cases hA20 : A < 20
  · rcases vanEck_prefix_lt_twenty_gap_and_01 A L hA20 hno2 with ⟨hL6, hgap, h01⟩
    rcases vanEck_short_window_zero_one_caps A L hL6 with ⟨hc0, hc1⟩
    exact ⟨by { omega }, by { omega }, hgap, by { omega }, h01, hc0, hc1, fun _ => by { omega }⟩
  · have hp : ∀ t < L, vanEckNthTerm (A + t) ≤ 5 → vanEckNthTerm (A + t + 1) ≠ 0 :=
      fun t _ hle => vanEck_post_births_le_five (A + t) (by { omega }) hle
    have h11 : ∀ j, A ≤ j → j < A + L → ¬ (vanEckNthTerm j = 1 ∧ vanEckNthTerm (j + 1) = 1) :=
      fun j _ _ => vanEck_no_consecutive_ones j
    have h5 := verified_horizon_all8_bounds vanEckNthTerm 0 5 12 A L spec_H5 mtree_H5 initIds_H5
      (by { omega }) (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) cert_H5_all8_ok hno2 h11 hp
    have hm := horizon_H5_moment_and_density_bounds vanEckNthTerm 0 A L
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 h11 hp
    dsimp only [spec_H5] at h5
    exact ⟨by { omega }, by { omega }, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2,
      h5.2.2.2.2.2.2.2⟩
}

/-- **Cutoff-Free Global `vanEckNthTerm` Return-Forest Squeeze**: eliminates `max N_0 66` from
`Road09.vanEck_no_twos_forest_H5_squeeze`, starting directly at `N_0 + 1` for EVERY `N_0 : ℕ`. -/
theorem vanEck_no_twos_forest_H5_squeeze_all_N0 (N_0 N : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (hN : N_0 + 1 ≤ N) :
    3 * (N - (N_0 + 1)) ≤ (posZeroIndices N).card * (N - (posZeroIndices N).card) + 12 := by {
  have hmean := (vanEck_two_free_window_all8_unconditional (N_0 + 1) (N - (N_0 + 1))
    (fun j hj1 _ => h_no_twos j (by { omega }))).2.2.1
  have hsub := sum_ico_succ_le_sum_icc (N_0 + 1) (N - (N_0 + 1)) vanEckNthTerm
  rw [(by { omega } : N_0 + 1 + (N - (N_0 + 1)) = N)] at hmean hsub
  have hup := sum_vanEck_le_zeros_mul_complement N
  omega
}

end R09Sub01
