/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 06.02: Deep Anatomy of Exceptional `(1, X, 0)` Motifs & Finite Small-`X` Depletion.
-/
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road02_SwapEchoDynamics

namespace R06Sub02

/-! ## Section 1: Deep 7-Term Neighborhood Anatomy of Exceptional `(1, X, 0)` Motifs -/

/-- Pre-`1` stutter and self-resonance down to `q = A + 1` in `PostCutTwoFree`: `g q = 1` forces
`g (q - 2) = g (q - 1) ≥ 3` and `IsSelfResonantAt g (q - 1)`. -/
lemma postCut_eq_one_prev_stutter {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq : A + 1 ≤ q) (hone : g q = 1) :
    g (q - 2) = g (q - 1) ∧ 3 ≤ g (q - 2) ∧ 3 ≤ g (q - 1) ∧ IsSelfResonantAt g (q - 1) := by {
  have h_cut := hT.cut_le
  have hone' : g (q - 1 + 1) = 1 := (by { omega } : q - 1 + 1 = q).symm ▸ hone
  have h_stut : g (q - 2) = g (q - 1) := (by { omega } : q - 1 - 1 = q - 2) ▸
    (isVanEckFrom_succ_eq_one_iff g M_0 (q - 1) hT.rec_from (by { omega }) (by { omega })).mp hone'
  have hne0 : g (q - 1) ≠ 0 := fun hz1 => by {
    rcases hT.zero_seen with ⟨z_0, hz0_lt, hz0⟩
    have hz2 : g (q - 2) = 0 := h_stut.trans hz1
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 (q - 2) hT.rec_from (by { omega })).mpr
      ⟨z_0, by { omega }, hz0.trans hz2.symm⟩
    rw [(by { omega } : q - 2 + 1 = q - 1), hz1] at hpos
    omega }
  have hne1 : g (q - 1) ≠ 1 := fun h1 => hT.no_one_stutter (q - 1) (by { omega }) ⟨h1, hone'⟩
  have hne2 : g (q - 1) ≠ 2 := hT.no_two (q - 1) (by { omega })
  exact ⟨h_stut, by { omega }, by { omega }, isVanEckFrom_selfResonant_of_succ_eq_one g M_0 (q - 1)
    hT.rec_from (by { omega }) hone' (by { omega })⟩
}

/-- Post-zero anatomy after `(1, X, 0)` (`A + 1 ≤ q`): `5 ≤ g (q + 3)` with `g (q + 3) ≠ X`, and
`4 ≤ g (q + 4)` with `g (q + 4) ≠ 5` and `g (q + 4) = 4 ↔ g (q - 1) = g (q + 3)`. -/
lemma postCut_one_zero_post_steps_anatomy {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq : A + 1 ≤ q) (hone : g q = 1) (hz : g (q + 2) = 0) :
    5 ≤ g (q + 3) ∧ g (q + 3) ≠ g (q + 1) ∧ 4 ≤ g (q + 4) ∧ g (q + 4) ≠ 5 ∧
      (g (q + 4) = 4 ↔ g (q - 1) = g (q + 3)) := by {
  have h_cut := hT.cut_le
  have hpre := postCut_eq_one_prev_stutter hT hq hone
  have hclr := postCut_zero_two_step_clearance hT (by { omega } : A ≤ q + 2) hz
  have hs3 : (q + 2) + 1 = q + 3 := by { omega }
  have hs4 : (q + 2) + 2 = q + 4 := by { omega }
  rw [hs3, hs4] at hclr
  have hl3 := isVanEckFrom_pos_link g M_0 (q + 2) hT.rec_from (by { omega })
    (lt_of_lt_of_le (by { omega } : 0 < 3) (hs3.symm ▸ hclr.1))
  rw [hs3, hz] at hl3
  have hZ5 : 5 ≤ g (q + 3) := by {
    by_contra hlt5
    rcases (by { omega } : g (q + 3) = 3 ∨ g (q + 3) = 4) with h3 | h4
    · have heq := (congrArg g (by { omega } : q - 1 = q + 2 - g (q + 3))).trans hl3.2.1
      omega
    · have heq := (congrArg g (by { omega } : q - 2 = q + 2 - g (q + 3))).trans hl3.2.1
      omega }
  have hZ_ne_X : g (q + 3) ≠ g (q + 1) := fun heq =>
    postCut_no_step_two_repeat hT (i := q + 1) (by { omega }) heq.symm
  have hs34 : (q + 3) + 1 = q + 4 := by { omega }
  have hl4 := isVanEckFrom_pos_link g M_0 (q + 3) hT.rec_from (by { omega })
    (lt_of_lt_of_le (by { omega } : 0 < 3) (hs34.symm ▸ hclr.2))
  rw [hs34] at hl4
  have hW_ne3 : g (q + 4) ≠ 3 := fun hw3 => by {
    have heq := (congrArg g (by { omega } : q = q + 3 - g (q + 4))).trans hl4.2.1
    omega }
  have hW_ne5 : g (q + 4) ≠ 5 := fun hw5 => by {
    have heq := (congrArg g (by { omega } : q - 2 = q + 3 - g (q + 4))).trans hl4.2.1
    exact hl4.2.2 (q - 1) (by { omega }) (by { omega }) (hpre.1.symm.trans heq) }
  refine ⟨hZ5, hZ_ne_X, by { omega }, hW_ne5, ⟨fun hw4 => ?_, fun hyz => ?_⟩⟩
  · exact (congrArg g (by { omega } : q - 1 = q + 3 - g (q + 4))).trans hl4.2.1
  · have hc := isVanEckFrom_consec_gap_at g M_0 (q - 1) (q + 3) (q + 4) hT.rec_from
      (by { omega }) (by { omega }) (by { omega }) hyz (fun k hk1 hk2 => by {
        rcases (by { omega } : k = q ∨ k = q + 1 ∨ k = q + 2) with rfl | rfl | rfl
        · omega
        · exact hZ_ne_X.symm
        · omega })
    omega
}

/-- **Deep Anatomy of Exceptional `(1, X, 0)` Motifs** (`q ≥ A + 1`): `g(q-2) = g(q-1) ≥ 3`,
`X = g(q+1) ≥ 3` brand-new, `g(q+3) ≥ 5` (`≥ 3`, `≠ X`), and `g(q+4) ≥ 4` (`≥ 3`, `≠ 5`). -/
theorem postCut_one_zero_motif_anatomy {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq : A + 1 ≤ q) (hone : g q = 1) (hz : g (q + 2) = 0) :
    g (q - 2) = g (q - 1) ∧ 3 ≤ g (q - 2) ∧ 3 ≤ g (q - 1) ∧ IsSelfResonantAt g (q - 1) ∧
      3 ≤ g (q + 1) ∧ (∀ j < q + 1, g j ≠ g (q + 1)) ∧ g (q + 1) ≤ q ∧ g (q - g (q + 1)) = 1 ∧
      3 ≤ g (q + 3) ∧ 5 ≤ g (q + 3) ∧ g (q + 3) ≠ g (q + 1) ∧
      3 ≤ g (q + 4) ∧ 4 ≤ g (q + 4) ∧ g (q + 4) ≠ 5 ∧
      (g (q + 4) = 4 ↔ g (q - 1) = g (q + 3)) := by {
  have h_cut := hT.cut_le
  have hpre := postCut_eq_one_prev_stutter hT hq hone
  have hmid := postCut_one_zero_mid_new_and_ge_three hT (by { omega }) hone hz
  have hpost := postCut_one_zero_post_steps_anatomy hT hq hone hz
  have hl1 := isVanEckFrom_pos_link g M_0 q hT.rec_from (by { omega }) (by { omega })
  rw [hone] at hl1
  exact ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2, hmid.1, hmid.2, hl1.1, hl1.2.1,
    by { omega }, hpost.1, hpost.2.1, by { omega }, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2⟩
}

/-- **3-Rung Stutter Coupling on `(1, X, 0)`**: for `M_0 + 4 + 2 * Y ≤ q` (`Y = g (q - 1)`),
`X = g(q+1)` avoids `{Y, Y + 1, Y + 2, Y + 3, 2 * Y + 1, 2 * Y + 3}` (`Y = 3 → 8 ≤ X ∧ X ≠ 9`). -/
theorem postCut_one_zero_mid_stutter_obstructions {g : ℕ → ℕ} {M_0 A q : ℕ}
    (hT : PostCutTwoFree g M_0 A) (hq : A + 1 ≤ q) (h_deep : M_0 + 4 + 2 * g (q - 1) ≤ q)
    (hone : g q = 1) (hz : g (q + 2) = 0) :
    let Y := g (q - 1)
    g (q + 1) ≠ Y ∧ g (q + 1) ≠ Y + 1 ∧ g (q + 1) ≠ Y + 2 ∧ g (q + 1) ≠ Y + 3 ∧
      g (q + 1) ≠ 2 * Y + 1 ∧ g (q + 1) ≠ 2 * Y + 3 ∧
      (Y = 3 → 8 ≤ g (q + 1) ∧ g (q + 1) ≠ 9) := by {
  have hpre := postCut_eq_one_prev_stutter hT hq hone
  have hmid := (postCut_one_zero_mid_new_and_ge_three hT (by { omega }) hone hz).1
  have hm := isVanEckFrom_stutter_next_forbidden_master g M_0 (q - 2) hT.rec_from
    (by { omega }) (by { omega }) ((by { omega } : q - 2 + 1 = q - 1).symm ▸ hpre.1)
  rw [(by { omega } : q - 2 + 3 = q + 1), hpre.1] at hm
  exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2, fun hy3 => ⟨by { omega }, by { omega }⟩⟩
}

/-! ## Section 2: Global Injectivity & Finite Small-`X` Depletion Across `[a + 1, ∞)` -/

/-- **Global Infinite-Tail Injectivity of `q ↦ g (q + 1)`** across `(1, X, 0)` motifs (`q ≥ A`). -/
theorem postCut_one_zero_mid_injOn {g : ℕ → ℕ} {M_0 A : ℕ} (hT : PostCutTwoFree g M_0 A) :
    Set.InjOn (fun q => g (q + 1)) {q : ℕ | A ≤ q ∧ g q = 1 ∧ g (q + 2) = 0} := by {
  intro q_1 h1 q_2 h2 heq
  change g (q_1 + 1) = g (q_2 + 1) at heq
  rcases lt_trichotomy q_1 q_2 with hlt | rfl | hgt
  · have hn := (postCut_one_zero_mid_new_and_ge_three hT h2.1 h2.2.1 h2.2.2).2
    exact absurd heq (hn (q_1 + 1) (by { omega }))
  · rfl
  · have hn := (postCut_one_zero_mid_new_and_ge_three hT h1.1 h1.2.1 h1.2.2).2
    exact absurd heq.symm (hn (q_2 + 1) (by { omega }))
}

/-- **General Unseen-Palette Depletion on `[a + 1, ∞)`** for any `P : Finset ℕ` (`A ≤ a`). -/
theorem postCut_one_zero_palette_depletion {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a : ℕ) (ha : A ≤ a) (P : Finset ℕ) :
    let U := (P.filter (fun v => 3 ≤ v)) \ (Finset.range (a + 2)).image g
    let M : Set ℕ := {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ P}
    M.Finite ∧ M.ncard ≤ U.card ∧ ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ M → S.card ≤ U.card := by {
  dsimp only
  let U := (P.filter (fun v => 3 ≤ v)) \ (Finset.range (a + 2)).image g
  let M : Set ℕ := {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ P}
  have h_maps : Set.MapsTo (fun q => g (q + 1)) M (U : Set ℕ) := fun q hq => by {
    have hqM : a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ P := hq
    have hnew := postCut_one_zero_mid_new_and_ge_three hT (by { omega }) hqM.2.1 hqM.2.2.1
    refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hqM.2.2.2, hnew.1⟩, fun himg => ?_⟩)
    rcases Finset.mem_image.mp himg with ⟨j, hj, hj_eq⟩
    exact hnew.2 j (lt_of_lt_of_le (Finset.mem_range.mp hj) (by { omega })) hj_eq }
  have h_inj : Set.InjOn (fun q => g (q + 1)) M :=
    (postCut_one_zero_mid_injOn hT).mono (fun q hq => by {
      have hqM : a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ P := hq
      exact (⟨by { omega }, hqM.2.1, hqM.2.2.1⟩ : A ≤ q ∧ g q = 1 ∧ g (q + 2) = 0) })
  refine ⟨Set.Finite.of_injOn h_maps h_inj (Finset.finite_toSet U),
    (Set.ncard_le_ncard_of_injOn _ h_maps h_inj (Finset.finite_toSet U)).trans_eq
      (Set.ncard_coe_finset U), fun S hS => ?_⟩
  rw [← Finset.card_image_of_injOn (h_inj.mono hS)]
  exact Finset.card_le_card (fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    exact h_maps (hS hq) })
}

/-- **Global `K - 2` Small-`X` Depletion Across ALL of `[a + 1, ∞)`** (`A ≤ a`): at most `K - 2`
indices `q ≥ a + 1` EVER satisfy `g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ≤ K`. -/
theorem postCut_one_zero_le_depletion {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a K : ℕ) (ha : A ≤ a) :
    let M : Set ℕ := {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ≤ K}
    M.Finite ∧ M.ncard ≤ K - 2 ∧
      (∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ M → S.card ≤ K - 2) ∧
      (∀ L : ℕ, ((Finset.Icc (a + 1) (a + L)).filter
        (fun q => g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ≤ K)).card ≤ K - 2) ∧
      (∀ L : ℕ, ((oneZeroPairs g a L).filter (fun q => g (q + 1) ≤ K)).card ≤ K - 2) := by {
  dsimp only
  let P := Finset.range (K + 1)
  have h_pal := postCut_one_zero_palette_depletion hT a ha P
  dsimp only at h_pal
  have hM_eq : {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ≤ K} =
      {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ P} := by {
    ext q
    simp only [P, Set.mem_setOf_eq, Finset.mem_range]
    omega }
  have h_sub : (P.filter (fun v => 3 ≤ v)) \ (Finset.range (a + 2)).image g ⊆ Finset.Icc 3 K :=
    fun v hv => by {
      have hvf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1
      have hvr := Finset.mem_range.mp hvf.1
      exact Finset.mem_Icc.mpr ⟨hvf.2, by { omega }⟩ }
  have hU_le : ((P.filter (fun v => 3 ≤ v)) \ (Finset.range (a + 2)).image g).card ≤ K - 2 := by {
    have hc := Finset.card_le_card h_sub
    simp only [Nat.card_Icc] at hc
    omega }
  rw [← hM_eq] at h_pal
  refine ⟨h_pal.1, h_pal.2.1.trans hU_le, fun S hS => (h_pal.2.2 S hS).trans hU_le,
    fun L => (h_pal.2.2 _ (fun q hq => ?_)).trans hU_le,
    fun L => (h_pal.2.2 _ (fun q hq => ?_)).trans hU_le⟩
  · have hqf := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hqf.1).1, hqf.2.1, hqf.2.2.1, hqf.2.2.2⟩
  · have hqf := Finset.mem_filter.mp hq
    have hoz := Finset.mem_filter.mp hqf.1
    exact ⟨(Finset.mem_Icc.mp hoz.1).1, hoz.2.2.1, hoz.2.2.2, hqf.2⟩
}

/-- **`{3, 4, 5}` Small-`X` Depletion (`≤ 3` in Entire Tail) & Eventual Threshold** (`A ≤ a`). -/
theorem postCut_one_zero_three_four_five_at_most_three {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a : ℕ) (ha : A ≤ a) :
    let M345 : Set ℕ :=
      {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ ({3, 4, 5} : Finset ℕ)}
    M345.Finite ∧ M345.ncard ≤ 3 ∧
      (∀ L : ℕ, ((oneZeroPairs g a L).filter (fun q => g (q + 1) ≤ 5)).card ≤ 3) ∧
      (∀ K : ℕ, ∃ B ≥ a + 1, ∀ q ≥ B, g q = 1 → g (q + 2) = 0 → K < g (q + 1)) := by {
  dsimp only
  have hd5 := postCut_one_zero_le_depletion hT a 5 ha
  dsimp only at hd5
  have h_eq : {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ∈ ({3, 4, 5} : Finset ℕ)} =
      {q : ℕ | a + 1 ≤ q ∧ g q = 1 ∧ g (q + 2) = 0 ∧ g (q + 1) ≤ 5} := by {
    ext q
    simp only [Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hq1, ho, hz, hmem⟩ => ⟨hq1, ho, hz, by { omega }⟩, fun ⟨hq1, ho, hz, hle5⟩ => ?_⟩
    have h3 := (postCut_one_zero_mid_new_and_ge_three hT (by { omega }) ho hz).1
    exact ⟨hq1, ho, hz, by { omega }⟩ }
  rw [h_eq]
  refine ⟨hd5.1, hd5.2.1, hd5.2.2.2.2, fun K => ?_⟩
  have hdK := postCut_one_zero_le_depletion hT a K ha
  let F := hdK.1.toFinset
  refine ⟨max (a + 1) (F.sup id + 1), le_max_left _ _, fun q hqB ho hz => ?_⟩
  by_contra hleK
  have hqF : q ∈ F := (Set.Finite.mem_toFinset hdK.1).mpr
    ⟨le_trans (le_max_left _ _) hqB, ho, hz, by { omega }⟩
  have hq_sup : q ≤ F.sup id := Finset.le_sup (f := id) hqF
  have hB_sup : F.sup id + 1 ≤ q := le_trans (le_max_right _ _) hqB
  omega
}

/-- **Concrete `vanEckNthTerm` Specialization (`X ≥ 7`, `ncard ≤ K - 6`)** (`a ≥ max N_0 3 + 1`):
every `(1, X, 0)` motif at `q ≥ a + 1` has `7 ≤ X`, and at most `K - 6` satisfy `X ≤ K`. -/
theorem no_twos_vanEck_one_zero_depletion_and_ge_seven (N_0 a K : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) (ha : max N_0 3 + 1 ≤ a) :
    let M : Set ℕ := {q : ℕ | a + 1 ≤ q ∧ vanEckNthTerm q = 1 ∧
      vanEckNthTerm (q + 2) = 0 ∧ vanEckNthTerm (q + 1) ≤ K}
    (∀ q ≥ a + 1, vanEckNthTerm q = 1 → vanEckNthTerm (q + 2) = 0 →
      vanEckNthTerm (q - 2) = vanEckNthTerm (q - 1) ∧ 3 ≤ vanEckNthTerm (q - 1) ∧
      7 ≤ vanEckNthTerm (q + 1) ∧ 5 ≤ vanEckNthTerm (q + 3) ∧
      vanEckNthTerm (q + 3) ≠ vanEckNthTerm (q + 1) ∧ 4 ≤ vanEckNthTerm (q + 4)) ∧
    M.Finite ∧ M.ncard ≤ K - 6 := by {
  dsimp only
  have hT := vanEck_postCutTwoFree N_0 h_no_twos
  have ha22 : 22 ≤ N_0 := by_contra (fun hlt => h_no_twos 22 (by { omega }) rfl)
  have hv : vanEckNthTerm 9 = 6 ∧ vanEckNthTerm 11 = 5 ∧ vanEckNthTerm 16 = 4 ∧
      vanEckNthTerm 19 = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have h_anat : ∀ q ≥ a + 1, vanEckNthTerm q = 1 → vanEckNthTerm (q + 2) = 0 →
      vanEckNthTerm (q - 2) = vanEckNthTerm (q - 1) ∧ 3 ≤ vanEckNthTerm (q - 1) ∧
      7 ≤ vanEckNthTerm (q + 1) ∧ 5 ≤ vanEckNthTerm (q + 3) ∧
      vanEckNthTerm (q + 3) ≠ vanEckNthTerm (q + 1) ∧ 4 ≤ vanEckNthTerm (q + 4) :=
    fun q hqa ho hz => by {
      have han := postCut_one_zero_motif_anatomy hT (by { omega }) ho hz
      have hn3 := han.2.2.2.2.2.1 19 (by { omega })
      have hn4 := han.2.2.2.2.2.1 16 (by { omega })
      have hn5 := han.2.2.2.2.2.1 11 (by { omega })
      have hn6 := han.2.2.2.2.2.1 9 (by { omega })
      exact ⟨han.1, han.2.2.1, by { omega }, han.2.2.2.2.2.2.2.2.2.1,
        han.2.2.2.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
  let M : Set ℕ := {q : ℕ | a + 1 ≤ q ∧ vanEckNthTerm q = 1 ∧
    vanEckNthTerm (q + 2) = 0 ∧ vanEckNthTerm (q + 1) ≤ K}
  have h_maps : Set.MapsTo (fun q => vanEckNthTerm (q + 1)) M (Finset.Icc 7 K : Set ℕ) :=
    fun q hq => Finset.mem_coe.mpr
      (Finset.mem_Icc.mpr ⟨(h_anat q hq.1 hq.2.1 hq.2.2.1).2.2.1, hq.2.2.2⟩)
  have h_inj : Set.InjOn (fun q => vanEckNthTerm (q + 1)) M := (postCut_one_zero_mid_injOn hT).mono
    (fun q hq => by {
      have hqM : a + 1 ≤ q ∧ vanEckNthTerm q = 1 ∧ vanEckNthTerm (q + 2) = 0 ∧
        vanEckNthTerm (q + 1) ≤ K := hq
      exact (⟨by { omega }, hqM.2.1, hqM.2.2.1⟩ :
        max N_0 3 + 1 ≤ q ∧ vanEckNthTerm q = 1 ∧ vanEckNthTerm (q + 2) = 0) })
  have hc_le : (Finset.Icc 7 K).card ≤ K - 6 := by {
    simp only [Nat.card_Icc]
    omega }
  exact ⟨h_anat, Set.Finite.of_injOn h_maps h_inj (Finset.finite_toSet _),
    ((Set.ncard_le_ncard_of_injOn _ h_maps h_inj (Finset.finite_toSet _)).trans_eq
      (Set.ncard_coe_finset _)).trans hc_le⟩
}

end R06Sub02
