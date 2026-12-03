/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 08.06: Inhomogeneous Per-Symbol Cooldown Packing & Harmonic Dormancy Bounds.
-/
import Roads.Road08_DormancyAndGrowthJump
import Roads.Road06_OnesZerosTwosTriad

namespace R08Sub06

/-- Occurrence indices `Occ_v` of symbol `v` inside the post-cut window `[A, N)`. -/
def occWindow (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ := (Finset.Ico A N).filter (fun m => g m = v)

/-! ## Section 1: Per-Symbol Dormancy Interval Disjointness & Window Sum -/

/-- Same-symbol occurrences `m₁ < m₂` (`M_0 ≤ m₂`) have disjoint dormancy intervals. -/
lemma isVanEckFrom_same_symbol_dormancy_disjoint (g : ℕ → ℕ) (M_0 m₁ m₂ : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm₂ : M_0 ≤ m₂) (hlt : m₁ < m₂) (hsame : g m₁ = g m₂) :
    0 < g (m₂ + 1) ∧ g (m₂ + 1) ≤ m₂ ∧ m₁ ≤ m₂ - g (m₂ + 1) ∧
      Disjoint (Finset.Ico (m₁ - g (m₁ + 1)) m₁) (Finset.Ico (m₂ - g (m₂ + 1)) m₂) := by {
  have hpos := (isVanEckFrom_pos_iff_seen g M_0 m₂ h_rec hm₂).mpr ⟨m₁, hlt, hsame⟩
  have hl := isVanEckFrom_pos_link g M_0 m₂ h_rec hm₂ hpos
  have hle : m₁ ≤ m₂ - g (m₂ + 1) := by_contra (fun hgt => hl.2.2 m₁ (by { omega }) hlt hsame)
  refine ⟨hpos, hl.1, hle, Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)⟩
  have h1 := Finset.mem_Ico.mp hx1
  have h2 := Finset.mem_Ico.mp hx2
  omega
}

/-- Non-minimal dormancy intervals in `S ⊆ Occ_v` are disjoint and sum to `≤ N - 1 - A`. -/
theorem isVanEckFrom_per_symbol_dormancy_sum_le (g : ℕ → ℕ) (M_0 A N v : ℕ) (S : Finset ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hne : S.Nonempty)
    (hS : ∀ m ∈ S, A ≤ m ∧ m < N ∧ g m = v) :
    ((S.erase (S.min' hne) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun m => Finset.Ico (m - g (m + 1)) m) ∧
      (∑ m ∈ S.erase (S.min' hne), g (m + 1)) ≤ S.max' hne - S.min' hne ∧
      (∑ m ∈ S.erase (S.min' hne), g (m + 1)) ≤ N - 1 - A := by {
  rcases hS (S.min' hne) (Finset.min'_mem S hne) with ⟨hm0_a, _, hm0_v⟩
  rcases hS (S.max' hne) (Finset.max'_mem S hne) with ⟨_, hm1_n, _⟩
  have hpw : ((S.erase (S.min' hne) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => Finset.Ico (m - g (m + 1)) m) := fun x hx y hy hxy => by {
    rcases hS x (Finset.mem_of_mem_erase hx) with ⟨hxa, _, hxv⟩
    rcases hS y (Finset.mem_of_mem_erase hy) with ⟨hya, _, hyv⟩
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact (isVanEckFrom_same_symbol_dormancy_disjoint g M_0 x y h_rec (by { omega }) hlt
        (hxv.trans hyv.symm)).2.2.2
    · exact absurd rfl hxy
    · exact (isVanEckFrom_same_symbol_dormancy_disjoint g M_0 y x h_rec (by { omega }) hgt
        (hyv.trans hxv.symm)).2.2.2.symm }
  have hsub : (S.erase (S.min' hne)).biUnion (fun m => Finset.Ico (m - g (m + 1)) m) ⊆
      Finset.Ico (S.min' hne) (S.max' hne) := fun x hx => by {
    rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxI⟩
    have hms := Finset.mem_of_mem_erase hm
    rcases hS m hms with ⟨hma, _, hmv⟩
    have hlt := lt_of_le_of_ne (Finset.min'_le S m hms) (Finset.ne_of_mem_erase hm).symm
    have hle1 := Finset.le_max' S m hms
    have hd := isVanEckFrom_same_symbol_dormancy_disjoint g M_0 (S.min' hne) m h_rec
      (by { omega }) hlt (hm0_v.trans hmv.symm)
    have hxi := Finset.mem_Ico.mp hxI
    exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩ }
  have hc := Finset.card_le_card hsub
  have hsum : (∑ m ∈ S.erase (S.min' hne), (Finset.Ico (m - g (m + 1)) m).card) =
      ∑ m ∈ S.erase (S.min' hne), g (m + 1) := Finset.sum_congr rfl (fun m hm => by {
    have hms := Finset.mem_of_mem_erase hm
    rcases hS m hms with ⟨hma, _, hmv⟩
    have hlt := lt_of_le_of_ne (Finset.min'_le S m hms) (Finset.ne_of_mem_erase hm).symm
    have hd := isVanEckFrom_same_symbol_dormancy_disjoint g M_0 (S.min' hne) m h_rec
      (by { omega }) hlt (hm0_v.trans hmv.symm)
    rw [Nat.card_Ico]
    omega })
  rw [Finset.card_biUnion hpw, Nat.card_Ico, hsum] at hc
  exact ⟨hpw, hc, by { omega }⟩
}

/-! ## Section 2: Inhomogeneous Per-Symbol Cooldown Packing & Palette Bounds -/

/-- Inhomogeneous per-symbol and finite-palette cooldown bounds on `[A, N)`. -/
theorem isVanEckFrom_inhomogeneous_palette_cooldown_bound (g : ℕ → ℕ) (M_0 A N : ℕ)
    (P : Finset ℕ) (G : ℕ → ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hG : ∀ v ∈ P, ∀ m ∈ occWindow g A N v, G v ≤ g (m + 1)) :
    (∀ v ∈ P, ((occWindow g A N v).card - 1) * G v ≤ N - 1 - A ∧
      ((occWindow g A N v).card - 1) * G v ≤ N - A) ∧
    (∑ v ∈ P, ((occWindow g A N v).card - 1) * G v) ≤ P.card * (N - 1 - A) ∧
    (∑ v ∈ P, ((occWindow g A N v).card - 1) * G v) ≤ P.card * (N - A) ∧
    (∑ v ∈ P, (occWindow g A N v).card * G v) ≤ P.card * (N - A) + ∑ v ∈ P, G v := by {
  have hper : ∀ v ∈ P, ((occWindow g A N v).card - 1) * G v ≤ N - 1 - A ∧
      ((occWindow g A N v).card - 1) * G v ≤ N - A := fun v hv => by {
    by_cases hne : (occWindow g A N v).Nonempty
    · have ht := (isVanEckFrom_per_symbol_dormancy_sum_le g M_0 A N v (occWindow g A N v) h_rec hA
        hne (fun m hm => ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1,
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩)).2.2
      have hlow : ((occWindow g A N v).card - 1) * G v ≤
          ∑ m ∈ (occWindow g A N v).erase ((occWindow g A N v).min' hne), g (m + 1) := by {
        rw [← Finset.card_erase_of_mem (Finset.min'_mem _ hne), ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun m hm => hG v hv m (Finset.mem_of_mem_erase hm)) }
      exact ⟨le_trans hlow ht, by { omega }⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp }
  have hs1 : (∑ v ∈ P, ((occWindow g A N v).card - 1) * G v) ≤ P.card * (N - 1 - A) := by {
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun v hv => (hper v hv).1) }
  have hs2 := le_trans hs1 (Nat.mul_le_mul_left P.card (by { omega } : N - 1 - A ≤ N - A))
  have hfull : (∑ v ∈ P, (occWindow g A N v).card * G v) ≤
      ∑ v ∈ P, (((occWindow g A N v).card - 1) * G v + G v) := Finset.sum_le_sum (fun v _ => by {
    cases (occWindow g A N v).card with
    | zero => simp
    | succ c => simp [Nat.succ_mul] })
  rw [Finset.sum_add_distrib] at hfull
  exact ⟨hper, hs1, hs2, by { omega }⟩
}

/-- Emission-set generalization of `Road08.isVanEckFrom_palette_window_cooldown_bound`. -/
theorem isVanEckFrom_palette_emission_inhomogeneous_bound (g : ℕ → ℕ) (M_0 A B : ℕ)
    (P J : Finset ℕ) (G : ℕ → ℕ) (h_rec : IsVanEckFrom g M_0)
    (hJ : ∀ z ∈ J, M_0 + 2 ≤ z ∧ A ≤ z ∧ z ≤ B ∧ g (z - 2) ∈ P ∧ G (g (z - 2)) ≤ g (z - 1)) :
    (∑ v ∈ P, ((J.filter (fun z => g (z - 2) = v)).card - 1) * G v) ≤ P.card * (B - A) ∧
      (∑ z ∈ J, G (g (z - 2))) ≤ P.card * (B - A) + ∑ v ∈ P, G v := by {
  have hper : ∀ v ∈ P, ((J.filter (fun z => g (z - 2) = v)).card - 1) * G v ≤ B - A ∧
      (J.filter (fun z => g (z - 2) = v)).card * G v ≤ (B - A) + G v := fun v _ => by {
    cases hg : G v with
    | zero => simp
    | succ H =>
      exact isVanEckFrom_single_gen_window_cooldown_bound g M_0 v H A B _ h_rec (fun z hz => by {
        rcases Finset.mem_filter.mp hz with ⟨hzJ, hzv⟩
        have hp := hJ z hzJ
        have hle := hp.2.2.2.2
        rw [hzv, hg] at hle
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hzv, by { omega }⟩ }) }
  refine ⟨by {
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun v hv => (hper v hv).1) }, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := P)
    (g := fun z => g (z - 2)) (fun z hz => (hJ z hz).2.2.2.1) (fun z => G (g (z - 2)))]
  have hup : (∑ v ∈ P, ∑ z ∈ J.filter (fun z => g (z - 2) = v), G (g (z - 2))) ≤
      ∑ v ∈ P, ((B - A) + G v) := Finset.sum_le_sum (fun v hv => by {
    rw [Finset.sum_congr rfl (fun z hz => congrArg G (Finset.mem_filter.mp hz).2),
      Finset.sum_const, smul_eq_mul]
    exact (hper v hv).2 })
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hup
  exact hup
}

/-! ## Section 3: Harmonic Dormancy Bounds & Sub-Critical Escape -/

/-- Discrete and rational (`ℚ`) harmonic dormancy bounds and sub-critical window escape. -/
theorem isVanEckFrom_harmonic_dormancy_bound (g : ℕ → ℕ) (M_0 A N : ℕ)
    (P : Finset ℕ) (G : ℕ → ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hpos : ∀ v ∈ P, 0 < G v) (hG : ∀ v ∈ P, ∀ m ∈ occWindow g A N v, G v ≤ g (m + 1)) :
    ((Finset.Ico A N).filter (fun m => g m ∈ P)).card ≤ P.card + ∑ v ∈ P, (N - 1 - A) / G v ∧
      (((Finset.Ico A N).filter (fun m => g m ∈ P)).card : ℚ) ≤
        (P.card : ℚ) + ((N - A : ℕ) : ℚ) * ∑ v ∈ P, (1 : ℚ) / (G v : ℚ) ∧
      ((∀ m ∈ Finset.Ico A N, g m ∈ P) →
        ((N - A : ℕ) : ℚ) * (1 - ∑ v ∈ P, (1 : ℚ) / (G v : ℚ)) ≤ (P.card : ℚ)) := by {
  have hper := (isVanEckFrom_inhomogeneous_palette_cooldown_bound g M_0 A N P G h_rec hA hG).1
  have hcard : ((Finset.Ico A N).filter (fun m => g m ∈ P)).card =
      ∑ v ∈ P, (occWindow g A N v).card := by {
    have hbi : (Finset.Ico A N).filter (fun m => g m ∈ P) = P.biUnion (occWindow g A N) := by {
      ext m
      simp only [occWindow, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ => ⟨g m, h2, h1, rfl⟩, fun ⟨v, hv, h1, h2⟩ => ⟨h1, h2.symm ▸ hv⟩⟩ }
    rw [hbi, Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_left.mpr (fun m hmu hmv =>
      huv ((Finset.mem_filter.mp hmu).2.symm.trans (Finset.mem_filter.mp hmv).2)))] }
  have hnat : ((Finset.Ico A N).filter (fun m => g m ∈ P)).card ≤
      P.card + ∑ v ∈ P, (N - 1 - A) / G v := by {
    rw [hcard]
    calc (∑ v ∈ P, (occWindow g A N v).card) ≤ ∑ v ∈ P, (1 + (N - 1 - A) / G v) :=
          Finset.sum_le_sum (fun v hv => by {
            have hd := (Nat.le_div_iff_mul_le (hpos v hv)).mpr (hper v hv).1
            omega })
      _ = P.card + ∑ v ∈ P, (N - 1 - A) / G v := by {
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] } }
  have hrat : (((Finset.Ico A N).filter (fun m => g m ∈ P)).card : ℚ) ≤
      (P.card : ℚ) + ((N - A : ℕ) : ℚ) * ∑ v ∈ P, (1 : ℚ) / (G v : ℚ) := by {
    rw [hcard, Nat.cast_sum, Finset.mul_sum]
    calc (∑ v ∈ P, ((occWindow g A N v).card : ℚ)) ≤
          ∑ v ∈ P, ((1 : ℚ) + ((N - A : ℕ) : ℚ) * ((1 : ℚ) / (G v : ℚ))) :=
          Finset.sum_le_sum (fun v hv => by {
            have hgq : (0 : ℚ) < (G v : ℚ) := Nat.cast_pos.mpr (hpos v hv)
            cases hc : (occWindow g A N v).card with
            | zero => positivity
            | succ c =>
              have h1 := (hper v hv).2
              rw [hc, Nat.add_sub_cancel] at h1
              have hm : (c : ℚ) * (G v : ℚ) ≤ ((N - A : ℕ) : ℚ) := by { exact_mod_cast h1 }
              have hd := (le_div_iff₀ hgq).mpr hm
              rw [← mul_one_div] at hd
              push_cast
              linarith })
      _ = (P.card : ℚ) + ∑ v ∈ P, ((N - A : ℕ) : ℚ) * ((1 : ℚ) / (G v : ℚ)) := by {
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] } }
  refine ⟨hnat, hrat, fun hall => ?_⟩
  rw [Finset.filter_eq_self.mpr hall, Nat.card_Ico] at hrat
  linarith
}

/-! ## Section 4: Explicit Per-Symbol & Palette Caps on `2`-Free Palettes `{0, 1, 3, ..., K}` -/

/-- Stutter predecessor injection `#S₁ ≤ #S_v + 1` on `S.erase min` in `PostCutTwoFree`. -/
lemma postCut_stutter_card_le {g : ℕ → ℕ} {M_0 A a N v : ℕ}
    (hT : PostCutTwoFree g M_0 A) (ha : A ≤ a) (S : Finset ℕ) (hne : S.Nonempty)
    (hS_eq : S = occWindow g a N v) :
    ((S.erase (S.min' hne)).filter (fun m => g (m + 1) = 1)).card ≤
      ((S.erase (S.min' hne)).filter (fun q => g (q + 1) = v)).card + 1 := by {
  have hcut := hT.cut_le
  have hm0_m : S.min' hne ∈ occWindow g a N v := hS_eq ▸ Finset.min'_mem S hne
  have hm0_a := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm0_m).1).1
  have hsub : (((S.erase (S.min' hne)).filter (fun m => g (m + 1) = 1)).erase
      (S.min' hne + 1)).image (fun m => m - 1) ⊆
      (S.erase (S.min' hne)).filter (fun q => g (q + 1) = v) := fun q hq => by {
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    have hm1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)
    have hmS := Finset.mem_of_mem_erase hm1.1
    have hmS_w : m ∈ occWindow g a N v := hS_eq ▸ hmS
    rcases Finset.mem_filter.mp hmS_w with ⟨hmi, hmv⟩
    have hlt := lt_of_le_of_ne (Finset.min'_le S m hmS) (Finset.ne_of_mem_erase hm1.1).symm
    have hne1 := Finset.ne_of_mem_erase hm
    have hst := (isVanEckFrom_succ_eq_one_iff g M_0 m hT.rec_from (by { omega })
      (by { omega })).mp hm1.2
    have hqS : m - 1 ∈ S := hS_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by { omega }, lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_Ico.mp hmi).2⟩, hst.trans hmv⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by { omega }, hqS⟩, ?_⟩
    rw [(by { omega } : m - 1 + 1 = m)]
    exact hmv }
  have hinj : Set.InjOn (fun m => m - 1)
      ((((S.erase (S.min' hne)).filter (fun m => g (m + 1) = 1)).erase (S.min' hne + 1) :
        Finset ℕ) : Set ℕ) := fun x hx y hy hxy => by {
    change x - 1 = y - 1 at hxy
    have hx_er := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    have hy_er := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
    have h1 := lt_of_le_of_ne (Finset.min'_le S x (Finset.mem_of_mem_erase hx_er))
      (Finset.ne_of_mem_erase hx_er).symm
    have h2 := lt_of_le_of_ne (Finset.min'_le S y (Finset.mem_of_mem_erase hy_er))
      (Finset.ne_of_mem_erase hy_er).symm
    omega }
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  by_cases hmem : S.min' hne + 1 ∈ (S.erase (S.min' hne)).filter (fun m => g (m + 1) = 1)
  · have he := Finset.card_erase_of_mem hmem
    have hp := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · rw [Finset.erase_eq_of_notMem hmem] at hc
    omega
}

/-- Parametric self-resonant amortized cap `α * (#Occ_v - 1) ≤ β * (N - 1 - a) + γ` (`3 ≤ v`). -/
lemma postCut_ge_three_parametric_cap {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a N v α β γ : ℕ) (ha : A ≤ a) (hv : 3 ≤ v)
    (h1 : α ≤ β + γ) (hv_eq : α + γ ≤ β * v) (h3 : α ≤ 3 * β) :
    α * ((occWindow g a N v).card - 1) ≤ β * (N - 1 - a) + γ := by {
  by_cases hne : (occWindow g a N v).Nonempty
  · have hcut := hT.cut_le
    have hS : ∀ m ∈ occWindow g a N v, a ≤ m ∧ m < N ∧ g m = v := fun m hm =>
      ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1,
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
    have hm0_v := (hS _ (Finset.min'_mem _ hne)).2.2
    have htel := (isVanEckFrom_per_symbol_dormancy_sum_le g M_0 a N v (occWindow g a N v)
      hT.rec_from (by { omega }) hne hS).2.2
    have hst := postCut_stutter_card_le hT ha (occWindow g a N v) hne rfl
    have hsum := Finset.sum_le_sum
      (s := (occWindow g a N v).erase ((occWindow g a N v).min' hne)) (fun m hm => by {
        have hmS := Finset.mem_of_mem_erase hm
        rcases hS m hmS with ⟨hma, _, hmv⟩
        have hlt := lt_of_le_of_ne (Finset.min'_le _ m hmS) (Finset.ne_of_mem_erase hm).symm
        have hd := isVanEckFrom_same_symbol_dormancy_disjoint g M_0 _ m hT.rec_from
          (by { omega }) hlt (hm0_v.trans hmv.symm)
        have hne2 := hT.no_two (m + 1) (by { omega })
        change α + (if g (m + 1) = v then γ else 0) ≤
          β * g (m + 1) + (if g (m + 1) = 1 then γ else 0)
        by_cases ha1 : g (m + 1) = v
        · rw [if_pos ha1, if_neg (by { omega }), ha1, Nat.add_zero]
          exact hv_eq
        · rw [if_neg ha1, Nat.add_zero]
          by_cases ha2 : g (m + 1) = 1
          · rw [if_pos ha2, ha2, mul_one]
            exact h1
          · rw [if_neg ha2, Nat.add_zero, Nat.mul_comm β _]
            exact le_trans h3 (Nat.mul_le_mul_right β (by { omega })) })
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_filter] at hsum
    rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne), Nat.mul_comm _ α] at hsum
    have hmt := Nat.mul_le_mul_left β htel
    have hms := Nat.mul_le_mul_right γ hst
    rw [Nat.add_mul, Nat.one_mul] at hms
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp
}

/-- Explicit per-symbol and palette frequency caps on `{0, 1, 3, 4, ..., K}` (`2 ≤ K`). -/
theorem postCut_twoFreePalette_frequency_caps {g : ℕ → ℕ} {M_0 A : ℕ}
    (hT : PostCutTwoFree g M_0 A) (a N K : ℕ) (ha : A ≤ a) (hK : 2 ≤ K) :
    ((Finset.Icc 0 K).erase 2).card = K ∧
      (∀ v ≤ 1, 3 * ((occWindow g a N v).card - 1) ≤ N - 1 - a) ∧
      2 * ((occWindow g a N 3).card - 1) ≤ (N - 1 - a) + 1 ∧
      5 * ((occWindow g a N 4).card - 1) ≤ 2 * (N - 1 - a) + 3 ∧
      (∀ v ≥ 5, 3 * ((occWindow g a N v).card - 1) ≤ (N - 1 - a) + 2) ∧
      (∑ v ∈ (Finset.Icc 0 K).erase 2, 2 * ((occWindow g a N v).card - 1)) ≤
        K * ((N - 1 - a) + 1) := by {
  have h01 : ∀ v ≤ 1, 3 * ((occWindow g a N v).card - 1) ≤ N - 1 - a := fun v hv => by {
    have hb := (isVanEckFrom_inhomogeneous_palette_cooldown_bound g M_0 a N {v} (fun _ => 3)
      hT.rec_from (le_trans (Nat.le_of_add_right_le hT.cut_le) ha) (fun u hu m hm => by {
        rcases Finset.mem_singleton.mp hu with rfl
        rcases Finset.mem_filter.mp hm with ⟨hmi, hmv⟩
        have hma := (Finset.mem_Ico.mp hmi).1
        exact hT.small_next_ge_three m (by { omega }) (by { omega }) })).1 v
        (Finset.mem_singleton_self v)
    omega }
  have hge3 : ∀ v ≥ 3, 2 * ((occWindow g a N v).card - 1) ≤ (N - 1 - a) + 1 := fun v hv => by {
    have hp := postCut_ge_three_parametric_cap hT a N v 2 1 1 ha hv
      (by { omega }) (by { omega }) (by { omega })
    omega }
  have h4 := postCut_ge_three_parametric_cap hT a N 4 5 2 3 ha (by { omega })
    (by { omega }) (by { omega }) (by { omega })
  have h5 : ∀ v ≥ 5, 3 * ((occWindow g a N v).card - 1) ≤ (N - 1 - a) + 2 := fun v hv => by {
    have hp := postCut_ge_three_parametric_cap hT a N v 3 1 2 ha (by { omega })
      (by { omega }) (by { omega }) (by { omega })
    omega }
  have hP_card := (twoFreePalette_card K hK).2
  refine ⟨hP_card, h01, hge3 3 le_rfl, h4, h5, ?_⟩
  calc (∑ v ∈ (Finset.Icc 0 K).erase 2, 2 * ((occWindow g a N v).card - 1)) ≤
        ∑ _v ∈ (Finset.Icc 0 K).erase 2, ((N - 1 - a) + 1) := Finset.sum_le_sum (fun v hv => by {
          have hne2 := (Finset.mem_erase.mp hv).1
          by_cases hv1 : v ≤ 1
          · have hb := h01 v hv1
            omega
          · exact hge3 v (by { omega }) })
    _ = K * ((N - 1 - a) + 1) := by { rw [Finset.sum_const, smul_eq_mul, hP_card] }
}

/-- Sub-unit `7 / 8` `{0, 1, 3}` density cap (`L ≤ 8 * #{4 ≤ g m} + 15`) & `vanEckNthTerm` caps. -/
theorem postCut_and_vanEck_twoFree_palette_caps :
    (∀ {g : ℕ → ℕ} {M_0 A : ℕ}, PostCutTwoFree g M_0 A → ∀ a L : ℕ, A ≤ a →
      8 * ((Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => g m ≤ 3)).card ≤ 7 * L + 15 ∧
      L ≤ 8 * ((Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => 4 ≤ g m)).card + 15) ∧
    (∀ (N_0 a N K : ℕ), (∀ m > N_0, vanEckNthTerm m ≠ 2) → max N_0 3 + 1 ≤ a → 2 ≤ K →
      (∀ v ≤ 1, 3 * ((occWindow vanEckNthTerm a N v).card - 1) ≤ N - 1 - a) ∧
      2 * ((occWindow vanEckNthTerm a N 3).card - 1) ≤ (N - 1 - a) + 1 ∧
      5 * ((occWindow vanEckNthTerm a N 4).card - 1) ≤ 2 * (N - 1 - a) + 3 ∧
      (∀ v ≥ 5, 3 * ((occWindow vanEckNthTerm a N v).card - 1) ≤ (N - 1 - a) + 2)) := by {
  refine ⟨fun {g M_0 A} hT a L ha => ?_, fun N_0 a N K hno2 ha hK => ?_⟩
  · have hsm := postCut_small_eight_window_bound hT a L ha
    have heq_sm : (Finset.Icc (a + 1) (a + L)).filter (fun n => g n ≤ 1) =
        (Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => g m ≤ 1) := by {
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, by { omega }⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, by { omega }⟩, h3⟩⟩ }
    rw [heq_sm] at hsm
    have h3 := (postCut_twoFreePalette_frequency_caps hT (a + 1) (a + 1 + L) 3
      (by { omega }) (by { omega })).2.2.1
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => g m ≤ 3)) (p := fun m => g m ≤ 1)
    have hp1 : ((Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => g m ≤ 3)).filter
        (fun m => g m ≤ 1) = (Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => g m ≤ 1) := by {
      rw [Finset.filter_filter]
      exact Finset.filter_congr (fun m _ => ⟨fun h => h.2, fun h => ⟨by { omega }, h⟩⟩) }
    have hp2 : ((Finset.Ico (a + 1) (a + 1 + L)).filter (fun m => g m ≤ 3)).filter
        (fun m => ¬ g m ≤ 1) = occWindow g (a + 1) (a + 1 + L) 3 := by {
      rw [Finset.filter_filter]
      refine Finset.filter_congr (fun m hm =>
        ⟨fun ⟨hle, hgt⟩ => ?_, fun h => ⟨by { omega }, by { omega }⟩⟩)
      have hmi := (Finset.mem_Ico.mp hm).1
      have hne2 := hT.no_two m (by { omega })
      omega }
    rw [hp1, hp2] at hpart
    have htot := Finset.card_filter_add_card_filter_not
      (s := Finset.Ico (a + 1) (a + 1 + L)) (p := fun m => g m ≤ 3)
    rw [Finset.filter_congr (fun m _ => (by { omega } : ¬ g m ≤ 3 ↔ 4 ≤ g m)),
      Nat.card_Ico, Nat.add_sub_cancel_left] at htot
    exact ⟨by { omega }, by { omega }⟩
  · have hcaps := postCut_twoFreePalette_frequency_caps (vanEck_postCutTwoFree N_0 hno2) a N K ha hK
    exact ⟨hcaps.2.1, hcaps.2.2.1, hcaps.2.2.2.1, hcaps.2.2.2.2.1⟩
}

end R08Sub06
