/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 05.10 — `2 mod 4`-Free (`g m % 4 ≠ 2`) Four-Track Sub-Lattice Structure.
Proves `4 ∣ g m` for even terms, `p % 4 = m % 4` (`4 ∣ m - p`) on same-parity consecutive links,
opposite-parity routing on multi-step antipodal returns, consecutive `0` and `1` mod-`4` spacing,
nearest-neighbor `C_4` circulation, and `z = Complex.I` spectral collapse (`√2` Gaussian bound).
-/
import Roads.Road05_ForbiddenSetsAndPalettes
import Roads.Road04_SpectralMirskyNewman

namespace R05Sub10

/-- Post-`N_0` exclusion of residue class `2 mod 4` (`{2, 6, 10, 14, ...}`). -/
def TwoModFourFreeFrom (g : ℕ → ℕ) (N_0 : ℕ) : Prop := ∀ m ≥ N_0, g m % 4 ≠ 2

/-- Net boundary return-chain circulation into residue track `s mod 4` on `[A, N)`. -/
def fromModFourCirculation (g : ℕ → ℕ) (A N s : ℕ) : ℤ :=
  (((fromLastIdx g A N).filter (fun p => p % 4 = s)).card : ℤ) -
    (((fromZeroIdx g A N).filter (fun m => m % 4 = s)).card : ℤ) -
    (((fromPreAnchorIdx g A N).filter (fun p => p % 4 = s)).card : ℤ)

/-- **Palette Trichotomy & Automatic `2`-Freeness**: every `2 mod 4`-free term avoids `2`, has
`g m % 2 = 0 ↔ 4 ∣ g m`, and is either `0`, a positive multiple of `4`, or odd. -/
lemma twoModFourFree_palette_trichotomy (g : ℕ → ℕ) (N_0 m : ℕ)
    (h_free : TwoModFourFreeFrom g N_0) (hm : N_0 ≤ m) :
    g m ≠ 2 ∧ (g m % 2 = 0 ↔ 4 ∣ g m) ∧ (g m = 0 ∨ (4 ≤ g m ∧ 4 ∣ g m) ∨ g m % 2 = 1) := by {
  have hne : g m % 4 ≠ 2 := h_free m hm
  refine ⟨by { omega }, ⟨fun _ => Nat.dvd_of_mod_eq_zero (by { omega }), fun _ => by { omega }⟩, ?_⟩
  by_cases hz : g m = 0
  · exact Or.inl hz
  · by_cases hev : g m % 2 = 0
    · exact Or.inr (Or.inl ⟨by { omega }, Nat.dvd_of_mod_eq_zero (by { omega })⟩)
    · exact Or.inr (Or.inr (by { omega }))
}

/-- **Four-Track Same-Parity Link Rigidity**: every consecutive link `(p, m)` avoids antipodal
jumps `(p + 2) % 4 = m % 4`, and `p % 2 = m % 2 ↔ p % 4 = m % 4 ∧ 4 ∣ m - p ∧ p + 4 ≤ m`. -/
theorem twoModFourFree_same_parity_link_mod_four_eq (g : ℕ → ℕ) (M_0 N_0 p m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : TwoModFourFreeFrom g N_0)
    (hm : M_0 ≤ m) (hN : N_0 ≤ m + 1) (hpm : p < m) (h_eq : g p = g m)
    (h_no : ∀ k, p < k → k < m → g k ≠ g m) :
    (m - p) % 4 ≠ 2 ∧ (p + 2) % 4 ≠ m % 4 ∧
      (p % 2 = m % 2 ↔ (p % 4 = m % 4 ∧ 4 ∣ m - p ∧ p + 4 ≤ m)) := by {
  have hmod : (m - p) % 4 ≠ 2 :=
    (isVanEckFrom_eq_gap_of_consec g M_0 p m h_rec hm hpm h_eq h_no) ▸ h_free (m + 1) hN
  refine ⟨hmod, by { omega }, ⟨fun _ => ?_, fun _ => by { omega }⟩⟩
  exact ⟨by { omega }, Nat.dvd_of_mod_eq_zero (by { omega }), by { omega }⟩
}

/-- **Back-Pointer Four-Track Equivalence**: at every positive post-cut index `m`, `m - g (m + 1)`
avoids `+ 2 mod 4` shifts and shares parity with `m` iff it shares residue mod `4`. -/
theorem twoModFourFree_backPtr_same_parity_iff (g : ℕ → ℕ) (M_0 N_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : TwoModFourFreeFrom g N_0)
    (hm : M_0 ≤ m) (hN : N_0 ≤ m + 1) (hpos : 0 < g (m + 1)) :
    (m - g (m + 1) + 2) % 4 ≠ m % 4 ∧ ((m - g (m + 1)) % 2 = m % 2 ↔
      ((m - g (m + 1)) % 4 = m % 4 ∧ 4 ∣ g (m + 1) ∧ 4 ≤ g (m + 1))) := by {
  rcases isVanEckFrom_pos_link g M_0 m h_rec hm hpos with ⟨hle, h_eq, h_no⟩
  have hlink := twoModFourFree_same_parity_link_mod_four_eq g M_0 N_0 (m - g (m + 1)) m
    h_rec h_free hm hN (by { omega }) h_eq h_no
  rw [(by { omega } : m - (m - g (m + 1)) = g (m + 1))] at hlink
  refine ⟨hlink.2.1, ⟨fun hp => ?_, fun _ => by { omega }⟩⟩
  rcases hlink.2.2.mp hp with ⟨hmod4, hdvd, _⟩
  exact ⟨hmod4, hdvd, by { omega }⟩
}

/-- **Multi-Step Antipodal Return Routing**: if `g a = g b` (`max M_0 N_0 ≤ a ≤ b`) with
`a % 2 = b % 2` yet `a % 4 ≠ b % 4`, `g a` must hit an opposite-parity index `q ∈ (a, b)`. -/
theorem twoModFourFree_antipodal_return_forces_opposite_parity (g : ℕ → ℕ) (M_0 N_0 a b : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : TwoModFourFreeFrom g N_0)
    (ha : max M_0 N_0 ≤ a) (hab : a ≤ b) (heq : g a = g b) :
    ((∀ q, a ≤ q → q ≤ b → g q = g a → q % 2 = a % 2) → a % 4 = b % 4 ∧ 4 ∣ b - a) ∧
      (a % 2 = b % 2 → a % 4 ≠ b % 4 → ∃ q, a < q ∧ q < b ∧ g q = g a ∧ q % 2 ≠ a % 2) := by {
  classical
  have h_ch : ∀ d x, b - x = d → max M_0 N_0 ≤ x → x ≤ b → g x = g b →
      (∀ q, x ≤ q → q ≤ b → g q = g x → q % 2 = x % 2) → x % 4 = b % 4 := by {
    intro d
    refine Nat.strong_induction_on d (fun d ih x _ hx hxb hgx hall => ?_)
    rcases eq_or_lt_of_le hxb with rfl | hlt
    · rfl
    · have hex : ∃ q, x < q ∧ g q = g x := ⟨b, hlt, hgx.symm⟩
      have hq_sp : x < Nat.find hex ∧ g (Nat.find hex) = g x := Nat.find_spec hex
      have hq_le : Nat.find hex ≤ b := Nat.find_min' hex ⟨hlt, hgx.symm⟩
      have hpar : x % 2 = Nat.find hex % 2 := (hall _ (by { omega }) hq_le hq_sp.2).symm
      have hx4 : x % 4 = Nat.find hex % 4 := ((twoModFourFree_same_parity_link_mod_four_eq g M_0 N_0
        x (Nat.find hex) h_rec h_free (by { omega }) (by { omega }) hq_sp.1 hq_sp.2.symm
        (fun k hxk hkq hgk => Nat.find_min hex hkq ⟨hxk, hgk.trans hq_sp.2⟩)).2.2.mp hpar).1
      exact hx4.trans (ih (b - Nat.find hex) (by { omega }) _ rfl (by { omega }) hq_le
        (hq_sp.2.trans hgx) (fun r hqr hrb hgr =>
          (hall r (by { omega }) hrb (hgr.trans hq_sp.2)).trans hpar))
  }
  refine ⟨fun hall => ?_, fun hpar hne4 => ?_⟩
  · have hm4 := h_ch (b - a) a rfl ha hab heq hall
    exact ⟨hm4, Nat.dvd_of_mod_eq_zero (by { omega })⟩
  · by_contra hnone
    push Not at hnone
    refine hne4 (h_ch (b - a) a rfl ha hab heq (fun q haq hqb hgq => ?_))
    exact (eq_or_lt_of_le haq).elim (fun h => h ▸ rfl) (fun hgt =>
      (eq_or_lt_of_le hqb).elim (fun h => h ▸ hpar.symm) (fun hlt => hnone q hgt hlt hgq))
}

/-- **Consecutive `0`s and `1`s Spacing in `IsVanEckFrom`**: consecutive `0`s and `1`s avoid gap
`2 mod 4`, satisfy `4 ∣ d` on same-parity returns, and have gap `≥ 3` when seen-`0` / no-`(1,1)`. -/
theorem twoModFourFree_isVanEckFrom_zeros_and_ones (g : ℕ → ℕ) (M_0 N_0 p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_free : TwoModFourFreeFrom g N_0)
    (hqM : M_0 ≤ q) (hqN : N_0 ≤ q + 1) (hpq : p < q) :
    ((g p = 0 ∧ g q = 0 ∧ ∀ k, p < k → k < q → g k ≠ 0) →
      (q - p) % 4 ≠ 2 ∧ (p % 2 = q % 2 → p % 4 = q % 4 ∧ 4 ∣ q - p ∧ p + 4 ≤ q) ∧
        (M_0 ≤ p → (∃ r < p, g r = 0) → 3 ≤ q - p)) ∧
    ((g p = 1 ∧ g q = 1 ∧ ∀ k, p < k → k < q → g k ≠ 1) →
      (q - p) % 4 ≠ 2 ∧ (p % 2 = q % 2 → p % 4 = q % 4 ∧ 4 ∣ q - p ∧ p + 4 ≤ q) ∧
        (¬ (g p = 1 ∧ g (p + 1) = 1) → 3 ≤ q - p)) := by {
  refine ⟨fun ⟨hp0, hq0, hno0⟩ => ?_, fun ⟨hp1, hq1, hno1⟩ => ?_⟩
  · have hl := twoModFourFree_same_parity_link_mod_four_eq g M_0 N_0 p q h_rec h_free hqM hqN hpq
      (hp0.trans hq0.symm) (fun k h1 h2 hk => hno0 k h1 h2 (hk.trans hq0))
    refine ⟨hl.1, hl.2.2.mp, fun hpM ⟨r, hrp, hr0⟩ => ?_⟩
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 p h_rec hpM).mpr ⟨r, hrp, hr0.trans hp0.symm⟩
    have hne1 : q ≠ p + 1 := fun heq => absurd (heq ▸ hq0) (Nat.ne_of_gt hpos)
    have hmod := hl.1
    omega
  · have hl := twoModFourFree_same_parity_link_mod_four_eq g M_0 N_0 p q h_rec h_free hqM hqN hpq
      (hp1.trans hq1.symm) (fun k h1 h2 hk => hno1 k h1 h2 (hk.trans hq1))
    refine ⟨hl.1, hl.2.2.mp, fun hno11 => ?_⟩
    have hne1 : q ≠ p + 1 := fun heq => hno11 ⟨hp1, heq ▸ hq1⟩
    have hmod := hl.1
    omega
}

/-- **Consecutive `0`s and `1`s Spacing for `vanEckNthTerm`**: post-cut consecutive `0`s (`0 < z_1`)
and consecutive `1`s have gap `≥ 3`, avoid `2 mod 4`, and satisfy `4 ∣ d` on same-parity links. -/
theorem twoModFourFree_vanEck_zeros_and_ones (N_0 : ℕ)
    (h_free : TwoModFourFreeFrom vanEckNthTerm N_0) :
    (∀ z_1 z_2, 0 < z_1 → N_0 ≤ z_2 + 1 → IsConsecValOcc 0 z_1 z_2 →
      3 ≤ z_2 - z_1 ∧ (z_2 - z_1) % 4 ≠ 2 ∧
        (z_1 % 2 = z_2 % 2 → z_1 % 4 = z_2 % 4 ∧ 4 ∣ z_2 - z_1)) ∧
    (∀ q_1 q_2, N_0 ≤ q_2 + 1 → IsConsecValOcc 1 q_1 q_2 →
      3 ≤ q_2 - q_1 ∧ (q_2 - q_1) % 4 ≠ 2 ∧
        (q_1 % 2 = q_2 % 2 → q_1 % 4 = q_2 % 4 ∧ 4 ∣ q_2 - q_1)) := by {
  have hrec := vanEckNthTerm_isVanEckFrom 0
  refine ⟨fun z_1 z_2 hz1 hzN hc => ?_, fun q_1 q_2 hqN hc => ?_⟩
  · have h0 := (twoModFourFree_isVanEckFrom_zeros_and_ones vanEckNthTerm 0 N_0 z_1 z_2
      hrec h_free (Nat.zero_le z_2) hzN hc.1).1 ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
    exact ⟨h0.2.2 (Nat.zero_le z_1) ⟨0, hz1, rfl⟩, h0.1,
      fun hp => ⟨(h0.2.1 hp).1, (h0.2.1 hp).2.1⟩⟩
  · have h1 := (twoModFourFree_isVanEckFrom_zeros_and_ones vanEckNthTerm 0 N_0 q_1 q_2
      hrec h_free (Nat.zero_le q_2) hqN hc.1).2 ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
    exact ⟨one_occ_dist_ge_three hc.1 hc.2.1 hc.2.2.1, h1.1,
      fun hp => ⟨(h1.2.1 hp).1, (h1.2.1 hp).2.1⟩⟩
}

/-- Helper: indicator sum of `k % 4 = s` over `S` equals `#(S.filter (· % 4 = s))`, and on fiber
`r` (`s < 4`) shifts back-pointer residue to `(s + r) % 4`. -/
lemma sum_modFour_ind_and_fiber_shift (g : ℕ → ℕ) (M_0 A N r s : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hs : s < 4) :
    (∀ S : Finset ℕ, ∑ k ∈ S, (if k % 4 = s then (1 : ℤ) else 0) =
      ((S.filter (fun k => k % 4 = s)).card : ℤ)) ∧
    ∑ m ∈ fromModGapFiber g A N 4 r,
        ((if m % 4 = s then (1 : ℤ) else 0) - (if (m - g (m + 1)) % 4 = s then 1 else 0)) =
      (((fromModGapFiber g A N 4 r).filter (fun m => m % 4 = s)).card : ℤ) -
        (((fromModGapFiber g A N 4 r).filter (fun m => m % 4 = (s + r) % 4)).card : ℤ) := by {
  have hind : ∀ t : ℕ, ∀ S : Finset ℕ, ∑ k ∈ S, (if k % 4 = t then (1 : ℤ) else 0) =
      ((S.filter (fun k => k % 4 = t)).card : ℤ) := fun t S => by {
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  }
  have hcongr : ∀ m ∈ fromModGapFiber g A N 4 r,
      (if m % 4 = s then (1 : ℤ) else 0) - (if (m - g (m + 1)) % 4 = s then 1 else 0) =
        (if m % 4 = s then 1 else 0) - (if m % 4 = (s + r) % 4 then 1 else 0) := fun m hm => by {
    have hmf := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmf.1).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    have hmod := hmf.2
    exact congrArg ((if m % 4 = s then (1 : ℤ) else 0) - ·) (if_congr (by { omega }) rfl rfl)
  }
  refine ⟨hind s, ?_⟩
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, hind s, hind ((s + r) % 4)]
}

/-- **Nearest-Neighbor `C_4` Circulation Theorem**: on a `2 mod 4`-free window `[A, N)`, even gaps
contribute zero to `fromModFourCirculation g A N s` (`s < 4`), leaving pure odd-step `C_4` flux. -/
theorem twoModFourFree_mod_four_circulation_odd_flux (g : ℕ → ℕ) (M_0 A N s : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hs : s < 4)
    (h_no2m4 : ∀ m ∈ Finset.Ico A N, g (m + 1) % 4 ≠ 2) :
    fromModFourCirculation g A N s =
      (((fromModGapFiber g A N 4 1).filter (fun m => m % 4 = s)).card : ℤ) -
        (((fromModGapFiber g A N 4 1).filter (fun m => m % 4 = (s + 1) % 4)).card : ℤ) +
        (((fromModGapFiber g A N 4 3).filter (fun m => m % 4 = s)).card : ℤ) -
        (((fromModGapFiber g A N 4 3).filter (fun m => m % 4 = (s + 3) % 4)).card : ℤ) := by {
  have h0 := sum_modFour_ind_and_fiber_shift g M_0 A N 0 s h_rec hA hs
  have h1 := sum_modFour_ind_and_fiber_shift g M_0 A N 1 s h_rec hA hs
  have h3 := sum_modFour_ind_and_fiber_shift g M_0 A N 3 s h_rec hA hs
  have hcons := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA
    (fun k => if k % 4 = s then (1 : ℤ) else 0)
  rw [h1.1 (fromLastIdx g A N), h1.1 (fromZeroIdx g A N), h1.1 (fromPreAnchorIdx g A N)] at hcons
  change ∑ m ∈ Finset.Ico A N, _ = fromModFourCirculation g A N s at hcons
  have hr2 : fromModGapFiber g A N 4 2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun m hm =>
    h_no2m4 m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1 (Finset.mem_filter.mp hm).2)
  rw [← hcons, sum_chain_diff_eq_sum_fromPosIdx,
    fromPosIdx_eq_biUnion_fromModGapFiber g A N 4 (by { omega }),
    Finset.sum_biUnion (fromModGapFiber_pairwiseDisjoint g A N 4 (Finset.range 4 : Set ℕ)),
    (by { decide } : Finset.range 4 = insert 0 (insert 1 (insert 2 {3}))),
    Finset.sum_insert (by { decide }), Finset.sum_insert (by { decide }),
    Finset.sum_insert (by { decide }), Finset.sum_singleton, h0.2, Nat.add_zero,
    Nat.mod_eq_of_lt hs, sub_self, hr2, Finset.sum_empty, h1.2, h3.2]
  ring
}

/-- **Quarter-Turn (`z = Complex.I`) Spectral Collapse & `(1 + i)` Factorization**: when
`g (m + 1) % 4 ≠ 2` on `[A, N)`, `Road04`'s `2 mod 4` fiber vanishes identically, `1 + i` factors
out of `fromSpectralLHS` / `fromSpectralRHS` at `i`, and `‖F_1(i) - i * F_3(i)‖ ≤ √2 * #seen`. -/
theorem twoModFourFree_quarter_turn_spectral_collapse (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (h_no : ∀ m ∈ Finset.Ico A N, g (m + 1) % 4 ≠ 2) :
    fromModGapFiber g A N 4 2 = ∅ ∧ (∀ z : ℂ, fromModGapPoly g A N 4 2 z = 0) ∧
      (1 + Complex.I) * fromModGapPoly g A N 4 1 Complex.I +
          (1 - Complex.I) * fromModGapPoly g A N 4 3 Complex.I = fromSpectralRHS g A N Complex.I ∧
      fromSpectralLHS g A N Complex.I = (1 + Complex.I) *
        (fromModGapPoly g A N 4 1 Complex.I - Complex.I * fromModGapPoly g A N 4 3 Complex.I) ∧
      ‖fromModGapPoly g A N 4 1 Complex.I - Complex.I * fromModGapPoly g A N 4 3 Complex.I‖ ≤
        Real.sqrt 2 * (((Finset.Ico A N).image g).card : ℝ) := by {
  have hempty : fromModGapFiber g A N 4 2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun m hm =>
    h_no m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1 (Finset.mem_filter.mp hm).2)
  have hpoly0 : ∀ z : ℂ, fromModGapPoly g A N 4 2 z = 0 := fun z => by {
    unfold fromModGapPoly
    rw [hempty, Finset.sum_empty]
  }
  have hqt := isVanEckFrom_quarter_turn_mod_four_identity g M_0 A N h_rec hA
  rw [hpoly0 Complex.I, mul_zero, add_zero] at hqt
  have hfac : (1 + Complex.I) * (fromModGapPoly g A N 4 1 Complex.I -
      Complex.I * fromModGapPoly g A N 4 3 Complex.I) = fromSpectralRHS g A N Complex.I := by {
    linear_combination hqt - fromModGapPoly g A N 4 3 Complex.I * Complex.I_sq
  }
  have hm : ((1 : ℂ) + Complex.I) * starRingEnd ℂ (1 + Complex.I) = 2 := by {
    rw [map_add, map_one, Complex.conj_I]
    linear_combination -Complex.I_sq
  }
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
  have h2 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by { exact_mod_cast hm }
  have hn1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := (sq_eq_sq₀ (norm_nonneg _)
    (Real.sqrt_nonneg 2)).mp (h2.trans (Real.sq_sqrt (by { norm_num } : (0 : ℝ) ≤ 2)).symm)
  have hprod : Real.sqrt 2 * ‖fromModGapPoly g A N 4 1 Complex.I -
      Complex.I * fromModGapPoly g A N 4 3 Complex.I‖ ≤
      Real.sqrt 2 * (Real.sqrt 2 * (((Finset.Ico A N).image g).card : ℝ)) := by {
    calc Real.sqrt 2 * ‖fromModGapPoly g A N 4 1 Complex.I -
          Complex.I * fromModGapPoly g A N 4 3 Complex.I‖
      _ = ‖fromSpectralRHS g A N Complex.I‖ := by { rw [← hn1I, ← norm_mul, hfac] }
      _ ≤ 2 * (((Finset.Ico A N).image g).card : ℝ) :=
        fromSpectralRHS_norm_le_two_mul_seen g M_0 A N h_rec hA Complex.I (le_of_eq Complex.norm_I)
      _ = Real.sqrt 2 * (Real.sqrt 2 * (((Finset.Ico A N).image g).card : ℝ)) := by {
        rw [← mul_assoc, ← sq, Real.sq_sqrt (by { norm_num } : (0 : ℝ) ≤ 2)]
      }
  }
  exact ⟨hempty, hpoly0, hqt, (isVanEckFrom_aperiodic_mirsky_newman_identity g M_0 A N h_rec hA
    Complex.I Complex.I_ne_zero).trans hfac.symm,
    le_of_mul_le_mul_left hprod (Real.sqrt_pos.mpr (by { norm_num }))⟩
}

/-- **Sharpened `√2` Quarter-Turn Spectral Criterion for `2 mod 4` Hits in `vanEckNthTerm`**:
arbitrarily late windows violating `‖F_1(i) - i * F_3(i)‖ ≤ √2 * #seen` force infinitely many
indices `n` with `vanEckNthTerm n % 4 = 2`. -/
theorem vanEck_two_mod_four_of_gaussian_excess
    (h_exc : ∀ K : ℕ, ∃ A N : ℕ, K ≤ A ∧ Real.sqrt 2 * (((Finset.Ico A N).image vanEckNthTerm).card
      : ℝ) < ‖fromModGapPoly vanEckNthTerm A N 4 1 Complex.I -
        Complex.I * fromModGapPoly vanEckNthTerm A N 4 3 Complex.I‖) :
    ∀ K : ℕ, ∃ n > K, vanEckNthTerm n % 4 = 2 := by {
  intro K
  rcases h_exc K with ⟨A, N, hKA, hgt⟩
  by_contra hnone
  push Not at hnone
  have hno : ∀ m ∈ Finset.Ico A N, vanEckNthTerm (m + 1) % 4 ≠ 2 := fun m hm =>
    hnone (m + 1) (by {
      have hmi := Finset.mem_Ico.mp hm
      omega
    })
  have hle := (twoModFourFree_quarter_turn_spectral_collapse vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno).2.2.2.2
  linarith
}

end R05Sub10
