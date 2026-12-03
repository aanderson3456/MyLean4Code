/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
Sub-Road 05.04 — Lucas (`L_0 = 2, L_1 = 1`), Pell & Second-Order Recurrence Palettes.
-/
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R05Sub04

def LinRec2Set (u : ℕ → ℕ) : Set ℕ := {x | x = 0 ∨ ∃ k, x = u k}
def linRec2Finset (u : ℕ → ℕ) (K : ℕ) : Finset ℕ := insert 0 ((Finset.range (2 * K + 3)).image u)
def ModSubpalette (S : Set ℕ) (M : ℕ) : Set ℕ := {x | x ∈ S ∧ (x ≤ 2 ∨ x % M = 0)}
def PaletteUnboundedGaps (S : Set ℕ) : Prop :=
  ∀ N_0 M_1 s X, 0 < s → (∀ m > N_0, vanEckNthTerm m ∈ S) → N_0 ≤ M_1 →
    (∀ H_idx, ∃ m > H_idx, vanEckNthTerm m = s) →
    (∀ v a b, M_1 < a → a ≤ b → vanEckNthTerm a = v → vanEckNthTerm b = v → NoTwoValSteps v a b s) →
    ∃ p q, M_1 + s + 2 < p ∧ IsConsecValOcc s p q ∧ X < q - p

lemma linRec2_mod_eq_mod_period (u : ℕ → ℕ) (A B M P : ℕ)
    (hrec : ∀ k, u (k + 2) = A * u (k + 1) + B * u k)
    (h0 : u P % M = u 0 % M) (h1 : u (P + 1) % M = u 1 % M) (k : ℕ) :
    u k % M = u (k % P) % M := by {
  have hshift : ∀ n, u (n + P) % M = u n % M := fun n =>
    Nat.strong_induction_on n (fun j ih => by {
      match j with
      | 0 => simpa using h0
      | 1 => simpa [Nat.add_comm 1 P] using h1
      | m + 2 =>
        rw [congrArg u (by { omega } : m + 2 + P = (m + P) + 2), hrec (m + P),
          congrArg u (by { omega } : m + P + 1 = (m + 1) + P), hrec m, Nat.add_mod]
        rw [Nat.mul_mod A (u ((m + 1) + P)) M, ih (m + 1) (by { omega }), ← Nat.mul_mod]
        rw [Nat.mul_mod B (u (m + P)) M, ih m (by { omega }), ← Nat.mul_mod, ← Nat.add_mod]
    })
  have hmul : ∀ q r, u (r + P * q) % M = u r % M := fun q r => by {
    induction q with
    | zero => simp
    | succ q ih => rw [congrArg u (by { ring } : r + P * (q + 1) = (r + P * q) + P), hshift _, ih]
  }
  conv_lhs => rw [(Nat.mod_add_div k P).symm]
  exact hmul (k / P) (k % P)
}

lemma linRec2_mono_and_finset (u : ℕ → ℕ) (A B : ℕ) (hA : 1 ≤ A)
    (hrec : ∀ k, u (k + 2) = A * u (k + 1) + B * u k) :
    (∀ {j k}, 1 ≤ j → j ≤ k → u j ≤ u k) ∧ (1 ≤ B → 1 ≤ u 1 → ∀ K,
      (∀ x ∈ LinRec2Set u, x ≤ 2 ^ K → x ∈ linRec2Finset u K) ∧
        (linRec2Finset u K).card ≤ 2 * K + 4) := by {
  have hmono : ∀ {j k}, 1 ≤ j → j ≤ k → u j ≤ u k := fun {j k} hj hjk => by {
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · rcases k with _ | m
        · omega
        · have hmA := Nat.mul_le_mul_right (u (m + 1)) hA
          exact le_trans (ih (by { omega })) (by {
            rw [hrec m]
            omega
          })
  }
  refine ⟨hmono, fun hB hu1 K => ⟨fun x hx hle => ?_, ?_⟩⟩
  · have hpow : ∀ m, 2 ^ m ≤ u (2 * m + 1) := fun m => by {
      induction m with
      | zero => simpa using hu1
      | succ m ih =>
        have hmon := hmono (j := 2 * m + 1) (k := (2 * m + 1) + 1) (by { omega }) (by { omega })
        have hmA := Nat.mul_le_mul_right (u ((2 * m + 1) + 1)) hA
        have hmB := Nat.mul_le_mul_right (u (2 * m + 1)) hB
        rw [congrArg u (by { omega } : 2 * (m + 1) + 1 = (2 * m + 1) + 2), hrec _, pow_succ]
        omega
    }
    rcases hx with rfl | ⟨n, rfl⟩
    · exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩)
      by_contra hge
      have h1 : 2 ^ (K + 1) ≤ u (2 * (K + 1) + 1) := hpow (K + 1)
      have h2 := hmono (j := 2 * (K + 1) + 1) (k := n) (by { omega }) (by { omega })
      have hpowK := Nat.pow_lt_pow_right (by { decide } : 1 < 2) (Nat.lt_succ_self K)
      omega
  · have hc := le_trans (Finset.card_image_le (f := u)) (le_of_eq (Finset.card_range (2 * K + 3)))
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hc 1)
}

/-- **Second-Order Recurrence Engine (`A, B, u 1 ≥ 1`)**: unbounded gaps & `M ≥ 5` exclusion. -/
theorem linRec2_unbounded_gaps_and_mod_subpalette (u : ℕ → ℕ) (A B : ℕ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hu1 : 1 ≤ u 1)
    (hrec : ∀ k, u (k + 2) = A * u (k + 1) + B * u k) :
    PaletteUnboundedGaps (LinRec2Set u) ∧
      (∀ M, 5 ≤ M → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModSubpalette (LinRec2Set u) M) := by {
  have hfin := (linRec2_mono_and_finset u A B hA hrec).2 hB hu1
  refine ⟨fun N_0 M_1 s X hs_pos h_pal hM1 h_inf h_no_two => ?_, fun M hM =>
    sublinear_modOneTwoSet_impossible (ModSubpalette (LinRec2Set u) M) (linRec2Finset u) M 2 4 hM
      (fun _ hx => hx.2) (fun K x hx hle => (hfin K).1 x hx.1 hle) (fun K => (hfin K).2)⟩
  have hcnt : ∀ K, ((Finset.Icc (M_1 + s + 2) (2 ^ K)).filter
      (fun m => vanEckNthTerm m = s)).card ≤ 2 * K + 4 :=
    fun K => le_trans (palette_small_val_card_le (LinRec2Set u) (linRec2Finset u) N_0 M_1 s K
      hs_pos h_pal hM1 (fun x hx hle => (hfin K).1 x hx hle) h_no_two) (hfin K).2
  exact unbounded_consec_gaps_of_linear_log_count s (M_1 + s + 2) (M_1 + s + 2) X 2 4
    le_rfl h_inf hcnt
}

def lucas : ℕ → ℕ | 0 => 2 | 1 => 1 | k + 2 => lucas (k + 1) + lucas k
def LucasSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = lucas k}
def lucasFinset (K : ℕ) : Finset ℕ := linRec2Finset lucas K

/-- **Lucas Mod-`5` Zero-Exclusion**: `lucas k % 5 ∈ {1, 2, 3, 4}`, so `x = 0 ∨ x % 5 ≠ 0`. -/
theorem mem_lucasSet_eq_zero_or_mod_five_ne_zero :
    (∀ k, 1 ≤ lucas k % 5 ∧ lucas k % 5 ≤ 4) ∧ (∀ x ∈ LucasSet, x = 0 ∨ x % 5 ≠ 0) := by {
  have hcyc : ∀ r ∈ Finset.range 4, 1 ≤ lucas r % 5 ∧ lucas r % 5 ≤ 4 := by { decide }
  have hk5 : ∀ k, 1 ≤ lucas k % 5 ∧ lucas k % 5 ≤ 4 := fun k => by {
    rw [linRec2_mod_eq_mod_period lucas 1 1 5 4 (fun n => by { simp [lucas] })
      (by { decide }) (by { decide }) k]
    exact hcyc (k % 4) (Finset.mem_range.mpr (Nat.mod_lt k (by { decide })))
  }
  refine ⟨hk5, fun x hx => ?_⟩
  rcases hx with rfl | ⟨k, rfl⟩
  · exact Or.inl rfl
  · have h := (hk5 k).1
    exact Or.inr (by { omega })
}

/-- **Lucas Mod-`8` & Mod-`11` Obstructions**: `lucas k % 8 ∉ {0, 6}` (`= 5 ↔ k % 12 = 7`),
and `x % 11 ∉ {5, 6, 8, 9}` on `LucasSet`. -/
theorem mem_lucasSet_mod_eight_and_eleven_obstructions :
    (∀ k, lucas k % 8 ≠ 0 ∧ lucas k % 8 ≠ 6 ∧ (lucas k % 8 = 5 ↔ k % 12 = 7)) ∧
      (∀ x ∈ LucasSet, (x = 0 ∨ x % 8 ≠ 0) ∧ x % 8 ≠ 6) ∧
      (∀ x ∈ LucasSet, x % 11 ≠ 5 ∧ x % 11 ≠ 6 ∧ x % 11 ≠ 8 ∧ x % 11 ≠ 9) := by {
  have hc8 : ∀ r ∈ Finset.range 12,
      lucas r % 8 ≠ 0 ∧ lucas r % 8 ≠ 6 ∧ (lucas r % 8 = 5 ↔ r = 7) := by { decide }
  have hc11 : ∀ r ∈ Finset.range 10,
      lucas r % 11 ≠ 5 ∧ lucas r % 11 ≠ 6 ∧ lucas r % 11 ≠ 8 ∧ lucas r % 11 ≠ 9 := by { decide }
  have hk8 : ∀ k, lucas k % 8 ≠ 0 ∧ lucas k % 8 ≠ 6 ∧ (lucas k % 8 = 5 ↔ k % 12 = 7) :=
    fun k => by {
      rw [linRec2_mod_eq_mod_period lucas 1 1 8 12 (fun n => by { simp [lucas] })
        (by { decide }) (by { decide }) k]
      exact hc8 (k % 12) (Finset.mem_range.mpr (Nat.mod_lt k (by { decide })))
    }
  refine ⟨hk8, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with rfl | ⟨k, rfl⟩
    · exact ⟨Or.inl rfl, by { decide }⟩
    · exact ⟨Or.inr (hk8 k).1, (hk8 k).2.1⟩
  · rcases hx with rfl | ⟨k, rfl⟩
    · decide
    · rw [linRec2_mod_eq_mod_period lucas 1 1 11 10 (fun n => by { simp [lucas] })
        (by { decide }) (by { decide }) k]
      exact hc11 (k % 10) (Finset.mem_range.mpr (Nat.mod_lt k (by { decide })))
}

/-- **Lucas `2 * K + 5` Counting, Sub-Palette Refutations (`M ≥ 5`), `M = 4` & Unbounded Gaps**. -/
theorem lucasSet_counts_subpalettes_and_gaps :
    (∀ K, (∀ x ∈ LucasSet, x ≤ 2 ^ K → x ∈ lucasFinset K) ∧ (lucasFinset K).card ≤ 2 * K + 5 ∧
      (∀ F : Finset ℕ, (∀ x ∈ F, x ∈ LucasSet ∧ x ≤ 2 ^ K) → F.card ≤ 2 * K + 5)) ∧
    (∀ N_0 v p q, (∀ m > N_0, vanEckNthTerm m ∈ LucasSet) → N_0 ≤ q → IsConsecValOcc v p q →
      (q - p) % 5 ≠ 0 ∧ (q - p) % 8 ≠ 0 ∧ (q - p) % 8 ≠ 6) ∧ PaletteUnboundedGaps LucasSet ∧
    (∀ M, 5 ≤ M → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModSubpalette LucasSet M) ∧
    (∀ N_0, (∀ m > N_0, vanEckNthTerm m ∈ ModSubpalette LucasSet 4) → InfiniteTwos) := by {
  have hfin := (linRec2_mono_and_finset lucas 1 1 (by { decide })
    (fun n => by { simp [lucas] })).2 (by { decide }) (by { decide })
  have heng := linRec2_unbounded_gaps_and_mod_subpalette lucas 1 1 (by { decide })
    (by { decide }) (by { decide }) (fun n => by { simp [lucas] })
  refine ⟨fun K => ?_, fun N_0 v p q h_luc hq hc => ?_, heng.1, heng.2,
    fun N_0 h4 => modOneTwoSet_forces_infinite_twos 4 N_0 (by { decide }) (fun m hm => (h4 m hm).2)⟩
  · have hc4 : (lucasFinset K).card ≤ 2 * K + 4 := (hfin K).2
    have hc5 : (lucasFinset K).card ≤ 2 * K + 5 := by { omega }
    exact ⟨(hfin K).1, hc5, fun F hF =>
      le_trans (Finset.card_le_card (fun x hx => (hfin K).1 x (hF x hx).1 (hF x hx).2)) hc5⟩
  · have hlt : p < q := hc.1
    have hmem : q - p ∈ LucasSet := (consecValOcc_next_eq hc) ▸ h_luc (q + 1) (by { omega })
    have h5 := (mem_lucasSet_eq_zero_or_mod_five_ne_zero.2 (q - p) hmem).resolve_left (by { omega })
    have h8 := mem_lucasSet_mod_eight_and_eleven_obstructions.2.1 (q - p) hmem
    exact ⟨h5, h8.1.resolve_left (by { omega }), h8.2⟩
}

def pell : ℕ → ℕ | 0 => 0 | 1 => 1 | k + 2 => 2 * pell (k + 1) + pell k
def PellSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = pell k}
def pellFinset (K : ℕ) : Finset ℕ := (Finset.range (K + 2)).image pell

/-- **Pell Modular Obstructions & `3, 4 ⟹ 12` Upgrade**: `x % 4 ≠ 3`, `x % 8 ∉ {3, 7}`,
and `(x % 3 = 0 ∨ x % 4 = 0) → x % 12 = 0` for all `x ∈ PellSet`. -/
theorem mem_pellSet_modular_obstructions {x : ℕ} (hx : x ∈ PellSet) :
    x % 4 ≠ 3 ∧ x % 8 ≠ 3 ∧ x % 8 ≠ 7 ∧ ((x % 3 = 0 ∨ x % 4 = 0) → x % 12 = 0) := by {
  rcases hx with rfl | ⟨k, rfl⟩
  · decide
  · have hc8 : ∀ r ∈ Finset.range 8, pell r % 4 ≠ 3 ∧ pell r % 8 ≠ 3 ∧ pell r % 8 ≠ 7 := by {
      decide
    }
    have hc12 : ∀ r ∈ Finset.range 8,
        ((pell r % 12) % 3 = 0 ∨ (pell r % 12) % 4 = 0) → pell r % 12 = 0 := by { decide }
    have hp4 := linRec2_mod_eq_mod_period pell 2 1 4 8 (fun n => by { simp [pell] })
      (by { decide }) (by { decide }) k
    have hp8 := linRec2_mod_eq_mod_period pell 2 1 8 8 (fun n => by { simp [pell] })
      (by { decide }) (by { decide }) k
    have hp12 := linRec2_mod_eq_mod_period pell 2 1 12 8 (fun n => by { simp [pell] })
      (by { decide }) (by { decide }) k
    have hm8 : k % 8 ∈ Finset.range 8 := Finset.mem_range.mpr (Nat.mod_lt k (by { decide }))
    have h8 := hc8 (k % 8) hm8
    refine ⟨hp4.trans_ne h8.1, hp8.trans_ne h8.2.1, hp8.trans_ne h8.2.2, fun h34 => ?_⟩
    have h12 := hc12 (k % 8) hm8
    rw [← hp12, Nat.mod_mod_of_dvd _ (by { decide } : 3 ∣ 12),
      Nat.mod_mod_of_dvd _ (by { decide } : 4 ∣ 12)] at h12
    exact h12 h34
}

/-- **Pell Linear Logarithmic Counting (`≤ K + 2 ≤ 2 * K + 4`)**. -/
theorem pellSet_log_count_bound (K : ℕ) :
    (∀ x ∈ PellSet, x ≤ 2 ^ K → x ∈ pellFinset K) ∧ (pellFinset K).card ≤ K + 2 ∧
      (pellFinset K).card ≤ 2 * K + 4 ∧
      (∀ F : Finset ℕ, (∀ x ∈ F, x ∈ PellSet ∧ x ≤ 2 ^ K) → F.card ≤ 2 * K + 4) := by {
  have hpow : ∀ m, 2 ^ m ≤ pell (m + 1) := fun m => by {
    induction m with
    | zero => decide
    | succ m ih =>
      change 2 ^ (m + 1) ≤ 2 * pell (m + 1) + pell m
      rw [pow_succ]
      omega
  }
  have hcov : ∀ x ∈ PellSet, x ≤ 2 ^ K → x ∈ pellFinset K := fun x hx hle => by {
    rcases hx with rfl | ⟨n, rfl⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by { omega }), rfl⟩
    · refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hge
      have h1 : 2 ^ (K + 1) ≤ pell (K + 2) := hpow (K + 1)
      have h2 := (linRec2_mono_and_finset pell 2 1 (by { decide })
        (fun j => by { simp [pell] })).1 (j := K + 2) (k := n) (by { omega }) (by { omega })
      have hpowK := Nat.pow_lt_pow_right (by { decide } : 1 < 2) (Nat.lt_succ_self K)
      omega
  }
  have hc1 : (pellFinset K).card ≤ K + 2 :=
    le_trans Finset.card_image_le (le_of_eq (Finset.card_range (K + 2)))
  have hc2 : (pellFinset K).card ≤ 2 * K + 4 := by { omega }
  exact ⟨hcov, hc1, hc2, fun F hF =>
    le_trans (Finset.card_le_card (fun x hx => hcov x (hF x hx).1 (hF x hx).2)) hc2⟩
}

lemma pell_add_succ_and_dvd_mul :
    (∀ m n, pell (m + n + 1) = pell (m + 1) * pell (n + 1) + pell m * pell n) ∧
      (∀ d k, pell d ∣ pell (d * k)) := by {
  have hadd : ∀ m n, pell (m + n + 1) = pell (m + 1) * pell (n + 1) + pell m * pell n := fun m =>
    Nat.strong_induction_on m (fun k ih n => by {
      match k with
      | 0 => simp [pell]
      | 1 =>
        rw [congrArg pell (by { omega } : 1 + n + 1 = n + 2)]
        change 2 * pell (n + 1) + pell n = (2 * 1 + 0) * pell (n + 1) + 1 * pell n
        ring
      | k' + 2 =>
        rw [congrArg pell (by { omega } : k' + 2 + n + 1 = (k' + n + 1) + 2), pell,
          congrArg pell (by { omega } : (k' + n + 1) + 1 = (k' + 1) + n + 1),
          ih (k' + 1) (by { omega }) n, ih k' (by { omega }) n]
        change 2 * (pell (k' + 2) * pell (n + 1) + pell (k' + 1) * pell n) +
            (pell (k' + 1) * pell (n + 1) + pell k' * pell n) =
          (2 * pell (k' + 2) + pell (k' + 1)) * pell (n + 1) +
            (2 * pell (k' + 1) + pell k') * pell n
        ring
    })
  refine ⟨hadd, fun d k => ?_⟩
  rcases d with _ | d'
  · simp
  · induction k with
    | zero => simp [pell]
    | succ k ih =>
      rw [congrArg pell (by { ring } : (d' + 1) * (k + 1) = d' + (d' + 1) * k + 1), hadd]
      exact dvd_add (dvd_mul_right (pell (d' + 1)) _) (dvd_mul_of_dvd_right ih _)
}

/-- **Pell Modular (`∀ M ≥ 3`) & Stride (`∀ d ≥ 3`) Sub-Palette Refutations & Unbounded Gaps**. -/
theorem pellSet_subpalettes_and_unbounded_gaps :
    PaletteUnboundedGaps PellSet ∧
    (∀ M, 3 ≤ M → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModSubpalette PellSet M) ∧
    (∀ d, 3 ≤ d →
      ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = pell (d * k)) := by {
  have heng := linRec2_unbounded_gaps_and_mod_subpalette pell 2 1 (by { decide })
    (by { decide }) (by { decide }) (fun n => by { simp [pell] })
  refine ⟨heng.1, fun M hM => ?_, fun d hd => ?_⟩
  · by_cases h5 : 5 ≤ M
    · exact heng.2 M h5
    · rintro ⟨N_0, h_sub⟩
      refine heng.2 12 (by { decide }) ⟨N_0, fun m hm => ⟨(h_sub m hm).1, ?_⟩⟩
      rcases (h_sub m hm).2 with hle | hdiv
      · exact Or.inl hle
      · refine Or.inr ((mem_pellSet_modular_obstructions (h_sub m hm).1).2.2.2 ?_)
        rcases (by { omega } : M = 3 ∨ M = 4) with rfl | rfl
        · exact Or.inl hdiv
        · exact Or.inr hdiv
  · rintro ⟨N_0, h_str⟩
    have hpd5 : 5 ≤ pell d := (linRec2_mono_and_finset pell 2 1 (by { decide })
      (fun j => by { simp [pell] })).1 (j := 3) (k := d) (by { decide }) hd
    have h012 : ∀ r ∈ Finset.range 3, r = pell r := by { decide }
    refine heng.2 (pell d) hpd5 ⟨N_0, fun m hm => ?_⟩
    rcases h_str m hm with hle | ⟨k, hk⟩
    · exact ⟨Or.inr ⟨vanEckNthTerm m, h012 _ (Finset.mem_range.mpr (by { omega }))⟩, Or.inl hle⟩
    · exact ⟨Or.inr ⟨d * k, hk⟩, Or.inr (Nat.mod_eq_zero_of_dvd
        (hk ▸ pell_add_succ_and_dvd_mul.2 d k))⟩
}

end R05Sub04
