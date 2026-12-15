/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F4: Generalized Lucas Stride Palettes `b03_f4_lucasStrideSet`,
Modulus-5 Thresholds, Universal Exponential-or-Zero Compression & Unconditional Refutation. -/
import Crystals.B03.F1
import Crystals.B03.F2

/-- Stride-`d` generalized Lucas palette `{0, 1, 2} ∪ {U_{d * k}(a, b) : k ∈ ℕ}`. -/
def b03_f4_lucasStrideSet (a b d : ℕ) : Set ℕ := {x | x ≤ 2 ∨ ∃ k, x = b03_f2_lucasU a b (d * k)}

/-- Every generalized Lucas stride palette embeds into `ModOneTwoSet (U_d(a, b))`. -/
theorem b03_f4_lucasStrideSet_sub_modOneTwoSet (a b d : ℕ) :
    b03_f4_lucasStrideSet a b d ⊆ ModOneTwoSet (b03_f2_lucasU a b d) := fun _ hx =>
  hx.imp_right (fun ⟨k, hk⟩ => hk ▸ Nat.mod_eq_zero_of_dvd (b03_f2_lucasU_mul_dvd a b d k))

/-- **Modulus-5 Criteria**: `5 ≤ U_d(a, b)` for Fibonacci (`1 ≤ a, 1 ≤ b, 5 ≤ d`), Pell
(`2 ≤ a, 1 ≤ b, 3 ≤ d`), Jacobsthal (`1 ≤ a, 2 ≤ b, 4 ≤ d`, `U_4(1, 2) = 5`), & `5 ≤ a, 2 ≤ d`. -/
theorem b03_f4_lucasU_ge_five_criteria (a b d : ℕ)
    (h : (1 ≤ a ∧ 1 ≤ b ∧ 5 ≤ d) ∨ (2 ≤ a ∧ 1 ≤ b ∧ 3 ≤ d) ∨
      (1 ≤ a ∧ 2 ≤ b ∧ 4 ≤ d) ∨ (5 ≤ a ∧ 2 ≤ d)) :
    5 ≤ b03_f2_lucasU a b d := by {
  rcases h with ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hd⟩
  · exact le_trans (b03_f1_fib_ge_five d hd) (b03_f2_lucasU_exp_lower a b d ha hb).1
  · exact le_trans (b03_f2_lucasU_mono_params ha hb 3)
      (b03_f2_lucasU_mono a b (le_trans (Nat.le_succ 1) ha) hd)
  · exact le_trans (b03_f2_lucasU_mono_params ha hb 4) (b03_f2_lucasU_mono a b ha hd)
  · exact le_trans (b03_f2_lucasU_mono_params ha (Nat.zero_le b) 2)
      (b03_f2_lucasU_mono a b (le_trans (Nat.succ_pos 4) ha) hd)
}

/-- Whenever `5 ≤ U_d(a, b)` (even if `a = 0` or `b = 0`), `U_{m+2} = 0 ∨ 2^(m/2) ≤ U_{m+2}`. -/
lemma b03_f4_lucasU_ge_five_exp_or_zero (a b d m : ℕ) (h5 : 5 ≤ b03_f2_lucasU a b d) :
    b03_f2_lucasU a b (m + 2) = 0 ∨ 2 ^ (m / 2) ≤ b03_f2_lucasU a b (m + 2) := by {
  have h2 : 2 ≤ a + b := by {
    by_contra hlt
    have hle1 : ∀ k, b03_f2_lucasU a b k ≤ 1 ∧ b03_f2_lucasU a b (k + 1) ≤ 1 := fun k => by {
      induction k with
      | zero => exact ⟨Nat.zero_le 1, le_rfl⟩
      | succ k ih =>
        refine ⟨ih.2, le_trans (Nat.add_le_add (Nat.mul_le_mul_left a ih.2)
          (Nat.mul_le_mul_left b ih.1)) (by {
            simpa [Nat.mul_one] using Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt) })⟩
    }
    exact Nat.not_succ_le_zero 3 (Nat.le_of_succ_le_succ (le_trans h5 (hle1 d).1))
  }
  have hC : 2 ≤ a * a + b := le_trans h2 (Nat.add_le_add_right (Nat.le_mul_self a) b)
  let P j := (a = 0 ∧ b03_f2_lucasU a b (j + 2) = 0) ∨ 2 ^ (j / 2) ≤ b03_f2_lucasU a b (j + 2)
  have hstep : ∀ k, P k ∧ P (k + 1) := fun k => by {
    induction k with
    | zero =>
      have hU2 : b03_f2_lucasU a b 2 = a := by { simp [b03_f2_lucasU] }
      refine ⟨(Nat.eq_zero_or_pos a).elim (fun h0 => Or.inl ⟨h0, hU2.trans h0⟩)
          (fun hp => Or.inr (hU2.symm ▸ hp)),
        Or.inr (by { simpa [b03_f2_lucasU] using le_trans (Nat.le_succ 1) hC })⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hid : b03_f2_lucasU a b (k + 4) =
          (a * a + b) * b03_f2_lucasU a b (k + 2) + a * b * b03_f2_lucasU a b (k + 1) := by {
        conv_lhs => rw [b03_f2_lucasU, b03_f2_lucasU]
        ring
      }
      dsimp only [P]
      rw [hid]
      rcases ih.1 with ⟨rfl, hz⟩ | hpow
      · exact Or.inl ⟨rfl, by { rw [hz, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul] }⟩
      · rw [Nat.add_div_right k Nat.zero_lt_two, pow_succ']
        exact Or.inr (le_trans (Nat.mul_le_mul hC hpow) (Nat.le_add_right _ _))
  }
  exact (hstep m).1.imp_left And.right
}

/-- Whenever `5 ≤ U_d(a, b)`, `b03_f4_lucasStrideSet a b d ∩ [0, 2^K]` has cover size `≤ 2K + 7`. -/
theorem b03_f4_lucasStride_cover_bound (a b d K : ℕ) (h5 : 5 ≤ b03_f2_lucasU a b d) :
    (∀ x ∈ b03_f4_lucasStrideSet a b d, x ≤ 2 ^ K →
      x ∈ Finset.range 3 ∪ (Finset.range (2 * K + 4)).image (b03_f2_lucasU a b)) ∧
    (Finset.range 3 ∪ (Finset.range (2 * K + 4)).image (b03_f2_lucasU a b)).card ≤
      2 * K + 7 := by {
  refine ⟨fun x hx hle => ?_, le_trans (Finset.card_union_le _ _) (by {
    rw [Finset.card_range]
    exact le_trans (Nat.add_le_add_left (le_trans Finset.card_image_le
      (le_of_eq (Finset.card_range (2 * K + 4)))) 3) (le_of_eq (by { ring })) })⟩
  rcases hx with hx2 | ⟨k, rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hx2))
  · rcases lt_or_ge (d * k) (2 * K + 4) with hlt | hge
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d * k, Finset.mem_range.mpr hlt, rfl⟩)
    · rcases Nat.exists_eq_add_of_le hge with ⟨r, hr⟩
      rw [hr, (by { ring } : 2 * K + 4 + r = (2 * K + 2 + r) + 2)] at hle ⊢
      rcases b03_f4_lucasU_ge_five_exp_or_zero a b d (2 * K + 2 + r) h5 with hz | hpow
      · exact hz.symm ▸ Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.succ_pos 2))
      · have hdiv : K + 1 ≤ (2 * K + 2 + r) / 2 :=
          (Nat.mul_div_cancel_left (K + 1) Nat.zero_lt_two).symm ▸ Nat.div_le_div_right
            (le_trans (le_of_eq (by { ring })) (Nat.le_add_right (2 * K + 2) r))
        exact False.elim (Nat.lt_irrefl (2 ^ K) (lt_of_lt_of_le
          (lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self K))
            (Nat.pow_le_pow_right Nat.zero_lt_two hdiv)) (le_trans hpow hle)))
}

/-- **Unconditional Refutation**: `5 ≤ U_d(a, b)` refutes `vanEckNthTerm` & `IsVanEckFrom g 0`. -/
theorem b03_f4_lucasStride_refuted (a b d : ℕ) (h5 : 5 ≤ b03_f2_lucasU a b d) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d) ∧
    (∀ N_0, ∃ m > N_0, vanEckNthTerm m ∉ b03_f4_lucasStrideSet a b d) ∧
    (∀ g : ℕ → ℕ, g 0 = 0 → IsVanEckFrom g 0 →
      ¬ (∃ N_0, ∀ m > N_0, g m ∈ b03_f4_lucasStrideSet a b d)) := by {
  have hnot := sublinear_modOneTwoSet_impossible (b03_f4_lucasStrideSet a b d)
    (fun K => Finset.range 3 ∪ (Finset.range (2 * K + 4)).image (b03_f2_lucasU a b))
    (b03_f2_lucasU a b d) 2 7 h5 (fun _ hx => b03_f4_lucasStrideSet_sub_modOneTwoSet a b d hx)
    (fun K x hx hle => (b03_f4_lucasStride_cover_bound a b d K h5).1 x hx hle)
    (fun K => (b03_f4_lucasStride_cover_bound a b d K h5).2)
  refine ⟨hnot, fun N_0 => by_contra (fun h => hnot ⟨N_0, fun m hm => by_contra
      (fun hnm => h ⟨m, hm, hnm⟩)⟩), fun g hg0 hrec ⟨N_0, htail⟩ => ?_⟩
  have hlast : ∀ m v, (∀ i < m, g i = vanEckNthTerm i) →
      lastOccBeforeFn g m v = lastOccBeforeFn vanEckNthTerm m v := fun m v heq => by {
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [lastOccBeforeFn, heq k (Nat.lt_succ_self k),
        ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))]
  }
  have hgv : ∀ n, g n = vanEckNthTerm n := fun n => Nat.strong_induction_on n (fun k ih => by {
    cases k with
    | zero => exact hg0
    | succ m =>
      rw [hrec m (Nat.zero_le m), vanEckNthTerm_isVanEckFrom 0 m (Nat.zero_le m),
        ih m (Nat.lt_succ_self m), hlast m _ (fun i hi => ih i (Nat.lt_succ_of_lt hi))]
  })
  exact hnot ⟨N_0, fun m hm => hgv m ▸ htail m hm⟩
}

/-- **Pell, Jacobsthal, Fibonacci & Large-`a` Corollaries**: refutes `(2,1)` (`d≥3`), `(1,2)`
(`d≥4`), `(1,1)` (`d≥5`, equal to `b03_f1_fibStrideSet d`), and all `5 ≤ a, 2 ≤ d`. -/
theorem b03_f4_pell_jacobsthal_fib_corollaries :
    (∀ d, 3 ≤ d → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 2 1 d) ∧
    (∀ d, 4 ≤ d → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet 1 2 d) ∧
    (∀ d, 5 ≤ d → b03_f4_lucasStrideSet 1 1 d = b03_f1_fibStrideSet d ∧
      ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) ∧
    (∀ a b d, 5 ≤ a → 2 ≤ d →
      ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f4_lucasStrideSet a b d) := by {
  refine ⟨fun d hd => (b03_f4_lucasStride_refuted 2 1 d
      (b03_f4_lucasU_ge_five_criteria 2 1 d (Or.inr (Or.inl ⟨le_rfl, le_rfl, hd⟩)))).1,
    fun d hd => (b03_f4_lucasStride_refuted 1 2 d
      (b03_f4_lucasU_ge_five_criteria 1 2 d (Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl, hd⟩))))).1,
    fun d hd => ?_,
    fun a b d ha hd => (b03_f4_lucasStride_refuted a b d
      (b03_f4_lucasU_ge_five_criteria a b d (Or.inr (Or.inr (Or.inr ⟨ha, hd⟩))))).1⟩
  have heq : b03_f4_lucasStrideSet 1 1 d = b03_f1_fibStrideSet d := Set.ext (fun x => by {
    simp only [b03_f4_lucasStrideSet, b03_f1_fibStrideSet, Set.mem_setOf_eq,
      b03_f2_lucasU_one_one_eq_fib] })
  exact ⟨heq, heq ▸ (b03_f4_lucasStride_refuted 1 1 d
    (b03_f4_lucasU_ge_five_criteria 1 1 d (Or.inl ⟨le_rfl, le_rfl, hd⟩))).1⟩
}
