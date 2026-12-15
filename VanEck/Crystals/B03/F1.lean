/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Crystal B03 / Facet F1 — Transparent Fibonacci Addition, Stride Divisibility, and
`ModOneTwoSet` Embedding for Fibonacci Stride Sublattices (`{0, 1, 2} ∪ {F_{d*k}}`).

Exports (root-level `b03_f1_...` declarations, transparent structural proofs only):
1. `b03_f1_fib_small_values`: `Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5`.
2. `b03_f1_fib_ge_five`: `∀ d, 5 ≤ d → 5 ≤ Nat.fib d`.
3. `b03_f1_fib_dvd_add`: `∀ d n, Nat.fib d ∣ Nat.fib n → Nat.fib d ∣ Nat.fib (n + d)`.
4. `b03_f1_fib_mul_dvd`: `∀ d k, Nat.fib d ∣ Nat.fib (d * k)`.
5. `b03_f1_fibStrideSet`: `{x | x ≤ 2 ∨ ∃ k, x = Nat.fib (d * k)}`.
6. `b03_f1_fibStrideSet_sub_modOneTwoSet`: `b03_f1_fibStrideSet d ⊆ ModOneTwoSet (Nat.fib d)`
   and `b03_f1_fibStrideSet d ⊆ FibonacciSet`.
7. `b03_f1_fibStrideSet_sublinear_hull`: combined `d ≥ 5` hub packaging `5 ≤ Nat.fib d`,
   `ModOneTwoSet` / `FibonacciSet ∪ {2}` embeddings, and `fibFinset` logarithmic cover data.
-/
import Roads.Road05_ForbiddenSetsAndPalettes

/-!
## Section 1: Small Fibonacci Values, Monotonicity Floor, and Transparent Stride Divisibility
-/

/-- Explicit small Fibonacci values `F_3 = 2`, `F_4 = 3`, and `F_5 = 5` via `Nat.fib_add_two`. -/
theorem b03_f1_fib_small_values :
    Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 := by {
  have h3 : Nat.fib 3 = 2 := by {
    change Nat.fib (1 + 2) = 1 + 1
    rw [Nat.fib_add_two, Nat.fib_one, Nat.fib_two]
  }
  have h4 : Nat.fib 4 = 3 := by {
    change Nat.fib (2 + 2) = 1 + 2
    rw [Nat.fib_add_two, Nat.fib_two, h3]
  }
  have h5 : Nat.fib 5 = 5 := by {
    change Nat.fib (3 + 2) = 2 + 3
    rw [Nat.fib_add_two, h3, h4]
  }
  exact ⟨h3, h4, h5⟩
}

/-- Every Fibonacci number of index `d ≥ 5` satisfies `5 ≤ Nat.fib d` (modulus threshold for
`sublinear_modOneTwoSet_impossible`). -/
theorem b03_f1_fib_ge_five (d : ℕ) (hd : 5 ≤ d) : 5 ≤ Nat.fib d := by {
  calc 5 = Nat.fib 5 := b03_f1_fib_small_values.2.2.symm
    _ ≤ Nat.fib d := Nat.fib_mono hd
}

/-- Transparent Fibonacci addition divisibility step: if `F_d ∣ F_n`, then `F_d ∣ F_{n + d}`. -/
theorem b03_f1_fib_dvd_add (d n : ℕ) (h : Nat.fib d ∣ Nat.fib n) :
    Nat.fib d ∣ Nat.fib (n + d) := by {
  cases d with
  | zero =>
    rw [Nat.add_zero]
    exact h
  | succ m =>
    change Nat.fib (m + 1) ∣ Nat.fib (n + m + 1)
    rw [Nat.fib_add]
    refine Nat.dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left h (Nat.fib m)
    · exact Nat.dvd_mul_left (Nat.fib (m + 1)) (Nat.fib (n + 1))
}

/-- **Fibonacci Stride Divisibility**: for all `d, k : ℕ`, `Nat.fib d ∣ Nat.fib (d * k)`. -/
theorem b03_f1_fib_mul_dvd (d k : ℕ) : Nat.fib d ∣ Nat.fib (d * k) := by {
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.fib_zero]
    exact Nat.dvd_zero (Nat.fib d)
  | succ k ih =>
    rw [Nat.mul_succ]
    exact b03_f1_fib_dvd_add d (d * k) ih
}

/-!
## Section 2: Fibonacci Stride Sublattices & `ModOneTwoSet` / `FibonacciSet` Embeddings
-/

/-- The stride-`d` Fibonacci sublattice palette `{0, 1, 2} ∪ {F_{d * k} : k ∈ ℕ}`. -/
def b03_f1_fibStrideSet (d : ℕ) : Set ℕ := {x | x ≤ 2 ∨ ∃ k, x = Nat.fib (d * k)}

/-- **Stride Sublattice Embeddings**: for every stride `d`, `b03_f1_fibStrideSet d` embeds both
into `ModOneTwoSet (Nat.fib d)` and into `FibonacciSet`. -/
theorem b03_f1_fibStrideSet_sub_modOneTwoSet (d : ℕ) :
    b03_f1_fibStrideSet d ⊆ ModOneTwoSet (Nat.fib d) ∧
      b03_f1_fibStrideSet d ⊆ FibonacciSet := by {
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with hle | ⟨k, rfl⟩
    · exact Or.inl hle
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (b03_f1_fib_mul_dvd d k))
  · intro x hx
    rcases hx with hle | ⟨k, rfl⟩
    · match x, hle with
      | 0, _ => exact ⟨0, Nat.fib_zero.symm⟩
      | 1, _ => exact ⟨1, Nat.fib_one.symm⟩
      | 2, _ => exact ⟨3, b03_f1_fib_small_values.1.symm⟩
      | n + 3, hge =>
        exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 n) hge))
    · exact ⟨d * k, rfl⟩
}

/-- **Layer-2 Sublinear Hull Hub**: for every stride `d ≥ 5`, packages the modulus lower bound
`5 ≤ Nat.fib d`, the `ModOneTwoSet (Nat.fib d)` and `FibonacciSet ∪ {2} = FibonacciSet`
inclusions, and the `2 * K + 5` finite cover `fibFinset K`. -/
theorem b03_f1_fibStrideSet_sublinear_hull (d : ℕ) (hd : 5 ≤ d) :
    5 ≤ Nat.fib d ∧
      b03_f1_fibStrideSet d ⊆ ModOneTwoSet (Nat.fib d) ∧
      b03_f1_fibStrideSet d ⊆ FibonacciSet ∪ ({2} : Set ℕ) ∧
      FibonacciSet ∪ ({2} : Set ℕ) = FibonacciSet ∧
      (∀ K x, x ∈ b03_f1_fibStrideSet d → x ≤ 2 ^ K → x ∈ fibFinset K) ∧
      (∀ K, (fibFinset K).card ≤ 2 * K + 5) := by {
  have hsub := b03_f1_fibStrideSet_sub_modOneTwoSet d
  have htwo : (2 : ℕ) ∈ FibonacciSet := ⟨3, b03_f1_fib_small_values.1.symm⟩
  have hunion : FibonacciSet ∪ ({2} : Set ℕ) = FibonacciSet :=
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr htwo)
  refine ⟨b03_f1_fib_ge_five d hd, hsub.1, ?_, hunion, ?_, ?_⟩
  · exact Set.Subset.trans hsub.2 Set.subset_union_left
  · intro K x hx hle
    exact (mem_fibFinset_and_card K x (hsub.2 hx) hle).1
  · intro K
    exact (mem_fibFinset_and_card K 0 ⟨0, Nat.fib_zero.symm⟩ (Nat.zero_le (2 ^ K))).2
}
