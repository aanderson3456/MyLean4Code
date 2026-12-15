/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F2: Generalized Lucas Divisibility Sequences `U_n(a, b)`,
Exact Stride Divisibility `U_d ∣ U_{d * k}`, and Exponential Lower Bounds.
-/
import Roads.Road05_ForbiddenSetsAndPalettes

/-- Generalized Lucas divisibility sequence `U_n(a, b)` satisfying `U_0 = 0`, `U_1 = 1`, and
`U_{n + 2} = a * U_{n + 1} + b * U_n`. -/
def b03_f2_lucasU (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * b03_f2_lucasU a b (n + 1) + b * b03_f2_lucasU a b n

/-- At parameters `(1, 1)`, the generalized Lucas sequence recovers `Nat.fib`. -/
theorem b03_f2_lucasU_one_one_eq_fib (n : ℕ) : b03_f2_lucasU 1 1 n = Nat.fib n := by {
  have h : ∀ k, b03_f2_lucasU 1 1 k = Nat.fib k ∧
      b03_f2_lucasU 1 1 (k + 1) = Nat.fib (k + 1) := by {
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change b03_f2_lucasU 1 1 (k + 2) = Nat.fib (k + 2)
      rw [b03_f2_lucasU, Nat.one_mul, Nat.one_mul, ih.1, ih.2, Nat.fib_add_two, Nat.add_comm]
  }
  exact (h n).1
}

/-- Parameter monotonicity: increasing `a` and `b` increases every term `U_n(a, b)`. -/
lemma b03_f2_lucasU_mono_params {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (n : ℕ) :
    b03_f2_lucasU a₁ b₁ n ≤ b03_f2_lucasU a₂ b₂ n := by {
  have h : ∀ k, b03_f2_lucasU a₁ b₁ k ≤ b03_f2_lucasU a₂ b₂ k ∧
      b03_f2_lucasU a₁ b₁ (k + 1) ≤ b03_f2_lucasU a₂ b₂ (k + 1) := by {
    intro k
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change b03_f2_lucasU a₁ b₁ (k + 2) ≤ b03_f2_lucasU a₂ b₂ (k + 2)
      rw [b03_f2_lucasU, b03_f2_lucasU]
      exact Nat.add_le_add (Nat.mul_le_mul ha ih.2) (Nat.mul_le_mul hb ih.1)
  }
  exact (h n).1
}

/-- Index monotonicity: whenever `1 ≤ a`, the sequence `n ↦ U_n(a, b)` is nondecreasing. -/
theorem b03_f2_lucasU_mono (a b : ℕ) (ha : 1 ≤ a) : Monotone (b03_f2_lucasU a b) := by {
  refine monotone_nat_of_le_succ (fun n => ?_)
  cases n with
  | zero => exact Nat.zero_le 1
  | succ k =>
    change b03_f2_lucasU a b (k + 1) ≤ b03_f2_lucasU a b (k + 2)
    rw [b03_f2_lucasU]
    calc b03_f2_lucasU a b (k + 1)
      _ = 1 * b03_f2_lucasU a b (k + 1) := (Nat.one_mul _).symm
      _ ≤ a * b03_f2_lucasU a b (k + 1) := Nat.mul_le_mul_right _ ha
      _ ≤ a * b03_f2_lucasU a b (k + 1) + b * b03_f2_lucasU a b k := Nat.le_add_right _ _
}

/-- Shifted Lucas addition law:
`U_{m + n + 1}(a, b) = b * U_m(a, b) * U_n(a, b) + U_{m + 1}(a, b) * U_{n + 1}(a, b)`. -/
theorem b03_f2_lucasU_shift_add (a b m n : ℕ) :
    b03_f2_lucasU a b (m + n + 1) =
      b * b03_f2_lucasU a b m * b03_f2_lucasU a b n +
        b03_f2_lucasU a b (m + 1) * b03_f2_lucasU a b (n + 1) := by {
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add, b03_f2_lucasU, b03_f2_lucasU]
    ring
  | succ m ih =>
    have hidx : m + 1 + n + 1 = m + (n + 1) + 1 := by { ring }
    rw [hidx, ih (n + 1)]
    change b * b03_f2_lucasU a b m * b03_f2_lucasU a b (n + 1) +
        b03_f2_lucasU a b (m + 1) * b03_f2_lucasU a b (n + 2) =
      b * b03_f2_lucasU a b (m + 1) * b03_f2_lucasU a b n +
        b03_f2_lucasU a b (m + 2) * b03_f2_lucasU a b (n + 1)
    rw [b03_f2_lucasU, b03_f2_lucasU]
    ring
}

/-- Exact stride divisibility: `U_d(a, b) ∣ U_{d * k}(a, b)` for all `d` and `k`. -/
theorem b03_f2_lucasU_mul_dvd (a b d k : ℕ) :
    b03_f2_lucasU a b d ∣ b03_f2_lucasU a b (d * k) := by {
  cases d with
  | zero => rw [Nat.zero_mul]
  | succ d' =>
    induction k with
    | zero =>
      rw [Nat.mul_zero, b03_f2_lucasU]
      exact dvd_zero _
    | succ k ih =>
      have hidx : (d' + 1) * (k + 1) = (d' + 1) * k + d' + 1 := by { ring }
      rw [hidx, b03_f2_lucasU_shift_add]
      exact Nat.dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ih b) _)
        (dvd_mul_left _ _)
}

/-- Fibonacci domination and exponential lower bound: for `1 ≤ a` and `1 ≤ b`,
`Nat.fib n ≤ U_n(a, b)` and `2 ^ (n / 2) ≤ U_{n + 2}(a, b)`. -/
theorem b03_f2_lucasU_exp_lower (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.fib n ≤ b03_f2_lucasU a b n ∧ 2 ^ (n / 2) ≤ b03_f2_lucasU a b (n + 2) := by {
  have hfib : Nat.fib n ≤ b03_f2_lucasU a b n := by {
    rw [← b03_f2_lucasU_one_one_eq_fib n]
    exact b03_f2_lucasU_mono_params ha hb n
  }
  have hU2 : 1 ≤ b03_f2_lucasU a b 2 := b03_f2_lucasU_mono_params ha hb 2
  have hU3 : 2 ≤ b03_f2_lucasU a b 3 := b03_f2_lucasU_mono_params ha hb 3
  have heven : ∀ k, 2 ^ k ≤ b03_f2_lucasU a b (2 * k + 2) := by {
    intro k
    induction k with
    | zero => exact hU2
    | succ k ih =>
      have hidx : 2 * (k + 1) + 2 = 2 + (2 * k + 1) + 1 := by { ring }
      rw [pow_succ, Nat.mul_comm, hidx, b03_f2_lucasU_shift_add]
      change 2 * 2 ^ k ≤
        b * b03_f2_lucasU a b 2 * b03_f2_lucasU a b (2 * k + 1) +
          b03_f2_lucasU a b 3 * b03_f2_lucasU a b (2 * k + 2)
      calc 2 * 2 ^ k
        _ ≤ 2 * b03_f2_lucasU a b (2 * k + 2) := Nat.mul_le_mul_left 2 ih
        _ ≤ b03_f2_lucasU a b 3 * b03_f2_lucasU a b (2 * k + 2) := Nat.mul_le_mul_right _ hU3
        _ ≤ b * b03_f2_lucasU a b 2 * b03_f2_lucasU a b (2 * k + 1) +
              b03_f2_lucasU a b 3 * b03_f2_lucasU a b (2 * k + 2) := Nat.le_add_left _ _
  }
  have hstep : 2 * (n / 2) + 2 ≤ n + 2 := Nat.add_le_add_right (Nat.mul_div_le n 2) 2
  exact ⟨hfib, le_trans (heven (n / 2)) (b03_f2_lucasU_mono a b ha hstep)⟩
}
