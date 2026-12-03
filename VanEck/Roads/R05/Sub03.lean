/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 05.03 — Multi-Modulus Pisano Sieve on `FibonacciSet` & Missing-Residue Subpalettes.
-/
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R05Sub03

/-- Pisano Period Reduction: if `M ∣ F_P` and `F_{P - 1} ≡ 1 (mod M)` (`P ≥ 1`), then
`F_n % M = F_{n % P} % M` for all `n`. -/
lemma fib_mod_periodic_of_pisano (M P : ℕ) (hP : 1 ≤ P)
    (h0 : Nat.fib P % M = 0) (h1 : Nat.fib (P - 1) % M = 1 % M) (n : ℕ) :
    Nat.fib n % M = Nat.fib (n % P) % M := by {
  have hstep : ∀ m, Nat.fib (m + P) % M = Nat.fib m % M := by {
    intro m
    have heq : m + P = m + (P - 1) + 1 := by { omega }
    have hp1 : P - 1 + 1 = P := by { omega }
    rw [heq, Nat.fib_add m (P - 1), hp1, Nat.add_mod]
    have hm0 : (Nat.fib (m + 1) * Nat.fib P) % M = 0 := by {
      rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    }
    have hm1 : (Nat.fib m * Nat.fib (P - 1)) % M = Nat.fib m % M := by {
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, Nat.mul_one]
    }
    rw [hm0, hm1, Nat.add_zero, Nat.mod_mod]
  }
  refine Nat.strong_induction_on n (fun k ih => ?_)
  by_cases hlt : k < P
  · rw [Nat.mod_eq_of_lt hlt]
  · have hsub : k = (k - P) + P := by { omega }
    have hmod : k % P = (k - P) % P := by {
      conv_lhs => rw [hsub]
      exact Nat.add_mod_right (k - P) P
    }
    calc Nat.fib k % M = Nat.fib ((k - P) + P) % M := by { rw [← hsub] }
      _ = Nat.fib (k - P) % M := hstep (k - P)
      _ = Nat.fib ((k - P) % P) % M := ih (k - P) (by { omega })
      _ = Nat.fib (k % P) % M := by { rw [← hmod] }
}

/-- Finite Pisano Image: under period `P`, `FibonacciSet % M` equals `{F_k % M | k < P}`. -/
theorem fibonacciSet_mod_iff_pisano_range (M P r : ℕ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (h0 : Nat.fib P % M = 0) (h1 : Nat.fib (P - 1) % M = 1 % M) :
    (∃ x ∈ FibonacciSet, x % M = r) ↔
      r < M ∧ ∃ k ∈ Finset.range P, Nat.fib k % M = r := by {
  constructor
  · rintro ⟨x, ⟨n, rfl⟩, hmod⟩
    refine ⟨hmod ▸ Nat.mod_lt (Nat.fib n) hM, n % P, Finset.mem_range.mpr (Nat.mod_lt n hP), ?_⟩
    rw [← fib_mod_periodic_of_pisano M P hP h0 h1 n]
    exact hmod
  · rintro ⟨_, k, _, hk⟩
    exact ⟨Nat.fib k, ⟨k, rfl⟩, hk⟩
}

/-- **Exact Pisano Mod-`11` Sieve (`π(11) = 10`, `4` Missing Classes `{4, 6, 7, 9}`)**: no Fibonacci
number is `4, 6, 7,` or `9` mod `11`, and the `7` remaining classes `{0,1,2,3,5,8,10}` occur. -/
theorem mem_fibonacciSet_mod_eleven_sieve :
    (∀ x ∈ FibonacciSet, x % 11 ≠ 4 ∧ x % 11 ≠ 6 ∧ x % 11 ≠ 7 ∧ x % 11 ≠ 9) ∧
      ∀ r, (∃ x ∈ FibonacciSet, x % 11 = r) ↔
        r < 11 ∧ r ∉ ({4, 6, 7, 9} : Finset ℕ) := by {
  have hfin : ∀ u < 11, (∃ k ∈ Finset.range 10, Nat.fib k % 11 = u) ↔
      u ∉ ({4, 6, 7, 9} : Finset ℕ) := by { decide }
  have hiff : ∀ r, (∃ x ∈ FibonacciSet, x % 11 = r) ↔
      r < 11 ∧ r ∉ ({4, 6, 7, 9} : Finset ℕ) := fun r =>
    (fibonacciSet_mod_iff_pisano_range 11 10 r (by { decide }) (by { decide }) (by { decide })
      (by { decide })).trans (and_congr_right (hfin r))
  refine ⟨fun x hx => ⟨fun e => ((hiff 4).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((hiff 6).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((hiff 7).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((hiff 9).mp ⟨x, hx, e⟩).2 (by { decide })⟩, hiff⟩
}

/-- **Pisano Mod-`9` Completeness vs Mod-`18` `7`-Class Sieve**: `FibonacciSet` hits all `9` classes
mod `9` (`F_7 = 13 ≡ 4`, `F_5 = 5 ≡ 5`), yet misses `{4, 6, 7, 9, 11, 12, 14}` mod `18`. -/
theorem mem_fibonacciSet_mod_nine_and_eighteen_sieve :
    (Nat.fib 7 % 9 = 4 ∧ Nat.fib 5 % 9 = 5) ∧
      (∀ r, (∃ x ∈ FibonacciSet, x % 9 = r) ↔ r < 9) ∧
      (∀ x ∈ FibonacciSet, x % 18 ∉ ({4, 6, 7, 9, 11, 12, 14} : Finset ℕ)) ∧
      ∀ r, (∃ x ∈ FibonacciSet, x % 18 = r) ↔
        r < 18 ∧ r ∉ ({4, 6, 7, 9, 11, 12, 14} : Finset ℕ) := by {
  have hf9 : ∀ u < 9, ∃ k ∈ Finset.range 24, Nat.fib k % 9 = u := by { decide }
  have h9 : ∀ r, (∃ x ∈ FibonacciSet, x % 9 = r) ↔ r < 9 := fun r =>
    (fibonacciSet_mod_iff_pisano_range 9 24 r (by { decide }) (by { decide }) (by { decide })
      (by { decide })).trans ⟨fun h => h.1, fun hr => ⟨hr, hf9 r hr⟩⟩
  have hf18 : ∀ u < 18, (∃ k ∈ Finset.range 24, Nat.fib k % 18 = u) ↔
      u ∉ ({4, 6, 7, 9, 11, 12, 14} : Finset ℕ) := by { decide }
  have h18 : ∀ r, (∃ x ∈ FibonacciSet, x % 18 = r) ↔
      r < 18 ∧ r ∉ ({4, 6, 7, 9, 11, 12, 14} : Finset ℕ) := fun r =>
    (fibonacciSet_mod_iff_pisano_range 18 24 r (by { decide }) (by { decide }) (by { decide })
      (by { decide })).trans (and_congr_right (hf18 r))
  exact ⟨by { decide }, h9, fun x hx hmem => ((h18 (x % 18)).mp ⟨x, hx, rfl⟩).2 hmem, h18⟩
}

/-- **Exact Pisano Mod-`16` (`5` Missing) & Mod-`24` (`11` Missing) Sieves**: mod `16` misses
exactly `{4, 6, 10, 12, 14}` (`F_{11} ≡ 9, F_{16} ≡ 11`), while mod `24` misses `11` classes. -/
theorem mem_fibonacciSet_mod_sixteen_and_twentyfour_sieve :
    (Nat.fib 11 % 16 = 9 ∧ Nat.fib 16 % 16 = 11) ∧
      (∀ x ∈ FibonacciSet,
        x % 16 ≠ 4 ∧ x % 16 ≠ 6 ∧ x % 16 ≠ 10 ∧ x % 16 ≠ 12 ∧ x % 16 ≠ 14) ∧
      (∀ r, (∃ x ∈ FibonacciSet, x % 16 = r) ↔
        r < 16 ∧ r ∉ ({4, 6, 10, 12, 14} : Finset ℕ)) ∧
      ∀ r, (∃ x ∈ FibonacciSet, x % 24 = r) ↔
        r < 24 ∧ r ∉ ({4, 6, 9, 11, 12, 14, 15, 18, 19, 20, 22} : Finset ℕ) := by {
  have hf16 : ∀ u < 16, (∃ k ∈ Finset.range 24, Nat.fib k % 16 = u) ↔
      u ∉ ({4, 6, 10, 12, 14} : Finset ℕ) := by { decide }
  have h16 : ∀ r, (∃ x ∈ FibonacciSet, x % 16 = r) ↔
      r < 16 ∧ r ∉ ({4, 6, 10, 12, 14} : Finset ℕ) := fun r =>
    (fibonacciSet_mod_iff_pisano_range 16 24 r (by { decide }) (by { decide }) (by { decide })
      (by { decide })).trans (and_congr_right (hf16 r))
  have hf24 : ∀ u < 24, (∃ k ∈ Finset.range 24, Nat.fib k % 24 = u) ↔
      u ∉ ({4, 6, 9, 11, 12, 14, 15, 18, 19, 20, 22} : Finset ℕ) := by { decide }
  have h24 : ∀ r, (∃ x ∈ FibonacciSet, x % 24 = r) ↔
      r < 24 ∧ r ∉ ({4, 6, 9, 11, 12, 14, 15, 18, 19, 20, 22} : Finset ℕ) := fun r =>
    (fibonacciSet_mod_iff_pisano_range 24 24 r (by { decide }) (by { decide }) (by { decide })
      (by { decide })).trans (and_congr_right (hf24 r))
  refine ⟨by { decide }, fun x hx => ⟨fun e => ((h16 4).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((h16 6).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((h16 10).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((h16 12).mp ⟨x, hx, e⟩).2 (by { decide }),
    fun e => ((h16 14).mp ⟨x, hx, e⟩).2 (by { decide })⟩, h16, h24⟩
}

/-- **Optimal `M ≤ 32` Pisano Sieve (`M = 29`, `π(29) = 14`, `19/29` Missing)**: mod `29`,
`FibonacciSet` hits only `{0, 1, 2, 3, 5, 8, 13, 21, 26, 28}`, omitting `19` classes. -/
theorem mem_fibonacciSet_mod_twentynine_sieve :
    ({r ∈ Finset.range 29 | r ∉ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ)}).card = 19 ∧
      (∀ x ∈ FibonacciSet, x % 29 ∈ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ)) ∧
      ∀ r, (∃ x ∈ FibonacciSet, x % 29 = r) ↔
        r ∈ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ) := by {
  have hf29 : ∀ u < 29, (∃ k ∈ Finset.range 14, Nat.fib k % 29 = u) ↔
      u ∈ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ) := by { decide }
  have hlt : ∀ u ∈ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ), u < 29 := by { decide }
  have h29 : ∀ r, (∃ x ∈ FibonacciSet, x % 29 = r) ↔
      r ∈ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ) := fun r =>
    (fibonacciSet_mod_iff_pisano_range 29 14 r (by { decide }) (by { decide }) (by { decide })
      (by { decide })).trans
      ⟨fun h => (hf29 r h.1).mp h.2, fun hm => ⟨hlt r hm, (hf29 r (hlt r hm)).mpr hm⟩⟩
  exact ⟨by { decide }, fun x hx => (h29 (x % 29)).mp ⟨x, hx, rfl⟩, h29⟩
}

/-- **Pisano Entry-Point Divisibility Upgrade**: on `FibonacciSet`, divisibility by `4` upgrades to
`8` (`F_6`), divisibility by `9, 16, 18,` or `24` upgrades to `144` (`F_{12}`), and `11` to `55`. -/
theorem mem_fibonacciSet_entry_divisibility_upgrade {x : ℕ} (hx : x ∈ FibonacciSet) :
    (x % 4 = 0 ↔ x % 8 = 0) ∧
      (x % 9 = 0 ↔ x % 144 = 0) ∧ (x % 16 = 0 ↔ x % 144 = 0) ∧
      (x % 18 = 0 ↔ x % 144 = 0) ∧ (x % 24 = 0 ↔ x % 144 = 0) ∧
      (x % 11 = 0 ↔ x % 55 = 0) := by {
  rcases hx with ⟨n, rfl⟩
  rw [fib_mod_periodic_of_pisano 4 12 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 8 12 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 9 24 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 16 24 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 18 24 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 24 24 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 144 24 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 11 20 (by { decide }) (by { decide }) (by { decide }) n,
    fib_mod_periodic_of_pisano 55 20 (by { decide }) (by { decide }) (by { decide }) n]
  have hf12 : ∀ k < 12, Nat.fib k % 4 = 0 ↔ Nat.fib k % 8 = 0 := by { decide }
  have hf24 : ∀ k < 24, (Nat.fib k % 9 = 0 ↔ Nat.fib k % 144 = 0) ∧
      (Nat.fib k % 16 = 0 ↔ Nat.fib k % 144 = 0) ∧
      (Nat.fib k % 18 = 0 ↔ Nat.fib k % 144 = 0) ∧
      (Nat.fib k % 24 = 0 ↔ Nat.fib k % 144 = 0) := by { decide }
  have hf20 : ∀ k < 20, Nat.fib k % 11 = 0 ↔ Nat.fib k % 55 = 0 := by { decide }
  have c24 := hf24 (n % 24) (Nat.mod_lt n (by { decide }))
  exact ⟨hf12 (n % 12) (Nat.mod_lt n (by { decide })), c24.1, c24.2.1, c24.2.2.1, c24.2.2.2,
    hf20 (n % 20) (Nat.mod_lt n (by { decide }))⟩
}

/-- **Multi-Modulus Consecutive-Gap Sieve**: in any `FibonacciSet` tail, every consecutive return
gap `q - p` obeys the Pisano sieves modulo `11, 16, 18, 24,` and `29`. -/
theorem fib_tail_multi_modulus_consec_gap_sieve (N_0 v p q : ℕ)
    (h_fib : ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet)
    (hq : N_0 ≤ q) (hc : IsConsecValOcc v p q) :
    ((q - p) % 11 ≠ 4 ∧ (q - p) % 11 ≠ 6 ∧ (q - p) % 11 ≠ 7 ∧ (q - p) % 11 ≠ 9) ∧
      ((q - p) % 16 ≠ 4 ∧ (q - p) % 16 ≠ 6 ∧ (q - p) % 16 ≠ 10 ∧
        (q - p) % 16 ≠ 12 ∧ (q - p) % 16 ≠ 14) ∧
      (q - p) % 18 ∉ ({4, 6, 7, 9, 11, 12, 14} : Finset ℕ) ∧
      (q - p) % 24 ∉ ({4, 6, 9, 11, 12, 14, 15, 18, 19, 20, 22} : Finset ℕ) ∧
      (q - p) % 29 ∈ ({0, 1, 2, 3, 5, 8, 13, 21, 26, 28} : Finset ℕ) := by {
  have hmem : q - p ∈ FibonacciSet := by {
    have h1 := h_fib (q + 1) (by { omega })
    rw [consecValOcc_next_eq hc] at h1
    exact h1
  }
  exact ⟨mem_fibonacciSet_mod_eleven_sieve.1 (q - p) hmem,
    mem_fibonacciSet_mod_sixteen_and_twentyfour_sieve.2.1 (q - p) hmem,
    mem_fibonacciSet_mod_nine_and_eighteen_sieve.2.2.1 (q - p) hmem,
    fun h24 => ((mem_fibonacciSet_mod_sixteen_and_twentyfour_sieve.2.2.2 ((q - p) % 24)).mp
      ⟨q - p, hmem, rfl⟩).2 h24,
    mem_fibonacciSet_mod_twentynine_sieve.2.1 (q - p) hmem⟩
}

/-- **Universal Pisano Missing-Residue Subpalette Exclusion (`∀ M ≥ 4`)**: for every `M ≥ 4` and
missing set `E` (`∀ x ∈ FibonacciSet, x % M ∉ E`), `{x ∈ FibonacciSet | x ≤ 2 ∨ x % M ∈ {0} ∪ E}`
cannot contain an eventual tail of `vanEckNthTerm`. -/
theorem vanEck_not_eventually_fib_mod_or_missing_subpalette (M : ℕ) (E : Set ℕ) (hM : 4 ≤ M)
    (h_miss : ∀ x ∈ FibonacciSet, x % M ∉ E) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet ∧
        (vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m % M = 0 ∨ vanEckNthTerm m % M ∈ E)) := by {
  rcases eq_or_lt_of_le hM with rfl | hM5
  · rintro ⟨N_0, h_pal⟩
    refine vanEck_not_eventually_fib_mod_eight_subpalette ⟨N_0, fun m hm => ?_⟩
    rcases h_pal m hm with ⟨hfib, hle | hdiv4 | hE⟩
    · exact ⟨hfib, Or.inl hle⟩
    · exact ⟨hfib, Or.inr ((mem_fibonacciSet_entry_divisibility_upgrade hfib).1.mp hdiv4)⟩
    · exact False.elim (h_miss _ hfib hE)
  · let S : Set ℕ := {x | x ∈ FibonacciSet ∧ (x ≤ 2 ∨ x % M = 0 ∨ x % M ∈ E)}
    refine sublinear_modOneTwoSet_impossible S fibFinset M 2 5 (by { omega }) ?_
      (fun K x hx hle => (mem_fibFinset_and_card K x hx.1 hle).1)
      (fun K => (mem_fibFinset_and_card K 0 ⟨0, rfl⟩ (Nat.zero_le _)).2)
    intro x hx
    rcases hx with ⟨hfib, hle | hdiv | hE⟩
    · exact Or.inl hle
    · exact Or.inr hdiv
    · exact False.elim (h_miss x hfib hE)
}

/-- **Unconditional Refutation of Mod-`9`, Mod-`11`, and Missing-Residue `11`/`16` Subpalettes**:
refutes `{x ∈ FibonacciSet | x ≤ 2 ∨ x % 9 = 0}` and `{x ∈ FibonacciSet | x ≤ 2 ∨ x % 11 = 0}`,
together with their `5`-class mod-`11` and `6`-class mod-`16` Pisano expansions. -/
theorem vanEck_not_eventually_fib_nine_eleven_sixteen_subpalettes :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet ∧
        (vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m % 9 = 0)) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet ∧
        (vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m % 11 = 0)) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet ∧
        (vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m % 11 ∈ ({0, 4, 6, 7, 9} : Finset ℕ))) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ FibonacciSet ∧
        (vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m % 16 ∈ ({0, 4, 6, 10, 12, 14} : Finset ℕ))) := by {
  have h9 := vanEck_not_eventually_fib_mod_or_missing_subpalette 9 ∅ (by { decide })
    (fun _ _ h => h)
  have h11_raw := vanEck_not_eventually_fib_mod_or_missing_subpalette 11
    (({4, 6, 7, 9} : Finset ℕ) : Set ℕ) (by { decide })
    (fun x hx hmem => ((mem_fibonacciSet_mod_eleven_sieve.2 (x % 11)).mp ⟨x, hx, rfl⟩).2 hmem)
  have h16_raw := vanEck_not_eventually_fib_mod_or_missing_subpalette 16
    (({4, 6, 10, 12, 14} : Finset ℕ) : Set ℕ) (by { decide })
    (fun x hx hmem =>
      ((mem_fibonacciSet_mod_sixteen_and_twentyfour_sieve.2.2.1 (x % 16)).mp ⟨x, hx, rfl⟩).2 hmem)
  refine ⟨fun ⟨N_0, h⟩ => h9 ⟨N_0, fun m hm => ⟨(h m hm).1, (h m hm).2.imp_right Or.inl⟩⟩,
    fun ⟨N_0, h⟩ => h11_raw ⟨N_0, fun m hm => ⟨(h m hm).1, (h m hm).2.imp_right Or.inl⟩⟩,
    fun ⟨N_0, h⟩ => h11_raw ⟨N_0, fun m hm => ?_⟩,
    fun ⟨N_0, h⟩ => h16_raw ⟨N_0, fun m hm => ?_⟩⟩
  · rcases h m hm with ⟨hf, hle | hmem⟩
    · exact ⟨hf, Or.inl hle⟩
    · by_cases h0 : vanEckNthTerm m % 11 = 0
      · exact ⟨hf, Or.inr (Or.inl h0)⟩
      · have hsp : ∀ u ∈ ({0, 4, 6, 7, 9} : Finset ℕ), u = 0 ∨ u ∈ ({4, 6, 7, 9} : Finset ℕ) :=
          by { decide }
        exact ⟨hf, Or.inr (Or.inr ((hsp _ hmem).resolve_left h0))⟩
  · rcases h m hm with ⟨hf, hle | hmem⟩
    · exact ⟨hf, Or.inl hle⟩
    · by_cases h0 : vanEckNthTerm m % 16 = 0
      · exact ⟨hf, Or.inr (Or.inl h0)⟩
      · have hsp : ∀ u ∈ ({0, 4, 6, 10, 12, 14} : Finset ℕ),
            u = 0 ∨ u ∈ ({4, 6, 10, 12, 14} : Finset ℕ) := by { decide }
        exact ⟨hf, Or.inr (Or.inr ((hsp _ hmem).resolve_left h0))⟩
}

end R05Sub03
