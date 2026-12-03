/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 05.01 — Impossibility of Primorials, Double Factorials, LCM-Chains &
Divisibility-Chain Palettes (`Roads/R05/Sub01.lean`, `namespace R05Sub01`, zero `sorry`):
Hadamard-lacunary (`2 < x < y → 2 * x ≤ y`), eventual-doubling, and positive divisibility-chain
(`d k ∣ d (k + 1)`) `ModOneTwoSet M` (`M ≥ 5`) exclusion engines, refuting cumulative LCMs,
primorials, even double factorials `(2k)!! = 2^k * k!`, superfactorials, and hyperfactorials.
-/
import Roads.Road05_ForbiddenSetsAndPalettes

namespace R05Sub01

/-! ## Section 1: Hadamard-Lacunary (`2`-Ratio) Sets & Eventual-Doubling `ModOneTwoSet` Engines -/

/-- Base-`2` logarithm injectivity bound on `[3, 2^K]` for `2`-lacunary sets. -/
lemma lacunary_above_two_card_le (S : Set ℕ) (Q : Finset ℕ) (K : ℕ)
    (h_lac : ∀ x ∈ S, ∀ y ∈ S, 2 < x → x < y → 2 * x ≤ y)
    (hQ : ∀ x ∈ Q, x ∈ S ∧ 3 ≤ x ∧ x ≤ 2 ^ K) :
    Q.card ≤ K + 1 := by {
  have hlog_lt : ∀ x ∈ Q, ∀ y ∈ Q, x < y → Nat.log 2 x < Nat.log 2 y := by {
    intro x hx y hy hxy
    have hx3 : 3 ≤ x := (hQ x hx).2.1
    have h2x : 2 * x ≤ y := h_lac x (hQ x hx).1 y (hQ y hy).1 (by { omega }) hxy
    have hpow : 2 ^ (Nat.log 2 x + 1) ≤ y := by {
      rw [pow_succ, Nat.mul_comm]
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by { omega }))) h2x
    }
    exact Nat.le_log_of_pow_le (by { decide }) hpow
  }
  have hinj : Set.InjOn (Nat.log 2) (Q : Set ℕ) := fun x hx y hy heq =>
    (lt_trichotomy x y).elim (fun h => False.elim (ne_of_lt (hlog_lt x hx y hy h) heq))
      (fun h => h.elim id (fun h => False.elim (ne_of_lt (hlog_lt y hy x hx h) heq.symm)))
  have himg : Q.image (Nat.log 2) ⊆ Finset.range (K + 1) := by {
    rintro l hl
    rcases Finset.mem_image.mp hl with ⟨x, hx, rfl⟩
    have hxB := hQ x hx
    refine Finset.mem_range.mpr (by {
      by_contra hge
      have h1 : 2 ^ (K + 1) ≤ 2 ^ Nat.log 2 x := Nat.pow_le_pow_right (by { decide }) (by { omega })
      have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by { omega })
      have h3 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by { decide }) (Nat.lt_succ_self K)
      omega
    })
  }
  calc Q.card = (Q.image (Nat.log 2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (K + 1)).card := Finset.card_le_card himg
    _ = K + 1 := Finset.card_range (K + 1)
}

/-- **Hadamard-Lacunary `ModOneTwoSet` Exclusion (`M ≥ 5`)**: refutes any `S ⊆ ModOneTwoSet M`
(`M ≥ 5`) with `2 < x < y → 2 * x ≤ y` (even with `{0, 1, 2}` adjoined). -/
theorem vanEck_not_eventually_lacunary_set_modOneTwo (S : Set ℕ) (M : ℕ) (hM : 5 ≤ M)
    (h_mod : ∀ x ∈ S, x ≤ 2 ∨ x % M = 0)
    (h_lac : ∀ x ∈ S, ∀ y ∈ S, 2 < x → x < y → 2 * x ≤ y) :
    (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m ∈ S) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ S) := by {
  classical
  have hmain : ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ vanEckNthTerm m ∈ S := by {
    let Q : ℕ → Finset ℕ := fun K => (Finset.Icc 3 (2 ^ K)).filter (fun x => x ∈ S)
    refine sublinear_modOneTwoSet_impossible {x | x ≤ 2 ∨ x ∈ S}
      (fun K => Finset.range 3 ∪ Q K) M 1 4 hM (fun x hx => hx.elim Or.inl (h_mod x)) ?_ ?_
    · intro K x hx hle
      by_cases hx2 : x ≤ 2
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by { omega }))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, hle⟩, hx.resolve_left hx2⟩)
    · intro K
      have hQ : (Q K).card ≤ K + 1 := lacunary_above_two_card_le S (Q K) K h_lac (fun x hx => by {
        rcases Finset.mem_filter.mp hx with ⟨hxi, hxS⟩
        exact ⟨hxS, (Finset.mem_Icc.mp hxi).1, (Finset.mem_Icc.mp hxi).2⟩
      })
      have hc := Finset.card_union_le (Finset.range 3) (Q K)
      rw [Finset.card_range] at hc
      change (Finset.range 3 ∪ Q K).card ≤ 1 * K + 4
      omega
  }
  exact ⟨hmain, fun ⟨N_0, hS⟩ => hmain ⟨N_0, fun m hm => Or.inr (hS m hm)⟩⟩
}

/-- **Eventually-`M`-Divisible (`M ≥ 5`) Tail-Doubling Exclusion**: relaxes `2 * d k ≤ d (k + 1)`
and `M ∣ d k` to hold only from an arbitrary index threshold `k ≥ k_0`. -/
theorem vanEck_not_eventually_tail_doubling_modOneTwo (d : ℕ → ℕ) (M k_0 : ℕ) (hM : 5 ≤ M)
    (hpos : 1 ≤ d k_0) (hdbl : ∀ k ≥ k_0, 2 * d k ≤ d (k + 1))
    (hmod_hi : ∀ k ≥ k_0, d k % M = 0) (hmod_lo : ∀ k < k_0, d k ≤ 2 ∨ d k % M = 0) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = d k) := by {
  have hpow : ∀ j, 2 ^ j ≤ d (k_0 + j) := fun j => by {
    induction j with
    | zero => simpa using hpos
    | succ j ih =>
      rw [pow_succ, Nat.mul_comm, ← Nat.add_assoc]
      exact le_trans (Nat.mul_le_mul_left 2 ih) (hdbl (k_0 + j) (by { omega }))
  }
  let P_fin : ℕ → Finset ℕ := fun K => Finset.range 3 ∪ (Finset.range (k_0 + K + 1)).image d
  refine sublinear_modOneTwoSet_impossible {x | x ≤ 2 ∨ ∃ k, x = d k} P_fin M 1 (k_0 + 4) hM
    ?_ ?_ ?_
  · rintro x (hle | ⟨k, rfl⟩)
    · exact Or.inl hle
    · exact if hk : k < k_0 then hmod_lo k hk else Or.inr (hmod_hi k (by { omega }))
  · rintro K x (hx2 | ⟨k, rfl⟩) hle
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by { omega }))
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩)
      by_contra hge
      have hkeq : k_0 + (k - k_0) = k := by { omega }
      have h1 : 2 ^ (K + 1) ≤ 2 ^ (k - k_0) := Nat.pow_le_pow_right (by { decide }) (by { omega })
      have h2 : 2 ^ (k - k_0) ≤ d k := le_trans (hpow (k - k_0)) (le_of_eq (congrArg d hkeq))
      have h3 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by { decide }) (Nat.lt_succ_self K)
      omega
  · intro K
    have hc := Finset.card_union_le (Finset.range 3) ((Finset.range (k_0 + K + 1)).image d)
    have him : ((Finset.range (k_0 + K + 1)).image d).card ≤ k_0 + K + 1 :=
      le_trans Finset.card_image_le (le_of_eq (Finset.card_range (k_0 + K + 1)))
    rw [Finset.card_range] at hc
    change (Finset.range 3 ∪ (Finset.range (k_0 + K + 1)).image d).card ≤ 1 * K + (k_0 + 4)
    omega
}

/-! ## Section 2: General Divisibility-Chain Palettes (`d k ∣ d (k + 1)`) -/

/-- A positive divisibility chain `d : ℕ → ℕ` satisfies `0 < d k` and `d k ∣ d (k + 1)`. -/
def IsDivChain (d : ℕ → ℕ) : Prop := (∀ k, 0 < d k) ∧ ∀ k, d k ∣ d (k + 1)

/-- Every positive divisibility chain satisfies `i ≤ j → d i ∣ d j` and `x < y → 2 * x ≤ y` on
distinct range values. -/
lemma isDivChain_dvd_and_lacunary {d : ℕ → ℕ} (hd : IsDivChain d) :
    (∀ {i j}, i ≤ j → d i ∣ d j) ∧
      (∀ x ∈ Set.range d, ∀ y ∈ Set.range d, x < y → 2 * x ≤ y) := by {
  have hdvd : ∀ {i j}, i ≤ j → d i ∣ d j := fun {i j} hij =>
    Nat.le_induction dvd_rfl (fun k _ ih => dvd_trans ih (hd.2 k)) j hij
  refine ⟨hdvd, fun x ⟨i, hxi⟩ y ⟨j, hyj⟩ hxy => ?_⟩
  subst hxi hyj
  have hij : i ≤ j := by {
    by_contra hgt
    have hle := Nat.le_of_dvd (hd.1 i) (hdvd (by { omega } : j ≤ i))
    omega
  }
  rcases hdvd hij with ⟨q, hq⟩
  have hdj_pos : 0 < d j := hd.1 j
  have hq_ge2 : 2 ≤ q := by {
    by_contra hlt2
    rcases (by { omega } : q = 0 ∨ q = 1) with rfl | rfl
    · rw [Nat.mul_zero] at hq
      omega
    · rw [Nat.mul_one] at hq
      omega
  }
  calc 2 * d i = d i * 2 := Nat.mul_comm 2 (d i)
    _ ≤ d i * q := Nat.mul_le_mul_left (d i) hq_ge2
    _ = d j := hq.symm
}

/-- **Master Divisibility-Chain Exclusion (`M ≥ 5`)**: refutes `{x | x ≤ 2 ∨ ∃ k, x = d k}`
whenever `IsDivChain d`, `M ∣ d k_0` (`M ≥ 5`), and `d k ≤ 2 ∨ M ∣ d k` for `k < k_0`. -/
theorem vanEck_not_eventually_divChain_modOneTwo (d : ℕ → ℕ) (M k_0 : ℕ)
    (hd : IsDivChain d) (hM : 5 ≤ M) (hdvd0 : M ∣ d k_0)
    (hlo : ∀ k < k_0, d k ≤ 2 ∨ M ∣ d k) :
    (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = d k) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m = 0 ∨ ∃ k, vanEckNthTerm m = d k) := by {
  have hpair := isDivChain_dvd_and_lacunary hd
  have hmod : ∀ x ∈ Set.range d, x ≤ 2 ∨ x % M = 0 := by {
    rintro _ ⟨k, rfl⟩
    exact if hk : k < k_0 then (hlo k hk).imp id Nat.mod_eq_zero_of_dvd
      else Or.inr (Nat.mod_eq_zero_of_dvd (dvd_trans hdvd0 (hpair.1 (by { omega }))))
  }
  have hres := (vanEck_not_eventually_lacunary_set_modOneTwo (Set.range d) M hM hmod
    (fun x hx y hy _ hxy => hpair.2 x hx y hy hxy)).1
  refine ⟨fun ⟨N_0, h⟩ => hres ⟨N_0, fun m hm => (h m hm).imp id (fun ⟨k, hk⟩ => ⟨k, hk.symm⟩)⟩,
    fun ⟨N_0, h⟩ => hres ⟨N_0, fun m hm => ?_⟩⟩
  rcases h m hm with h0 | ⟨k, hk⟩
  · exact Or.inl (by { omega })
  · exact Or.inr ⟨k, hk.symm⟩
}

/-! ## Section 3: LCM-Chains, Primorials, Double Factorials, Superfactorials & Hyperfactorials -/

/-- Cumulative least common multiple `lcmChain k = lcm_{1 ≤ j ≤ k} j` (`1, 1, 2, 6, 12, 60…`). -/
def lcmChain (k : ℕ) : ℕ := (Finset.Icc 1 k).lcm id
def LcmChainSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = lcmChain k}

/-- **Cumulative LCM-Chain Exclusion**: refutes `LcmChainSet` and `{0, 1, 2} ∪ range lcmChain`. -/
theorem vanEck_not_eventually_lcmChains :
    (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = lcmChain k) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ LcmChainSet) := by {
  have hd : IsDivChain lcmChain := by {
    refine ⟨fun k => Nat.pos_of_ne_zero (fun hz => ?_),
      fun k => Finset.lcm_mono (Finset.Icc_subset_Icc_right (Nat.le_succ k))⟩
    rcases Finset.lcm_eq_zero_iff.mp hz with ⟨b, hb, hb0⟩
    have hb1 := (Finset.mem_Icc.mp hb).1
    change b = 0 at hb0
    omega
  }
  exact vanEck_not_eventually_divChain_modOneTwo lcmChain 6 3 hd
    (by { decide }) (by { decide }) (by { decide })
}

def PrimorialSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = primorial k}

/-- **Primorial Palette Exclusion**: refutes `PrimorialSet` (`∏_{p ≤ k} p`) & `{0, 1, 2}` union. -/
theorem vanEck_not_eventually_primorials :
    (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨
        ∃ k, vanEckNthTerm m = ∏ p ∈ Finset.range (k + 1) with Nat.Prime p, p) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ PrimorialSet) := by {
  have hd : IsDivChain primorial :=
    ⟨primorial_pos, fun k => primorial_dvd_primorial (Nat.le_succ k)⟩
  exact vanEck_not_eventually_divChain_modOneTwo primorial 6 3 hd
    (by { decide }) (by { decide }) (by { decide })
}

def EvenDoubleFactorialSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = (2 * k).doubleFactorial}

/-- **Even Double Factorial Exclusion (`(2k)!! = 2^k * k!`)**: refutes `EvenDoubleFactorialSet`. -/
theorem vanEck_not_eventually_even_double_factorials :
    (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = 2 ^ k * Nat.factorial k) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ EvenDoubleFactorialSet) := by {
  have hd : IsDivChain (fun k => (2 * k).doubleFactorial) := by {
    refine ⟨fun k => Nat.doubleFactorial_pos (2 * k), fun k => ?_⟩
    change (2 * k).doubleFactorial ∣ (2 * (k + 1)).doubleFactorial
    have heq : 2 * (k + 1) = 2 * k + 2 := by { omega }
    rw [heq, Nat.doubleFactorial_add_two]
    exact dvd_mul_left _ _
  }
  have hboth := vanEck_not_eventually_divChain_modOneTwo (fun k => (2 * k).doubleFactorial) 8 2 hd
    (by { decide }) (by { decide }) (by { decide })
  refine ⟨fun ⟨N_0, h⟩ => hboth.1 ⟨N_0, fun m hm => ?_⟩, hboth.2⟩
  exact (h m hm).imp id (fun ⟨k, hk⟩ => ⟨k, hk.trans (Nat.doubleFactorial_two_mul k).symm⟩)
}

/-- Superfactorial `superfactorial k = ∏_{j=1}^k j!` (`1, 1, 2, 12, 288, 34560, ...`). -/
def superfactorial (k : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 k, Nat.factorial j
def SuperfactorialSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = superfactorial k}

/-- **Superfactorial Palette Exclusion**: refutes `SuperfactorialSet` (`∏_{j=1}^k j!`). -/
theorem vanEck_not_eventually_superfactorials :
    (¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ≤ 2 ∨ ∃ k, vanEckNthTerm m = superfactorial k) ∧
      ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ SuperfactorialSet) := by {
  have hd : IsDivChain superfactorial :=
    ⟨fun k => Finset.prod_pos (fun j _ => Nat.factorial_pos j),
      fun k => Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (Nat.le_succ k))⟩
  exact vanEck_not_eventually_divChain_modOneTwo superfactorial 12 3 hd
    (by { decide }) (by { decide }) (by { decide })
}

/-- Hyperfactorial `hyperfactorial k = ∏_{j=1}^k j^j` (`1, 1, 4, 108, 27648, ...`). -/
def hyperfactorial (k : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 k, j ^ j
def HyperfactorialSet : Set ℕ := {x | x = 0 ∨ ∃ k, x = hyperfactorial k}

/-- **Hyperfactorial Palette Exclusion**: refutes `HyperfactorialSet` & `{0, 1, 2}` tail `k ≥ 3`. -/
theorem vanEck_not_eventually_hyperfactorials :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ HyperfactorialSet) ∧
      ¬ (∃ N_0, ∀ m > N_0,
          vanEckNthTerm m ≤ 2 ∨ ∃ k ≥ 3, vanEckNthTerm m = hyperfactorial k) := by {
  have hd : IsDivChain hyperfactorial :=
    ⟨fun k => Finset.prod_pos (fun j hj => Nat.pow_pos (Finset.mem_Icc.mp hj).1),
      fun k => Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (Nat.le_succ k))⟩
  have hpair := isDivChain_dvd_and_lacunary hd
  refine ⟨fun ⟨N_0, h⟩ => ?_, fun ⟨N_0, h⟩ => ?_⟩
  · refine vanEck_not_eventually_singleExceptMod 4 1 (by { decide }) (by { decide })
      ⟨N_0, fun m hm => ?_⟩
    rcases h m hm with h0 | ⟨k, hkeq⟩
    · refine Or.inr ?_
      rw [h0]
    · by_cases hk : k < 2
      · have hk1 : ∀ j < 2, hyperfactorial j = 1 := by { decide }
        exact Or.inl (hkeq.trans (hk1 k hk))
      · have hd4 : 4 ∣ hyperfactorial 2 := by { decide }
        exact Or.inr (hkeq ▸ Nat.mod_eq_zero_of_dvd (dvd_trans hd4 (hpair.1 (by { omega }))))
  · have hd3 : IsDivChain (fun k => hyperfactorial (k + 3)) :=
      ⟨fun k => hd.1 (k + 3), fun k => hd.2 (k + 3)⟩
    have htail := (vanEck_not_eventually_divChain_modOneTwo (fun k => hyperfactorial (k + 3))
      108 0 hd3 (by { decide }) (by { decide }) (by { decide })).1
    refine htail ⟨N_0, fun m hm => (h m hm).imp id (fun ⟨k, hk3, hkeq⟩ => ⟨k - 3, ?_⟩)⟩
    have hsub : k - 3 + 3 = k := by { omega }
    exact hkeq.trans (congrArg hyperfactorial hsub.symm)
}

end R05Sub01
