/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.02: Singleton-Multiplicity Law & Half-Period Alphabet Cap for Periodic Orbits.
-/
import Roads.Road10_RecurrenceToTwosBridge

namespace R10Sub02

/-- Set `S` of distinct symbols occurring in one fundamental period `[k, k + P)` of `f`. -/
def periodAlphabet (f : ℕ → ℕ) (k P : ℕ) : Finset ℕ := (Finset.range P).image (fun i => f (k + i))
/-- Multiplicity `mult(v)` of symbol `v` across one fundamental period `[k, k + P)`. -/
def periodMult (f : ℕ → ℕ) (k P v : ℕ) : ℕ :=
  ((Finset.range P).filter (fun i => f (k + i) = v)).card
/-- Subset `{v ∈ S | mult(v) = 1}` of singleton-multiplicity symbols in the period. -/
def singletonSymbols (f : ℕ → ℕ) (k P : ℕ) : Finset ℕ :=
  (periodAlphabet f k P).filter (fun v => periodMult f k P v = 1)
/-- Subset `{v ∈ S | 2 ≤ mult(v)}` of repeated symbols in the period. -/
def repeatedSymbols (f : ℕ → ℕ) (k P : ℕ) : Finset ℕ :=
  (periodAlphabet f k P).filter (fun v => 2 ≤ periodMult f k P v)
/-- Cyclic offsets `{i ∈ Fin P | f(k + (i + 1) % P) = P}` whose next emitted term is `P`. -/
def nextIsPeriodIdx (f : ℕ → ℕ) (k P : ℕ) : Finset (Fin P) :=
  Finset.univ.filter (fun i : Fin P => f (k + (i.val + 1) % P) = P)
/-- Cyclic offsets `{i ∈ Fin P | mult(f(k + i)) = 1}` carrying singleton-multiplicity symbols. -/
def singletonOccIdx (f : ℕ → ℕ) (k P : ℕ) : Finset (Fin P) :=
  Finset.univ.filter (fun i : Fin P => periodMult f k P (f (k + i.val)) = 1)

/-- Multiplicity positivity, singleton/repeated partition, and fiber sum `P`. -/
lemma periodAlphabet_partition_and_sum_mult (f : ℕ → ℕ) (k P : ℕ) :
    (∀ v, v ∈ periodAlphabet f k P ↔ 1 ≤ periodMult f k P v) ∧
      periodAlphabet f k P = singletonSymbols f k P ∪ repeatedSymbols f k P ∧
      Disjoint (singletonSymbols f k P) (repeatedSymbols f k P) ∧
      (periodAlphabet f k P).card =
        (singletonSymbols f k P).card + (repeatedSymbols f k P).card ∧
      ∑ v ∈ singletonSymbols f k P, periodMult f k P v = (singletonSymbols f k P).card ∧
      ∑ v ∈ periodAlphabet f k P, periodMult f k P v = P := by {
  have h_mem : ∀ v, v ∈ periodAlphabet f k P ↔ 1 ≤ periodMult f k P v := fun v => by {
    change v ∈ (Finset.range P).image (fun i => f (k + i)) ↔
      0 < ((Finset.range P).filter (fun i => f (k + i) = v)).card
    rw [Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_image]
  }
  have h_union : periodAlphabet f k P = singletonSymbols f k P ∪ repeatedSymbols f k P := by {
    ext v
    simp only [singletonSymbols, repeatedSymbols, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hv => (eq_or_lt_of_le ((h_mem v).mp hv)).elim
      (fun heq => Or.inl ⟨hv, heq.symm⟩) (fun hgt => Or.inr ⟨hv, hgt⟩),
      fun h => h.elim And.left And.left⟩
  }
  have h_disj : Disjoint (singletonSymbols f k P) (repeatedSymbols f k P) :=
    Finset.disjoint_left.mpr (fun _ hv1 hv2 =>
      absurd ((Finset.mem_filter.mp hv1).2 ▸ (Finset.mem_filter.mp hv2).2) (by { decide }))
  have hs1 : ∑ v ∈ singletonSymbols f k P, periodMult f k P v =
      (singletonSymbols f k P).card := by {
    have hc : ∑ v ∈ singletonSymbols f k P, periodMult f k P v = ∑ _v ∈ singletonSymbols f k P, 1 :=
      Finset.sum_congr rfl (fun _ hv => (Finset.mem_filter.mp hv).2)
    rw [hc, Finset.sum_const, smul_eq_mul, mul_one]
  }
  have h_fib := Finset.sum_fiberwise_of_maps_to (s := Finset.range P) (t := periodAlphabet f k P)
    (g := fun i => f (k + i)) (fun i hi => Finset.mem_image_of_mem _ hi) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h_fib
  exact ⟨h_mem, h_union, h_disj, h_union ▸ Finset.card_union_of_disjoint h_disj, hs1, h_fib⟩
}

/-- Modulo-`P` reduction, cyclic shift inverses, and unique-index singleton criterion. -/
lemma periodic_mod_and_mult_one_iff (f : ℕ → ℕ) (k P : ℕ) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    (∀ t, f (k + t) = f (k + t % P)) ∧ (∀ j < P, ((j + P - 1) % P + 1) % P = j) ∧
      (∀ j < P, ((j + 1) % P + (P - 1)) % P = j) ∧
      (∀ i < P, periodMult f k P (f (k + i)) = 1 ↔ ∀ u < P, f (k + u) = f (k + i) → u = i) := by {
  have h_mod : ∀ t, f (k + t) = f (k + t % P) := fun t => by {
    have hsh := isVanEckFrom_periodic_shift_mul f k P h_per (t / P) (t % P)
    have hd := Nat.div_add_mod t P
    exact ((congrArg f (by { linarith } : k + t = k + (t / P) * P + t % P)).trans hsh.symm)
  }
  refine ⟨h_mod,
    fun j hj => by {
      rw [Nat.mod_add_mod, (by { omega } : j + P - 1 + 1 = j + P), Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    },
    fun j hj => by {
      rw [Nat.mod_add_mod, (by { omega } : j + 1 + (P - 1) = j + P), Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    },
    fun i hi => ⟨fun h1 u hu hfu =>
      Finset.card_le_one_iff.mp (le_of_eq h1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hfu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩), fun huniq => ?_⟩⟩
  have h_eq : (Finset.range P).filter (fun u => f (k + u) = f (k + i)) = {i} := by {
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun h => huniq u h.1 h.2, fun h => h.symm ▸ ⟨hi, rfl⟩⟩
  }
  exact congrArg Finset.card h_eq
}

/-- **Exact Next-Period-Gap ↔ Singleton-Multiplicity Bijection on `Fin P`**:
In every `P`-periodic tail (`1 ≤ P`), `f(k + (i + 1) % P) = P` iff `mult(f(k + i)) = 1`. -/
theorem isVanEckFrom_periodic_next_eq_period_iff_mult_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    (∀ i : Fin P, f (k + (i.val + 1) % P) = P ↔ periodMult f k P (f (k + i.val)) = 1) ∧
      nextIsPeriodIdx f k P = singletonOccIdx f k P ∧
      Nonempty ({i : Fin P // f (k + (i.val + 1) % P) = P} ≃
        {i : Fin P // periodMult f k P (f (k + i.val)) = 1}) := by {
  have h_aux := periodic_mod_and_mult_one_iff f k P hP h_per
  have h_iff : ∀ i : Fin P, f (k + (i.val + 1) % P) = P ↔
      periodMult f k P (f (k + i.val)) = 1 := fun i => by {
    let m := k + P + i.val
    have hm1_eq : f (m + 1) = f (k + (i.val + 1) % P) := by {
      rw [(by { omega } : m + 1 = k + (P + (i.val + 1))), h_aux.1 (P + (i.val + 1)),
        Nat.add_mod_left]
    }
    have hb := isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per (P + i.val + 1)
    rw [(by { omega } : k + (P + i.val + 1) = m + 1)] at hb
    have hl := isVanEckFrom_pos_link f M_0 m h_rec (by { omega }) hb.1
    rw [← hm1_eq, h_aux.2.2.2 i.val i.isLt]
    refine ⟨fun hdP u hu hfu => ?_, fun huniq => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hl.2.2 (k + P + u) (by { omega }) (by { omega })
          ((h_per u).symm.trans (hfu.trans (h_per i.val)))
      · exact hl.2.2 (k + u) (by { omega }) (by { omega }) (hfu.trans (h_per i.val))
    · by_contra hneP
      let r := P + i.val - f (m + 1)
      have hltP : f (m + 1) < P := lt_of_le_of_ne hb.2 hneP
      have hr_eq : f (k + r % P) = f (k + i.val) :=
        (h_aux.1 r).symm.trans (((congrArg f (by { omega } : k + r = m - f (m + 1))).trans
          hl.2.1).trans (h_per i.val).symm)
      have hrmod : r % P = i.val := huniq (r % P) (Nat.mod_lt r hP) hr_eq
      by_cases hdi : f (m + 1) ≤ i.val
      · rw [(by { omega } : r = (i.val - f (m + 1)) + P), Nat.add_mod_right,
          Nat.mod_eq_of_lt (by { omega })] at hrmod
        omega
      · rw [Nat.mod_eq_of_lt (by { omega } : r < P)] at hrmod
        omega
  }
  exact ⟨h_iff, Finset.filter_congr (fun i _ => h_iff i), ⟨Equiv.subtypeEquivRight h_iff⟩⟩
}

/-- Cardinality bijections for `nextIsPeriodIdx` (`= mult(P)`) and `singletonOccIdx`. -/
lemma nextIsPeriodIdx_and_singletonOccIdx_card (f : ℕ → ℕ) (k P : ℕ) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    (nextIsPeriodIdx f k P).card = periodMult f k P P ∧
      (singletonOccIdx f k P).card = (singletonSymbols f k P).card := by {
  have h_aux := periodic_mod_and_mult_one_iff f k P hP h_per
  refine ⟨Finset.card_nbij (fun i : Fin P => (i.val + 1) % P)
    (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP), (Finset.mem_filter.mp hi).2⟩)
    (fun i1 _ i2 _ heq => Fin.ext ((h_aux.2.2.1 i1.val i1.isLt).symm.trans
      ((congrArg (fun x => (x + (P - 1)) % P) heq).trans (h_aux.2.2.1 i2.val i2.isLt))))
    (fun j hj => by {
      have hjf := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hp := h_aux.2.1 j (Finset.mem_range.mp hjf.1)
      exact ⟨⟨(j + P - 1) % P, Nat.mod_lt _ hP⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm ▸ hjf.2⟩), hp⟩
    }),
    Finset.card_nbij (fun i : Fin P => f (k + i.val))
      (fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt), (Finset.mem_filter.mp hi).2⟩)
      (fun i1 hi1 i2 _ heq => Fin.ext (((h_aux.2.2.2 i1.val i1.isLt).mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi1)).2 i2.val i2.isLt heq.symm).symm))
      (fun v hv => by {
        have hvf := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        rcases Finset.mem_image.mp hvf.1 with ⟨u, hu_mem, hfu⟩
        exact ⟨⟨u, Finset.mem_range.mp hu_mem⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu.symm ▸ hvf.2⟩), hfu⟩
      })⟩
}

/-- **Unconditional Singleton-Multiplicity Law (`#{v ∈ S | mult(v) = 1} = mult(P)`)**:
For EVERY `P`-periodic orbit (`1 ≤ P`), the number of singleton symbols equals `mult(P)`. -/
theorem isVanEckFrom_periodic_singleton_card_eq_mult_period (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    (singletonSymbols f k P).card = periodMult f k P P ∧
      (P ∉ periodAlphabet f k P ↔ singletonSymbols f k P = ∅) ∧
      (P ∉ periodAlphabet f k P ↔ ∀ v ∈ periodAlphabet f k P, 2 ≤ periodMult f k P v) := by {
  have hbij := isVanEckFrom_periodic_next_eq_period_iff_mult_one f M_0 k P h_rec hk hP h_per
  have hcards := nextIsPeriodIdx_and_singletonOccIdx_card f k P hP h_per
  have h_eq : (singletonSymbols f k P).card = periodMult f k P P :=
    hcards.2.symm.trans ((congrArg Finset.card hbij.2.1.symm).trans hcards.1)
  have h_part := periodAlphabet_partition_and_sum_mult f k P
  have h_emp : P ∉ periodAlphabet f k P ↔ singletonSymbols f k P = ∅ := by {
    rw [h_part.1 P, ← Finset.card_eq_zero, h_eq]
    omega
  }
  refine ⟨h_eq, h_emp, h_emp.trans ⟨fun hemp v hv =>
    (Finset.mem_union.mp (h_part.2.1 ▸ hv)).elim
      (fun hs1 => False.elim (Finset.notMem_empty v (hemp ▸ hs1)))
      (fun hs2 => (Finset.mem_filter.mp hs2).2),
    fun hall => Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by {
      have h2 := hall v (Finset.mem_filter.mp hv).1
      have h1 := (Finset.mem_filter.mp hv).2
      omega
    })⟩⟩
}

/-- **Master Multiplicity-Partition Balance & Sharp Alphabet Caps (`P ≥ 1`)**:
Proves `P + mult(P) = 2 * |S| + ∑_{v ∈ S₂} (mult(v) - 2)`, yielding `2 * |S| ≤ P + 2`
unconditionally, `2 * |S| ≤ P` when `P ∉ S`, and `2 * |S| ≤ P + 1` when `mult(P) = 1`. -/
theorem isVanEckFrom_periodic_multiplicity_balance_and_caps (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    P + periodMult f k P P = 2 * (periodAlphabet f k P).card +
        ∑ v ∈ repeatedSymbols f k P, (periodMult f k P v - 2) ∧
      (2 ≤ periodMult f k P P → P + 2 = 2 * (periodAlphabet f k P).card +
        ∑ v ∈ (repeatedSymbols f k P).erase P, (periodMult f k P v - 2)) ∧
      2 * (periodAlphabet f k P).card ≤ P + 2 ∧ (periodAlphabet f k P).card ≤ P / 2 + 1 ∧
      (P ∉ periodAlphabet f k P →
        2 * (periodAlphabet f k P).card ≤ P ∧ (periodAlphabet f k P).card ≤ P / 2) ∧
      (periodMult f k P P = 1 → 2 * (periodAlphabet f k P).card ≤ P + 1) := by {
  have h_part := periodAlphabet_partition_and_sum_mult f k P
  have h_sing := (isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P
    h_rec hk hP h_per).1
  have h_sum_P := h_part.2.2.2.2.2
  rw [h_part.2.1, Finset.sum_union h_part.2.2.1, h_part.2.2.2.2.1, h_sing] at h_sum_P
  have hs2_sum : ∑ v ∈ repeatedSymbols f k P, periodMult f k P v =
      2 * (repeatedSymbols f k P).card +
        ∑ v ∈ repeatedSymbols f k P, (periodMult f k P v - 2) := by {
    have h_each : ∑ v ∈ repeatedSymbols f k P, periodMult f k P v =
        ∑ v ∈ repeatedSymbols f k P, (2 + (periodMult f k P v - 2)) :=
      Finset.sum_congr rfl (fun v hv => by {
        have h2 := (Finset.mem_filter.mp hv).2
        omega
      })
    rw [h_each, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  }
  have h_card := h_part.2.2.2.1
  have h_bal : P + periodMult f k P P = 2 * (periodAlphabet f k P).card +
      ∑ v ∈ repeatedSymbols f k P, (periodMult f k P v - 2) := by { omega }
  have h_bal2 : 2 ≤ periodMult f k P P → P + 2 = 2 * (periodAlphabet f k P).card +
      ∑ v ∈ (repeatedSymbols f k P).erase P, (periodMult f k P v - 2) := fun h2 => by {
    have h_er := Finset.add_sum_erase (repeatedSymbols f k P) (fun v => periodMult f k P v - 2)
      (Finset.mem_filter.mpr ⟨(h_part.1 P).mpr (by { omega }), h2⟩)
    dsimp only at h_er
    omega
  }
  have h_cap : 2 * (periodAlphabet f k P).card ≤ P + 2 :=
    if h2 : 2 ≤ periodMult f k P P then by {
      have hb := h_bal2 h2
      omega
    } else by { omega }
  refine ⟨h_bal, h_bal2, h_cap, by { omega }, fun hnot => ?_, fun hm1 => by { omega }⟩
  have hm0 : ¬ 1 ≤ periodMult f k P P := mt (h_part.1 P).mpr hnot
  exact ⟨by { omega }, by { omega }⟩
}

/-- **Period-Symbol Multiplicity Dichotomy (`P ≥ 2`)**: in any `P`-periodic tail with `2 ≤ P`,
`mult(P) ≠ 1` (`P` is never a singleton symbol) and `2 * mult(P) ≤ P`. -/
theorem isVanEckFrom_periodic_mult_period_ne_one_and_le_half (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    periodMult f k P P ≠ 1 ∧ P ∉ singletonSymbols f k P ∧
      (P ∈ periodAlphabet f k P → 2 ≤ periodMult f k P P) ∧
      2 * periodMult f k P P ≤ P ∧ 2 * (singletonSymbols f k P).card ≤ P := by {
  have hP1 : 1 ≤ P := by { omega }
  have h_part := periodAlphabet_partition_and_sum_mult f k P
  have h_aux := periodic_mod_and_mult_one_iff f k P hP1 h_per
  have h_bij := isVanEckFrom_periodic_next_eq_period_iff_mult_one f M_0 k P h_rec hk hP1 h_per
  have h_sing := (isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P
    h_rec hk hP1 h_per).1
  have h_ne1 : periodMult f k P P ≠ 1 := fun h1 => by {
    have hP_in : P ∈ periodAlphabet f k P := (h_part.1 P).mpr (by { omega })
    rcases Finset.mem_image.mp hP_in with ⟨i, hi_mem, hfi⟩
    have hi_lt := Finset.mem_range.mp hi_mem
    let j : Fin P := ⟨(i + P - 1) % P, Nat.mod_lt _ hP1⟩
    have hj_s1 : f (k + j.val) ∈ singletonSymbols f k P := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.isLt),
        (h_bij.1 j).mp ((h_aux.2.1 i hi_lt).symm ▸ hfi)⟩
    have hfj_eq : f (k + j.val) = P := Finset.card_le_one_iff.mp
      (le_of_eq (h_sing.trans h1)) hj_s1 (Finset.mem_filter.mpr ⟨hP_in, h1⟩)
    have hji : j.val = i := (h_aux.2.2.2 i hi_lt).mp (hfi.symm ▸ h1) j.val j.isLt
      (hfj_eq.trans hfi.symm)
    have hp := h_aux.2.1 i hi_lt
    change (j.val + 1) % P = i at hp
    rw [hji] at hp
    by_cases hi1 : i + 1 = P
    · rw [hi1, Nat.mod_self] at hp
      omega
    · rw [Nat.mod_eq_of_lt (by { omega })] at hp
      omega
  }
  have h_half : 2 * periodMult f k P P ≤ P :=
    if h0 : periodMult f k P P = 0 then by { omega } else by {
      have h2 : 2 ≤ periodMult f k P P := by { omega }
      have hP_s2 : 1 ≤ (repeatedSymbols f k P).card := Finset.card_pos.mpr
        ⟨P, Finset.mem_filter.mpr ⟨(h_part.1 P).mpr (by { omega }), h2⟩⟩
      have hb2 := (isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P
        h_rec hk hP1 h_per).2.1 h2
      have h_card := h_part.2.2.2.1
      omega
    }
  exact ⟨h_ne1, fun hm => h_ne1 (Finset.mem_filter.mp hm).2,
    fun hm => Nat.lt_of_le_of_ne ((h_part.1 P).mp hm) h_ne1.symm, h_half, h_sing.symm ▸ h_half⟩
}

/-- **Half-Period Alphabet Cap for ALL Non-Constant Periodic Orbits (`P ≥ 2`)**:
Eliminates `|S| = P - 1, P - 2, ..., ⌊P / 2⌋ + 2` in one stroke for every period `P ≥ 2`. -/
theorem isVanEckFrom_periodic_nonconst_half_period_cap (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 2 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (h_nonconst : ∃ t, f (k + t) ≠ 1) :
    let S := (Finset.range P).image (fun i => f (k + i))
    3 ≤ S.card ∧ 2 * S.card ≤ P + 2 ∧ S.card ≤ P / 2 + 1 ∧ 4 ≤ P ∧
      (P ∉ S → 2 * S.card ≤ P ∧ S.card ≤ P / 2 ∧ 6 ≤ P) ∧ periodMult f k P P ≠ 1 := by {
  intro S
  have hP1 : 1 ≤ P := by { omega }
  have h_not_le1 : ¬ S.card ≤ 1 := fun hle1 =>
    let ⟨t, ht⟩ := h_nonconst
    ht (isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk hP1 h_per hle1 t)
  have h_ne2 : S.card ≠ 2 :=
    isVanEckFrom_periodic_two_values_impossible f M_0 k P h_rec hk hP1 h_per
  have h_caps := isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P h_rec hk hP1 h_per
  change P + periodMult f k P P = 2 * S.card + _ ∧ _ ∧ 2 * S.card ≤ P + 2 ∧
    S.card ≤ P / 2 + 1 ∧ (P ∉ S → 2 * S.card ≤ P ∧ S.card ≤ P / 2) ∧ _ at h_caps
  have h_dich := isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP h_per
  refine ⟨by { omega }, h_caps.2.2.1, h_caps.2.2.2.1, by { omega }, fun hnot => ?_, h_dich.1⟩
  have hc0 := h_caps.2.2.2.2.1 hnot
  exact ⟨hc0.1, hc0.2, by { omega }⟩
}

/-- **Odd-Period Extremal Cap**: for odd `P ≥ 2`, `2 * |S| ≤ P + 1` and equality forces `7 ≤ P`. -/
theorem isVanEckFrom_periodic_odd_extremal (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP2 : 2 ≤ P) (hodd : P % 2 = 1)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    2 * (periodAlphabet f k P).card ≤ P + 1 ∧
      (2 * (periodAlphabet f k P).card = P + 1 →
        4 ≤ (periodAlphabet f k P).card ∧ 7 ≤ P) := by {
  have hP1 : 1 ≤ P := by { omega }
  have h_part := periodAlphabet_partition_and_sum_mult f k P
  have h_sing := (isVanEckFrom_periodic_singleton_card_eq_mult_period f M_0 k P
    h_rec hk hP1 h_per).1
  have h_dich := isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P h_rec hk hP2 h_per
  have h_caps := isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P h_rec hk hP1 h_per
  have h_c22 := h_caps.2.2.1
  refine ⟨by { omega }, fun heq => ?_⟩
  have h_u2 : 2 ≤ periodMult f k P P := by {
    have hne1 := h_dich.1
    have hbal := h_caps.1
    omega
  }
  have hb2 := h_caps.2.1 h_u2
  have h_ne_emp : ((repeatedSymbols f k P).erase P).Nonempty := by {
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty.mp h_emp, Finset.sum_empty] at hb2
    omega
  }
  have h_er_card := Finset.card_erase_add_one (s := repeatedSymbols f k P)
    (Finset.mem_filter.mpr ⟨(h_part.1 P).mpr (by { omega }), h_u2⟩)
  have h_er_pos : 1 ≤ ((repeatedSymbols f k P).erase P).card := Finset.card_pos.mpr h_ne_emp
  have h_card := h_part.2.2.2.1
  omega
}

/-- **Purely Algebraic (Search-Free!) Period-`5` Rigidity**: every `5`-periodic tail of
`IsVanEckFrom` is identically `1`, proved directly from the Singleton-Multiplicity Law. -/
theorem isVanEckFrom_periodic_five_const_one_algebraic (f : ℕ → ℕ) (M_0 k : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (h_per : ∀ t, f (k + t) = f (k + 5 + t)) :
    ∀ t, f (k + t) = 1 := by {
  intro t
  by_contra ht_ne
  have hnc := isVanEckFrom_periodic_nonconst_half_period_cap f M_0 k 5 h_rec hk (by { decide })
    h_per ⟨t, ht_ne⟩
  have ho5 := isVanEckFrom_periodic_odd_extremal f M_0 k 5 h_rec hk (by { decide }) (by { decide })
    h_per
  change 3 ≤ (periodAlphabet f k 5).card ∧ _ at hnc
  have h7 := (ho5.2 (by { omega })).2
  omega
}

end R10Sub02
