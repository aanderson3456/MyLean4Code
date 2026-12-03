/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 3: Nonlinear, Quadratic & Convex Return-Forest Potentials
(Higher Moments, Position-Gap Covariance, Cauchy-Schwarz & Windowed Density Squeezes).
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

/-!
## Section 1: Exact Quadratic, Shifted-Quadratic & Cubic Return-Forest Identities
-/

/-- Pointwise quadratic difference along a valid lookback step `d ≤ m`. -/
lemma sq_sub_sq_backPtr_int {m d : ℕ} (hle : d ≤ m) :
    (m : ℤ) ^ 2 - ((m - d : ℕ) : ℤ) ^ 2 = 2 * (m : ℤ) * (d : ℤ) - (d : ℤ) ^ 2 := by {
  have hcast : ((m - d : ℕ) : ℤ) = (m : ℤ) - (d : ℤ) := Int.ofNat_sub hle
  rw [hcast]
  ring
}

/-- Shifted quadratic difference `(m - c)^2 - (m - d - c)^2` along `d ≤ m`. -/
lemma shifted_sq_sub_sq_backPtr_int {m d : ℕ} (c : ℤ) (hle : d ≤ m) :
    ((m : ℤ) - c) ^ 2 - (((m - d : ℕ) : ℤ) - c) ^ 2 =
      2 * ((m : ℤ) - c) * (d : ℤ) - (d : ℤ) ^ 2 := by {
  have hcast : ((m - d : ℕ) : ℤ) = (m : ℤ) - (d : ℤ) := Int.ofNat_sub hle
  rw [hcast]
  ring
}

/-- Right-endpoint concave quadratic difference: both `2(N - 1 - m)d` and `d^2` are positive! -/
lemma right_sq_diff_backPtr_int {N m d : ℕ} (hm : m < N) (hle : d ≤ m) :
    (-(((N - 1 - m : ℕ) : ℤ) ^ 2)) - (-(((N - 1 - (m - d) : ℕ) : ℤ) ^ 2)) =
      2 * ((N - 1 - m : ℕ) : ℤ) * (d : ℤ) + (d : ℤ) ^ 2 := by {
  have h_eq : N - 1 - (m - d) = (N - 1 - m) + d := by { omega }
  rw [h_eq]
  push_cast
  ring
}

/-- Pointwise cubic difference `m^3 - (m - d)^3` along `d ≤ m`. -/
lemma cube_sub_cube_backPtr_int {m d : ℕ} (hle : d ≤ m) :
    (m : ℤ) ^ 3 - ((m - d : ℕ) : ℤ) ^ 3 =
      3 * (m : ℤ) ^ 2 * (d : ℤ) - 3 * (m : ℤ) * (d : ℤ) ^ 2 + (d : ℤ) ^ 3 := by {
  have hcast : ((m - d : ℕ) : ℤ) = (m : ℤ) - (d : ℤ) := Int.ofNat_sub hle
  rw [hcast]
  ring
}

/-- Right-endpoint cubic difference: all three moment-covariance terms are positive! -/
lemma right_cube_diff_backPtr_int {N m d : ℕ} (hm : m < N) (hle : d ≤ m) :
    (-(((N - 1 - m : ℕ) : ℤ) ^ 3)) - (-(((N - 1 - (m - d) : ℕ) : ℤ) ^ 3)) =
      3 * ((N - 1 - m : ℕ) : ℤ) ^ 2 * (d : ℤ) +
        3 * ((N - 1 - m : ℕ) : ℤ) * (d : ℤ) ^ 2 + (d : ℤ) ^ 3 := by {
  have h_eq : N - 1 - (m - d) = (N - 1 - m) + d := by { omega }
  rw [h_eq]
  push_cast
  ring
}

/-- **Windowed Quadratic Return-Forest Identity (`ℤ`)** for general `IsVanEckFrom g M_0`. -/
theorem isVanEckFrom_quadratic_forest_eq_int (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (2 * (m : ℤ) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) =
      ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 2 - ∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 2 -
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 2 := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => (k : ℤ) ^ 2)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm_ico := Finset.mem_Ico.mp hm
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  exact (sq_sub_sq_backPtr_int hle).symm
}

/-- **Windowed Quadratic Return-Forest Identity (`ℕ`)** for general `IsVanEckFrom g M_0`. -/
theorem isVanEckFrom_quadratic_forest_eq_nat (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    2 * ∑ m ∈ Finset.Ico A N, m * g (m + 1) + ∑ m ∈ fromZeroIdx g A N, m ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g A N, p ^ 2 =
      ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 + ∑ p ∈ fromLastIdx g A N, p ^ 2 := by {
  have h_int := isVanEckFrom_quadratic_forest_eq_int g M_0 A N h_rec hA
  rw [Finset.sum_sub_distrib] at h_int
  have h_mul : ∑ m ∈ Finset.Ico A N, 2 * (m : ℤ) * (g (m + 1) : ℤ) =
      2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) * (g (m + 1) : ℤ) := by {
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  }
  rw [h_mul] at h_int
  zify
  linarith
}

/-- **Shifted Quadratic Return-Forest Identity (`h(k) = (k - c)^2`)** for arbitrary center `c`. -/
theorem isVanEckFrom_shifted_quadratic_forest_eq_int (g : ℕ → ℕ) (M_0 A N : ℕ) (c : ℤ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (2 * ((m : ℤ) - c) * (g (m + 1) : ℤ) - (g (m + 1) : ℤ) ^ 2) =
      ∑ p ∈ fromLastIdx g A N, ((p : ℤ) - c) ^ 2 -
        ∑ m ∈ fromZeroIdx g A N, ((m : ℤ) - c) ^ 2 -
        ∑ p ∈ fromPreAnchorIdx g A N, ((p : ℤ) - c) ^ 2 := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => ((k : ℤ) - c) ^ 2)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm_ico := Finset.mem_Ico.mp hm
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  exact (shifted_sq_sub_sq_backPtr_int c hle).symm
}

/-- **Right-Endpoint Concave Quadratic Identity (`ℕ`)**: makes both `g(m+1)^2` and
future-weighted covariance `2(N - 1 - m)g(m+1)` simultaneously positive! -/
theorem isVanEckFrom_right_quadratic_forest_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (2 * (N - 1 - m) * g (m + 1) + g (m + 1) ^ 2) +
        ∑ p ∈ fromLastIdx g A N, (N - 1 - p) ^ 2 =
      ∑ m ∈ fromZeroIdx g A N, (N - 1 - m) ^ 2 +
        ∑ p ∈ fromPreAnchorIdx g A N, (N - 1 - p) ^ 2 := by {
  let h : ℕ → ℤ := fun k => -(((N - 1 - k : ℕ) : ℤ) ^ 2)
  have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h
  have h_lhs : ∑ m ∈ Finset.Ico A N, (h m - h (m - g (m + 1))) =
      ∑ m ∈ Finset.Ico A N,
        (2 * ((N - 1 - m : ℕ) : ℤ) * (g (m + 1) : ℤ) + (g (m + 1) : ℤ) ^ 2) := by {
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_ico := Finset.mem_Ico.mp hm
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    exact right_sq_diff_backPtr_int hm_ico.2 hle
  }
  rw [h_lhs] at h_law
  dsimp only [h] at h_law
  simp only [Finset.sum_neg_distrib] at h_law
  zify
  linarith
}

/-- **Windowed Cubic Return-Forest Identity (`ℤ`)** for general `IsVanEckFrom g M_0`. -/
theorem isVanEckFrom_cubic_forest_eq_int (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (3 * (m : ℤ) ^ 2 * (g (m + 1) : ℤ) -
        3 * (m : ℤ) * (g (m + 1) : ℤ) ^ 2 + (g (m + 1) : ℤ) ^ 3) =
      ∑ p ∈ fromLastIdx g A N, (p : ℤ) ^ 3 - ∑ m ∈ fromZeroIdx g A N, (m : ℤ) ^ 3 -
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) ^ 3 := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => (k : ℤ) ^ 3)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm_ico := Finset.mem_Ico.mp hm
  have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  exact (cube_sub_cube_backPtr_int hle).symm
}

/-- **Right-Endpoint Cubic Return-Forest Identity (`ℕ`)**: bounds the 3rd moment `∑ g(m+1)^3`! -/
theorem isVanEckFrom_right_cubic_forest_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (3 * (N - 1 - m) ^ 2 * g (m + 1) +
        3 * (N - 1 - m) * g (m + 1) ^ 2 + g (m + 1) ^ 3) +
        ∑ p ∈ fromLastIdx g A N, (N - 1 - p) ^ 3 =
      ∑ m ∈ fromZeroIdx g A N, (N - 1 - m) ^ 3 +
        ∑ p ∈ fromPreAnchorIdx g A N, (N - 1 - p) ^ 3 := by {
  let h : ℕ → ℤ := fun k => -(((N - 1 - k : ℕ) : ℤ) ^ 3)
  have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h
  have h_lhs : ∑ m ∈ Finset.Ico A N, (h m - h (m - g (m + 1))) =
      ∑ m ∈ Finset.Ico A N, (3 * ((N - 1 - m : ℕ) : ℤ) ^ 2 * (g (m + 1) : ℤ) +
        3 * ((N - 1 - m : ℕ) : ℤ) * (g (m + 1) : ℤ) ^ 2 + (g (m + 1) : ℤ) ^ 3) := by {
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_ico := Finset.mem_Ico.mp hm
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    exact right_cube_diff_backPtr_int hm_ico.2 hle
  }
  rw [h_lhs] at h_law
  dsimp only [h] at h_law
  simp only [Finset.sum_neg_distrib] at h_law
  zify
  linarith
}

/-- **Quadratic Return-Forest Identity for `vanEckNthTerm` (`ℤ`)** on `[1, N]`. -/
theorem vanEck_quadratic_forest_eq_int (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (2 * ((n - 1 : ℕ) : ℤ) * (vanEckNthTerm n : ℤ) - (vanEckNthTerm n : ℤ) ^ 2) =
      ∑ v ∈ seenValues N, ((lastOccIn N v : ℤ) ^ 2 - (firstOccIn N v : ℤ) ^ 2) := by {
  rw [← sum_return_chain_diff_eq (fun k => (k : ℤ) ^ 2) N]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases h_pos : 0 < vanEckNthTerm n
  · have hle := (isConsecOcc_of_pos_term n h_pos).2.1
    exact (sq_sub_sq_backPtr_int hle).symm
  · have hz : vanEckNthTerm n = 0 := by { omega }
    rw [hz]
    simp
}

/-- **Right-Endpoint Quadratic Identity for `vanEckNthTerm` (`ℕ`)** on `[1, N]`. -/
theorem vanEck_right_quadratic_forest_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (2 * (N - n) * vanEckNthTerm n + vanEckNthTerm n ^ 2) +
        ∑ p ∈ lastOccIndices N, (N - 1 - p) ^ 2 =
      ∑ m ∈ firstOccIndices N, (N - 1 - m) ^ 2 := by {
  have h := isVanEckFrom_right_quadratic_forest_eq vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0)
  have hP : fromPreAnchorIdx vanEckNthTerm 0 N = ∅ := by { simp [fromPreAnchorIdx] }
  have hL : fromLastIdx vanEckNthTerm 0 N = lastOccIndices N := by {
    simp [fromLastIdx, lastOccIndices]
  }
  have hZ : fromZeroIdx vanEckNthTerm 0 N = firstOccIndices N := by {
    simp [fromZeroIdx, firstOccIndices]
  }
  rw [hP, hL, hZ, Finset.sum_empty, add_zero] at h
  have h_bij : ∑ m ∈ Finset.Ico 0 N,
        (2 * (N - 1 - m) * vanEckNthTerm (m + 1) + vanEckNthTerm (m + 1) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, (2 * (N - n) * vanEckNthTerm n + vanEckNthTerm n ^ 2) := by {
    refine Finset.sum_nbij (fun m => m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      have hm_i := Finset.mem_Ico.mp hm
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · change 1 ≤ m + 1
        omega
      · change m + 1 ≤ N
        omega
    · intro m1 _ m2 _ h_eq
      change m1 + 1 = m2 + 1 at h_eq
      omega
    · intro n hn
      have hn_i := Finset.mem_Icc.mp (Finset.mem_coe.mp hn)
      refine ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩), ?_⟩
      change n - 1 + 1 = n
      omega
    · intro m hm
      have hm_i := Finset.mem_Ico.mp hm
      have h_sub : N - (m + 1) = N - 1 - m := by { omega }
      rw [h_sub]
  }
  rw [← h_bij]
  exact h
}

/-!
## Section 2: General Monotone Potentials, Cauchy-Schwarz & Chain Convexity Bounds
-/

/-- **Monotone Potential Master Inequality**: for any `Monotone h : ℕ → ℤ` and threshold `c`,
restricting to links `g(m+1) ≥ c` (`c ≤ m`) lower-bounds the return-forest boundary! -/
theorem isVanEckFrom_monotone_potential_squeeze (g : ℕ → ℕ) (M_0 A N c : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) {h : ℕ → ℤ} (h_mono : Monotone h) :
    ∑ m ∈ (Finset.Ico A N).filter (fun m => c ≤ g (m + 1) ∧ c ≤ m), (h m - h (m - c)) ≤
      ∑ p ∈ fromLastIdx g A N, h p - ∑ m ∈ fromZeroIdx g A N, h m -
        ∑ p ∈ fromPreAnchorIdx g A N, h p := by {
  rw [← isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA h]
  let S := (Finset.Ico A N).filter (fun m => c ≤ g (m + 1) ∧ c ≤ m)
  have h_sub : S ⊆ Finset.Ico A N := Finset.filter_subset _ _
  have h_step : ∑ m ∈ S, (h m - h (m - c)) ≤ ∑ m ∈ S, (h m - h (m - g (m + 1))) := by {
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hmf := (Finset.mem_filter.mp hm).2
    have h_le_idx : m - g (m + 1) ≤ m - c := by { omega }
    have h_le_h := h_mono h_le_idx
    linarith
  }
  have h_nonneg : ∀ m ∈ Finset.Ico A N, m ∉ S → 0 ≤ h m - h (m - g (m + 1)) := by {
    intro m _ _
    have h_le_idx : m - g (m + 1) ≤ m := Nat.sub_le m (g (m + 1))
    have h_le_h := h_mono h_le_idx
    linarith
  }
  exact h_step.trans (Finset.sum_le_sum_of_subset_of_nonneg h_sub h_nonneg)
}

/-- **Exact Lagrange Variance Identity** on any `Finset` over `ℤ`. -/
theorem finset_lagrange_variance_identity {α : Type*} (S : Finset α) (f : α → ℤ) :
    2 * ((S.card : ℤ) * ∑ x ∈ S, f x ^ 2 - (∑ x ∈ S, f x) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 := by {
  have h_exp : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      ∑ x ∈ S, ((S.card : ℤ) * f x ^ 2 - 2 * f x * ∑ y ∈ S, f y + ∑ y ∈ S, f y ^ 2) := by {
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h1 : ∑ y ∈ S, (f x - f y) ^ 2 =
        ∑ y ∈ S, (f x ^ 2 - 2 * f x * f y + f y ^ 2) := by {
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    }
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  }
  rw [h_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  have h_mid : ∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y = 2 * (∑ x ∈ S, f x) ^ 2 := by {
    have h2 : ∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y = ∑ x ∈ S, f x * (2 * ∑ y ∈ S, f y) := by {
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    }
    rw [h2, ← Finset.sum_mul]
    ring
  }
  rw [h_mid]
  ring
}

/-- **Cauchy-Schwarz Inequality on `Finset` (`ℕ`)**: `(∑ f)^2 ≤ |S| * ∑ f^2`. -/
theorem finset_cauchy_schwarz_nat {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := by {
  have h_id := finset_lagrange_variance_identity S (fun x => (f x : ℤ))
  have h_nonneg : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 := by {
    refine Finset.sum_nonneg (fun x _ => ?_)
    exact Finset.sum_nonneg (fun y _ => sq_nonneg _)
  }
  zify
  linarith
}

/-- **Convex Simplex Vertex Upper Bound**: for positive integers `d x ≥ 1` on nonempty `S`,
`∑ d(x)^2 ≤ (|S| - 1) + (∑ d(x) - (|S| - 1))^2` (attained when `|S| - 1` steps equal `1`). -/
theorem finset_sum_sq_le_simplex_vertex {α : Type*} (S : Finset α) (d : α → ℕ)
    (hne : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ d x) :
    ∑ x ∈ S, d x ^ 2 ≤ (S.card - 1) + (∑ x ∈ S, d x - (S.card - 1)) ^ 2 := by {
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · have hposT : ∀ x ∈ T, 1 ≤ d x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
      have h_ih := ih hT hposT
      have ha1 : 1 ≤ d a := hpos a (Finset.mem_insert_self a T)
      have hT_card : 1 ≤ T.card := Finset.card_pos.mpr hT
      have hT_sum : T.card ≤ ∑ x ∈ T, d x := by {
        calc T.card = ∑ _x ∈ T, 1 := by { simp }
          _ ≤ ∑ x ∈ T, d x := Finset.sum_le_sum hposT
      }
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      let u := d a - 1
      let v := ∑ x ∈ T, d x - (T.card - 1)
      have hu : d a = u + 1 := by { omega }
      have hv_ge : 1 ≤ v := by { omega }
      have h_span : d a + ∑ x ∈ T, d x - (T.card + 1 - 1) = u + v := by { omega }
      rw [h_span]
      have hTc : T.card = T.card - 1 + 1 := by { omega }
      change d a ^ 2 + ∑ x ∈ T, d x ^ 2 ≤ T.card + (u + v) ^ 2
      change ∑ x ∈ T, d x ^ 2 ≤ T.card - 1 + v ^ 2 at h_ih
      rw [hu, hTc]
      nlinarith
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      simp
}

/-!
## Section 3: Monotone Range Packing & Sharp Quadratic Forest Upper Bound
-/

/-- Any `S : Finset ℕ` and `Monotone φ : ℕ → ℕ` satisfy `∑_{j < |S|} φ(j) ≤ ∑_{x ∈ S} φ(x)`. -/
lemma monotone_sum_range_le_sum (S : Finset ℕ) {φ : ℕ → ℕ} (hφ : Monotone φ) :
    ∑ j ∈ Finset.range S.card, φ j ≤ ∑ x ∈ S, φ x := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      let S' := S.erase m
      have hS'_card : S'.card = k' := by {
        rw [Finset.card_erase_of_mem hm_mem, h_card]
        rfl
      }
      have h_ih := ih k' (Nat.lt_succ_self k') S' hS'_card
      have hS'_sub : S' ⊆ Finset.range m := by {
        intro x hx
        have hxe := Finset.mem_erase.mp hx
        exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Finset.le_max' S x hxe.2) hxe.1)
      }
      have hk_le_m : k' ≤ m := by {
        have hc := Finset.card_le_card hS'_sub
        rw [hS'_card, Finset.card_range] at hc
        exact hc
      }
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase S φ hm_mem]
      exact Nat.add_le_add_iff_right.mp (by { linarith [hφ hk_le_m] })
}

/-- Any `S ⊆ range N` and `Monotone φ : ℕ → ℕ` satisfy
`∑_{x ∈ S} φ(x) ≤ ∑_{j < |S|} φ(N - 1 - j)`. -/
lemma monotone_sum_le_sum_range_rev {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N)
    {φ : ℕ → ℕ} (hφ : Monotone φ) :
    ∑ x ∈ S, φ x ≤ ∑ j ∈ Finset.range S.card, φ (N - 1 - j) := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    cases k with
    | zero =>
      have h_emp : S = ∅ := Finset.card_eq_zero.mp h_card
      subst h_emp
      simp
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.min' hne
      have hm_mem : m ∈ S := Finset.min'_mem S hne
      let S' := S.erase m
      have hS'_sub : S' ⊆ Finset.range N := (Finset.erase_subset m S).trans hS
      have hS'_card : S'.card = k' := by {
        rw [Finset.card_erase_of_mem hm_mem, h_card]
        rfl
      }
      have h_ih := ih k' (Nat.lt_succ_self k') hS'_sub hS'_card
      have hS'_ioo : S' ⊆ Finset.Ioo m N := by {
        intro x hx
        have hxe := Finset.mem_erase.mp hx
        have hxN := Finset.mem_range.mp (hS hxe.2)
        exact Finset.mem_Ioo.mpr ⟨Nat.lt_of_le_of_ne (Finset.min'_le S x hxe.2) hxe.1.symm, hxN⟩
      }
      have hm_le : m ≤ N - 1 - k' := by {
        have hc := Finset.card_le_card hS'_ioo
        rw [hS'_card, Nat.card_Ioo] at hc
        have hmN : m < N := Finset.mem_range.mp (hS hm_mem)
        omega
      }
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase S φ hm_mem, add_comm (φ m)]
      exact Nat.add_le_add h_ih (hφ hm_le)
}

/-- Exact quadratic range-reversal difference: `j^2` cancels identically! -/
lemma sum_range_rev_sq_eq {N Z : ℕ} (hZ : Z ≤ N) :
    ∑ j ∈ Finset.range Z, (N - 1 - j) ^ 2 =
      ∑ j ∈ Finset.range Z, j ^ 2 + Z * (N - 1) * (N - Z) := by {
  induction Z with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ N := by { omega }
    have hN1 : 1 ≤ N := by { omega }
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih hk_le]
    let u := N - 1 - k
    have h1 : N - 1 = u + k := by { omega }
    have h2 : N - k = u + 1 := by { omega }
    have h3 : N - (k + 1) = u := by { omega }
    change ∑ j ∈ Finset.range k, j ^ 2 + k * (N - 1) * (N - k) + u ^ 2 =
      ∑ j ∈ Finset.range k, j ^ 2 + k ^ 2 + (k + 1) * (N - 1) * (N - (k + 1))
    rw [h1, h2, h3]
    ring
}

/-- Reversing `S ⊆ range N` via `x ↦ N - 1 - x` preserves cardinality and sums. -/
lemma sum_rev_image_sq_bounds {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N) :
    ∑ j ∈ Finset.range S.card, j ^ 2 ≤ ∑ x ∈ S, (N - 1 - x) ^ 2 ∧
      ∑ x ∈ S, (N - 1 - x) ^ 2 ≤ ∑ j ∈ Finset.range S.card, (N - 1 - j) ^ 2 := by {
  let T := S.image (fun x => N - 1 - x)
  have h_inj : Set.InjOn (fun x => N - 1 - x) S := by {
    intro x hx y hy h_eq
    change N - 1 - x = N - 1 - y at h_eq
    have hxN := Finset.mem_range.mp (hS hx)
    have hyN := Finset.mem_range.mp (hS hy)
    omega
  }
  have hT_sub : T ⊆ Finset.range N := by {
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxN := Finset.mem_range.mp (hS hx)
    exact Finset.mem_range.mpr (by { omega })
  }
  have hT_card : T.card = S.card := Finset.card_image_of_injOn h_inj
  have hT_sum : ∑ y ∈ T, y ^ 2 = ∑ x ∈ S, (N - 1 - x) ^ 2 :=
    Finset.sum_image (f := fun y => y ^ 2) h_inj
  have h_mono : Monotone (fun y : ℕ => y ^ 2) := fun a b hab => Nat.pow_le_pow_left hab 2
  have h_lo := monotone_sum_range_le_sum T h_mono
  have h_hi := monotone_sum_le_sum_range_rev hT_sub h_mono
  rw [hT_card, hT_sum] at h_lo h_hi
  exact ⟨h_lo, h_hi⟩
}

/-- **Sharp Second-Moment + Covariance Packing Upper Bound** for `vanEckNthTerm`:
the 2nd-moment sibling of `sum_vanEck_le_zeros_mul_complement`! -/
theorem vanEck_second_moment_add_cov_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (2 * (N - n) * vanEckNthTerm n + vanEckNthTerm n ^ 2) ≤
      (posZeroIndices N).card * (N - 1) * (N - (posZeroIndices N).card) := by {
  have h_eq := vanEck_right_quadratic_forest_eq N
  let Z := (posZeroIndices N).card
  have hF_card : (firstOccIndices N).card = Z := by {
    have hc := sum_seenValues_firstOcc_eq (fun _ => (1 : ℕ)) N
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
    rw [← hc, seenValues_card_eq_posZeroIndices_card N]
  }
  have hL_card : (lastOccIndices N).card = Z := by {
    have hc := sum_seenValues_lastOcc_eq (fun _ => (1 : ℕ)) N
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
    rw [← hc, seenValues_card_eq_posZeroIndices_card N]
  }
  have hF_sub : firstOccIndices N ⊆ Finset.range N := Finset.filter_subset _ _
  have hL_sub : lastOccIndices N ⊆ Finset.range N := Finset.filter_subset _ _
  have hZ_le : Z ≤ N := by {
    rw [← hF_card]
    exact (Finset.card_le_card hF_sub).trans_eq (Finset.card_range N)
  }
  have hF_hi := (sum_rev_image_sq_bounds hF_sub).2
  have hL_lo := (sum_rev_image_sq_bounds hL_sub).1
  rw [hF_card] at hF_hi
  rw [hL_card] at hL_lo
  have h_diff := sum_range_rev_sq_eq hZ_le
  change _ ≤ Z * (N - 1) * (N - Z)
  omega
}

/-!
## Section 4: `3`-Spaced Zero Packing & Halved `Z * (W + 1 - 2 * Z)` Sum Bound
-/

/-- Maximum of a nonempty `3`-spaced `S : Finset ℕ` above `A` is at least `A + 3(|S| - 1)`. -/
lemma three_spaced_max_ge {S : Finset ℕ} {A : ℕ} (hne : S.Nonempty)
    (hA : ∀ x ∈ S, A ≤ x) (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → 3 ≤ y - x) :
    3 * (S.card - 1) ≤ S.max' hne - A := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk1 : k ≤ 1
    · omega
    · let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      let S' := S.erase m
      have hS'_card : S'.card = k - 1 := by {
        rw [Finset.card_erase_of_mem hm_mem, h_card]
      }
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by { omega })
      have hA' : ∀ x ∈ S', A ≤ x := fun x hx => hA x (Finset.erase_subset m S hx)
      have hsp' : ∀ x ∈ S', ∀ y ∈ S', x < y → 3 ≤ y - x :=
        fun x hx y hy hxy => hsp x (Finset.erase_subset m S hx) y (Finset.erase_subset m S hy) hxy
      have h_ih := ih (k - 1) (by { omega }) hS'_ne hA' hsp' hS'_card
      let m' := S'.max' hS'_ne
      have hm'_mem : m' ∈ S' := Finset.max'_mem S' hS'_ne
      have hm'_er := Finset.mem_erase.mp hm'_mem
      have hm'_lt : m' < m := Nat.lt_of_le_of_ne (Finset.le_max' S m' hm'_er.2) hm'_er.1
      have h_gap : 3 ≤ m - m' := hsp m' hm'_er.2 m hm_mem hm'_lt
      have hm'_A : A ≤ m' := hA' m' hm'_mem
      change 3 * (k - 1 - 1) ≤ m' - A at h_ih
      change 3 * (k - 1) ≤ m - A
      omega
}

/-- Sum of `x - A` over a `3`-spaced `S : Finset ℕ` above `A` is at least `3|S|(|S| - 1)/2`. -/
theorem three_spaced_sum_sub_ge (S : Finset ℕ) (A : ℕ)
    (hA : ∀ x ∈ S, A ≤ x) (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → 3 ≤ y - x) :
    3 * S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, (x - A) := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hm_ge := three_spaced_max_ge hne hA hsp
      rw [h_card] at hm_ge
      let S' := S.erase m
      have hS'_card : S'.card = k' := by {
        rw [Finset.card_erase_of_mem hm_mem, h_card]
        rfl
      }
      have hA' : ∀ x ∈ S', A ≤ x := fun x hx => hA x (Finset.erase_subset m S hx)
      have hsp' : ∀ x ∈ S', ∀ y ∈ S', x < y → 3 ≤ y - x :=
        fun x hx y hy hxy => hsp x (Finset.erase_subset m S hx) y (Finset.erase_subset m S hy) hxy
      have h_ih := ih k' (Nat.lt_succ_self k') S' hA' hsp' hS'_card
      rw [← Finset.add_sum_erase S (fun x => x - A) hm_mem]
      change 3 * (k' + 1) * k' ≤ 2 * (m - A + ∑ x ∈ S', (x - A))
      have h_alg : 3 * (k' + 1) * k' = 6 * k' + 3 * k' * (k' - 1) := by {
        cases k' with
        | zero => omega
        | succ k'' =>
          change 3 * (k'' + 2) * (k'' + 1) = 6 * (k'' + 1) + 3 * (k'' + 1) * k''
          ring
      }
      omega
}


/-- Upper bound on shifted frontier indices `∑_{p ∈ fromLastIdx} (p - A)` in `[A, N)`. -/
lemma fromLastIdx_two_mul_sum_sub_le (g : ℕ → ℕ) (A N : ℕ) :
    2 * ∑ p ∈ fromLastIdx g A N, (p - A) +
        (fromLastIdx g A N).card * ((fromLastIdx g A N).card - 1) ≤
      2 * ((fromLastIdx g A N).card * (N - A - 1)) := by {
  let L' := (fromLastIdx g A N).image (fun p => p - A)
  have hL_inj : Set.InjOn (fun p => p - A) (fromLastIdx g A N) := by {
    intro x hx y hy h_eq
    change x - A = y - A at h_eq
    have hxA := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
    have hyA := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
    omega
  }
  have hL'_sub : L' ⊆ Finset.range (N - A) := by {
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hp_i := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by { omega })
  }
  have hL_hi := two_mul_sum_le_of_subset_range hL'_sub
  rw [Finset.card_image_of_injOn hL_inj, Finset.sum_image hL_inj] at hL_hi
  exact hL_hi
}

/-- **Halved Windowed Packing Bound** when `fromZeroIdx g A N` is `3`-spaced:
for `P = 0` (`fromPreAnchorIdx g A N = ∅`), `∑ g(m+1) ≤ Z * (W + 1 - 2 * Z) ≤ (W + 1)^2 / 8`! -/
theorem isVanEckFrom_window_sum_le_three_spaced (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (_hAN : A ≤ N)
    (hsp : ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → 3 ≤ y - x) :
    2 * ∑ m ∈ Finset.Ico A N, g (m + 1) +
        3 * (fromZeroIdx g A N).card * ((fromZeroIdx g A N).card - 1) +
        (fromLastIdx g A N).card * ((fromLastIdx g A N).card - 1) ≤
      2 * ((fromLastIdx g A N).card * (N - A - 1)) +
        2 * ∑ p ∈ fromPreAnchorIdx g A N, (A - p) := by {
  have h_sum := isVanEckFrom_sum_succ_eq g M_0 A N h_rec hA
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  let Z := (fromZeroIdx g A N).card
  let P := (fromPreAnchorIdx g A N).card
  let L := (fromLastIdx g A N).card
  have hZ_A : ∀ x ∈ fromZeroIdx g A N, A ≤ x :=
    fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
  have hZ_lo := three_spaced_sum_sub_ge (fromZeroIdx g A N) A hZ_A hsp
  have hL_hi := fromLastIdx_two_mul_sum_sub_le g A N
  have hZ_shift : ∑ x ∈ fromZeroIdx g A N, (x - A) + Z * A = ∑ x ∈ fromZeroIdx g A N, x := by {
    have hc : Z * A = ∑ _x ∈ fromZeroIdx g A N, A := by { simp [Z] }
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hZ_A x hx))
  }
  have hL_shift : ∑ p ∈ fromLastIdx g A N, (p - A) + L * A = ∑ p ∈ fromLastIdx g A N, p := by {
    have hc : L * A = ∑ _p ∈ fromLastIdx g A N, A := by { simp [L] }
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p hp =>
      Nat.sub_add_cancel (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  }
  have hP_shift : ∑ p ∈ fromPreAnchorIdx g A N, (A - p) + ∑ p ∈ fromPreAnchorIdx g A N, p =
      P * A := by {
    rw [← Finset.sum_add_distrib]
    have hc : ∑ p ∈ fromPreAnchorIdx g A N, (A - p + p) = ∑ _p ∈ fromPreAnchorIdx g A N, A :=
      Finset.sum_congr rfl (fun p hp => by {
        have hpA := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        omega
      })
    rw [hc, Finset.sum_const, smul_eq_mul]
  }
  have hLA : L * A = Z * A + P * A := by {
    change (fromLastIdx g A N).card * A = _
    rw [h_card, add_mul]
  }
  change 2 * ∑ m ∈ Finset.Ico A N, g (m + 1) + 3 * Z * (Z - 1) + L * (L - 1) ≤
    2 * (L * (N - A - 1)) + 2 * ∑ p ∈ fromPreAnchorIdx g A N, (A - p)
  change 2 * ∑ x ∈ fromLastIdx g A N, (x - A) + L * (L - 1) ≤ 2 * (L * (N - A - 1)) at hL_hi
  change 3 * Z * (Z - 1) ≤ 2 * ∑ x ∈ fromZeroIdx g A N, (x - A) at hZ_lo
  omega
}

/-- Specialization when `fromPreAnchorIdx g A N = ∅` (`P = 0`):
`∑ g(m+1) ≤ Z * (N - A + 1 - 2 * Z)`, cutting the `Z * (N - A - Z)` cap in half! -/
theorem isVanEckFrom_depletion_sum_le_halved_cap (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hAN : A ≤ N)
    (hsp : ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → 3 ≤ y - x)
    (hP0 : fromPreAnchorIdx g A N = ∅) :
    ∑ m ∈ Finset.Ico A N, g (m + 1) ≤
      (fromZeroIdx g A N).card * (N - A + 1 - 2 * (fromZeroIdx g A N).card) := by {
  have h_main := isVanEckFrom_window_sum_le_three_spaced g M_0 A N h_rec hA hAN hsp
  have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
  rw [hP0, Finset.card_empty, add_zero] at h_card
  rw [hP0, Finset.sum_empty, mul_zero, add_zero, h_card] at h_main
  let Z := (fromZeroIdx g A N).card
  let W := N - A
  by_cases hZ0 : Z = 0
  · have hZ_eq : (fromZeroIdx g A N).card = 0 := hZ0
    rw [hZ_eq] at h_main
    change _ ≤ Z * (W + 1 - 2 * Z)
    rw [hZ0]
    omega
  · have hZ_le_W : Z ≤ W := by {
      have hc := Finset.card_le_card
        (Finset.filter_subset (fun m => g (m + 1) = 0) (Finset.Ico A N))
      rw [Nat.card_Ico] at hc
      exact hc
    }
    have h2Z : 2 * Z ≤ W + 1 := by {
      by_cases hZ1 : Z = 1
      · omega
      · have hne : (fromZeroIdx g A N).Nonempty := Finset.card_pos.mp (by { omega })
        have hmx := three_spaced_max_ge hne
          (fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1) hsp
        have hmx_lt : (fromZeroIdx g A N).max' hne < N :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).2
        change 3 * (Z - 1) ≤ (fromZeroIdx g A N).max' hne - A at hmx
        omega
    }
    have h1 : W - 1 = (W + 1 - 2 * Z) + 2 * (Z - 1) := by { omega }
    change 2 * ∑ m ∈ Finset.Ico A N, g (m + 1) + 3 * Z * (Z - 1) + Z * (Z - 1) ≤
      2 * (Z * (W - 1)) at h_main
    change ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ Z * (W + 1 - 2 * Z)
    have h_alg : 2 * (Z * (W - 1)) =
        2 * (Z * (W + 1 - 2 * Z)) + (3 * Z * (Z - 1) + Z * (Z - 1)) := by {
      rw [h1]
      ring
    }
    omega
}

/-!
## Section 5: Post-Anchor `2`-Free Spacing, `{0, 1}` Density & Windowed Moment Floors
-/

/-- `IsPostAnchorTwoFree g M_0 A` packages the post-cut `2`-free, `(1, 1)`-free invariants
on `[A, ∞)` with `M_0 + 1 ≤ A`, a prior positive zero `1 ≤ z_0 ≤ A`, and `1` anchored. -/
def IsPostAnchorTwoFree (g : ℕ → ℕ) (M_0 A : ℕ) : Prop :=
  g 0 = 0 ∧ IsVanEckFrom g M_0 ∧ M_0 + 1 ≤ A ∧
    (∀ j > M_0, g j ≠ 2) ∧
    (∀ j ≥ M_0, ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
    (∃ z_0, 1 ≤ z_0 ∧ z_0 ≤ A ∧ g z_0 = 0) ∧
    (∀ q > A, g q = 1 → ∃ i < q, g i = 1)

/-- `IsPostAnchorTwoFree` is upward-closed in the cut `A`. -/
lemma isPostAnchorTwoFree_mono {g : ℕ → ℕ} {M_0 A A' : ℕ} (hAA : A ≤ A')
    (h : IsPostAnchorTwoFree g M_0 A) : IsPostAnchorTwoFree g M_0 A' := by {
  rcases h with ⟨hg0, hrec, hMA, hno2, hno11, ⟨z_0, hz1, hzA, hgz0⟩, h1⟩
  refine ⟨hg0, hrec, by { omega }, hno2, hno11, ⟨z_0, hz1, by { omega }, hgz0⟩, ?_⟩
  intro q hq hgq
  exact h1 q (by { omega }) hgq
}

/-- `vanEckNthTerm` satisfies `IsPostAnchorTwoFree` on `[A, ∞)` for `max (N_0 + 1) 2 ≤ A`
whenever `∀ m > N_0, vanEckNthTerm m ≠ 2`. -/
lemma vanEck_isPostAnchorTwoFree (N_0 A : ℕ) (h_no2 : ∀ m > N_0, vanEckNthTerm m ≠ 2)
    (hA : max (N_0 + 1) 2 ≤ A) : IsPostAnchorTwoFree vanEckNthTerm N_0 A := by {
  refine ⟨rfl, vanEckNthTerm_isVanEckFrom N_0, by { omega }, h_no2,
    fun j _ => vanEck_no_consecutive_ones j, ⟨1, le_rfl, by { omega }, rfl⟩, ?_⟩
  intro q hq _
  exact ⟨2, by { omega }, rfl⟩
}

/-- Every post-anchor zero `g z = 0` (`z > A`) satisfies `3 ≤ g (z + 1)`. -/
lemma postAnchor_zero_next_ge_three {g : ℕ → ℕ} {M_0 A z : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hzA : A < z) (hgz : g z = 0) :
    3 ≤ g (z + 1) := by {
  rcases h with ⟨hg0, hrec, hMA, hno2, _, ⟨z_0, hz1, hz0A, hgz0⟩, _⟩
  let S := (Finset.Icc 1 (z - 1)).filter (fun k => g k = 0)
  have hS_ne : S.Nonempty :=
    ⟨z_0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, by { omega }⟩, hgz0⟩⟩
  let zp := S.max' hS_ne
  have hzp_f := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hzp_i := Finset.mem_Icc.mp hzp_f.1
  have h_no_int : ∀ k, zp < k → k < z → g k ≠ 0 := by {
    intro k hk1 hk2 hgk0
    have hk_mem : k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hgk0⟩
    have hle := Finset.le_max' S k hk_mem
    omega
  }
  have h_gap : g (z + 1) = z - zp :=
    isVanEckFrom_eq_gap_of_consec g M_0 zp z hrec (by { omega }) (by { omega })
      (hzp_f.2.trans hgz.symm) (fun k hk1 hk2 => by {
        rw [hgz]
        exact h_no_int k hk1 hk2
      })
  have h_ge2 : 2 ≤ z - zp := by {
    by_contra hlt2
    have h_eq : z = zp + 1 := by { omega }
    have hzp_pos : 0 < g (zp + 1) :=
      (isVanEckFrom_pos_iff_seen g M_0 zp hrec (by { omega })).mpr
        ⟨0, by { omega }, hg0.trans hzp_f.2.symm⟩
    rw [← h_eq, hgz] at hzp_pos
    omega
  }
  have hne2 : g (z + 1) ≠ 2 := hno2 (z + 1) (by { omega })
  omega
}

/-- Every post-anchor zero `g z = 0` (`z > A`) clears TWO steps: `3 ≤ g (z + 1) ∧ 3 ≤ g (z + 2)`. -/
theorem postAnchor_zero_next_two_ge_three {g : ℕ → ℕ} {M_0 A z : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hzA : A < z) (hgz : g z = 0) :
    3 ≤ g (z + 1) ∧ 3 ≤ g (z + 2) := by {
  have h1 := postAnchor_zero_next_ge_three h hzA hgz
  rcases h with ⟨_, hrec, hMA, hno2, _, _, _⟩
  refine ⟨h1, ?_⟩
  have hne0 : g (z + 2) ≠ 0 := by {
    intro hz2
    have h_gap2 : g (z + 3) = z + 2 - z :=
      isVanEckFrom_eq_gap_of_consec g M_0 z (z + 2) hrec (by { omega }) (by { omega })
        (hgz.trans hz2.symm) (fun k hk1 hk2 => by {
          have hk_eq : k = z + 1 := by { omega }
          rw [hk_eq, hz2]
          omega
        })
    exact hno2 (z + 3) (by { omega }) (by { omega })
  }
  have hne1 : g (z + 2) ≠ 1 := by {
    intro h_eq1
    have h_pos1 : 0 < g (z + 1 + 1) := by {
      have heq : z + 1 + 1 = z + 2 := by { omega }
      rw [heq, h_eq1]
      omega
    }
    have hl := isVanEckFrom_pos_link g M_0 (z + 1) hrec (by { omega }) h_pos1
    have h_idx : z + 1 - g (z + 1 + 1) = z := by {
      have heq : z + 1 + 1 = z + 2 := by { omega }
      rw [heq, h_eq1]
      omega
    }
    rw [h_idx, hgz] at hl
    omega
  }
  have hne2 : g (z + 2) ≠ 2 := hno2 (z + 2) (by { omega })
  omega
}

/-- Every post-anchor `1` (`q > A`) satisfies `3 ≤ g (q + 1)` and `g (q + 2) ∉ {1, 2}`. -/
lemma postAnchor_one_next_spec {g : ℕ → ℕ} {M_0 A q : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hqA : A < q) (hgq : g q = 1) :
    3 ≤ g (q + 1) ∧ g (q + 2) ≠ 1 ∧ g (q + 2) ≠ 2 := by {
  rcases h with ⟨_, hrec, hMA, hno2, hno11, _, h1_anc⟩
  have h_pos : 0 < g (q + 1) := by {
    rcases h1_anc q hqA hgq with ⟨i, hiq, hgi⟩
    exact (isVanEckFrom_pos_iff_seen g M_0 q hrec (by { omega })).mpr ⟨i, hiq, hgi.trans hgq.symm⟩
  }
  have hq1_ne1 : g (q + 1) ≠ 1 := fun h1 => hno11 q (by { omega }) ⟨hgq, h1⟩
  have hq1_ne2 : g (q + 1) ≠ 2 := hno2 (q + 1) (by { omega })
  have hq1_ge3 : 3 ≤ g (q + 1) := by { omega }
  have hq2_ne1 : g (q + 2) ≠ 1 := by {
    intro h2_1
    have h_pos2 : 0 < g (q + 1 + 1) := by {
      have heq : q + 1 + 1 = q + 2 := by { omega }
      rw [heq, h2_1]
      omega
    }
    have hl := isVanEckFrom_pos_link g M_0 (q + 1) hrec (by { omega }) h_pos2
    have h_idx : q + 1 - g (q + 1 + 1) = q := by {
      have heq : q + 1 + 1 = q + 2 := by { omega }
      rw [heq, h2_1]
      omega
    }
    rw [h_idx, hgq] at hl
    omega
  }
  exact ⟨hq1_ge3, hq2_ne1, hno2 (q + 2) (by { omega })⟩
}

/-- Any post-anchor `{0, 1}` term (`g n ≤ 1`, `n > A`) is followed by `3 ≤ g (n + 1)`. -/
lemma postAnchor_small_next_ge_three {g : ℕ → ℕ} {M_0 A n : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hnA : A < n) (hle : g n ≤ 1) :
    3 ≤ g (n + 1) := by {
  have hcases : g n = 0 ∨ g n = 1 := by { omega }
  rcases hcases with hz | h1
  · exact (postAnchor_zero_next_two_ge_three h hnA hz).1
  · exact (postAnchor_one_next_spec h hnA h1).1
}

/-- Post-anchor zeros in `[A, N)` (`fromZeroIdx g A N`, i.e. `g(m+1) = 0`) are `3`-spaced! -/
lemma postAnchor_fromZeroIdx_three_spaced {g : ℕ → ℕ} {M_0 A N : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) :
    ∀ x ∈ fromZeroIdx g A N, ∀ y ∈ fromZeroIdx g A N, x < y → 3 ≤ y - x := by {
  intro x hx y hy hxy
  have hxf := Finset.mem_filter.mp hx
  have hyf := Finset.mem_filter.mp hy
  have hxA : A < x + 1 := by {
    have hxi := Finset.mem_Ico.mp hxf.1
    omega
  }
  have h_two := postAnchor_zero_next_two_ge_three h hxA hxf.2
  by_contra hlt3
  have hcases : y = x + 1 ∨ y = x + 2 := by { omega }
  rcases hcases with rfl | rfl
  · have hz : g (x + 2) = 0 := hyf.2
    have h1 : x + 1 + 1 = x + 2 := by { omega }
    rw [h1] at h_two
    omega
  · have hz : g (x + 3) = 0 := hyf.2
    have h2 : x + 1 + 2 = x + 3 := by { omega }
    rw [h2] at h_two
    omega
}

/-- Split `Ioc a (a + (k + L'))` into `Ioc a (a + k)` and `Ioc (a + k) (a + k + L')`. -/
lemma card_filter_ioc_split (P : ℕ → Prop) [DecidablePred P] (a k L' : ℕ) :
    ((Finset.Ioc a (a + (k + L'))).filter P).card =
      ((Finset.Ioc a (a + k)).filter P).card +
        ((Finset.Ioc (a + k) (a + k + L')).filter P).card := by {
  have h_disj : Disjoint ((Finset.Ioc a (a + k)).filter P)
      ((Finset.Ioc (a + k) (a + k + L')).filter P) := by {
    refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1
    omega
  }
  have h_eq : (Finset.Ioc a (a + (k + L'))).filter P =
      (Finset.Ioc a (a + k)).filter P ∪ (Finset.Ioc (a + k) (a + k + L')).filter P := by {
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : x ≤ a + k
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by { omega }, by { omega }⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by { omega }⟩, hp⟩
      · exact ⟨⟨by { omega }, by { omega }⟩, hp⟩
  }
  rw [h_eq, Finset.card_union_of_disjoint h_disj]
}

/-- Singleton interval `Ioc a (a + 1) = {a + 1}`. -/
lemma ioc_add_one_eq (a : ℕ) : Finset.Ioc a (a + 1) = {a + 1} := by {
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_singleton]
  omega
}

/-- Left-step count reduction when `P (a + 1)` holds. -/
lemma card_filter_ioc_succ_pos (P : ℕ → Prop) [DecidablePred P] (a L : ℕ) (hp : P (a + 1)) :
    ((Finset.Ioc a (a + (L + 1))).filter P).card =
      1 + ((Finset.Ioc (a + 1) (a + 1 + L)).filter P).card := by {
  have h_eq : a + (L + 1) = a + (1 + L) := by { omega }
  rw [h_eq, card_filter_ioc_split P a 1 L, ioc_add_one_eq, Finset.filter_singleton, if_pos hp,
    Finset.card_singleton]
}

/-- Left-step count reduction when `¬ P (a + 1)`. -/
lemma card_filter_ioc_succ_neg (P : ℕ → Prop) [DecidablePred P] (a L : ℕ) (hnp : ¬ P (a + 1)) :
    ((Finset.Ioc a (a + (L + 1))).filter P).card =
      ((Finset.Ioc (a + 1) (a + 1 + L)).filter P).card := by {
  have h_eq : a + (L + 1) = a + (1 + L) := by { omega }
  rw [h_eq, card_filter_ioc_split P a 1 L, ioc_add_one_eq, Finset.filter_singleton, if_neg hnp,
    Finset.card_empty, zero_add]
}

/-- **Windowed Zero-Density Bound (`≤ 1/3`)**: in any post-anchor `2`-free window `(A, A + L]`,
`3 * #zeros ≤ L + 2`. -/
theorem postAnchor_zeros_one_third_bound {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    3 * ((Finset.Ioc A (A + L)).filter (fun n => g n = 0)).card ≤ L + 2 := by {
  induction L using Nat.strong_induction_on generalizing A with
  | h L ih =>
    match L with
    | 0 => simp
    | 1 =>
      rw [ioc_add_one_eq, Finset.filter_singleton]
      by_cases hz1 : g (A + 1) = 0
      · rw [if_pos hz1]
        simp
      · rw [if_neg hz1]
        simp
    | 2 =>
      by_cases hz1 : g (A + 1) = 0
      · have h_two := postAnchor_zero_next_two_ge_three h (by { omega }) hz1
        have hnz2 : ¬ g (A + 1 + 1) = 0 := by { omega }
        rw [card_filter_ioc_succ_pos _ A 1 hz1, card_filter_ioc_succ_neg _ (A + 1) 0 hnz2]
        simp
      · rw [card_filter_ioc_succ_neg _ A 1 hz1, ioc_add_one_eq, Finset.filter_singleton]
        by_cases hz2 : g (A + 1 + 1) = 0
        · rw [if_pos hz2]
          simp
        · rw [if_neg hz2]
          simp
    | L' + 3 =>
      by_cases hz1 : g (A + 1) = 0
      · have h_two := postAnchor_zero_next_two_ge_three h (by { omega }) hz1
        have hnz2 : ¬ g (A + 1 + 1) = 0 := by { omega }
        have hnz3 : ¬ g (A + 1 + 1 + 1) = 0 := by {
          have heq : A + 1 + 1 + 1 = A + 1 + 2 := by { omega }
          rw [heq]
          omega
        }
        rw [card_filter_ioc_succ_pos _ A (L' + 2) hz1,
          card_filter_ioc_succ_neg _ (A + 1) (L' + 1) hnz2,
          card_filter_ioc_succ_neg _ (A + 1 + 1) L' hnz3]
        have h_ih := ih L' (by { omega }) (A + 1 + 1 + 1)
          (isPostAnchorTwoFree_mono (by { omega }) h)
        omega
      · rw [card_filter_ioc_succ_neg _ A (L' + 2) hz1]
        have h_ih := ih (L' + 2) (by { omega }) (A + 1)
          (isPostAnchorTwoFree_mono (by { omega }) h)
        omega
}

/-- **Windowed One-Density Bound (`≤ 1/3`)**: in any post-anchor `2`-free window `(A, A + L]`,
`3 * #ones ≤ L + 2`. -/
theorem postAnchor_ones_one_third_bound {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    3 * ((Finset.Ioc A (A + L)).filter (fun n => g n = 1)).card ≤ L + 2 := by {
  induction L using Nat.strong_induction_on generalizing A with
  | h L ih =>
    match L with
    | 0 => simp
    | 1 =>
      rw [ioc_add_one_eq, Finset.filter_singleton]
      by_cases h1 : g (A + 1) = 1
      · rw [if_pos h1]
        simp
      · rw [if_neg h1]
        simp
    | 2 =>
      by_cases h1 : g (A + 1) = 1
      · have hsp := postAnchor_one_next_spec h (by { omega }) h1
        have hn2 : ¬ g (A + 1 + 1) = 1 := by { omega }
        rw [card_filter_ioc_succ_pos _ A 1 h1, card_filter_ioc_succ_neg _ (A + 1) 0 hn2]
        simp
      · rw [card_filter_ioc_succ_neg _ A 1 h1, ioc_add_one_eq, Finset.filter_singleton]
        by_cases h2 : g (A + 1 + 1) = 1
        · rw [if_pos h2]
          simp
        · rw [if_neg h2]
          simp
    | L' + 3 =>
      by_cases h1 : g (A + 1) = 1
      · have hsp := postAnchor_one_next_spec h (by { omega }) h1
        have hn2 : ¬ g (A + 1 + 1) = 1 := by { omega }
        have hn3 : ¬ g (A + 1 + 1 + 1) = 1 := by {
          have heq : A + 1 + 1 + 1 = A + 1 + 2 := by { omega }
          rw [heq]
          exact hsp.2.1
        }
        rw [card_filter_ioc_succ_pos _ A (L' + 2) h1,
          card_filter_ioc_succ_neg _ (A + 1) (L' + 1) hn2,
          card_filter_ioc_succ_neg _ (A + 1 + 1) L' hn3]
        have h_ih := ih L' (by { omega }) (A + 1 + 1 + 1)
          (isPostAnchorTwoFree_mono (by { omega }) h)
        omega
      · rw [card_filter_ioc_succ_neg _ A (L' + 2) h1]
        have h_ih := ih (L' + 2) (by { omega }) (A + 1)
          (isPostAnchorTwoFree_mono (by { omega }) h)
        omega
}

/-- Exceptional `1`s in `(A, N]`: indices `n` where `g n = 1` and `g (n + 2) = 0`. -/
def exceptionalOnes (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ioc A N).filter (fun n => g n = 1 ∧ g (n + 2) = 0)

/-- Non-exceptional `{0, 1}` at `A + 1` clears TWO steps (`g(A+2) ≥ 3` and `g(A+3) ≥ 3`). -/
lemma postAnchor_nonexceptional_small_clears_two {g : ℕ → ℕ} {M_0 A : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hs : g (A + 1) ≤ 1)
    (hne : ¬ (g (A + 1) = 1 ∧ g (A + 1 + 2) = 0)) :
    ¬ g (A + 1 + 1) ≤ 1 ∧ ¬ g (A + 1 + 1 + 1) ≤ 1 := by {
  have h2_ge3 := postAnchor_small_next_ge_three h (by { omega }) hs
  refine ⟨by { omega }, ?_⟩
  have hcases : g (A + 1) = 0 ∨ g (A + 1) = 1 := by { omega }
  rcases hcases with hz | h1
  · have h_two := postAnchor_zero_next_two_ge_three h (by { omega }) hz
    have heq : A + 1 + 1 + 1 = A + 1 + 2 := by { omega }
    rw [heq]
    omega
  · have hsp := postAnchor_one_next_spec h (by { omega }) h1
    have heq : A + 1 + 1 + 1 = A + 1 + 2 := by { omega }
    rw [heq]
    have hnz : g (A + 1 + 2) ≠ 0 := fun hz3 => hne ⟨h1, hz3⟩
    have hne1 := hsp.2.1
    have hne2 := hsp.2.2
    omega
}

/-- Inductive step (`L' + 3`) for the asymptotic `{0, 1}` one-third bound. -/
lemma postAnchor_small_asymptotic_step3 {g : ℕ → ℕ} {M_0 A L' : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A)
    (ih : ∀ m < L' + 3, ∀ A', IsPostAnchorTwoFree g M_0 A' →
      3 * ((Finset.Ioc A' (A' + m)).filter (fun n => g n ≤ 1)).card ≤
        m + 2 + (exceptionalOnes g A' (A' + m)).card) :
    3 * ((Finset.Ioc A (A + (L' + 3))).filter (fun n => g n ≤ 1)).card ≤
      L' + 3 + 2 + (exceptionalOnes g A (A + (L' + 3))).card := by {
  by_cases hs1 : g (A + 1) ≤ 1
  · by_cases hex : g (A + 1) = 1 ∧ g (A + 1 + 2) = 0
    · have h2_ge3 := postAnchor_small_next_ge_three h (by { omega }) hs1
      have hn2 : ¬ g (A + 1 + 1) ≤ 1 := by { omega }
      have hex2 : ¬ (g (A + 1 + 1) = 1 ∧ g (A + 1 + 1 + 2) = 0) := by { omega }
      rw [card_filter_ioc_succ_pos _ A (L' + 2) hs1,
        card_filter_ioc_succ_neg _ (A + 1) (L' + 1) hn2]
      unfold exceptionalOnes
      rw [card_filter_ioc_succ_pos _ A (L' + 2) hex,
        card_filter_ioc_succ_neg _ (A + 1) (L' + 1) hex2]
      have h_ih := ih (L' + 1) (by { omega }) (A + 1 + 1)
        (isPostAnchorTwoFree_mono (by { omega }) h)
      unfold exceptionalOnes at h_ih
      omega
    · have h_cl := postAnchor_nonexceptional_small_clears_two h hs1 hex
      rw [card_filter_ioc_succ_pos _ A (L' + 2) hs1,
        card_filter_ioc_succ_neg _ (A + 1) (L' + 1) h_cl.1,
        card_filter_ioc_succ_neg _ (A + 1 + 1) L' h_cl.2]
      have hex2 : ¬ (g (A + 1 + 1) = 1 ∧ g (A + 1 + 1 + 2) = 0) :=
        fun hx => h_cl.1 (by { omega })
      have hex3 : ¬ (g (A + 1 + 1 + 1) = 1 ∧ g (A + 1 + 1 + 1 + 2) = 0) :=
        fun hx => h_cl.2 (by { omega })
      unfold exceptionalOnes
      rw [card_filter_ioc_succ_neg _ A (L' + 2) hex,
        card_filter_ioc_succ_neg _ (A + 1) (L' + 1) hex2,
        card_filter_ioc_succ_neg _ (A + 1 + 1) L' hex3]
      have h_ih := ih L' (by { omega }) (A + 1 + 1 + 1)
        (isPostAnchorTwoFree_mono (by { omega }) h)
      unfold exceptionalOnes at h_ih
      omega
  · rw [card_filter_ioc_succ_neg _ A (L' + 2) hs1]
    have hex : ¬ (g (A + 1) = 1 ∧ g (A + 1 + 2) = 0) := fun hx => hs1 (by { omega })
    unfold exceptionalOnes
    rw [card_filter_ioc_succ_neg _ A (L' + 2) hex]
    have h_ih := ih (L' + 2) (by { omega }) (A + 1) (isPostAnchorTwoFree_mono (by { omega }) h)
    unfold exceptionalOnes at h_ih
    omega
}

/-- **Asymptotic `{0, 1}` One-Third Bound**: in any post-anchor `2`-free window `(A, A + L]`,
`3 * #{0, 1} ≤ L + 2 + |exceptionalOnes g A (A + L)|`. -/
theorem postAnchor_small_asymptotic_one_third_bound {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    3 * ((Finset.Ioc A (A + L)).filter (fun n => g n ≤ 1)).card ≤
      L + 2 + (exceptionalOnes g A (A + L)).card := by {
  induction L using Nat.strong_induction_on generalizing A with
  | h L ih =>
    match L with
    | 0 => simp [exceptionalOnes]
    | 1 =>
      have hc : ((Finset.Ioc A (A + 1)).filter (fun n => g n ≤ 1)).card ≤ 1 := by {
        rw [ioc_add_one_eq]
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton (A + 1))
      }
      omega
    | 2 =>
      by_cases hs1 : g (A + 1) ≤ 1
      · have h2_ge3 := postAnchor_small_next_ge_three h (by { omega }) hs1
        have hn2 : ¬ g (A + 1 + 1) ≤ 1 := by { omega }
        rw [card_filter_ioc_succ_pos _ A 1 hs1, card_filter_ioc_succ_neg _ (A + 1) 0 hn2]
        have hc0 : ((Finset.Ioc (A + 1 + 1) (A + 1 + 1 + 0)).filter (fun n => g n ≤ 1)).card = 0 :=
          by { simp }
        rw [hc0]
        omega
      · rw [card_filter_ioc_succ_neg _ A 1 hs1]
        have hc : ((Finset.Ioc (A + 1) (A + 1 + 1)).filter (fun n => g n ≤ 1)).card ≤ 1 := by {
          rw [ioc_add_one_eq]
          exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton (A + 1 + 1))
        }
        omega
    | L' + 3 => exact postAnchor_small_asymptotic_step3 h ih
}

/-- General `k`-spaced cardinality bound on `Ioc A (A + L)`: `k * |S| ≤ L + k - 1` (`k ≥ 1`). -/
lemma k_spaced_ioc_card_le {S : Finset ℕ} {A L k : ℕ} (hk : 1 ≤ k)
    (hS : S ⊆ Finset.Ioc A (A + L)) (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → k ≤ y - x) :
    k * S.card ≤ L + k - 1 := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S L with
  | h c ih =>
    cases c with
    | zero => omega
    | succ c' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hm_ioc := Finset.mem_Ioc.mp (hS hm_mem)
      cases c' with
      | zero => omega
      | succ c'' =>
        let S' := S.erase m
        have hS'_card : S'.card = c'' + 1 := by {
          rw [Finset.card_erase_of_mem hm_mem, h_card]
          rfl
        }
        have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by { omega })
        let m' := S'.max' hS'_ne
        have hm'_mem : m' ∈ S' := Finset.max'_mem S' hS'_ne
        have hm'_er := Finset.mem_erase.mp hm'_mem
        have hm'_ioc := Finset.mem_Ioc.mp (hS hm'_er.2)
        have hm'_lt : m' < m := Nat.lt_of_le_of_ne (Finset.le_max' S m' hm'_er.2) hm'_er.1
        have h_gap : k ≤ m - m' := hsp m' hm'_er.2 m hm_mem hm'_lt
        have hS'_sub : S' ⊆ Finset.Ioc A (A + (m' - A)) := by {
          intro x hx
          have hxe := Finset.mem_erase.mp hx
          have hxi := Finset.mem_Ioc.mp (hS hxe.2)
          have hx_le : x ≤ m' := Finset.le_max' S' x hx
          exact Finset.mem_Ioc.mpr ⟨hxi.1, by { omega }⟩
        }
        have hsp' : ∀ x ∈ S', ∀ y ∈ S', x < y → k ≤ y - x := by {
          intro x hx y hy hxy
          exact hsp x (Finset.erase_subset m S hx) y (Finset.erase_subset m S hy) hxy
        }
        have h_ih := ih (c'' + 1) (Nat.lt_succ_self _) hS'_sub hsp' hS'_card
        change k * (c'' + 2) ≤ L + k - 1
        have h_add : k * (c'' + 2) = k * (c'' + 1) + k := by { ring }
        omega
}

/-- Any `x ∈ exceptionalOnes g A N` has `g(x+1) ≥ 3, g(x+2) = 0, g(x+3) ≥ 3, g(x+4) ≥ 3`. -/
lemma exceptionalOne_four_step_profile {g : ℕ → ℕ} {M_0 A N x : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hx : x ∈ exceptionalOnes g A N) :
    A < x ∧ g x = 1 ∧ 3 ≤ g (x + 1) ∧ g (x + 2) = 0 ∧ 3 ≤ g (x + 3) ∧ 3 ≤ g (x + 4) := by {
  have hxf := Finset.mem_filter.mp hx
  have hxA : A < x := (Finset.mem_Ioc.mp hxf.1).1
  have hx1 := (postAnchor_one_next_spec h hxA hxf.2.1).1
  have hx2 := postAnchor_zero_next_two_ge_three h (by { omega }) hxf.2.2
  have h3 : x + 2 + 1 = x + 3 := by { omega }
  have h4 : x + 2 + 2 = x + 4 := by { omega }
  rw [h3, h4] at hx2
  exact ⟨hxA, hxf.2.1, hx1, hxf.2.2, hx2.1, hx2.2⟩
}

/-- If `x < y` in `exceptionalOnes g A N` satisfy `y < x + 8`, `(x, y)` has no `1` and
`(x + 2, y + 2)` has no `0`. -/
lemma exceptionalOnes_short_gap_clean {g : ℕ → ℕ} {M_0 A N x y : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hx : x ∈ exceptionalOnes g A N)
    (hy : y ∈ exceptionalOnes g A N) (hxy : x < y) (hlt8 : y < x + 8) :
    x + 5 ≤ y ∧ (∀ k, x < k → k < y → g k ≠ 1) ∧ (∀ k, x + 2 < k → k < y + 2 → g k ≠ 0) := by {
  have px := exceptionalOne_four_step_profile h hx
  have py := exceptionalOne_four_step_profile h hy
  have hy_ge5 : x + 5 ≤ y := by {
    by_contra hlt5
    rcases (by { omega } : y = x + 1 ∨ y = x + 2 ∨ y = x + 3 ∨ y = x + 4) with
      rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
  }
  refine ⟨hy_ge5, ?_, ?_⟩
  · intro k hk1 hk2 hgk1
    have hk_sp := postAnchor_one_next_spec h (by { omega }) hgk1
    have hk5 : x + 5 ≤ k := by {
      by_contra hlt
      rcases (by { omega } : k = x + 1 ∨ k = x + 2 ∨ k = x + 3 ∨ k = x + 4) with
        rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
    }
    rcases (by { omega } : y = k + 1 ∨ y = k + 2) with rfl | rfl
    · omega
    · exact hk_sp.2.1 py.2.1
  · intro k hk1 hk2 hgk0
    have hkz := postAnchor_zero_next_two_ge_three h (by { omega }) hgk0
    have hk5 : x + 5 ≤ k := by {
      by_contra hlt
      rcases (by { omega } : k = x + 3 ∨ k = x + 4) with rfl | rfl
      · omega
      · omega
    }
    rcases (by { omega } : k = y - 2 ∨ k = y - 1 ∨ k = y ∨ k = y + 1) with rfl | rfl | rfl | rfl
    · have heq : y - 2 + 2 = y := by { omega }
      rw [heq] at hkz
      omega
    · have heq : y - 1 + 1 = y := by { omega }
      rw [heq] at hkz
      omega
    · omega
    · omega
}

/-- Parallel-gap collision: any `x < y` in `exceptionalOnes g A N` satisfy `8 ≤ y - x`! -/
lemma postAnchor_exceptionalOnes_eight_spaced {g : ℕ → ℕ} {M_0 A N : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) :
    ∀ x ∈ exceptionalOnes g A N, ∀ y ∈ exceptionalOnes g A N, x < y → 8 ≤ y - x := by {
  intro x hx y hy hxy
  by_contra hlt8
  have hcl := exceptionalOnes_short_gap_clean h hx hy hxy (by { omega })
  have px := exceptionalOne_four_step_profile h hx
  have py := exceptionalOne_four_step_profile h hy
  rcases h with ⟨_, hrec, hMA, hno2, _, _, _⟩
  have hg_y1 : g (y + 1) = y - x :=
    isVanEckFrom_eq_gap_of_consec g M_0 x y hrec (by { omega }) hxy
      (px.2.1.trans py.2.1.symm) (fun k hk1 hk2 => by {
        rw [py.2.1]
        exact hcl.2.1 k hk1 hk2
      })
  have hg_y3 : g (y + 3) = y + 2 - (x + 2) :=
    isVanEckFrom_eq_gap_of_consec g M_0 (x + 2) (y + 2) hrec (by { omega }) (by { omega })
      (px.2.2.2.1.trans py.2.2.2.1.symm) (fun k hk1 hk2 => by {
        rw [py.2.2.2.1]
        exact hcl.2.2 k hk1 hk2
      })
  have h_ne_mid : ∀ k, y + 1 < k → k < y + 3 → g k ≠ g (y + 3) := by {
    intro k hk1 hk2
    have hk_eq : k = y + 2 := by { omega }
    rw [hk_eq, py.2.2.2.1]
    omega
  }
  have hg_y4 : g (y + 4) = y + 3 - (y + 1) :=
    isVanEckFrom_eq_gap_of_consec g M_0 (y + 1) (y + 3) hrec (by { omega }) (by { omega })
      (by { omega }) h_ne_mid
  exact hno2 (y + 4) (by { omega }) (by { omega })
}

/-- **Uniform `{0, 1}` Three-Eighths Window Bound (`≤ 3/8`, upgrading `1/2`)**:
in any post-anchor `2`-free window `(A, A + L]`, `8 * #{0, 1} ≤ 3 * L + 7`! -/
theorem postAnchor_small_three_eighths_bound {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    8 * ((Finset.Ioc A (A + L)).filter (fun n => g n ≤ 1)).card ≤ 3 * L + 7 := by {
  have h_asym := postAnchor_small_asymptotic_one_third_bound A L h
  have h_sub : exceptionalOnes g A (A + L) ⊆ Finset.Ioc A (A + L) := Finset.filter_subset _ _
  have h_e8 := k_spaced_ioc_card_le (k := 8) (by { omega }) h_sub
    (postAnchor_exceptionalOnes_eight_spaced h)
  omega
}

/-- Single-value chain span bound: for any `S : Finset ℕ` of occurrences of `v` in `[M_0, N]`
with positive return gaps `0 < g(n + 1)`, the sum of gaps `∑_{n ∈ S} g(n + 1) ≤ N`. -/
theorem isVanEckFrom_value_chain_sum_le (g : ℕ → ℕ) (M_0 v N : ℕ) (S : Finset ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (hS : ∀ n ∈ S, M_0 ≤ n ∧ n ≤ N ∧ g n = v ∧ 0 < g (n + 1)) :
    ∑ n ∈ S, g (n + 1) ≤ N := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S N with
  | h k ih =>
    cases k with
    | zero =>
      rw [Finset.card_eq_zero.mp h_card]
      simp
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hm_sp := hS m hm_mem
      let S' := S.erase m
      have hS'_card : S'.card = k' := (Finset.card_erase_of_mem hm_mem).trans (by { omega })
      rw [← Finset.add_sum_erase S (fun n => g (n + 1)) hm_mem]
      by_cases hS'_ne : S'.Nonempty
      · let m' := S'.max' hS'_ne
        have hm'_er := Finset.mem_erase.mp (Finset.max'_mem S' hS'_ne)
        have hm'_sp := hS m' hm'_er.2
        have hm'_lt : m' < m := Nat.lt_of_le_of_ne (Finset.le_max' S m' hm'_er.2) hm'_er.1
        have hl := isVanEckFrom_pos_link g M_0 m h_rec hm_sp.1 hm_sp.2.2.2
        have hm'_le_ptr : m' ≤ m - g (m + 1) := by {
          by_contra hgt
          exact hl.2.2 m' (by { omega }) hm'_lt (hm'_sp.2.2.1.trans hm_sp.2.2.1.symm)
        }
        have hS'_bound : ∀ n ∈ S', M_0 ≤ n ∧ n ≤ m' ∧ g n = v ∧ 0 < g (n + 1) := fun n hn =>
          ⟨(hS n (Finset.erase_subset m S hn)).1, Finset.le_max' S' n hn,
            (hS n (Finset.erase_subset m S hn)).2.2.1, (hS n (Finset.erase_subset m S hn)).2.2.2⟩
        have h_ih := ih k' (Nat.lt_succ_self k') m' S' hS'_bound hS'_card
        have h_le_m : g (m + 1) ≤ m := hl.1
        change g (m + 1) + ∑ n ∈ S', g (n + 1) ≤ N
        omega
      · have h_zero : ∑ x ∈ S.erase m, g (x + 1) = 0 := by {
          change ∑ x ∈ S', g (x + 1) = 0
          rw [Finset.not_nonempty_iff_eq_empty.mp hS'_ne]
          simp
        }
        rw [h_zero, add_zero]
        exact (isVanEckFrom_succ_le g M_0 m h_rec hm_sp.1).trans hm_sp.2.1
}

/-- Shifted gap `n ↦ g(n + 1) - 3` is injective on `exceptionalOnes g A N`. -/
lemma postAnchor_exceptionalOnes_inj {g : ℕ → ℕ} {M_0 A : ℕ} (N : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    Set.InjOn (fun n => g (n + 1) - 3) (exceptionalOnes g A N) := by {
  intro x hx y hy h_eq
  change g (x + 1) - 3 = g (y + 1) - 3 at h_eq
  have hx3 := (exceptionalOne_four_step_profile h hx).2.2.1
  have hy3 := (exceptionalOne_four_step_profile h hy).2.2.1
  have hg_eq : g (x + 1) = g (y + 1) := by { omega }
  rcases h with ⟨_, hrec, hMA, _, _, _, _⟩
  have hxf := Finset.mem_filter.mp hx
  have hyf := Finset.mem_filter.mp hy
  have hxi := Finset.mem_Ioc.mp hxf.1
  have hyi := Finset.mem_Ioc.mp hyf.1
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have hz := (isVanEckFrom_zero_iff_first_occ g M_0 (y + 1) hrec (by { omega })).mp hyf.2.2
    exact absurd hg_eq (hz (x + 1) (by { omega }))
  · exact heq
  · have hz := (isVanEckFrom_zero_iff_first_occ g M_0 (x + 1) hrec (by { omega })).mp hxf.2.2
    exact absurd hg_eq.symm (hz (y + 1) (by { omega }))
}

/-- **Quadratic Sublinear Bound on Exceptional `1`s**: `|E| * (|E| + 5) ≤ 2 * N` (`|E| = O(√N)`). -/
theorem postAnchor_exceptionalOnes_sq_bound {g : ℕ → ℕ} {M_0 A N : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) :
    (exceptionalOnes g A N).card * ((exceptionalOnes g A N).card + 5) ≤ 2 * N := by {
  let E := exceptionalOnes g A N
  have hE_ge3 : ∀ n ∈ E, 3 ≤ g (n + 1) :=
    fun n hn => (exceptionalOne_four_step_profile h hn).2.2.1
  have h_inj := postAnchor_exceptionalOnes_inj N h
  let T := E.image (fun n => g (n + 1) - 3)
  have hT_lo := card_mul_pred_le_two_mul_sum T
  rw [Finset.card_image_of_injOn h_inj, Finset.sum_image h_inj] at hT_lo
  have h_sh : ∑ n ∈ E, (g (n + 1) - 3) + 3 * E.card = ∑ n ∈ E, g (n + 1) := by {
    have hc : 3 * E.card = ∑ _n ∈ E, 3 := by {
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    }
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n hn => Nat.sub_add_cancel (hE_ge3 n hn))
  }
  rcases h with ⟨_, hrec, hMA, _, _, _, _⟩
  have h_sum_le : ∑ n ∈ E, g (n + 1) ≤ N := by {
    refine isVanEckFrom_value_chain_sum_le g M_0 1 N E hrec (fun n hn => ?_)
    have hnf := Finset.mem_filter.mp hn
    have hni := Finset.mem_Ioc.mp hnf.1
    have hn3 := hE_ge3 n hn
    exact ⟨by { omega }, hni.2, hnf.2.1, by { omega }⟩
  }
  have h_alg : E.card * (E.card + 5) = E.card * (E.card - 1) + 6 * E.card := by {
    cases ec : E.card with
    | zero => omega
    | succ k =>
      change (k + 1) * (k + 1 + 5) = (k + 1) * k + 6 * (k + 1)
      ring
  }
  change E.card * (E.card - 1) ≤ 2 * ∑ x ∈ E, (g (x + 1) - 3) at hT_lo
  change E.card * (E.card + 5) ≤ 2 * N
  omega
}

/-- Index shift bijection from `Ico A (A + L)` via `m ↦ m + 1` onto `Ioc A (A + L)`. -/
lemma sum_ico_succ_eq_sum_ioc (f : ℕ → ℕ) (A L : ℕ) :
    ∑ m ∈ Finset.Ico A (A + L), f (m + 1) = ∑ n ∈ Finset.Ioc A (A + L), f n := by {
  refine Finset.sum_nbij (fun m => m + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    have hmi := Finset.mem_Ico.mp hm
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · change A < m + 1
      omega
    · change m + 1 ≤ A + L
      omega
  · intro m1 _ m2 _ h_eq
    change m1 + 1 = m2 + 1 at h_eq
    omega
  · intro n hn
    have hni := Finset.mem_Ioc.mp (Finset.mem_coe.mp hn)
    refine ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩), ?_⟩
    change n - 1 + 1 = n
    omega
}

/-- Non-zero elements of `{n ∈ I | g n ≤ 1}` contribute at least `1` each to `∑ g n`. -/
lemma small_sdiff_zeros_le_sum (g : ℕ → ℕ) (I : Finset ℕ) :
    (I.filter (fun n => g n ≤ 1)).card - (I.filter (fun n => g n = 0)).card ≤
      ∑ n ∈ I.filter (fun n => g n ≤ 1), g n := by {
  let Zs := I.filter (fun n => g n = 0)
  let C := I.filter (fun n => g n ≤ 1)
  have hZ_sub : Zs ⊆ C := fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, by {
      have hz := (Finset.mem_filter.mp hn).2
      omega
    }⟩
  have h_sp := (Finset.sum_sdiff hZ_sub (f := g)).symm
  have h_lo : (C \ Zs).card ≤ ∑ n ∈ C \ Zs, g n :=
    (by { simp } : (C \ Zs).card = ∑ _n ∈ C \ Zs, 1).trans_le (Finset.sum_le_sum (fun n hn => by {
      have hsd := Finset.mem_sdiff.mp hn
      have hnz : g n ≠ 0 := fun hz => hsd.2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hsd.1).1, hz⟩)
      omega
    }))
  rw [Finset.card_sdiff_of_subset hZ_sub] at h_lo
  change C.card - Zs.card ≤ ∑ n ∈ C, g n
  omega
}

/-- Partition of a `2`-free window `(A, A + L]` into `0`s, `1`s, and `≥ 3`s, with exact moment
lower bounds on `∑ g(m+1)` and `∑ g(m+1)^2`. -/
lemma postAnchor_window_partition_and_moments {g : ℕ → ℕ} {M_0 A L : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) :
    let Z := ((Finset.Ioc A (A + L)).filter (fun n => g n = 0)).card
    let C01 := ((Finset.Ioc A (A + L)).filter (fun n => g n ≤ 1)).card
    Z ≤ C01 ∧ C01 ≤ L ∧
      (C01 - Z) + 3 * (L - C01) ≤ ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ∧
      (C01 - Z) + 9 * (L - C01) ≤ ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 := by {
  rcases h with ⟨_, _, hMA, hno2, _, _, _⟩
  let I := Finset.Ioc A (A + L)
  let Zs := I.filter (fun n => g n = 0)
  let C := I.filter (fun n => g n ≤ 1)
  let S3 := I.filter (fun n => ¬ g n ≤ 1)
  have hZ_sub : Zs ⊆ C := fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      (Finset.mem_filter.mp hn).2.le.trans (Nat.zero_le 1)⟩
  have hC_card : C.card + S3.card = L := by {
    have hu := Finset.card_filter_add_card_filter_not (s := I) (fun n => g n ≤ 1)
    rw [Nat.card_Ioc] at hu
    change C.card + S3.card = A + L - A at hu
    omega
  }
  have hS3_ge3 : ∀ n ∈ S3, 3 ≤ g n := fun n hn => by {
    have hni := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hnot := (Finset.mem_filter.mp hn).2
    have hne2 := hno2 n (by { omega })
    omega
  }
  have hC1 : C.card - Zs.card ≤ ∑ n ∈ C, g n := small_sdiff_zeros_le_sum g I
  have hC2 : C.card - Zs.card ≤ ∑ n ∈ C, g n ^ 2 :=
    hC1.trans (Finset.sum_le_sum (fun n _ => by { nlinarith }))
  have h3_1 : 3 * S3.card ≤ ∑ n ∈ S3, g n :=
    (by { rw [Finset.sum_const, smul_eq_mul, mul_comm] } : 3 * S3.card = ∑ _n ∈ S3, 3).trans_le
      (Finset.sum_le_sum hS3_ge3)
  have h3_2 : 9 * S3.card ≤ ∑ n ∈ S3, g n ^ 2 :=
    (by { rw [Finset.sum_const, smul_eq_mul, mul_comm] } : 9 * S3.card = ∑ _n ∈ S3, 9).trans_le
      (Finset.sum_le_sum (fun n hn => by { nlinarith [hS3_ge3 n hn] }))
  have h_sp1 := Finset.sum_filter_add_sum_filter_not I (fun n => g n ≤ 1) g
  have h_sp2 := Finset.sum_filter_add_sum_filter_not I (fun n => g n ≤ 1) (fun n => g n ^ 2)
  have hC_le : C.card ≤ L := by { omega }
  refine ⟨Finset.card_le_card hZ_sub, hC_le, ?_, ?_⟩
  · rw [sum_ico_succ_eq_sum_ioc g A L, ← h_sp1]
    change (C.card - Zs.card) + 3 * (L - C.card) ≤ ∑ x ∈ C, g x + ∑ x ∈ S3, g x
    omega
  · rw [sum_ico_succ_eq_sum_ioc (fun n => g n ^ 2) A L, ← h_sp2]
    change (C.card - Zs.card) + 9 * (L - C.card) ≤ ∑ x ∈ C, g x ^ 2 + ∑ x ∈ S3, g x ^ 2
    omega
}

/-- **Unconditional Windowed First-Moment Floor (`≥ 23/12 · L`)** on every `2`-free window! -/
theorem postAnchor_first_moment_floor {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    23 * L ≤ 12 * ∑ m ∈ Finset.Ico A (A + L), g (m + 1) + 29 := by {
  have hm := postAnchor_window_partition_and_moments (L := L) h
  have hZ := postAnchor_zeros_one_third_bound A L h
  have hC := postAnchor_small_three_eighths_bound A L h
  omega
}

/-- **Unconditional Windowed Second-Moment Floor (`≥ 17/3 · L`)** on every `2`-free window! -/
theorem postAnchor_second_moment_floor {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    17 * L ≤ 3 * ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 + 23 := by {
  have hm := postAnchor_window_partition_and_moments (L := L) h
  have hZ := postAnchor_zeros_one_third_bound A L h
  have hC := postAnchor_small_three_eighths_bound A L h
  omega
}

/-- **Asymptotic Windowed First-Moment Floor (`≥ 2L - |E| - 2`, where `|E| = O(√N)`)**! -/
theorem postAnchor_asymptotic_first_moment_floor {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    2 * L ≤ ∑ m ∈ Finset.Ico A (A + L), g (m + 1) + (exceptionalOnes g A (A + L)).card + 2 := by {
  have hm := postAnchor_window_partition_and_moments (L := L) h
  have hZ := postAnchor_zeros_one_third_bound A L h
  have hE := postAnchor_small_asymptotic_one_third_bound A L h
  omega
}

/-- **Asymptotic Windowed Second-Moment Floor (`≥ 6L - 3|E| - 6`, where `|E| = O(√N)`)**! -/
theorem postAnchor_asymptotic_second_moment_floor {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    6 * L ≤ ∑ m ∈ Finset.Ico A (A + L), g (m + 1) ^ 2 +
      3 * (exceptionalOnes g A (A + L)).card + 6 := by {
  have hm := postAnchor_window_partition_and_moments (L := L) h
  have hZ := postAnchor_zeros_one_third_bound A L h
  have hE := postAnchor_small_asymptotic_one_third_bound A L h
  omega
}

/-!
## Section 6: Stutter-Predecessor Duality, Quadratic Density Trap & CS-Quadratic Squeeze
-/

/-- **Stutter-Predecessor Duality**: any post-anchor `1` (`g (m + 1) = 1`, `A + 1 ≤ m`) comes
from an adjacent stutter `g (m - 1) = g m ≥ 3`, whose own predecessor is `m - 1 - g m`! -/
theorem postAnchor_stutter_prev_eq_and_ge_three {g : ℕ → ℕ} {M_0 A m : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hm : A + 1 ≤ m) (hg1 : g (m + 1) = 1) :
    g (m - 1) = g m ∧ 3 ≤ g m ∧ g m ≤ m - 1 ∧ g (m - 1 - g m) = g m := by {
  rcases h with ⟨hg0, hrec, hMA, hno2, hno11, hz0, h1_anc⟩
  have hfull : IsPostAnchorTwoFree g M_0 A := ⟨hg0, hrec, hMA, hno2, hno11, hz0, h1_anc⟩
  have hl1 := isVanEckFrom_pos_link g M_0 m hrec (by { omega }) (by { omega })
  have hm_eq : m - g (m + 1) = m - 1 := by { omega }
  rw [hm_eq] at hl1
  have hgm_ge3 : 3 ≤ g m := by {
    by_contra hlt3
    have hc : g m ≤ 1 ∨ g m = 2 := by { omega }
    rcases hc with hle1 | heq2
    · have h_ge3 := postAnchor_small_next_ge_three hfull (by { omega }) hle1
      omega
    · exact hno2 m (by { omega }) heq2
  }
  have hm1_pos : 0 < g (m - 1 + 1) := by {
    have heq : m - 1 + 1 = m := by { omega }
    rw [heq]
    omega
  }
  have hl2 := isVanEckFrom_pos_link g M_0 (m - 1) hrec (by { omega }) hm1_pos
  have heq : m - 1 + 1 = m := by { omega }
  rw [heq, hl1.2.1] at hl2
  exact ⟨hl1.2.1, hgm_ge3, hl2.1, hl2.2.1⟩
}

/-- Back-pointer consumption forbids repeating the stutter value at distance `v`
(`g(j + 1 + v) ≠ v`). -/
theorem isVanEckFrom_stutter_next_gap_ne_self (g : ℕ → ℕ) (M_0 j v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hj : M_0 ≤ j) (hv : 2 ≤ v)
    (h0 : g j = v) (h1 : g (j + 1) = v) :
    g (j + 1 + v) ≠ v := by {
  intro h_eq
  have hg_j2 : g (j + 1 + 1) = j + 1 - j :=
    isVanEckFrom_eq_gap_of_consec g M_0 j (j + 1) h_rec (by { omega }) (by { omega })
      (h0.trans h1.symm) (fun k hk1 hk2 => by { omega })
  have hpos_a : 0 < g (j + 1 + 1) := by { omega }
  have hpos_b : 0 < g (j + v + 1) := by {
    have heq : j + v + 1 = j + 1 + v := by { omega }
    rw [heq, h_eq]
    omega
  }
  have h_ptr : j + 1 - g (j + 1 + 1) = j + v - g (j + v + 1) := by {
    have heq : j + v + 1 = j + 1 + v := by { omega }
    rw [heq, h_eq, hg_j2]
    omega
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 (j + 1) (j + v) h_rec
    (by { omega }) (by { omega }) hpos_a hpos_b h_ptr
  omega
}

/-- After any `(3, 3)` stutter (`A < j`), the next `4` positions cannot equal `3` (`gap ≥ 5`)! -/
theorem postAnchor_three_stutter_clears_four {g : ℕ → ℕ} {M_0 A j : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hjA : A < j) (h0 : g j = 3) (h1 : g (j + 1) = 3) :
    g (j + 2) ≠ 3 ∧ g (j + 3) ≠ 3 ∧ g (j + 4) ≠ 3 ∧ g (j + 5) ≠ 3 := by {
  rcases h with ⟨_, hrec, hMA, hno2, _, _, _⟩
  have hg2 : g (j + 2) = j + 1 - j :=
    isVanEckFrom_eq_gap_of_consec g M_0 j (j + 1) hrec (by { omega }) (by { omega })
      (h0.trans h1.symm) (fun k hk1 hk2 => by { omega })
  have hn2 : g (j + 2) ≠ 3 := by { omega }
  have hn3 : g (j + 3) ≠ 3 := by {
    intro h3
    have hg4 : g (j + 4) = j + 3 - (j + 1) :=
      isVanEckFrom_eq_gap_of_consec g M_0 (j + 1) (j + 3) hrec (by { omega }) (by { omega })
        (h1.trans h3.symm) (fun k hk1 hk2 => by {
          have hk : k = j + 2 := by { omega }
          rw [hk, h3]
          exact hn2
        })
    exact hno2 (j + 4) (by { omega }) (by { omega })
  }
  have hn4 : g (j + 4) ≠ 3 := by {
    have h4 := isVanEckFrom_stutter_next_gap_ne_self g M_0 j 3 hrec (by { omega }) (by { omega })
      h0 h1
    have heq : j + 1 + 3 = j + 4 := by { omega }
    rw [heq] at h4
    exact h4
  }
  have hn5 : g (j + 5) ≠ 3 := by {
    intro h5
    have hpos5 : 0 < g (j + 4 + 1) := by {
      have heq : j + 4 + 1 = j + 5 := by { omega }
      rw [heq, h5]
      omega
    }
    have hl := isVanEckFrom_pos_link g M_0 (j + 4) hrec (by { omega }) hpos5
    have h_ptr : j + 4 - g (j + 4 + 1) = j + 1 := by {
      have heq : j + 4 + 1 = j + 5 := by { omega }
      rw [heq, h5]
      omega
    }
    rw [h_ptr, h1] at hl
    exact hn4 hl.2.1.symm
  }
  exact ⟨hn2, hn3, hn4, hn5⟩
}

/-- **Zero-Density Quadratic Interval Trap** on post-depletion `2`-free windows
(`fromPreAnchorIdx g A (A + W) = ∅`): pins `Z = #zeros` inside `3 * Z ≤ W + 2` and the
parabola `(4 * Z - (W + 1))^2 ≤ (W + 1)^2 - 8 * M_1`, with `23 * W ≤ 12 * M_1 + 29`! -/
theorem postAnchor_zero_density_quadratic_trap {g : ℕ → ℕ} {M_0 A W : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    let Z := (fromZeroIdx g A (A + W)).card
    let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
    3 * Z ≤ W + 2 ∧
      23 * W ≤ 12 * M_1 + 29 ∧
      M_1 ≤ Z * (W + 1 - 2 * Z) ∧
      8 * (M_1 : ℤ) + (4 * (Z : ℤ) - ((W : ℤ) + 1)) ^ 2 ≤ ((W : ℤ) + 1) ^ 2 := by {
  have hZ_eq := fromZeroIdx_card_eq g A (A + W)
  have hZ3 := postAnchor_zeros_one_third_bound A W h
  rw [← hZ_eq] at hZ3
  have hM1_lo := postAnchor_first_moment_floor A W h
  have hsp := postAnchor_fromZeroIdx_three_spaced (N := A + W) h
  rcases h with ⟨_, hrec, hMA, _, _, _, _⟩
  have h_cap := isVanEckFrom_depletion_sum_le_halved_cap g M_0 A (A + W) hrec
    (by { omega }) (by { omega }) hsp hP0
  have heqW : A + W - A = W := by { omega }
  rw [heqW] at h_cap
  let Z := (fromZeroIdx g A (A + W)).card
  let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
  have hZ_le_W : Z ≤ W := by {
    have hc := Finset.card_le_card
      (Finset.filter_subset (fun m => g (m + 1) = 0) (Finset.Ico A (A + W)))
    rw [Nat.card_Ico, heqW] at hc
    exact hc
  }
  have h2Z : 2 * Z ≤ W + 1 := by {
    change 3 * Z ≤ W + 2 at hZ3
    omega
  }
  have h_quad : 8 * (M_1 : ℤ) + (4 * (Z : ℤ) - ((W : ℤ) + 1)) ^ 2 ≤ ((W : ℤ) + 1) ^ 2 := by {
    have hcast : ((W + 1 - 2 * Z : ℕ) : ℤ) = (W : ℤ) + 1 - 2 * (Z : ℤ) := Int.ofNat_sub h2Z
    have hm : (M_1 : ℤ) ≤ ((Z * (W + 1 - 2 * Z) : ℕ) : ℤ) := Int.ofNat_le.mpr h_cap
    rw [Nat.cast_mul, hcast] at hm
    nlinarith
  }
  exact ⟨hZ3, hM1_lo, h_cap, h_quad⟩
}

/-- **Cauchy-Schwarz + Right-Endpoint Quadratic Squeeze** for general `IsVanEckFrom g M_0`:
couples `(∑ g(m+1))^2` and future-weighted covariance `2 ∑ (N - 1 - m) g(m+1)` to the
quadratic boundary! -/
theorem isVanEckFrom_cs_right_quadratic_squeeze (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∑ m ∈ Finset.Ico A N, g (m + 1)) ^ 2 +
        (fromPosIdx g A N).card *
          (2 * ∑ m ∈ Finset.Ico A N, (N - 1 - m) * g (m + 1) +
            ∑ p ∈ fromLastIdx g A N, (N - 1 - p) ^ 2) ≤
      (fromPosIdx g A N).card *
        (∑ m ∈ fromZeroIdx g A N, (N - 1 - m) ^ 2 +
          ∑ p ∈ fromPreAnchorIdx g A N, (N - 1 - p) ^ 2) := by {
  have h_pos_sum : ∑ m ∈ Finset.Ico A N, g (m + 1) = ∑ m ∈ fromPosIdx g A N, g (m + 1) := by {
    rw [← sum_fromPosIdx_add_fromZeroIdx g A N (fun m => g (m + 1))]
    have hz : ∑ m ∈ fromZeroIdx g A N, g (m + 1) = 0 :=
      Finset.sum_eq_zero (fun m hm => (Finset.mem_filter.mp hm).2)
    rw [hz, add_zero]
  }
  have h_cs := finset_cauchy_schwarz_nat (fromPosIdx g A N) (fun m => g (m + 1))
  have h_pos_sq : ∑ m ∈ fromPosIdx g A N, g (m + 1) ^ 2 ≤
      ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have h_rq := isVanEckFrom_right_quadratic_forest_eq g M_0 A N h_rec hA
  have h_cov : ∑ m ∈ Finset.Ico A N, 2 * (N - 1 - m) * g (m + 1) =
      2 * ∑ m ∈ Finset.Ico A N, (N - 1 - m) * g (m + 1) := by {
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  }
  rw [Finset.sum_add_distrib, h_cov] at h_rq
  rw [h_pos_sum]
  nlinarith
}

/-!
## Section 7: Window Moment-Deficit Refutations & Bridges to `InfiniteTwos`
-/

/-- **First-Moment Window Deficit Forces a `2`**: if any post-`max (N_0 + 1) 2` window of
`vanEckNthTerm` violates `23 * L ≤ 12 * ∑ a(m+1) + 29`, then `2` appears after `N_0`! -/
theorem vanEck_two_after_of_first_moment_deficit (N_0 A L : ℕ) (hA : max (N_0 + 1) 2 ≤ A)
    (h_def : 12 * ∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1) + 29 < 23 * L) :
    ∃ m > N_0, vanEckNthTerm m = 2 := by {
  by_contra h_none
  push Not at h_none
  have h_pa := vanEck_isPostAnchorTwoFree N_0 A h_none hA
  have h_fl := postAnchor_first_moment_floor A L h_pa
  omega
}

/-- **Second-Moment Window Deficit Forces a `2`**: if any post-`max (N_0 + 1) 2` window of
`vanEckNthTerm` violates `17 * L ≤ 3 * ∑ a(m+1)^2 + 23`, then `2` appears after `N_0`! -/
theorem vanEck_two_after_of_second_moment_deficit (N_0 A L : ℕ) (hA : max (N_0 + 1) 2 ≤ A)
    (h_def : 3 * ∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1) ^ 2 + 23 < 17 * L) :
    ∃ m > N_0, vanEckNthTerm m = 2 := by {
  by_contra h_none
  push Not at h_none
  have h_pa := vanEck_isPostAnchorTwoFree N_0 A h_none hA
  have h_fl := postAnchor_second_moment_floor A L h_pa
  omega
}

/-- Every `2`-free, `(1, 1)`-free `IsVanEckFrom g M_0` sequence with `g 0 = 0` and infinitely
many zeros enters `IsPostAnchorTwoFree g M_0 A` for all sufficiently large `A`! -/
lemma exists_postAnchorTwoFree_of_ray (g : ℕ → ℕ) (M_0 : ℕ)
    (hg0 : g 0 = 0) (h_no2 : ∀ j ≥ 1, g j ≠ 2)
    (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_inf0 : ∀ K, ∃ z > K, g z = 0) (h_rec : IsVanEckFrom g M_0) :
    ∃ A_0, ∀ A ≥ A_0, IsPostAnchorTwoFree g M_0 A := by {
  rcases h_inf0 (M_0 + 1) with ⟨z_0, hz0_gt, hgz0⟩
  by_cases h_ex1 : ∃ q, g q = 1
  · classical
    let q_0 := Nat.find h_ex1
    have hq0_spec : g q_0 = 1 := Nat.find_spec h_ex1
    refine ⟨max z_0 q_0, fun A hA => ?_⟩
    refine ⟨hg0, h_rec, by { omega }, fun j hj => h_no2 j (by { omega }),
      fun j _ => h_no11 j, ⟨z_0, by { omega }, by { omega }, hgz0⟩, ?_⟩
    intro q hq _
    exact ⟨q_0, by { omega }, hq0_spec⟩
  · refine ⟨z_0, fun A hA => ?_⟩
    refine ⟨hg0, h_rec, by { omega }, fun j hj => h_no2 j (by { omega }),
      fun j _ => h_no11 j, ⟨z_0, by { omega }, hA, hgz0⟩, ?_⟩
    intro q _ hgq
    exact False.elim (h_ex1 ⟨q, hgq⟩)
}

/-- **Nonlinear Forest Reduction of `InfiniteTwos`**: refuting unbounded, infinitely-many-zero
sequences satisfying `IsPostAnchorTwoFree` on `[A_0, ∞)` unconditionally implies `InfiniteTwos`! -/
theorem infinite_twos_of_no_postAnchor_nonlinear_tail
    (h_refute : ∀ (g : ℕ → ℕ) (M_0 A_0 : ℕ),
      (∀ A ≥ A_0, IsPostAnchorTwoFree g M_0 A) →
      (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) →
      False) :
    InfiniteTwos := by {
  refine (infinite_twos_of_no_post_cut_two_free_tail (fun g M_0 hg0 hno2 hno11 hinf0 hunb hrec =>
    ?_)).2
  rcases exists_postAnchorTwoFree_of_ray g M_0 hg0 hno2 hno11 hinf0 hrec with ⟨A_0, hA0⟩
  exact h_refute g M_0 A_0 hA0 hinf0 hunb
}
