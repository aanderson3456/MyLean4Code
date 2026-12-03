/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 03.06: Moment Log-Convexity (`M_2^2 ≤ M_1 * M_3`) & Joint `(M_1, M_2, M_3)` Feasibility.
-/
import Roads.Road03_NonlinearForestPotentials

namespace R03Sub06

/-- Windowed 1st return-gap moment `M_1 = ∑_{m ∈ [A, N)} g(m + 1)`. -/
def gapM1 (g : ℕ → ℕ) (A N : ℕ) : ℕ := ∑ m ∈ Finset.Ico A N, g (m + 1)
/-- Windowed 2nd return-gap moment `M_2 = ∑_{m ∈ [A, N)} g(m + 1)^2`. -/
def gapM2 (g : ℕ → ℕ) (A N : ℕ) : ℕ := ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 2
/-- Windowed 3rd return-gap moment `M_3 = ∑_{m ∈ [A, N)} g(m + 1)^3`. -/
def gapM3 (g : ℕ → ℕ) (A N : ℕ) : ℕ := ∑ m ∈ Finset.Ico A N, g (m + 1) ^ 3
/-- Future-weighted linear gap covariance `C_1 = ∑_{m ∈ [A, N)} (N - 1 - m) g(m + 1)`. -/
def rightCov1 (g : ℕ → ℕ) (A N : ℕ) : ℕ := ∑ m ∈ Finset.Ico A N, (N - 1 - m) * g (m + 1)
/-- Right-endpoint degree-`r` return-forest boundary surplus on `[A, N)`. -/
def rightForestSurplus (g : ℕ → ℕ) (A N r : ℕ) : ℕ :=
  (∑ m ∈ fromZeroIdx g A N, (N - 1 - m) ^ r + ∑ p ∈ fromPreAnchorIdx g A N, (N - 1 - p) ^ r) -
    ∑ p ∈ fromLastIdx g A N, (N - 1 - p) ^ r

/-- **Weighted Lagrange Identity** on any `Finset` over `ℤ`. -/
theorem finset_weighted_lagrange_identity {α : Type*} (S : Finset α) (w f : α → ℤ) :
    2 * ((∑ x ∈ S, w x) * (∑ x ∈ S, w x * f x ^ 2) - (∑ x ∈ S, w x * f x) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, w x * w y * (f x - f y) ^ 2 := by {
  let W := ∑ y ∈ S, w y
  let U := ∑ y ∈ S, w y * f y
  let V := ∑ y ∈ S, w y * f y ^ 2
  have h_in : ∀ x ∈ S, ∑ y ∈ S, w x * w y * (f x - f y) ^ 2 =
      (w x * f x ^ 2) * W - (w x * f x) * (2 * U) + w x * V := fun x _ => by {
    rw [Finset.sum_congr rfl (fun y _ => (by { ring } : w x * w y * (f x - f y) ^ 2 =
        (w x * f x ^ 2) * w y - (2 * (w x * f x)) * (w y * f y) + w x * (w y * f y ^ 2))),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    change (w x * f x ^ 2) * W - 2 * (w x * f x) * U + w x * V = _
    ring
  }
  rw [Finset.sum_congr rfl h_in, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  change 2 * (W * V - U ^ 2) = V * W - U * (2 * U) + W * V
  ring
}

/-- **Weighted Cauchy–Schwarz Inequality (`ℕ`)**: `(∑ w f)^2 ≤ (∑ w) * (∑ w f^2)`. -/
lemma finset_weighted_cauchy_schwarz_nat {α : Type*} (S : Finset α) (w f : α → ℕ) :
    (∑ x ∈ S, w x * f x) ^ 2 ≤ (∑ x ∈ S, w x) * (∑ x ∈ S, w x * f x ^ 2) := by {
  have h_id := finset_weighted_lagrange_identity S (fun x => (w x : ℤ)) (fun x => (f x : ℤ))
  have h_nn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (w x : ℤ) * (w y : ℤ) * ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  zify
  linarith
}

/-- **Moment Log-Convexity (`M_2^2 ≤ M_1 * M_3`)** on any `Finset` over `ℕ`. -/
theorem finset_moment_log_convexity_nat {α : Type*} (S : Finset α) (d : α → ℕ) :
    (∑ x ∈ S, d x ^ 2) ^ 2 ≤ (∑ x ∈ S, d x) * (∑ x ∈ S, d x ^ 3) := by {
  have h_cs := finset_weighted_cauchy_schwarz_nat S d d
  rw [Finset.sum_congr rfl (fun x _ => (by { ring } : d x * d x = d x ^ 2)),
    Finset.sum_congr rfl (fun x _ => (by { ring } : d x * d x ^ 2 = d x ^ 3))] at h_cs
  exact h_cs
}

/-- Positive-support restriction of degree-`r` (`r ≥ 1`) gap moments on `[A, N)`. -/
lemma sum_fromPosIdx_pow_eq (g : ℕ → ℕ) (A N r : ℕ) (hr : 1 ≤ r) :
    ∑ m ∈ fromPosIdx g A N, g (m + 1) ^ r = ∑ m ∈ Finset.Ico A N, g (m + 1) ^ r := by {
  have hs := sum_fromPosIdx_add_fromZeroIdx g A N (fun m => g (m + 1) ^ r)
  have hz : ∑ m ∈ fromZeroIdx g A N, g (m + 1) ^ r = 0 := Finset.sum_eq_zero (fun _ hm => by {
    rw [(Finset.mem_filter.mp hm).2]
    exact zero_pow (by { omega })
  })
  rw [hz, add_zero] at hs
  exact hs
}

/-- **Windowed `(Pos, M_1, M_2, M_3)` Cauchy–Schwarz & Hölder Hierarchy** on `[A, N)`. -/
theorem window_moment_holder_hierarchy (g : ℕ → ℕ) (A N : ℕ) :
    (∑ m ∈ fromPosIdx g A N, g (m + 1)) ^ 2 ≤ (fromPosIdx g A N).card * gapM2 g A N ∧
      gapM1 g A N ^ 2 ≤ (fromPosIdx g A N).card * gapM2 g A N ∧
      gapM2 g A N ^ 2 ≤ gapM1 g A N * gapM3 g A N ∧
      gapM1 g A N ^ 3 ≤ (fromPosIdx g A N).card ^ 2 * gapM3 g A N ∧
      gapM2 g A N ^ 3 ≤ (fromPosIdx g A N).card * gapM3 g A N ^ 2 := by {
  have h_p1 : ∑ m ∈ fromPosIdx g A N, g (m + 1) = gapM1 g A N := by {
    simpa [gapM1] using sum_fromPosIdx_pow_eq g A N 1 le_rfl
  }
  have h01 : (∑ m ∈ fromPosIdx g A N, g (m + 1)) ^ 2 ≤ (fromPosIdx g A N).card * gapM2 g A N := by {
    rw [gapM2, ← sum_fromPosIdx_pow_eq g A N 2 (by { omega })]
    exact finset_cauchy_schwarz_nat (fromPosIdx g A N) (fun m => g (m + 1))
  }
  have h12 : gapM1 g A N ^ 2 ≤ (fromPosIdx g A N).card * gapM2 g A N := h_p1 ▸ h01
  have h23 : gapM2 g A N ^ 2 ≤ gapM1 g A N * gapM3 g A N :=
    finset_moment_log_convexity_nat (Finset.Ico A N) (fun m => g (m + 1))
  have h13 : gapM1 g A N ^ 3 ≤ (fromPosIdx g A N).card ^ 2 * gapM3 g A N := by {
    by_cases hM1 : gapM1 g A N = 0
    · simp [hM1]
    · refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hM1)
      calc gapM1 g A N * gapM1 g A N ^ 3 = (gapM1 g A N ^ 2) ^ 2 := by { ring }
        _ ≤ ((fromPosIdx g A N).card * gapM2 g A N) ^ 2 := Nat.pow_le_pow_left h12 2
        _ = (fromPosIdx g A N).card ^ 2 * gapM2 g A N ^ 2 := by { ring }
        _ ≤ (fromPosIdx g A N).card ^ 2 * (gapM1 g A N * gapM3 g A N) := Nat.mul_le_mul_left _ h23
        _ = gapM1 g A N * ((fromPosIdx g A N).card ^ 2 * gapM3 g A N) := by { ring }
  }
  have h23_p : gapM2 g A N ^ 3 ≤ (fromPosIdx g A N).card * gapM3 g A N ^ 2 := by {
    by_cases hM2 : gapM2 g A N = 0
    · simp [hM2]
    · refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hM2)
      calc gapM2 g A N * gapM2 g A N ^ 3 = (gapM2 g A N ^ 2) ^ 2 := by { ring }
        _ ≤ (gapM1 g A N * gapM3 g A N) ^ 2 := Nat.pow_le_pow_left h23 2
        _ = gapM1 g A N ^ 2 * gapM3 g A N ^ 2 := by { ring }
        _ ≤ ((fromPosIdx g A N).card * gapM2 g A N) * gapM3 g A N ^ 2 := Nat.mul_le_mul_right _ h12
        _ = gapM2 g A N * ((fromPosIdx g A N).card * gapM3 g A N ^ 2) := by { ring }
  }
  exact ⟨h01, h12, h23, h13, h23_p⟩
}

/-- Weighted-sum decompositions of `rightForestSurplus` (`4 c = 3 d (2 u + d)^2 + d^3`). -/
lemma isVanEckFrom_rightForestSurplus_decomp (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    rightForestSurplus g A N 2 = ∑ m ∈ Finset.Ico A N, g (m + 1) * (2 * (N - 1 - m) + g (m + 1)) ∧
      4 * rightForestSurplus g A N 3 =
        3 * ∑ m ∈ Finset.Ico A N, g (m + 1) * (2 * (N - 1 - m) + g (m + 1)) ^ 2 + gapM3 g A N ∧
      gapM3 g A N ≤ rightForestSurplus g A N 3 := by {
  have h_rq := isVanEckFrom_right_quadratic_forest_eq g M_0 A N h_rec hA
  have h_rc := isVanEckFrom_right_cubic_forest_eq g M_0 A N h_rec hA
  have heq2 : ∑ m ∈ Finset.Ico A N, (2 * (N - 1 - m) * g (m + 1) + g (m + 1) ^ 2) =
      ∑ m ∈ Finset.Ico A N, g (m + 1) * (2 * (N - 1 - m) + g (m + 1)) :=
    Finset.sum_congr rfl (fun _ _ => by { ring })
  have heq3 : 4 * ∑ m ∈ Finset.Ico A N, (3 * (N - 1 - m) ^ 2 * g (m + 1) +
      3 * (N - 1 - m) * g (m + 1) ^ 2 + g (m + 1) ^ 3) =
      3 * ∑ m ∈ Finset.Ico A N, g (m + 1) * (2 * (N - 1 - m) + g (m + 1)) ^ 2 + gapM3 g A N := by {
    rw [gapM3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by { ring })
  }
  have hle : gapM3 g A N ≤ ∑ m ∈ Finset.Ico A N, (3 * (N - 1 - m) ^ 2 * g (m + 1) +
      3 * (N - 1 - m) * g (m + 1) ^ 2 + g (m + 1) ^ 3) :=
    Finset.sum_le_sum (fun _ _ => by { omega })
  unfold rightForestSurplus
  exact ⟨by { omega }, by { omega }, by { omega }⟩
}

/-- **Coupled Right-Quadratic & Right-Cubic Forest Bound**: `3 B_2^2 + M_2^2 ≤ 4 M_1 B_3`. -/
theorem isVanEckFrom_coupled_quad_cubic_forest_le (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    gapM2 g A N + 2 * rightCov1 g A N = rightForestSurplus g A N 2 ∧
      gapM3 g A N ≤ rightForestSurplus g A N 3 ∧
      3 * rightForestSurplus g A N 2 ^ 2 + gapM2 g A N ^ 2 ≤
        4 * gapM1 g A N * rightForestSurplus g A N 3 ∧
      gapM2 g A N ^ 2 + 3 * rightCov1 g A N * (gapM2 g A N + rightCov1 g A N) ≤
        gapM1 g A N * rightForestSurplus g A N 3 := by {
  rcases isVanEckFrom_rightForestSurplus_decomp g M_0 A N h_rec hA with ⟨hB2_w, h4B3, hM3⟩
  have hB2_c : gapM2 g A N + 2 * rightCov1 g A N = rightForestSurplus g A N 2 := by {
    rw [hB2_w, gapM2, rightCov1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by { ring })
  }
  have h_cs := finset_weighted_cauchy_schwarz_nat (Finset.Ico A N) (fun m => g (m + 1))
    (fun m => 2 * (N - 1 - m) + g (m + 1))
  have h_lc := finset_moment_log_convexity_nat (Finset.Ico A N) (fun m => g (m + 1))
  rw [← hB2_w] at h_cs
  have h_main : 3 * rightForestSurplus g A N 2 ^ 2 + gapM2 g A N ^ 2 ≤
      4 * gapM1 g A N * rightForestSurplus g A N 3 := by {
    calc 3 * rightForestSurplus g A N 2 ^ 2 + gapM2 g A N ^ 2
      _ ≤ 3 * (gapM1 g A N * ∑ m ∈ Finset.Ico A N, g (m + 1) * (2 * (N - 1 - m) + g (m + 1)) ^ 2) +
            gapM1 g A N * gapM3 g A N := Nat.add_le_add (Nat.mul_le_mul_left 3 h_cs) h_lc
      _ = gapM1 g A N * (3 * ∑ m ∈ Finset.Ico A N,
            g (m + 1) * (2 * (N - 1 - m) + g (m + 1)) ^ 2 + gapM3 g A N) := by { ring }
      _ = 4 * gapM1 g A N * rightForestSurplus g A N 3 := by {
          rw [← h4B3]
          ring
        }
  }
  refine ⟨hB2_c, hM3, h_main, Nat.le_of_mul_le_mul_left ?_ (by { omega } : 0 < 4)⟩
  have h_eq4 : 4 * (gapM2 g A N ^ 2 + 3 * rightCov1 g A N * (gapM2 g A N + rightCov1 g A N)) =
      3 * rightForestSurplus g A N 2 ^ 2 + gapM2 g A N ^ 2 := by {
    rw [← hB2_c]
    ring
  }
  linarith
}

/-- Pointwise `(d - 1)(d - 3) ≥ 0` moment bounds for positive `d ≠ 2` (exact at `d = 1, 3`). -/
lemma pos_ne_two_cubic_bounds {d : ℕ} (hpos : 0 < d) (hne2 : d ≠ 2) :
    4 * d ≤ d ^ 2 + 3 ∧ 4 * d ^ 2 ≤ d ^ 3 + 3 * d ∧ 13 * d ^ 2 ≤ 4 * d ^ 3 + 9 := by {
  by_cases hd4 : 4 ≤ d
  · let u := d - 4
    have hd : d = u + 4 := by { omega }
    rw [hd]
    have r2 : (u + 4) ^ 3 + 3 * (u + 4) =
        4 * (u + 4) ^ 2 + 12 + (u ^ 3 + 8 * u ^ 2 + 19 * u) := by { ring }
    have r3 : 4 * (u + 4) ^ 3 + 9 =
        13 * (u + 4) ^ 2 + 57 + (4 * u ^ 3 + 35 * u ^ 2 + 88 * u) := by { ring }
    exact ⟨by { nlinarith }, by { omega }, by { omega }⟩
  · rcases (by { omega } : d = 1 ∨ d = 3) with rfl | rfl
    · omega
    · omega
}

/-- **Forbidden-`2` Spectral-Gap Envelope** (`(d - 1)(d - 3) ≥ 0`, exact on `{0, 1, 3}`). -/
theorem twoFree_moment_linear_cubic_envelope (g : ℕ → ℕ) (A N : ℕ)
    (h_no2 : ∀ m ∈ Finset.Ico A N, g (m + 1) ≠ 2) :
    let P := (fromPosIdx g A N).card
    4 * gapM1 g A N ≤ gapM2 g A N + 3 * P ∧
      4 * gapM2 g A N ≤ gapM3 g A N + 3 * gapM1 g A N ∧
      13 * gapM2 g A N ≤ 4 * gapM3 g A N + 9 * P := by {
  have h_pt := fun m (hm : m ∈ fromPosIdx g A N) =>
    pos_ne_two_cubic_bounds (Finset.mem_filter.mp hm).2 (h_no2 m (Finset.mem_filter.mp hm).1)
  have h1 := Finset.sum_le_sum (fun m hm => (h_pt m hm).1)
  have h2 := Finset.sum_le_sum (fun m hm => (h_pt m hm).2.1)
  have h3 := Finset.sum_le_sum (fun m hm => (h_pt m hm).2.2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1 h2 h3
  have hp1 : ∑ m ∈ fromPosIdx g A N, g (m + 1) = gapM1 g A N := by {
    simpa [gapM1] using sum_fromPosIdx_pow_eq g A N 1 le_rfl
  }
  rw [hp1, sum_fromPosIdx_pow_eq g A N 2 (by { omega }), ← gapM2] at h1
  rw [hp1, sum_fromPosIdx_pow_eq g A N 2 (by { omega }),
    sum_fromPosIdx_pow_eq g A N 3 (by { omega }), ← gapM2, ← gapM3] at h2
  rw [sum_fromPosIdx_pow_eq g A N 2 (by { omega }),
    sum_fromPosIdx_pow_eq g A N 3 (by { omega }), ← gapM2, ← gapM3] at h3
  exact ⟨by { omega }, by { omega }, by { omega }⟩
}

/-- **Joint `(P, M_1, M_2, M_3)` Feasibility System on `2`-Free Post-Anchor Windows**:
couples log-convexity, Hölder, right-cubic forest bounds, and `17 * L ≤ 3 * M_2 + 23`. -/
theorem postAnchor_joint_moment_feasibility {g : ℕ → ℕ} {M_0 : ℕ} (A L : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    let P := (fromPosIdx g A (A + L)).card
    203 * L ≤ 12 * gapM3 g A (A + L) + 281 ∧
      (17 * L - 23) ^ 2 ≤ 9 * gapM1 g A (A + L) * gapM3 g A (A + L) ∧
      (17 * L - 23) ^ 3 ≤ 27 * P * gapM3 g A (A + L) ^ 2 ∧
      (17 * L - 23) ^ 2 + 27 * rightCov1 g A (A + L) *
          (gapM2 g A (A + L) + rightCov1 g A (A + L)) ≤
        9 * gapM1 g A (A + L) * rightForestSurplus g A (A + L) 3 ∧
      4 * gapM1 g A (A + L) ≤ gapM2 g A (A + L) + 3 * P ∧
      4 * gapM2 g A (A + L) ≤ gapM3 g A (A + L) + 3 * gapM1 g A (A + L) := by {
  have hm := postAnchor_window_partition_and_moments (L := L) h
  have hZ := postAnchor_zeros_one_third_bound A L h
  have hC := postAnchor_small_three_eighths_bound A L h
  have hM2_fl := postAnchor_second_moment_floor A L h
  rw [← gapM2] at hm hM2_fl
  have h_hol := window_moment_holder_hierarchy g A (A + L)
  have h_cp := (isVanEckFrom_coupled_quad_cubic_forest_le g M_0 A (A + L)
    h.2.1 (Nat.le_of_succ_le h.2.2.1)).2.2.2
  have h_env := twoFree_moment_linear_cubic_envelope g A (A + L) (fun m hm =>
    h.2.2.2.1 (m + 1) (Nat.lt_succ_of_le ((Nat.le_of_succ_le h.2.2.1).trans
      (Finset.mem_Ico.mp hm).1)))
  have hPZ : (fromPosIdx g A (A + L)).card +
      ((Finset.Ioc A (A + L)).filter (fun n => g n = 0)).card = L := by {
    have hu := sum_fromPosIdx_add_fromZeroIdx g A (A + L) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico, ← fromZeroIdx_card_eq] at hu ⊢
    omega
  }
  have h_sub2 : 17 * L - 23 ≤ 3 * gapM2 g A (A + L) := by { omega }
  have h_sq2 : (17 * L - 23) ^ 2 ≤ 9 * gapM2 g A (A + L) ^ 2 :=
    (Nat.pow_le_pow_left h_sub2 2).trans_eq (by { ring })
  have h_cu2 : (17 * L - 23) ^ 3 ≤ 27 * gapM2 g A (A + L) ^ 3 :=
    (Nat.pow_le_pow_left h_sub2 3).trans_eq (by { ring })
  refine ⟨by { omega },
    h_sq2.trans ((Nat.mul_le_mul_left 9 h_hol.2.2.1).trans_eq (by { ring })),
    h_cu2.trans ((Nat.mul_le_mul_left 27 h_hol.2.2.2.2).trans_eq (by { ring })),
    ?_, by { omega }, by { omega }⟩
  linarith [Nat.mul_le_mul_left 9 h_cp]
}

/-- **Joint Moment-Deficit Bridge to `InfiniteTwos`** on `(A, A + L]` (`max (N_0 + 1) 2 ≤ A`). -/
theorem vanEck_two_after_of_joint_moment_deficit (N_0 A L : ℕ) (hA : max (N_0 + 1) 2 ≤ A)
    (h_def : 9 * gapM1 vanEckNthTerm A (A + L) * gapM3 vanEckNthTerm A (A + L) < (17 * L - 23) ^ 2 ∨
      12 * gapM3 vanEckNthTerm A (A + L) + 281 < 203 * L ∨
      gapM3 vanEckNthTerm A (A + L) + 3 * gapM1 vanEckNthTerm A (A + L) <
        4 * gapM2 vanEckNthTerm A (A + L)) :
    ∃ m > N_0, vanEckNthTerm m = 2 := by {
  by_contra h_none
  push Not at h_none
  have h_jm := postAnchor_joint_moment_feasibility A L (vanEck_isPostAnchorTwoFree N_0 A h_none hA)
  rcases h_def with h1 | h2 | h3
  · exact absurd h_jm.2.1 (by { omega })
  · exact absurd h_jm.1 (by { omega })
  · exact absurd h_jm.2.2.2.2.2 (by { omega })
}

end R03Sub06
