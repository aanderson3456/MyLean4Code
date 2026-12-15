import Roads.R09.Sub02
import Roads.R03.Sub04
/-! # Branch 5, Facet F2: `(15/4)`-Spaced Zero-Chain Simplex Sum & Sharp `2/19` Envelope -/

/-- Elementary `ℕ` AM-GM inequality `2 * a * b ≤ a ^ 2 + b ^ 2`. -/
lemma b05_f2_two_mul_le_sq_add_sq (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by {
  rcases le_total a b with hle | hle
  · rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    exact (by { ring } : a ^ 2 + (a + d) ^ 2 = 2 * a * (a + d) + d ^ 2) ▸ Nat.le_add_right _ _
  · rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    exact (by { ring } : (b + d) ^ 2 + b ^ 2 = 2 * (b + d) * b + d ^ 2) ▸ Nat.le_add_right _ _
}

/-- **General `(p / q)`-Spaced Quadratic Envelope (`q / (2 (p + q))` Cap)**. -/
theorem b05_f2_general_spaced_envelope (p q c M_1 W Z S_zero : ℕ)
    (h_win : 2 * M_1 + 2 * S_zero + Z * (Z - 1) ≤ 2 * Z * W)
    (h_zero : p * Z * (Z - 1) ≤ 2 * q * S_zero + c * Z) :
    8 * q * (p + q) * M_1 ≤ (2 * q * W + c + p + q) ^ 2 := by {
  cases Z with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h_win
    simpa only [Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
      (le_trans (Nat.le_add_right _ _) h_win) Nat.zero_lt_two), Nat.mul_zero] using Nat.zero_le _
  | succ n =>
    rw [Nat.add_sub_cancel n 1] at h_win h_zero
    let a := 2 * (p + q) * (n + 1)
    let B := 2 * q * W + c + p + q
    let r := 4 * (p + q)
    let t := 2 * q * M_1 + q * ((n + 1) * n) + (p + q) * (n + 1)
    let u := r * ((c + p + q) * (n + 1))
    exact Nat.le_of_add_le_add_right (Nat.add_comm (a ^ 2) (B ^ 2) ▸
      calc 8 * q * (p + q) * M_1 + a ^ 2
          = r * t + r * (p * (n + 1) * n) := by { ring }
        _ ≤ r * t + r * (2 * q * S_zero + c * (n + 1)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left r h_zero) _
        _ = q * r * (2 * M_1 + 2 * S_zero + (n + 1) * n) + u := by { ring }
        _ ≤ q * r * (2 * (n + 1) * W) + u := Nat.add_le_add_right (Nat.mul_le_mul_left _ h_win) _
        _ = 2 * a * B := by { ring }
        _ ≤ a ^ 2 + B ^ 2 := b05_f2_two_mul_le_sq_add_sq a B)
}

/-- **Sharp `2 / 19 < 3 / 26` Quadratic Envelope (`≤ 2 * Z * W` Form)**. -/
theorem b05_f2_two_over_19_envelope (M_1 W Z S_zero : ℕ)
    (h_win : 2 * M_1 + 2 * S_zero + Z * (Z - 1) ≤ 2 * Z * W)
    (h_zero : 15 * Z * (Z - 1) ≤ 8 * S_zero + 12 * Z) :
    38 * M_1 ≤ 4 * W ^ 2 + 31 * W + 60 ∧ 19 * M_1 ≤ 2 * W ^ 2 + 16 * W + 30 := by {
  let K := 4 * W ^ 2 + 31 * W + 60
  have h38 : 38 * M_1 ≤ K := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 16)
    (calc 16 * (38 * M_1) = 8 * 4 * (15 + 4) * M_1 := by { ring }
      _ ≤ (2 * 4 * W + 12 + 15 + 4) ^ 2 :=
          b05_f2_general_spaced_envelope 15 4 12 M_1 W Z S_zero h_win h_zero
      _ = 16 * K + 1 := by { ring }
      _ < 16 * (K + 1) := Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 14)) _))
  exact ⟨h38, Nat.le_of_mul_le_mul_left (Nat.mul_assoc 2 19 M_1 ▸
    (by { ring } : 2 * (2 * W ^ 2 + 16 * W + 30) = K + W) ▸
    Nat.le_trans h38 (Nat.le_add_right K W)) Nat.zero_lt_two⟩
}

/-- **Sharp `2 / 19 < 3 / 26` Quadratic Envelope (`≤ 2 * Z * (W - 1)` Frontier Form)**. -/
theorem b05_f2_two_over_19_envelope_sub_one (M_1 W Z S_zero : ℕ)
    (h_win : 2 * M_1 + 2 * S_zero + Z * (Z - 1) ≤ 2 * Z * (W - 1))
    (h_zero : 15 * Z * (Z - 1) ≤ 8 * S_zero + 12 * Z) :
    38 * M_1 ≤ 4 * W ^ 2 + 23 * W + 33 ∧ 19 * M_1 ≤ 2 * W ^ 2 + 12 * W + 17 := by {
  cases W with
  | zero =>
    simp only [Nat.zero_sub, Nat.mul_zero, Nat.add_assoc] at h_win
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.le_add_right _ _) h_win) Nat.zero_lt_two)]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ w =>
    let K := 4 * (w + 1) ^ 2 + 23 * (w + 1) + 33
    have h38 : 38 * M_1 ≤ K := (by { ring } : K = 4 * w ^ 2 + 31 * w + 60) ▸
      (b05_f2_two_over_19_envelope M_1 w Z S_zero (Nat.add_sub_cancel w 1 ▸ h_win) h_zero).1
    exact ⟨h38, Nat.le_of_mul_le_mul_left (Nat.mul_assoc 2 19 M_1 ▸
      (by { ring } : 2 * (2 * (w + 1) ^ 2 + 12 * (w + 1) + 17) = K + (w + 2)) ▸
      Nat.le_trans h38 (Nat.le_add_right K _)) Nat.zero_lt_two⟩
}

/-- **`(15 / 4)`-Spaced Zero-Chain Index-Sum Lower Bound**. -/
theorem b05_f2_fifteen_quarter_simplex_sum (z : ℕ → ℕ) (A Z : ℕ) (hA : A ≤ z 0)
    (hspan : ∀ k < Z, 15 * k ≤ 4 * (z k - z 0) + 6) :
    15 * Z * (Z - 1) ≤ 8 * ∑ k ∈ Finset.range Z, (z k - A) + 12 * Z := by {
  have h2 := Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun k hk => Nat.le_trans
    (hspan k (Finset.mem_range.mp hk))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_left hA (z k))) 6))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Nat.mul_assoc, Nat.mul_comm 2 15, Nat.mul_assoc,
    Nat.mul_comm 2, Finset.sum_range_id_mul_two Z, ← Nat.mul_assoc] at h2
  exact (by { ring } : 2 * (4 * ∑ k ∈ Finset.range Z, (z k - A) + Z * 6) =
    8 * ∑ k ∈ Finset.range Z, (z k - A) + 12 * Z) ▸ h2
}

/-- Consecutive elements of `(fromZeroIdx g A N).orderEmbOfFin rfl` yield consecutive zeros. -/
lemma b05_f2_fromZeroIdx_consec_zeros (g : ℕ → ℕ) (A N r : ℕ)
    (hr1 : r + 1 < (fromZeroIdx g A N).card) :
    R09Sub02.IsConsecZeros g ((fromZeroIdx g A N).orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr1⟩ + 1)
      ((fromZeroIdx g A N).orderEmbOfFin rfl ⟨r + 1, hr1⟩ + 1) := by {
  set S := fromZeroIdx g A N
  let e := S.orderEmbOfFin rfl
  have hm0 := Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨r, Nat.lt_of_succ_lt hr1⟩)
  have hm1 := Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨r + 1, hr1⟩)
  refine ⟨Nat.add_lt_add_right (e.strictMono (Nat.lt_succ_self r)) 1, hm0.2, hm1.2,
    fun u hu1 hu2 hu0 => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hu1) with ⟨u', rfl⟩
  rcases ((Finset.range_orderEmbOfFin S rfl).symm ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt (Finset.mem_Ico.mp hm0.1).1
      (Nat.lt_of_succ_lt_succ hu1)), Nat.lt_trans (Nat.lt_of_succ_lt_succ hu2)
      (Finset.mem_Ico.mp hm1.1).2⟩, hu0⟩) : u' ∈ Set.range e) with ⟨j, rfl⟩
  exact Nat.not_lt_of_ge (Nat.succ_le_of_lt (e.lt_iff_lt.mp (Nat.lt_of_succ_lt_succ hu1)))
    (e.lt_iff_lt.mp (Nat.lt_of_succ_lt_succ hu2))
}

/-- **Window `fromZeroIdx` `(15 / 4)`-Spaced Index-Sum Floor**. -/
theorem b05_f2_fromZeroIdx_fifteen_quarter_sum (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hno2 : ∀ j, A ≤ j → j ≤ N + 4 → g j ≠ 2)
    (hpost : ∀ m, A ≤ m → m < N → g m ≤ 7 → g (m + 1) ≠ 0) :
    15 * (fromZeroIdx g A N).card * ((fromZeroIdx g A N).card - 1) ≤
      8 * ∑ m ∈ fromZeroIdx g A N, (m - A) + 12 * (fromZeroIdx g A N).card := by {
  set S := fromZeroIdx g A N
  by_cases hpos : 0 < S.card
  · let e := S.orderEmbOfFin rfl
    let z_m : ℕ → ℕ := fun r => if hr : r < S.card then e ⟨r, hr⟩ else 0
    have hIco : ∀ k (hk : k < S.card), A ≤ z_m k ∧ z_m k < N := fun k hk => by {
      simpa only [z_m, dif_pos hk] using Finset.mem_Ico.mp
        (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨k, hk⟩)).1 }
    have h0S := Nat.le_trans (hIco 0 hpos).1 (Nat.le_succ _)
    have hspan : ∀ k < S.card, 15 * k ≤ 4 * (z_m k - z_m 0) + 6 := fun k hk => by {
      have hN := Nat.succ_le_of_lt (hIco k hk).2
      simpa only [Nat.add_sub_add_right] using R09Sub02.consec_zeros_span_ge_fifteen_quarter g M_0 k
        (fun r => z_m r + 1) h_rec (Nat.le_trans hA h0S) (fun r hr => by {
          have h1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hr) hk
          simpa only [z_m, dif_pos (Nat.lt_trans hr hk), dif_pos h1] using
            b05_f2_fromZeroIdx_consec_zeros g A N r h1 })
        (fun j hj1 hj2 => hno2 j (Nat.le_trans h0S (Nat.le_trans (Nat.le_succ _) hj1))
          (Nat.le_trans hj2 (Nat.add_le_add_right hN 4)))
        (fun m hm1 hm2 => hpost m (Nat.le_trans h0S hm1) (Nat.lt_of_lt_of_le hm2 hN)) }
    exact ((Fin.sum_univ_eq_sum_range (fun k => z_m k - A) _).symm.trans (Finset.sum_bij
      (g := fun m => m - A) (fun i _ => e i) (fun i _ => S.orderEmbOfFin_mem rfl i)
      (fun _ _ _ _ h => e.injective h) (fun x hx => (Finset.range_orderEmbOfFin S rfl ▸
        Finset.mem_coe.mpr hx).imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
      (fun i _ => by { simp only [z_m, dif_pos i.isLt] }))) ▸
      b05_f2_fifteen_quarter_simplex_sum z_m A S.card (hIco 0 hpos).1 hspan
  · exact Nat.eq_zero_of_not_pos hpos ▸ Nat.zero_le _
}
