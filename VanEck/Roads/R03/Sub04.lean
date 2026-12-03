import Roads.Road03_NonlinearForestPotentials
import Roads.Road06_OnesZerosTwosTriad

/-!
# Sub-Road 03.04: Upgraded `(10/3)`-Spaced Zero Packing (`3/26 < 1/8` Post-Depletion Sum Cap)

Combines Road 06's `postCut_four_zeros_span_ge_ten` (`z_{j+3} - z_j ≥ 10`) with Road 03's return
forest, lifting `∑_{m ∈ fromZeroIdx} (m - A)` from `(3/2) Z^2` to `(5/3) Z^2` and sharpening
the post-depletion cap from `(W + 1)^2 / 8` to `26 M_1 ≤ 3 (W + 1)(W + 2)`.
-/

namespace R03Sub04

/-- `(3, 10)`-spacing (`10/3` slope): pairwise gaps `≥ 3` and ordered quadruple spans `≥ 10`. -/
def IsTenThirdsSpaced (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x < y → 3 ≤ y - x) ∧
    (∀ w ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, w < x → x < y → y < z → 10 ≤ z - w)

/-- Sharp maximum floor `3 * (|S| - 1) + (|S| - 1) / 3 ≤ max S - A` for `(3, 10)`-spaced `S`. -/
lemma ten_thirds_spaced_max_ge {S : Finset ℕ} {A : ℕ} (hne : S.Nonempty)
    (hA : ∀ x ∈ S, A ≤ x) (hsp : IsTenThirdsSpaced S) :
    3 * (S.card - 1) + (S.card - 1) / 3 ≤ S.max' hne - A := by {
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk3 : k ≤ 3
    · have h3 := three_spaced_max_ge hne hA hsp.1
      omega
    · let z := S.max' hne
      let S1 := S.erase z
      have hc1 : S1.card = k - 1 := (Finset.card_erase_of_mem (S.max'_mem hne)).trans (by { omega })
      have hne1 : S1.Nonempty := Finset.card_pos.mp (by { omega })
      let y := S1.max' hne1
      let S2 := S1.erase y
      have hc2 : S2.card = k - 2 :=
        (Finset.card_erase_of_mem (S1.max'_mem hne1)).trans (by { omega })
      have hne2 : S2.Nonempty := Finset.card_pos.mp (by { omega })
      let x := S2.max' hne2
      let S3 := S2.erase x
      have hc3 : S3.card = k - 3 :=
        (Finset.card_erase_of_mem (S2.max'_mem hne2)).trans (by { omega })
      have hne3 : S3.Nonempty := Finset.card_pos.mp (by { omega })
      let w := S3.max' hne3
      have hs1 : S1 ⊆ S := Finset.erase_subset z S
      have hs2 : S2 ⊆ S := (Finset.erase_subset y S1).trans hs1
      have hs3 : S3 ⊆ S := (Finset.erase_subset x S2).trans hs2
      have hyz : y < z := lt_of_le_of_ne (S.le_max' y (hs1 (S1.max'_mem hne1)))
        (Finset.ne_of_mem_erase (S1.max'_mem hne1))
      have hxy : x < y := lt_of_le_of_ne (S1.le_max' x (Finset.mem_of_mem_erase (S2.max'_mem hne2)))
        (Finset.ne_of_mem_erase (S2.max'_mem hne2))
      have hwx : w < x := lt_of_le_of_ne (S2.le_max' w (Finset.mem_of_mem_erase (S3.max'_mem hne3)))
        (Finset.ne_of_mem_erase (S3.max'_mem hne3))
      have h10 := hsp.2 w (hs3 (S3.max'_mem hne3)) x (hs2 (S2.max'_mem hne2))
        y (hs1 (S1.max'_mem hne1)) z (S.max'_mem hne) hwx hxy hyz
      have hsp3 : IsTenThirdsSpaced S3 := ⟨fun a ha b hb => hsp.1 a (hs3 ha) b (hs3 hb),
        fun a ha b hb c hm d hd => hsp.2 a (hs3 ha) b (hs3 hb) c (hs3 hm) d (hs3 hd)⟩
      have h_ih := ih (k - 3) (by { omega }) hne3 (fun a ha => hA a (hs3 ha)) hsp3 hc3
      have hwA : A ≤ w := hA w (hs3 (S3.max'_mem hne3))
      change 3 * (k - 3 - 1) + (k - 3 - 1) / 3 ≤ w - A at h_ih
      change 3 * (k - 1) + (k - 1) / 3 ≤ z - A
      omega
}

/-- **Sharp `(5/3) Z^2` Zero-Packing Floor**: `5 |S|^2 + δ_3(|S|) ≤ 3 ∑_{x ∈ S} (x - A) + 6 |S|`. -/
theorem ten_thirds_spaced_sum_sub_ge (S : Finset ℕ) (A : ℕ)
    (hA : ∀ x ∈ S, A ≤ x) (hsp : IsTenThirdsSpaced S) :
    ∑ j ∈ Finset.range S.card, (3 * j + j / 3) ≤ ∑ x ∈ S, (x - A) ∧
      5 * S.card ^ 2 + (if S.card % 3 = 0 then 0 else 1) ≤
        3 * ∑ x ∈ S, (x - A) + 6 * S.card := by {
  have h_prof : ∑ j ∈ Finset.range S.card, (3 * j + j / 3) ≤ ∑ x ∈ S, (x - A) := by {
    induction hc : S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
        let m := S.max' hne
        have hm : m ∈ S := Finset.max'_mem S hne
        have hm_ge := ten_thirds_spaced_max_ge hne hA hsp
        rw [hc] at hm_ge
        let S' := S.erase m
        have hs' : S' ⊆ S := Finset.erase_subset m S
        have hsp' : IsTenThirdsSpaced S' := ⟨fun a ha b hb => hsp.1 a (hs' ha) b (hs' hb),
          fun a ha b hb c hm' d hd => hsp.2 a (hs' ha) b (hs' hb) c (hs' hm') d (hs' hd)⟩
        have h_ih := ih k' (Nat.lt_succ_self k') S' (fun x hx => hA x (hs' hx)) hsp'
          ((Finset.card_erase_of_mem hm).trans (by { omega }))
        rw [Finset.sum_range_succ, ← Finset.add_sum_erase S (fun x => x - A) hm]
        change ∑ j ∈ Finset.range k', (3 * j + j / 3) + (3 * k' + k' / 3) ≤
          (m - A) + ∑ x ∈ S', (x - A)
        change 3 * k' + k' / 3 ≤ m - A at hm_ge
        omega
  }
  have h_eq : ∀ Z : ℕ, 3 * ∑ j ∈ Finset.range Z, (3 * j + j / 3) + 6 * Z =
      5 * Z ^ 2 + (if Z % 3 = 0 then 0 else 1) := by {
    intro Z
    induction Z with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, (by { ring } : 5 * (k + 1) ^ 2 = 5 * k ^ 2 + 10 * k + 5)]
      rcases (by { omega } : k % 3 = 0 ∨ (k + 1) % 3 = 0 ∨ (k % 3 ≠ 0 ∧ (k + 1) % 3 ≠ 0)) with
        h0 | hs | ⟨hn0, hns⟩
      · rw [if_pos h0, if_neg (by { omega } : (k + 1) % 3 ≠ 0)] at *
        omega
      · rw [if_neg (by { omega } : k % 3 ≠ 0), if_pos hs] at *
        omega
      · rw [if_neg hn0, if_neg hns] at *
        omega
  }
  have hZ := h_eq S.card
  exact ⟨h_prof, by { omega }⟩
}

/-- Bridges `IsPostAnchorTwoFree` to `PostCutTwoFree g M_0 (A + 1)` and `(3, 10)`-spacing. -/
lemma postAnchor_fromZeroIdx_ten_thirds_spaced {g : ℕ → ℕ} {M_0 A N : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) :
    PostCutTwoFree g M_0 (A + 1) ∧ IsTenThirdsSpaced (fromZeroIdx g A N) := by {
  have hfull := h
  rcases h with ⟨hg0, hrec, hMA, hno2, hno11, _, _⟩
  have hT : PostCutTwoFree g M_0 (A + 1) :=
    ⟨hrec, by { omega }, ⟨0, by { omega }, hg0⟩, fun n hn => hno2 n (by { omega }),
      fun n _ => hno11 n (by { omega }),
      fun n hn hle => postAnchor_small_next_ge_three hfull (by { omega }) hle⟩
  refine ⟨hT, ⟨postAnchor_fromZeroIdx_three_spaced hfull, ?_⟩⟩
  intro w hw x hx y hy z hz hwx hxy hyz
  have hwi := Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1
  have h10 := postCut_four_zeros_span_ge_ten hT (by { omega } : A + 1 ≤ w + 1) (by { omega })
    (by { omega }) (by { omega }) (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hx).2
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  omega
}

/-- **Upgraded Windowed Gap-Sum Inequality** under `(3, 10)`-spaced `fromZeroIdx g A N`. -/
theorem isVanEckFrom_window_sum_le_ten_thirds_spaced (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hsp : IsTenThirdsSpaced (fromZeroIdx g A N)) :
    6 * ∑ m ∈ Finset.Ico A N, g (m + 1) + 10 * (fromZeroIdx g A N).card ^ 2 +
        2 * (if (fromZeroIdx g A N).card % 3 = 0 then 0 else 1) +
        3 * ((fromLastIdx g A N).card * ((fromLastIdx g A N).card - 1)) ≤
      6 * ((fromLastIdx g A N).card * (N - A - 1)) + 12 * (fromZeroIdx g A N).card +
        6 * ∑ p ∈ fromPreAnchorIdx g A N, (A - p) := by {
  have h_law := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA (fun k => (k : ℤ) - A)
  have h_lhs : ∑ m ∈ Finset.Ico A N, (((m : ℤ) - A) - (((m - g (m + 1) : ℕ) : ℤ) - A)) =
      ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) :=
    Finset.sum_congr rfl (fun m hm => by {
      rw [Int.ofNat_sub (isVanEckFrom_succ_le g M_0 m h_rec (hA.trans (Finset.mem_Ico.mp hm).1))]
      ring
    })
  have hL_s : ∑ p ∈ fromLastIdx g A N, ((p : ℤ) - A) = ∑ p ∈ fromLastIdx g A N, ((p - A : ℕ) : ℤ) :=
    Finset.sum_congr rfl (fun p hp =>
      (Int.ofNat_sub (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1).symm)
  have hZ_s : ∑ x ∈ fromZeroIdx g A N, ((x : ℤ) - A) = ∑ x ∈ fromZeroIdx g A N, ((x - A : ℕ) : ℤ) :=
    Finset.sum_congr rfl (fun x hx =>
      (Int.ofNat_sub (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1).symm)
  have hP_s : ∑ p ∈ fromPreAnchorIdx g A N, ((p : ℤ) - A) =
      -∑ p ∈ fromPreAnchorIdx g A N, ((A - p : ℕ) : ℤ) := by {
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p hp => by {
      rw [Int.ofNat_sub (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))]
      ring
    })
  }
  rw [h_lhs, hL_s, hZ_s, hP_s] at h_law
  have hZ_lo := (ten_thirds_spaced_sum_sub_ge (fromZeroIdx g A N) A
    (fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1) hsp).2
  have hL_hi := fromLastIdx_two_mul_sum_sub_le g A N
  zify at hZ_lo hL_hi ⊢
  linarith
}

/-- Parity-mod-3 square floor: `6 W + 9 - 6 P` is an odd multiple of `3`, forcing `≥ 9`. -/
lemma rem_add_sq_ge_nine (Z W P : ℕ) :
    9 ≤ 104 * (if Z % 3 = 0 then (0 : ℤ) else 1) +
      (26 * (Z : ℤ) - (6 * (W : ℤ) + 9 - 6 * (P : ℤ))) ^ 2 := by {
  by_cases hmod : Z % 3 = 0
  · rw [if_pos hmod]
    have hZ3 : (Z : ℤ) = 3 * ((Z / 3 : ℕ) : ℤ) := by { omega }
    have ht : 26 * ((Z / 3 : ℕ) : ℤ) - 2 * (W : ℤ) - 3 + 2 * (P : ℤ) ≤ -1 ∨
        1 ≤ 26 * ((Z / 3 : ℕ) : ℤ) - 2 * (W : ℤ) - 3 + 2 * (P : ℤ) := by { omega }
    rcases ht with h1 | h2
    · rw [hZ3]
      nlinarith
    · rw [hZ3]
      nlinarith
  · rw [if_neg hmod]
    nlinarith [sq_nonneg (26 * (Z : ℤ) - (6 * (W : ℤ) + 9 - 6 * (P : ℤ)))]
}

/-- Exact completion of the square in `Z` and mod-12 reduction for general anchor count `P`. -/
lemma general_ten_thirds_parabola_cap {M_1 W Z P S_pre : ℕ} (hW : 1 ≤ W)
    (h_in : 6 * M_1 + 10 * Z ^ 2 + 2 * (if Z % 3 = 0 then 0 else 1) +
        3 * ((Z + P) * (Z + P - 1)) ≤
      6 * ((Z + P) * (W - 1)) + 12 * Z + 6 * S_pre) :
    312 * (M_1 : ℤ) + 104 * (if Z % 3 = 0 then (0 : ℤ) else 1) +
        (26 * (Z : ℤ) - (6 * (W : ℤ) + 9 - 6 * (P : ℤ))) ^ 2 ≤
      (6 * (W : ℤ) + 9 - 6 * (P : ℤ)) ^ 2 +
        52 * (6 * (P : ℤ) * (W : ℤ) - 3 * (P : ℤ) - 3 * (P : ℤ) ^ 2 + 6 * (S_pre : ℤ)) ∧
      26 * M_1 + 10 * P ^ 2 + 22 * P ≤ 3 * (W + 1) * (W + 2) + 20 * P * W + 26 * S_pre := by {
  have h_int : 6 * (M_1 : ℤ) + 10 * (Z : ℤ) ^ 2 + 2 * (if Z % 3 = 0 then (0 : ℤ) else 1) +
      3 * ((Z : ℤ) + (P : ℤ)) * ((Z : ℤ) + (P : ℤ) - 1) ≤
      6 * (((Z : ℤ) + (P : ℤ)) * ((W : ℤ) - 1)) + 12 * (Z : ℤ) + 6 * (S_pre : ℤ) := by {
    by_cases hZP0 : Z + P = 0
    · rw [(by { omega } : Z = 0), (by { omega } : P = 0)] at h_in ⊢
      simp at h_in ⊢
      omega
    · have hZP1 : 1 ≤ Z + P := by { omega }
      by_cases hmod : Z % 3 = 0
      · rw [if_pos hmod] at h_in ⊢
        zify [hW, hZP1] at h_in
        linarith
      · rw [if_neg hmod] at h_in ⊢
        zify [hW, hZP1] at h_in
        linarith
  }
  have h9 := rem_add_sq_ge_nine Z W P
  refine ⟨by { nlinarith }, ?_⟩
  zify
  nlinarith
}

/-- **Upgraded Post-Depletion `3 / 26` Gap-Sum Cap** (`fromPreAnchorIdx g A N = ∅`):
proves `6 M_1 + 2 δ_3(Z) ≤ Z (6 W + 9 - 13 Z)`, completed-square parabola, discrete-sharp
`26 M_1 ≤ 3 (W + 1)(W + 2)`, and strictness `8 M_1 < (W + 1)^2` for all `12 ≤ W`. -/
theorem isVanEckFrom_depletion_sum_le_ten_thirds_cap (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hsp : IsTenThirdsSpaced (fromZeroIdx g A N)) (hP0 : fromPreAnchorIdx g A N = ∅) :
    let Z := (fromZeroIdx g A N).card
    let W := N - A
    let M_1 := ∑ m ∈ Finset.Ico A N, g (m + 1)
    6 * M_1 + 2 * (if Z % 3 = 0 then 0 else 1) ≤ Z * (6 * W + 9 - 13 * Z) ∧
      312 * (M_1 : ℤ) + 104 * (if Z % 3 = 0 then (0 : ℤ) else 1) +
        (26 * (Z : ℤ) - (6 * (W : ℤ) + 9)) ^ 2 ≤ (6 * (W : ℤ) + 9) ^ 2 ∧
      26 * M_1 ≤ 3 * (W + 1) * (W + 2) ∧ (12 ≤ W → 8 * M_1 < (W + 1) ^ 2) := by {
  dsimp only
  by_cases hW0 : N - A = 0
  · have h_emp : Finset.Ico A N = ∅ := Finset.Ico_eq_empty (by { omega })
    rw [h_emp, (by { simp [fromZeroIdx, h_emp] } : (fromZeroIdx g A N).card = 0), hW0]
    simp
  · have hW1 : 1 ≤ N - A := Nat.pos_of_ne_zero hW0
    have h_main := isVanEckFrom_window_sum_le_ten_thirds_spaced g M_0 A N h_rec hA hsp
    have h_card := isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA
    rw [hP0, Finset.card_empty, add_zero] at h_card
    rw [hP0, Finset.sum_empty, mul_zero, add_zero, h_card] at h_main
    have h_all := general_ten_thirds_parabola_cap (P := 0) (S_pre := 0) hW1
      (by { simpa using h_main })
    have h26 : 26 * ∑ m ∈ Finset.Ico A N, g (m + 1) ≤ 3 * (N - A + 1) * (N - A + 2) := by {
      simpa using h_all.2
    }
    refine ⟨?_, by { simpa using h_all.1 }, h26, fun h12 => by { nlinarith }⟩
    generalize (fromZeroIdx g A N).card = Z at h_main ⊢
    generalize (∑ m ∈ Finset.Ico A N, g (m + 1)) = M_1 at h_main ⊢
    generalize (if Z % 3 = 0 then 0 else 1) = r at h_main ⊢
    by_cases hZ0 : Z = 0
    · rw [hZ0] at h_main ⊢
      omega
    · have hZ1 : 1 ≤ Z := Nat.pos_of_ne_zero hZ0
      have h13 : 13 * Z ≤ 6 * (N - A) + 9 := by {
        zify [hW1, hZ1] at h_main ⊢
        nlinarith
      }
      zify [hW1, hZ1, h13] at h_main ⊢
      nlinarith
}

/-- **Upgraded Post-Anchor Zero-Density Quadratic Trap** (`3/10` zero density, `39/20` moment floor,
`13 Z` parabola, and `3/26` cap, sharpening `postAnchor_zero_density_quadratic_trap`). -/
theorem postAnchor_upgraded_zero_density_quadratic_trap {g : ℕ → ℕ} {M_0 A W : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hP0 : fromPreAnchorIdx g A (A + W) = ∅) :
    let Z := (fromZeroIdx g A (A + W)).card
    let M_1 := ∑ m ∈ Finset.Ico A (A + W), g (m + 1)
    10 * Z ≤ 3 * W + 9 ∧ 39 * W ≤ 20 * M_1 + 53 ∧
      6 * M_1 + 2 * (if Z % 3 = 0 then 0 else 1) ≤ Z * (6 * W + 9 - 13 * Z) ∧
      312 * (M_1 : ℤ) + 104 * (if Z % 3 = 0 then (0 : ℤ) else 1) +
        (26 * (Z : ℤ) - (6 * (W : ℤ) + 9)) ^ 2 ≤ (6 * (W : ℤ) + 9) ^ 2 ∧
      26 * M_1 ≤ 3 * (W + 1) * (W + 2) := by {
  dsimp only
  have hsp := (postAnchor_fromZeroIdx_ten_thirds_spaced (N := A + W) h).2
  have hZ10 : 10 * (fromZeroIdx g A (A + W)).card ≤ 3 * W + 9 := by {
    by_cases hZ0 : (fromZeroIdx g A (A + W)).card = 0
    · omega
    · have hne : (fromZeroIdx g A (A + W)).Nonempty := Finset.card_pos.mp (by { omega })
      have hmx := ten_thirds_spaced_max_ge hne
        (fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1) hsp
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
      have hA_le : A ≤ (fromZeroIdx g A (A + W)).max' hne := hmi.1
      have hlt : (fromZeroIdx g A (A + W)).max' hne < A + W := hmi.2
      omega
  }
  have hm := postAnchor_window_partition_and_moments (L := W) h
  have hC := postAnchor_small_three_eighths_bound A W h
  rw [← fromZeroIdx_card_eq g A (A + W)] at hm
  rcases h with ⟨_, hrec, hMA, _, _, _, _⟩
  have h_cap := isVanEckFrom_depletion_sum_le_ten_thirds_cap g M_0 A (A + W) hrec
    (by { omega }) hsp hP0
  dsimp only at h_cap
  rw [(by { omega } : A + W - A = W)] at h_cap
  exact ⟨hZ10, by { omega }, h_cap.1, h_cap.2.1, h_cap.2.2.1⟩
}

/-- **Unconditional Fixed-Cut `3 / 26` Window Sum Bound** (for arbitrary `fromPreAnchorIdx`). -/
theorem postAnchor_window_sum_three_twenty_sixths_bound {g : ℕ → ℕ} {M_0 : ℕ} (A W : ℕ)
    (h : IsPostAnchorTwoFree g M_0 A) :
    26 * ∑ m ∈ Finset.Ico A (A + W), g (m + 1) ≤
      3 * (W + 1) * (W + 2) + 20 * A * W + 13 * A * (A + 1) := by {
  by_cases hW0 : W = 0
  · rw [hW0]
    simp
  · have hsp := (postAnchor_fromZeroIdx_ten_thirds_spaced (N := A + W) h).2
    rcases h with ⟨_, hrec, hMA, _, _, _, _⟩
    have h_main := isVanEckFrom_window_sum_le_ten_thirds_spaced g M_0 A (A + W) hrec
      (by { omega }) hsp
    rw [isVanEckFrom_lastIdx_card_eq g M_0 A (A + W) hrec (by { omega }),
      (by { omega } : A + W - A = W)] at h_main
    have hp := (general_ten_thirds_parabola_cap (by { omega } : 1 ≤ W) h_main).2
    have hP_sub : fromPreAnchorIdx g A (A + W) ⊆ Finset.range A := Finset.filter_subset _ _
    have hP_le : (fromPreAnchorIdx g A (A + W)).card ≤ A :=
      (Finset.card_le_card hP_sub).trans_eq (Finset.card_range A)
    have hS_sub : ∑ p ∈ fromPreAnchorIdx g A (A + W), (A - p) ≤ ∑ p ∈ Finset.range A, (A - p) :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => Nat.zero_le _)
    have h_add : ∑ p ∈ Finset.range A, (A - p) + ∑ p ∈ Finset.range A, p = A * A := by {
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun p hp =>
        Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hp))), Finset.sum_const,
        Finset.card_range, smul_eq_mul]
    }
    have h_id := Finset.sum_range_id_mul_two A
    have hA1 : 1 ≤ A := by { omega }
    zify [hA1] at h_id h_add hP_le hS_sub hp ⊢
    nlinarith
}

/-- **Bridge to `InfiniteTwos`** whenever arbitrarily late windows exceed the `3 / 26` cap. -/
theorem infinite_twos_of_window_sum_exceeds_three_twenty_sixths
    (h_exceed : ∀ N_0, ∃ A ≥ max (N_0 + 1) 2, ∃ W,
      3 * (W + 1) * (W + 2) + 20 * A * W + 13 * A * (A + 1) <
        26 * ∑ m ∈ Finset.Ico A (A + W), vanEckNthTerm (m + 1)) :
    InfiniteTwos := by {
  intro N_0
  by_contra h_none
  push Not at h_none
  rcases h_exceed N_0 with ⟨A, hA, W, hgt⟩
  have hle := postAnchor_window_sum_three_twenty_sixths_bound A W
    (vanEck_isPostAnchorTwoFree N_0 A h_none hA)
  omega
}

end R03Sub04
