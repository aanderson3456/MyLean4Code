import Roads.Road03_NonlinearForestPotentials

/-!
# Sub-Road 03.07: Stutter-Isolated `2`-Free Chain Variance & Upgraded Simplex Upper Bound

Along any value `v ≥ 3`'s consecutive-occurrence chain in a post-anchor `2`-free tail, no two
consecutive or step-2 links equal `1` (`#1s ≤ (r + 2) / 3 ≤ (r + 1) / 2`, remaining links `≥ 3`),
strictly sharpening Road 03's simplex vertex and Popoviciu variance bounds for all `r ≥ 3`.
-/

namespace R03Sub07

/-- Unbroken finite chain of occurrences of `v` with positive return gaps (`0 < g (m + 1)`). -/
def IsConsecValueChain (g : ℕ → ℕ) (v : ℕ) (S : Finset ℕ) : Prop :=
  (∀ m ∈ S, g m = v ∧ 0 < g (m + 1)) ∧
    ∀ m_1 ∈ S, ∀ m_2 ∈ S, ∀ k, m_1 < k → k < m_2 → g k = v → k ∈ S

/-- Windowed positive return-link chain of a single value `v` on `[A, N)`. -/
def fromValueChain (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ :=
  (fromPosIdx g A N).filter (fun m => g m = v)

/-- Peeling `S.max' hne` preserves `IsConsecValueChain` and yields an adjacent chain pair. -/
lemma consecValueChain_erase_max {g : ℕ → ℕ} {v : ℕ} {S : Finset ℕ}
    (hC : IsConsecValueChain g v S) (hne : S.Nonempty) :
    IsConsecValueChain g v (S.erase (S.max' hne)) ∧
      ∀ (hne' : (S.erase (S.max' hne)).Nonempty), (S.erase (S.max' hne)).max' hne' < S.max' hne ∧
        ∀ k ∈ S, ¬ ((S.erase (S.max' hne)).max' hne' < k ∧ k < S.max' hne) := by {
  refine ⟨⟨fun x hx => hC.1 x (Finset.erase_subset (S.max' hne) S hx), ?_⟩, fun hne' => ?_⟩
  · intro x hx y hy k hxk hky hgk
    have hy_er := Finset.mem_erase.mp hy
    have hy_lt : y < S.max' hne := Nat.lt_of_le_of_ne (Finset.le_max' S y hy_er.2) hy_er.1
    exact Finset.mem_erase.mpr ⟨by { omega },
      hC.2 x (Finset.erase_subset (S.max' hne) S hx) y hy_er.2 k hxk hky hgk⟩
  · have hm'_er := Finset.mem_erase.mp (Finset.max'_mem (S.erase (S.max' hne)) hne')
    refine ⟨Nat.lt_of_le_of_ne (Finset.le_max' S _ hm'_er.2) hm'_er.1, fun k hkS h_bet => ?_⟩
    have hk_le := Finset.le_max' _ k (Finset.mem_erase.mpr ⟨ne_of_lt h_bet.2, hkS⟩)
    omega
}

/-- **Stutter-Isolated Chain Link Theorem**: a unit link `g (m_2 + 1) = 1` along `S` (`2 ≤ v`)
forces `m_2 = m_1 + 1`, `g (m_1 + 1) = v ≠ 1`, and `m_1 = m_0 + v` with `g (m_0 + 1) ≠ 1`. -/
theorem consecValueChain_stutter_isolated {g : ℕ → ℕ} {M_0 v : ℕ} {S : Finset ℕ}
    (h_rec : IsVanEckFrom g M_0) (hv : 2 ≤ v) (hC : IsConsecValueChain g v S)
    {m_1 m_2 : ℕ} (hm1 : m_1 ∈ S) (hm2 : m_2 ∈ S) (h12 : m_1 < m_2) (hm2_ge : M_0 ≤ m_2)
    (hadj12 : ∀ k ∈ S, ¬ (m_1 < k ∧ k < m_2)) (hg2 : g (m_2 + 1) = 1) :
    m_2 = m_1 + 1 ∧ g (m_1 + 1) = v ∧ g (m_1 + 1) ≠ 1 ∧
      ∀ m_0 ∈ S, M_0 + 1 ≤ m_0 → m_0 < m_1 →
        (∀ k ∈ S, ¬ (m_0 < k ∧ k < m_1)) → m_1 = m_0 + v ∧ g (m_0 + 1) ≠ 1 := by {
  have hno12 : ∀ k, m_1 < k → k < m_2 → g k ≠ g m_2 := fun k hk1 hk2 hgk =>
    hadj12 k (hC.2 m_1 hm1 m_2 hm2 k hk1 hk2 (hgk.trans (hC.1 m_2 hm2).1)) ⟨hk1, hk2⟩
  have hgap12 := isVanEckFrom_eq_gap_of_consec g M_0 m_1 m_2 h_rec hm2_ge h12
    ((hC.1 m_1 hm1).1.trans (hC.1 m_2 hm2).1.symm) hno12
  have hm2_eq : m_2 = m_1 + 1 := by { omega }
  have hm1_v : g (m_1 + 1) = v := hm2_eq ▸ (hC.1 m_2 hm2).1
  refine ⟨hm2_eq, hm1_v, by { omega }, fun m_0 hm0 hm0_ge h01 hadj01 => ?_⟩
  have hno01 : ∀ k, m_0 < k → k < m_1 → g k ≠ g m_1 := fun k hk1 hk2 hgk =>
    hadj01 k (hC.2 m_0 hm0 m_1 hm1 k hk1 hk2 (hgk.trans (hC.1 m_1 hm1).1)) ⟨hk1, hk2⟩
  have hgap01 := isVanEckFrom_eq_gap_of_consec g M_0 m_0 m_1 h_rec (by { omega }) h01
    ((hC.1 m_0 hm0).1.trans (hC.1 m_1 hm1).1.symm) hno01
  refine ⟨by { omega }, fun hg0 => ?_⟩
  have hl0 := isVanEckFrom_pos_link g M_0 m_0 h_rec (by { omega }) (by { omega })
  have h_prev : g (m_0 - 1) = v := ((by { omega } : m_0 - g (m_0 + 1) = m_0 - 1) ▸ hl0.2.1).trans
    (hC.1 m_0 hm0).1
  have h_ne := isVanEckFrom_stutter_next_gap_ne_self g M_0 (m_0 - 1) v h_rec
    (by { omega }) hv h_prev ((by { omega } : m_0 - 1 + 1 = m_0).symm ▸ (hC.1 m_0 hm0).1)
  exact h_ne ((by { omega } : m_0 - 1 + 1 + v = m_1).symm ▸ (hC.1 m_1 hm1).1)
}

/-- Up-to-three-element top peel when `2 ≤ |S|` and `g (S.max' hne + 1) = 1`. -/
lemma consecValueChain_unit_top_peel {g : ℕ → ℕ} {M_0 v : ℕ} {S : Finset ℕ}
    (h_rec : IsVanEckFrom g M_0) (hv : 2 ≤ v) (hC : IsConsecValueChain g v S)
    (hM : ∀ m ∈ S, M_0 + 1 ≤ m) (hne2 : S.Nonempty) (hc2 : 2 ≤ S.card)
    (hp2 : g (S.max' hne2 + 1) = 1) :
    ∃ T : Finset ℕ, IsConsecValueChain g v T ∧ (∀ m ∈ T, M_0 + 1 ≤ m) ∧ T.card = S.card - 3 ∧
      (S.filter (fun m => g (m + 1) = 1)).card =
        (T.filter (fun m => g (m + 1) = 1)).card + 1 := by {
  let S1 := S.erase (S.max' hne2)
  have hs1 := consecValueChain_erase_max hC hne2
  have hc1 : S1.card = S.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem S hne2)
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by { omega })
  let S0 := S1.erase (S1.max' hne1)
  have hs0 := consecValueChain_erase_max hs1.1 hne1
  have hc0 : S0.card = S.card - 2 :=
    (Finset.card_erase_of_mem (Finset.max'_mem S1 hne1)).trans (by { omega })
  have hiso := consecValueChain_stutter_isolated h_rec hv hC
    (Finset.erase_subset _ S (Finset.max'_mem S1 hne1)) (Finset.max'_mem S hne2)
    (hs1.2 hne1).1 (Nat.le_of_succ_le (hM _ (Finset.max'_mem S hne2))) (hs1.2 hne1).2 hp2
  have hp_s2 : (S1.filter (fun m => g (m + 1) = 1)).card + 1 =
      (S.filter (fun m => g (m + 1) = 1)).card := by {
    rw [Finset.filter_erase]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.max'_mem S hne2, hp2⟩)
  }
  have hp_s1 : (S0.filter (fun m => g (m + 1) = 1)).card =
      (S1.filter (fun m => g (m + 1) = 1)).card := by {
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem
      (fun h : S1.max' hne1 ∈ _ => hiso.2.2.1 (Finset.mem_filter.mp h).2)]
  }
  by_cases hne0 : S0.Nonempty
  · have hs' := consecValueChain_erase_max hs0.1 hne0
    have hm0_S := Finset.erase_subset _ S (Finset.erase_subset _ S1 (Finset.max'_mem S0 hne0))
    have hadj01 : ∀ x ∈ S, ¬ (S0.max' hne0 < x ∧ x < S1.max' hne1) := fun x hx hbet =>
      (hs0.2 hne0).2 x (Finset.mem_erase.mpr ⟨ne_of_lt (hbet.2.trans (hs1.2 hne1).1), hx⟩) hbet
    have hiso0 := hiso.2.2.2 _ hm0_S (hM _ hm0_S) (hs0.2 hne0).1 hadj01
    have hp_s0 : ((S0.erase (S0.max' hne0)).filter (fun m => g (m + 1) = 1)).card =
        (S0.filter (fun m => g (m + 1) = 1)).card := by {
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem
        (fun h : S0.max' hne0 ∈ _ => hiso0.2 (Finset.mem_filter.mp h).2)]
    }
    have hc' : (S0.erase (S0.max' hne0)).card = S.card - 3 :=
      (Finset.card_erase_of_mem (Finset.max'_mem S0 hne0)).trans (by { omega })
    exact ⟨S0.erase (S0.max' hne0), hs'.1, fun m hm => hM m (Finset.erase_subset _ S
      (Finset.erase_subset _ S1 (Finset.erase_subset _ S0 hm))), hc', by { omega }⟩
  · have h0 : S0.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne0)
    have hle0 := Finset.card_filter_le S0 (fun m => g (m + 1) = 1)
    exact ⟨S0, hs0.1, fun m hm => hM m (Finset.erase_subset _ S (Finset.erase_subset _ S1 hm)),
      by { omega }, by { omega }⟩
}

/-- **Chain Unit-Link Multiplicity Bounds**: `3 * #1s ≤ |S| + 2` AND `2 * #1s ≤ |S| + 1`. -/
theorem consecValueChain_unit_links_card_le {g : ℕ → ℕ} {M_0 v : ℕ} {S : Finset ℕ}
    (h_rec : IsVanEckFrom g M_0) (hv : 2 ≤ v) (hC : IsConsecValueChain g v S)
    (hM : ∀ m ∈ S, M_0 + 1 ≤ m) :
    3 * (S.filter (fun m => g (m + 1) = 1)).card ≤ S.card + 2 ∧
      2 * (S.filter (fun m => g (m + 1) = 1)).card ≤ S.card + 1 := by {
  suffices h3 : 3 * (S.filter (fun m => g (m + 1) = 1)).card ≤ S.card + 2 by {
    exact ⟨h3, by { omega }⟩
  }
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk1 : k ≤ 1
    · have hle := Finset.card_filter_le S (fun m => g (m + 1) = 1)
      omega
    · have hne2 : S.Nonempty := Finset.card_pos.mp (by { omega })
      by_cases hp2 : g (S.max' hne2 + 1) = 1
      · rcases consecValueChain_unit_top_peel h_rec hv hC hM hne2 (by { omega }) hp2 with
          ⟨T, hCT, hMT, hcT, hpT⟩
        have h_ih := ih (k - 3) (by { omega }) hCT hMT (hcT.trans (by { omega }))
        omega
      · have hs1 := consecValueChain_erase_max hC hne2
        have hc1 : (S.erase (S.max' hne2)).card = k - 1 :=
          (Finset.card_erase_of_mem (Finset.max'_mem S hne2)).trans (by { omega })
        have hp_np : ((S.erase (S.max' hne2)).filter (fun m => g (m + 1) = 1)).card =
            (S.filter (fun m => g (m + 1) = 1)).card := by {
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem
            (fun h : S.max' hne2 ∈ _ => hp2 (Finset.mem_filter.mp h).2)]
        }
        have h_ih := ih (k - 1) (by { omega }) hs1.1
          (fun m hm => hM m (Finset.erase_subset _ S hm)) hc1
        omega
}

/-- Shifted simplex vertex bound for `≥ 3`-valued functions via `Road03`. -/
lemma finset_three_floor_sum_sq_le {α : Type*} (T : Finset α) (d : α → ℕ)
    (hne : T.Nonempty) (hd3 : ∀ x ∈ T, 3 ≤ d x) :
    3 * T.card ≤ ∑ x ∈ T, d x ∧
      ∑ x ∈ T, d x ^ 2 ≤ 9 * (T.card - 1) + (∑ x ∈ T, d x - 3 * (T.card - 1)) ^ 2 := by {
  let b : α → ℕ := fun x => d x - 2
  have hb1 : ∀ x ∈ T, 1 ≤ b x := fun x hx => Nat.le_sub_of_add_le (hd3 x hx)
  have h_sim := finset_sum_sq_le_simplex_vertex T b hne hb1
  have h_sum_d : ∑ x ∈ T, b x + 2 * T.card = ∑ x ∈ T, d x := by {
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (Nat.le_of_succ_le (hd3 x hx)))
  }
  have h_sq_d : ∑ x ∈ T, d x ^ 2 = ∑ x ∈ T, b x ^ 2 + 4 * ∑ x ∈ T, b x + 4 * T.card := by {
    rw [Finset.mul_sum, mul_comm 4 T.card, ← smul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Nat.sub_add_cancel (Nat.le_of_succ_le (hd3 x hx))).symm]
    ring
  }
  have hb_lo : T.card ≤ ∑ x ∈ T, b x :=
    (by { simp } : T.card = ∑ _x ∈ T, 1).trans_le (Finset.sum_le_sum hb1)
  have hTc_pos : 1 ≤ T.card := Finset.card_pos.mpr hne
  refine ⟨by { omega }, ?_⟩
  let k := T.card - 1
  let v := ∑ x ∈ T, b x - k
  have hT_k : T.card = k + 1 := by { omega }
  have hb_kv : ∑ x ∈ T, b x = k + v := by { omega }
  have hd_sh : ∑ x ∈ T, d x - 3 * k = v + 2 := by { omega }
  change ∑ x ∈ T, d x ^ 2 ≤ 9 * k + (∑ x ∈ T, d x - 3 * k) ^ 2
  change ∑ x ∈ T, b x ^ 2 ≤ k + v ^ 2 at h_sim
  rw [h_sq_d, hd_sh, hT_k, hb_kv]
  nlinarith
}

/-- **Exact `2`-Free Simplex Step & Deficit Identity** (`u_0 ≤ u_1 < r`). -/
lemma two_free_simplex_mono_eq {r u_0 u_1 D : ℕ} (hu : u_0 ≤ u_1) (hlt : u_1 < r)
    (hD : u_0 + 3 * (r - u_0) ≤ D) :
    (u_0 + 9 * (r - 1 - u_0) + (D - (u_0 + 3 * (r - 1 - u_0))) ^ 2) +
        4 * (u_1 - u_0) * (D + u_0 + u_1 + 1 - 3 * r) =
      u_1 + 9 * (r - 1 - u_1) + (D - (u_1 + 3 * (r - 1 - u_1))) ^ 2 := by {
  let d_u := u_1 - u_0
  let k_1 := r - 1 - u_1
  let e_0 := D - (u_0 + 3 * (r - u_0))
  have h1 : u_1 = u_0 + d_u := by { omega }
  have h2 : r - 1 - u_0 = k_1 + d_u := by { omega }
  have h3 : D - (u_0 + 3 * (r - 1 - u_0)) = e_0 + 3 := by { omega }
  have h4 : D - (u_1 + 3 * k_1) = e_0 + 3 + 2 * d_u := by { omega }
  have h5 : D + u_0 + u_1 + 1 - 3 * r = e_0 + d_u + 1 := by { omega }
  change (u_0 + 9 * (r - 1 - u_0) + (D - (u_0 + 3 * (r - 1 - u_0))) ^ 2) +
      4 * d_u * (D + u_0 + u_1 + 1 - 3 * r) = u_1 + 9 * k_1 + (D - (u_1 + 3 * k_1)) ^ 2
  rw [h3, h2, h4, h5, h1]
  ring
}

/-- **Upgraded `2`-Free Simplex Vertex Upper Bound** with exact deficit below Road 03's cap. -/
theorem finset_sum_sq_le_two_free_simplex {α : Type*} (S : Finset α) (d : α → ℕ) (u : ℕ)
    (hu_lt : u < S.card) (hd : ∀ x ∈ S, d x = 1 ∨ 3 ≤ d x)
    (hu_cap : (S.filter (fun x => d x = 1)).card ≤ u) :
    u + 3 * (S.card - u) ≤ ∑ x ∈ S, d x ∧
      ∑ x ∈ S, d x ^ 2 ≤
        u + 9 * (S.card - 1 - u) + (∑ x ∈ S, d x - (u + 3 * (S.card - 1 - u))) ^ 2 ∧
      (u + 9 * (S.card - 1 - u) + (∑ x ∈ S, d x - (u + 3 * (S.card - 1 - u))) ^ 2) +
          4 * (S.card - 1 - u) * (∑ x ∈ S, d x + u - 2 * S.card) =
        (S.card - 1) + (∑ x ∈ S, d x - (S.card - 1)) ^ 2 := by {
  let U := S.filter (fun x => d x = 1)
  let T := S.filter (fun x => ¬ d x = 1)
  have h_part_c := Finset.card_filter_add_card_filter_not (s := S) (fun x => d x = 1)
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by {
    dsimp only [T]
    omega
  })
  have hd3 : ∀ x ∈ T, 3 ≤ d x := fun x hx =>
    (hd x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2
  have hU_sum : ∑ x ∈ U, d x = U.card :=
    (Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)).trans
      (by { rw [Finset.sum_const, smul_eq_mul, mul_one] })
  have hU_sq : ∑ x ∈ U, d x ^ 2 = U.card :=
    (Finset.sum_congr rfl (fun x hx => by { rw [(Finset.mem_filter.mp hx).2, one_pow] })).trans
      (by { rw [Finset.sum_const, smul_eq_mul, mul_one] })
  have h_sp1 := (Finset.sum_filter_add_sum_filter_not S (fun x => d x = 1) d).symm
  have h_sp2 :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => d x = 1) (fun x => d x ^ 2)).symm
  have hT_bd := finset_three_floor_sum_sq_le T d hT_ne hd3
  dsimp only [U, T] at *
  have hD_u0 : (S.filter (fun x => d x = 1)).card +
      3 * (S.card - (S.filter (fun x => d x = 1)).card) ≤ ∑ x ∈ S, d x := by { omega }
  have hD_u : u + 3 * (S.card - u) ≤ ∑ x ∈ S, d x := by { omega }
  have h_mono := two_free_simplex_mono_eq hu_cap hu_lt hD_u0
  have h_def := two_free_simplex_mono_eq (u_1 := S.card - 1) (by { omega }) (by { omega }) hD_u
  have h_r1 : S.card - 1 - (S.card - 1) = 0 := by { omega }
  have h_lin : ∑ x ∈ S, d x + u + (S.card - 1) + 1 - 3 * S.card =
      ∑ x ∈ S, d x + u - 2 * S.card := by { omega }
  rw [h_r1, mul_zero, add_zero, mul_zero, add_zero, h_lin] at h_def
  have hTs : ∑ x ∈ S.filter (fun x => ¬ d x = 1), d x -
      3 * ((S.filter (fun x => ¬ d x = 1)).card - 1) =
    ∑ x ∈ S, d x - ((S.filter (fun x => d x = 1)).card +
      3 * (S.card - 1 - (S.filter (fun x => d x = 1)).card)) := by { omega }
  rw [hTs] at hT_bd
  exact ⟨hD_u, by { omega }, h_def⟩
}

/-- **Upgraded `2`-Free Chain Variance Bound**: subtracts `4r(r - 1 - u)(D + u - 2r)`. -/
theorem finset_two_free_chain_variance_le {α : Type*} (S : Finset α) (d : α → ℕ) (u : ℕ)
    (hu_lt : u < S.card) (hd : ∀ x ∈ S, d x = 1 ∨ 3 ≤ d x)
    (hu_cap : (S.filter (fun x => d x = 1)).card ≤ u) :
    S.card * ∑ x ∈ S, d x ^ 2 +
        4 * S.card * (S.card - 1 - u) * (∑ x ∈ S, d x + u - 2 * S.card) ≤
      (∑ x ∈ S, d x) ^ 2 + (S.card - 1) * (∑ x ∈ S, d x - S.card) ^ 2 := by {
  have h_sim := finset_sum_sq_le_two_free_simplex S d u hu_lt hd hu_cap
  let r := S.card
  let D := ∑ x ∈ S, d x
  have hDr : r ≤ D := by {
    have hfl := h_sim.1
    dsimp only [r, D] at *
    omega
  }
  have h_pop : r * ((r - 1) + (D - (r - 1)) ^ 2) = D ^ 2 + (r - 1) * (D - r) ^ 2 := by {
    let k := r - 1
    let e := D - r
    have hk : r = k + 1 := by { omega }
    have hD1 : D - k = e + 1 := by { omega }
    have hD2 : D = k + 1 + e := by { omega }
    change r * (k + (D - k) ^ 2) = D ^ 2 + k * e ^ 2
    rw [hD1, hk, hD2]
    ring
  }
  have h_mul := Nat.mul_le_mul_left r h_sim.2.1
  have h_eq := congrArg (fun t => r * t) h_sim.2.2
  dsimp only [r, D] at *
  rw [mul_add, h_pop] at h_eq
  have h_assoc : S.card * (4 * (S.card - 1 - u) * (∑ x ∈ S, d x + u - 2 * S.card)) =
      4 * S.card * (S.card - 1 - u) * (∑ x ∈ S, d x + u - 2 * S.card) := by { ring }
  rw [h_assoc] at h_eq
  omega
}

/-- **Strict Simplex Upgrade for `2`-Free Consecutive-Occurrence Chains (`v ≥ 3`, `r ≥ 3`)**. -/
theorem consecValueChain_sum_sq_strict_upgrade {g : ℕ → ℕ} {M_0 v : ℕ} {S : Finset ℕ}
    (h_rec : IsVanEckFrom g M_0) (h_no2 : ∀ j > M_0, g j ≠ 2) (hv : 3 ≤ v)
    (hC : IsConsecValueChain g v S) (hM : ∀ m ∈ S, M_0 + 1 ≤ m) (hr3 : 3 ≤ S.card) :
    let r := S.card
    let u := (r + 2) / 3
    let D := ∑ m ∈ S, g (m + 1)
    (S.filter (fun m => g (m + 1) = 1)).card ≤ (r + 1) / 2 ∧
      (S.filter (fun m => g (m + 1) = 1)).card ≤ u ∧
      ∑ m ∈ S, g (m + 1) ^ 2 ≤ u + 9 * (r - 1 - u) + (D - (u + 3 * (r - 1 - u))) ^ 2 ∧
      ∑ m ∈ S, g (m + 1) ^ 2 + 8 ≤ (r - 1) + (D - (r - 1)) ^ 2 ∧
      r * ∑ m ∈ S, g (m + 1) ^ 2 + 4 * r * (r - 1 - u) * (D + u - 2 * r) ≤
        D ^ 2 + (r - 1) * (D - r) ^ 2 := by {
  have h_unit := consecValueChain_unit_links_card_le h_rec (by { omega }) hC hM
  have hd : ∀ m ∈ S, g (m + 1) = 1 ∨ 3 ≤ g (m + 1) := fun m hm => by {
    have hpos := (hC.1 m hm).2
    have hm_ge := hM m hm
    have hne2 := h_no2 (m + 1) (by { omega })
    omega
  }
  have hu_cap : (S.filter (fun m => g (m + 1) = 1)).card ≤ (S.card + 2) / 3 := by { omega }
  have h_sim := finset_sum_sq_le_two_free_simplex S (fun m => g (m + 1)) ((S.card + 2) / 3)
    (by { omega }) hd hu_cap
  have h_var := finset_two_free_chain_variance_le S (fun m => g (m + 1)) ((S.card + 2) / 3)
    (by { omega }) hd hu_cap
  dsimp only at h_sim h_var ⊢
  have hk3_ge1 : 1 ≤ S.card - 1 - (S.card + 2) / 3 := by { omega }
  have hDu_ge2 : 2 ≤ ∑ m ∈ S, g (m + 1) + (S.card + 2) / 3 - 2 * S.card := by { omega }
  have h_prod : 8 ≤ 4 * (S.card - 1 - (S.card + 2) / 3) *
      (∑ m ∈ S, g (m + 1) + (S.card + 2) / 3 - 2 * S.card) := by { nlinarith }
  exact ⟨by { omega }, hu_cap, h_sim.2.1, by { omega }, h_var⟩
}

/-- **Post-Anchor Windowed Value-Chain Second-Moment, Variance & Horizon Bound** (`v, |C| ≥ 3`). -/
theorem postAnchor_fromValueChain_sq_and_variance_le {g : ℕ → ℕ} {M_0 A N v : ℕ}
    (h : IsPostAnchorTwoFree g M_0 A) (hv : 3 ≤ v) (hr3 : 3 ≤ (fromValueChain g A N v).card) :
    let C := fromValueChain g A N v
    let r := C.card
    let u := (r + 2) / 3
    let D := ∑ m ∈ C, g (m + 1)
    IsConsecValueChain g v C ∧ D ≤ N ∧ ∑ m ∈ C, g (m + 1) ^ 2 < (r - 1) + (D - (r - 1)) ^ 2 ∧
      r * ∑ m ∈ C, g (m + 1) ^ 2 + 4 * r * (r - 1 - u) * (D + u - 2 * r) ≤
        D ^ 2 + (r - 1) * (D - r) ^ 2 := by {
  rcases h with ⟨_, hrec, hMA, hno2, _, _, _⟩
  dsimp only
  have hC : IsConsecValueChain g v (fromValueChain g A N v) := by {
    refine ⟨fun m hm => ⟨(Finset.mem_filter.mp hm).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2⟩, ?_⟩
    intro m_1 hm_1 m_2 hm_2 k hk1 hk2 hgk
    have h1f := Finset.mem_filter.mp hm_1
    have h1i := Finset.mem_Ico.mp (Finset.mem_filter.mp h1f.1).1
    have h2i := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm_2).1).1
    have hk_pos := (isVanEckFrom_pos_iff_seen g M_0 k hrec (by { omega })).mpr
      ⟨m_1, hk1, h1f.2.trans hgk.symm⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hk_pos⟩, hgk⟩
  }
  have hM : ∀ m ∈ fromValueChain g A N v, M_0 + 1 ≤ m := fun m hm => by {
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    omega
  }
  have h_up := consecValueChain_sum_sq_strict_upgrade hrec hno2 hv hC hM hr3
  dsimp only at h_up
  have h_D_le := isVanEckFrom_value_chain_sum_le g M_0 v N (fromValueChain g A N v) hrec
    (fun m hm => by {
      have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      exact ⟨by { omega }, by { omega }, (hC.1 m hm).1, (hC.1 m hm).2⟩
    })
  exact ⟨hC, h_D_le, by { omega }, h_up.2.2.2.2⟩
}

end R03Sub07
