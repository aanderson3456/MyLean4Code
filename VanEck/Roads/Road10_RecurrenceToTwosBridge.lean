/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Road 10 — Periodic-Tail Rigidity & The Logical Implication Web Around `InfiniteTwos`:
1. Periodic-tail positivity, period bounds, and backward determinism for `IsVanEckFrom`.
2. Upgraded Mirsky–Newman theorem (`Xmax ≥ 2`, allowing `2 ∈ S`) and uniform-gap rigidity.
3. Exact periodic fiber-sum law (`∑ c_i = |S| * P`), `|S| ≤ 2` and `|S| = P` elimination,
   and finite cyclic verification of `[D3]` for small periods.
4. Zero-free post-cut windows: prefix confinement, finite horizon upper bounds via clamped-age
   pigeonhole, and sublinear-zero density bridges.
5. Logical implication lattice around `InfiniteTwos`: `NoDeadIndices ↔ AllSeenRecur`,
   `TailSurjective`, static surjectivity independence, record zero-gap bridges, and
   sliding-window non-injectivity characterizations of `{1, 2}` and `[1, K]`.
-/
import InfiniteTwos
import CollisionLemma
import ReturnForestFrom
import MirskyNewman

/-!
## Section 1. Periodic-Tail Positivity, Bounds & Backward Determinism (`IsVanEckFrom`)
-/

/-- Iterating a period `P` shift `m` times from `k`. -/
lemma isVanEckFrom_periodic_shift_mul (f : ℕ → ℕ) (k P : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (m t : ℕ) :
    f (k + t) = f (k + m * P + t) := by {
  induction m generalizing t with
  | zero =>
    have hz : k + 0 * P + t = k + t := by { omega }
    rw [hz]
  | succ m ih =>
    have hstep := ih (P + t)
    have ha1 : k + (P + t) = k + P + t := by { omega }
    have ha2 : k + m * P + (P + t) = k + (m + 1) * P + t := by { ring }
    rw [ha1, ha2] at hstep
    exact (h_per t).trans hstep
}

/-- Every term in a `P`-periodic tail (`M_0 ≤ k`, `1 ≤ P`) of `IsVanEckFrom f M_0` is strictly
positive and bounded above by the period `P` (`1 ≤ f (k + t) ≤ P`). -/
theorem isVanEckFrom_periodic_pos_and_le (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (t : ℕ) :
    1 ≤ f (k + t) ∧ f (k + t) ≤ P := by {
  have h2 := isVanEckFrom_periodic_shift_mul f k P h_per 2 t
  let m := k + 2 * P + t - 1
  have hm_succ : m + 1 = k + 2 * P + t := by { omega }
  have hm_prev : f (k + (P + t - 1)) = f m := by {
    have hp := h_per (P + t - 1)
    have ha : k + P + (P + t - 1) = m := by { omega }
    rw [ha] at hp
    exact hp
  }
  have hm_ge : M_0 ≤ m := by { omega }
  have h_pos : 0 < f (m + 1) := (isVanEckFrom_pos_iff_seen f M_0 m h_rec hm_ge).mpr
    ⟨k + (P + t - 1), by { omega }, hm_prev⟩
  have hlink := isVanEckFrom_pos_link f M_0 m h_rec hm_ge h_pos
  have h_le : f (m + 1) ≤ P := by {
    by_contra hgt
    exact hlink.2.2 (k + (P + t - 1)) (by { omega }) (by { omega }) hm_prev
  }
  rw [hm_succ] at h_pos h_le
  rw [h2]
  exact ⟨h_pos, h_le⟩
}

/-- In any finite local period `g (n_1 + u) = g (n_2 + u)` (`u ≤ K`, `M_0 ≤ n_1 < n_2`),
every repeated index `n_2 + u` (`1 ≤ u ≤ K`) is positive and bounded by `n_2 - n_1`. -/
lemma isVanEckFrom_local_period_pos_and_le (g : ℕ → ℕ) (M_0 n_1 n_2 K u : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn1 : M_0 ≤ n_1) (hlt : n_1 < n_2)
    (h_per : ∀ j ≤ K, g (n_1 + j) = g (n_2 + j)) (hu1 : 1 ≤ u) (huK : u ≤ K) :
    1 ≤ g (n_2 + u) ∧ g (n_2 + u) ≤ n_2 - n_1 := by {
  let m := n_2 + (u - 1)
  have hm_succ : m + 1 = n_2 + u := by { omega }
  have hm_prev : g (n_1 + (u - 1)) = g m := h_per (u - 1) (by { omega })
  have hm_ge : M_0 ≤ m := by { omega }
  have h_pos : 0 < g (m + 1) := (isVanEckFrom_pos_iff_seen g M_0 m h_rec hm_ge).mpr
    ⟨n_1 + (u - 1), by { omega }, hm_prev⟩
  have hlink := isVanEckFrom_pos_link g M_0 m h_rec hm_ge h_pos
  have h_le : g (m + 1) ≤ n_2 - n_1 := by {
    by_contra hgt
    exact hlink.2.2 (n_1 + (u - 1)) (by { omega }) (by { omega }) hm_prev
  }
  rw [hm_succ] at h_pos h_le
  exact ⟨h_pos, h_le⟩
}

/-- Distinct offsets in a local period of `IsVanEckFrom g M_0` have distinct mod-`P` pointers. -/
lemma isVanEckFrom_local_period_disp_ne_of_lt (g : ℕ → ℕ) (M_0 n_1 n_2 K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn1 : M_0 ≤ n_1) (hlt : n_1 < n_2)
    (hK : n_2 - n_1 ≤ K) (h_per : ∀ j ≤ K, g (n_1 + j) = g (n_2 + j))
    (k_1 k_2 : Fin (n_2 - n_1)) (hk_lt : k_1.val < k_2.val) :
    (k_1.val + (n_2 - n_1) - g (n_2 + k_1.val + 1)) % (n_2 - n_1) ≠
      (k_2.val + (n_2 - n_1) - g (n_2 + k_2.val + 1)) % (n_2 - n_1) := by {
  intro hmod
  let P := n_2 - n_1
  have hk1 := k_1.isLt
  have hk2 := k_2.isLt
  have hb1 := isVanEckFrom_local_period_pos_and_le g M_0 n_1 n_2 K (k_1.val + 1)
    h_rec hn1 hlt h_per (by { omega }) (by { omega })
  have hb2 := isVanEckFrom_local_period_pos_and_le g M_0 n_1 n_2 K (k_2.val + 1)
    h_rec hn1 hlt h_per (by { omega }) (by { omega })
  have ha1 : n_2 + (k_1.val + 1) = n_2 + k_1.val + 1 := by { omega }
  have ha2 : n_2 + (k_2.val + 1) = n_2 + k_2.val + 1 := by { omega }
  rw [ha1] at hb1
  rw [ha2] at hb2
  rcases mod_eq_cases (k_1.val + P - g (n_2 + k_1.val + 1))
      (k_2.val + P - g (n_2 + k_2.val + 1)) P (by { omega }) (by { omega }) hmod with
    heq | hadd1 | hadd2
  · have hinj := isVanEckFrom_backPtr_inj g M_0 (n_2 + k_1.val) (n_2 + k_2.val) h_rec
      (by { omega }) (by { omega }) hb1.1 hb2.1 (by { omega })
    omega
  · have hp2 : g (n_1 + k_2.val + 1) = g (n_2 + k_2.val + 1) := by {
      have hp := h_per (k_2.val + 1) (by { omega })
      have hb_idx1 : n_1 + (k_2.val + 1) = n_1 + k_2.val + 1 := by { omega }
      rw [hb_idx1, ha2] at hp
      exact hp
    }
    have hle1 : g (n_1 + k_2.val + 1) ≤ n_1 + k_2.val :=
      isVanEckFrom_succ_le g M_0 (n_1 + k_2.val) h_rec (by { omega })
    have hinj := isVanEckFrom_backPtr_inj g M_0 (n_1 + k_2.val) (n_2 + k_1.val) h_rec
      (by { omega }) (by { omega }) (hp2.symm ▸ hb2.1) hb1.1 (by { omega })
    omega
  · omega
}

/-- Bijectivity of the mod-`P` back-pointer map across any local period of `IsVanEckFrom`. -/
lemma isVanEckFrom_local_period_disp_bijective (g : ℕ → ℕ) (M_0 n_1 n_2 K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn1 : M_0 ≤ n_1) (hlt : n_1 < n_2)
    (hK : n_2 - n_1 ≤ K) (h_per : ∀ j ≤ K, g (n_1 + j) = g (n_2 + j)) :
    Function.Bijective (fun k : Fin (n_2 - n_1) =>
      (⟨(k.val + (n_2 - n_1) - g (n_2 + k.val + 1)) % (n_2 - n_1),
        Nat.mod_lt _ (by { omega })⟩ : Fin (n_2 - n_1))) := by {
  refine Finite.injective_iff_bijective.mp ?_
  intro k_1 k_2 heq
  have hmod := congrArg Fin.val heq
  rcases lt_trichotomy k_1.val k_2.val with hlt_k | hval_eq | hgt_k
  · exact False.elim (isVanEckFrom_local_period_disp_ne_of_lt g M_0 n_1 n_2 K
      h_rec hn1 hlt hK h_per k_1 k_2 hlt_k hmod)
  · exact Fin.ext hval_eq
  · exact False.elim (isVanEckFrom_local_period_disp_ne_of_lt g M_0 n_1 n_2 K
      h_rec hn1 hlt hK h_per k_2 k_1 hgt_k hmod.symm)
}

/-- Backward determinism step for `IsVanEckFrom`: if `M_0 < n_1 < n_2` and `g` agrees at distance
`P = n_2 - n_1` across `[0, P]`, then `g (n_1 - 1) = g (n_2 - 1)`. -/
theorem isVanEckFrom_local_period_step_backward (g : ℕ → ℕ) (M_0 n_1 n_2 K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn1 : M_0 < n_1) (hlt : n_1 < n_2)
    (hK : n_2 - n_1 ≤ K) (h_per : ∀ j ≤ K, g (n_1 + j) = g (n_2 + j)) :
    g (n_1 - 1) = g (n_2 - 1) := by {
  let P := n_2 - n_1
  have hP : 1 ≤ P := by { omega }
  have hbij := isVanEckFrom_local_period_disp_bijective g M_0 n_1 n_2 K
    h_rec (by { omega }) hlt hK h_per
  rcases hbij.2 ⟨P - 1, by { omega }⟩ with ⟨k, hk_eq⟩
  have hk_mod : (k.val + P - g (n_2 + k.val + 1)) % P = P - 1 := congrArg Fin.val hk_eq
  have hk_lt := k.isLt
  have hb := isVanEckFrom_local_period_pos_and_le g M_0 n_1 n_2 K (k.val + 1)
    h_rec (by { omega }) hlt h_per (by { omega }) (by { omega })
  have ha2 : n_2 + (k.val + 1) = n_2 + k.val + 1 := by { omega }
  rw [ha2] at hb
  have hnum_eq : k.val + P - g (n_2 + k.val + 1) = P - 1 :=
    mod_eq_pred_of_le_two_mul_sub_two _ P hP (by { omega }) hk_mod
  have hd2 : g (n_2 + k.val + 1) = k.val + 1 := by { omega }
  have hd1 : g (n_1 + k.val + 1) = k.val + 1 := by {
    have hp := h_per (k.val + 1) (by { omega })
    have ha1 : n_1 + (k.val + 1) = n_1 + k.val + 1 := by { omega }
    rw [ha1, ha2] at hp
    exact hp.trans hd2
  }
  have hl1 := (isVanEckFrom_pos_link g M_0 (n_1 + k.val) h_rec (by { omega }) (by { omega })).2.1
  have hl2 := (isVanEckFrom_pos_link g M_0 (n_2 + k.val) h_rec (by { omega }) (by { omega })).2.1
  have hs1 : n_1 + k.val - g (n_1 + k.val + 1) = n_1 - 1 := by { omega }
  have hs2 : n_2 + k.val - g (n_2 + k.val + 1) = n_2 - 1 := by { omega }
  rw [hs1] at hl1
  rw [hs2] at hl2
  exact hl1.trans ((h_per k.val (by { omega })).trans hl2.symm)
}

/-- Any local period of length `K ≥ n_2 - n_1` in `IsVanEckFrom g M_0` at `n_1 ≥ z_0 - 1`
is impossible whenever `g z_0 = 0` at some post-cut index `M_0 < z_0 ≤ n_1 + 1`. -/
theorem isVanEckFrom_local_period_impossible_of_zero (g : ℕ → ℕ) (M_0 z_0 d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz_gt : M_0 < z_0) (hz0 : g z_0 = 0) :
    ∀ n_2 K, z_0 - 1 + d < n_2 → n_2 - (z_0 - 1 + d) ≤ K → 1 ≤ K →
      (∀ j ≤ K, g (z_0 - 1 + d + j) = g (n_2 + j)) → False := by {
  induction d with
  | zero =>
    intro n_2 K hlt _hK hK1 h_per
    have hb := isVanEckFrom_local_period_pos_and_le g M_0 (z_0 - 1) n_2 K 1
      h_rec (by { omega }) (by { omega })
      (fun j hj => by {
        have hp := h_per j hj
        have ha : z_0 - 1 + 0 + j = z_0 - 1 + j := by { omega }
        rw [ha] at hp
        exact hp
      }) (le_refl 1) hK1
    have hp1 := h_per 1 hK1
    have hz_eq : z_0 - 1 + 0 + 1 = z_0 := by { omega }
    rw [hz_eq, hz0] at hp1
    omega
  | succ d ih =>
    intro n_2 K hlt hK _hK1 h_per
    have hprev := isVanEckFrom_local_period_step_backward g M_0 (z_0 - 1 + (d + 1)) n_2 K
      h_rec (by { omega }) hlt hK h_per
    refine ih (n_2 - 1) (K + 1) (by { omega }) (by { omega }) (by { omega }) (fun j hj => ?_)
    cases j with
    | zero =>
      have ha1 : z_0 - 1 + d + 0 = z_0 - 1 + (d + 1) - 1 := by { omega }
      have ha2 : n_2 - 1 + 0 = n_2 - 1 := by { omega }
      rw [ha1, ha2]
      exact hprev
    | succ u =>
      have hp := h_per u (by { omega })
      have ha1 : z_0 - 1 + d + (u + 1) = z_0 - 1 + (d + 1) + u := by { omega }
      have ha2 : n_2 - 1 + (u + 1) = n_2 + u := by { omega }
      rw [ha1, ha2]
      exact hp
}

/-- Infinite periodic tails of `IsVanEckFrom f M_0` propagate backward down to `M_0`. -/
theorem isVanEckFrom_periodic_backward_to_cut (f : ℕ → ℕ) (M_0 d P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hP : 1 ≤ P)
    (h_per : ∀ t, f (M_0 + d + t) = f (M_0 + d + P + t)) :
    ∀ t, f (M_0 + t) = f (M_0 + P + t) := by {
  induction d with
  | zero =>
    intro t
    have hp := h_per t
    have ha1 : M_0 + 0 + t = M_0 + t := by { omega }
    have ha2 : M_0 + 0 + P + t = M_0 + P + t := by { omega }
    rw [ha1, ha2] at hp
    exact hp
  | succ d ih =>
    refine ih (fun t => ?_)
    cases t with
    | zero =>
      have hprev := isVanEckFrom_local_period_step_backward f M_0
        (M_0 + (d + 1)) (M_0 + (d + 1) + P) P h_rec (by { omega }) (by { omega })
        (by { omega }) (fun j _ => h_per j)
      have ha1 : M_0 + d + 0 = M_0 + (d + 1) - 1 := by { omega }
      have ha2 : M_0 + d + P + 0 = M_0 + (d + 1) + P - 1 := by { omega }
      rw [ha1, ha2]
      exact hprev
    | succ u =>
      have hp := h_per u
      have ha1 : M_0 + d + (u + 1) = M_0 + (d + 1) + u := by { omega }
      have ha2 : M_0 + d + P + (u + 1) = M_0 + (d + 1) + P + u := by { omega }
      rw [ha1, ha2]
      exact hp
}

/-- No `IsVanEckFrom f M_0` sequence containing a zero at or after `M_0` can ever enter a
periodic tail of any period `P ≥ 1`. -/
theorem isVanEckFrom_no_periodic_tail_of_post_cut_zero (f : ℕ → ℕ) (M_0 z k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hz : M_0 ≤ z) (hz0 : f z = 0)
    (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) : False := by {
  have h_cut : ∀ t, f (M_0 + t) = f (M_0 + P + t) := by {
    have hk_eq : k = M_0 + (k - M_0) := by { omega }
    exact isVanEckFrom_periodic_backward_to_cut f M_0 (k - M_0) P h_rec hP (fun t => by {
      have hp := h_per t
      have ha1 : M_0 + (k - M_0) + t = k + t := by { omega }
      have ha2 : M_0 + (k - M_0) + P + t = k + P + t := by { omega }
      rw [ha1, ha2]
      exact hp
    })
  }
  have hb := isVanEckFrom_periodic_pos_and_le f M_0 M_0 P h_rec (le_refl M_0) hP h_cut (z - M_0)
  have hz_eq : M_0 + (z - M_0) = z := by { omega }
  rw [hz_eq, hz0] at hb
  omega
}

/-!
## Section 2. Upgraded Mirsky–Newman (`Xmax ≥ 2`) & Uniform-Gap Periodic Rigidity
-/

/-- Upgraded root-of-unity cancellation on `Fin P`: holds for all `Xmax ≥ 2` (not just `≥ 3`). -/
lemma total_sum_eq_zero_of_ge_two (P Xmax : ℕ) (z : ℂ) (hP : 0 < P)
    (hz : IsPrimitiveRoot z Xmax) (h_div : Xmax ∣ P) (hXmax : 2 ≤ Xmax) :
    ∑ k ∈ Finset.univ (α := Fin P), z ^ k.val = 0 := by {
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j) P]
  have hzP : z ^ P = 1 := by {
    rcases h_div with ⟨c, rfl⟩
    rw [pow_mul, hz.pow_eq_one, one_pow]
  }
  have hz_ne_one : z ≠ 1 := by {
    intro h1
    have hdvd := hz.dvd_of_pow_eq_one 1 (by { rw [h1, pow_one] })
    have hle : Xmax ≤ 1 := Nat.le_of_dvd (by { decide }) hdvd
    omega
  }
  exact geom_sum_zero_of_pow_eq_one z P hzP hz_ne_one
}

lemma mirsky_newman_max_term_ne_zero (P Xmax start : ℕ) (ζ : ℂ) (hP : 0 < P)
    (hXmax : 2 ≤ Xmax) (h_div_max : Xmax ∣ P) (hz : IsPrimitiveRoot ζ Xmax) :
    ((P / Xmax : ℕ) : ℂ) * ζ ^ start ≠ 0 := by {
  have h_fac1 : ((P / Xmax : ℕ) : ℂ) ≠ 0 := by {
    intro h0
    have hdiv0 : P / Xmax = 0 := Nat.cast_eq_zero.mp h0
    have hp := Nat.div_mul_cancel h_div_max
    rw [hdiv0, zero_mul] at hp
    omega
  }
  have h_z_ne : ζ ≠ 0 := by {
    intro hz0
    have hp0 : ζ ^ Xmax = 0 := by {
      rw [hz0]
      exact zero_pow (by { omega })
    }
    rw [hz.pow_eq_one] at hp0
    exact one_ne_zero hp0
  }
  exact mul_ne_zero h_fac1 (pow_ne_zero start h_z_ne)
}

open Classical in
/-- **Full Mirsky–Newman Theorem for Distinct Moduli**: no finite cyclic group `Fin P` (`P > 0`)
can be partitioned into single arithmetic progressions with pairwise distinct moduli `S`
(`∀ X ∈ S, 1 ≤ X ∧ X ∣ P`) if `S` contains any modulus `X ≥ 2` (even allowing `2 ∈ S`). -/
theorem mirsky_newman_distinct_moduli_ge_two (P : ℕ) (hP : 0 < P) (S : Finset ℕ)
    (h_pos : ∀ X ∈ S, 1 ≤ X)
    (h_has_ge_two : ∃ X ∈ S, 2 ≤ X)
    (h_div : ∀ X ∈ S, X ∣ P)
    (cover : ℕ → Finset (Fin P))
    (h_partition : ∀ k : Fin P, ∃! X, X ∈ S ∧ k ∈ cover X)
    (h_ap : ∀ X ∈ S, ∃ start : Fin P,
      cover X = Finset.filter (fun k : Fin P => ∃ i : ℕ, k.val = (start.val + i * X) % P)
        Finset.univ) :
    False := by {
  rcases h_has_ge_two with ⟨X_0, hX0_in, hX0_ge⟩
  have hS_ne : S.Nonempty := ⟨X_0, hX0_in⟩
  let Xmax := S.max' hS_ne
  have hXmax_in : Xmax ∈ S := Finset.max'_mem S hS_ne
  have hXmax_ge : 2 ≤ Xmax := le_trans hX0_ge (Finset.le_max' S X_0 hX0_in)
  have h_div_max : Xmax ∣ P := h_div Xmax hXmax_in
  let ζ := Complex.exp (2 * Real.pi * Complex.I / Xmax)
  have hz : IsPrimitiveRoot ζ Xmax := root_of_unity_exists Xmax (by { omega })
  have hzP : ζ ^ P = 1 := by {
    rcases h_div_max with ⟨c, rfl⟩
    rw [pow_mul, hz.pow_eq_one, one_pow]
  }
  have h_sum_cov := total_sum_eq_sum_cover P S cover ζ h_partition
  rw [total_sum_eq_zero_of_ge_two P Xmax ζ hP hz h_div_max hXmax_ge] at h_sum_cov
  let st (X : ℕ) : ℕ := if h : X ∈ S then (Classical.choose (h_ap X h)).val else 0
  have h_eval : ∑ X ∈ S, ∑ k ∈ cover X, ζ ^ k.val = ∑ X ∈ S, evalAP X (st X) P ζ :=
    Finset.sum_congr rfl (fun X hX => by {
      have h_sv : st X = (Classical.choose (h_ap X hX)).val := dif_pos hX
      rw [h_sv]
      exact sum_cover_eq_evalAP P X (Classical.choose (h_ap X hX)) ζ hzP (cover X)
        (Classical.choose_spec (h_ap X hX)) (h_div X hX)
    })
  rw [h_eval, ← Finset.add_sum_erase S (fun X => evalAP X (st X) P ζ) hXmax_in] at h_sum_cov
  have h_rest : ∑ X ∈ S.erase Xmax, evalAP X (st X) P ζ = 0 :=
    Finset.sum_eq_zero (fun X hXe => by {
      have hXin := Finset.mem_of_mem_erase hXe
      have hXne := Finset.ne_of_mem_erase hXe
      have hXle := Finset.le_max' S X hXin
      exact evalAP_of_lt X P Xmax (st X) ζ hz (by { omega }) (h_div X hXin) h_div_max (h_pos X hXin)
    })
  rw [h_rest, add_zero, evalAP_of_eq Xmax P (st Xmax) ζ hz (by { omega }) h_div_max] at h_sum_cov
  exact mirsky_newman_max_term_ne_zero P Xmax (st Xmax) ζ hP hXmax_ge h_div_max hz h_sum_cov.symm
}

open Classical in
lemma forward_ap_filter_card_le (P X L : ℕ) (hP : 0 < P) (hL_pos : 0 < L) (hLX : L * X = P)
    (k0 : Fin P) :
    (Finset.filter (fun k : Fin P => ∃ i : ℕ, k.val = (k0.val + i * X) % P)
      Finset.univ).card ≤ L := by {
  have h_flt_sub : Finset.filter (fun k : Fin P => ∃ i : ℕ, k.val = (k0.val + i * X) % P)
      Finset.univ ⊆ Finset.image (fun r : Fin L =>
        (⟨(k0.val + r.val * X) % P, Nat.mod_lt _ hP⟩ : Fin P)) Finset.univ := by {
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨i, hi⟩
    refine Finset.mem_image.mpr ⟨⟨i % L, Nat.mod_lt i hL_pos⟩, Finset.mem_univ _, ?_⟩
    apply Fin.eq_of_val_eq
    dsimp only
    have h_mod : ((i % L) * X) % P = (i * X) % P := by {
      rw [← hLX, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
    }
    rw [hi, Nat.add_mod, h_mod, ← Nat.add_mod]
  }
  have h1 := Finset.card_le_card h_flt_sub
  have h2 := Finset.card_image_le (f := fun r : Fin L =>
    (⟨(k0.val + r.val * X) % P, Nat.mod_lt _ hP⟩ : Fin P)) (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact le_trans h1 h2
}

open Classical in
/-- Helper converting the backward `-X` cyclic orbit of size `P / X` into the forward `+X`
arithmetic progression filter on `Fin P`. -/
lemma backward_orbit_eq_forward_ap_filter (P X : ℕ) (hP : 0 < P) (hX : 0 < X) (h_div : X ∣ P)
    (k0 : Fin P) :
    let L := P / Nat.gcd P X
    Finset.image (fun n : Fin L =>
      (⟨(k0.val + P - (n.val * X) % P) % P, Nat.mod_lt _ hP⟩ : Fin P)) Finset.univ =
      Finset.filter (fun k : Fin P => ∃ i : ℕ, k.val = (k0.val + i * X) % P) Finset.univ := by {
  intro L
  have hL_eq : L = P / X := congrArg (P / ·) (Nat.gcd_eq_right h_div)
  have hLX : L * X = P := by {
    rw [hL_eq]
    exact Nat.div_mul_cancel h_div
  }
  have hL_pos : 0 < L := by {
    rw [hL_eq]
    exact Nat.div_pos (Nat.le_of_dvd hP h_div) hX
  }
  let orb := Finset.image (fun n : Fin L =>
    (⟨(k0.val + P - (n.val * X) % P) % P, Nat.mod_lt _ hP⟩ : Fin P)) Finset.univ
  let flt := Finset.filter (fun k : Fin P => ∃ i : ℕ, k.val = (k0.val + i * X) % P) Finset.univ
  have h_sub : orb ⊆ flt := by {
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L - n.val, ?_⟩
    have hn_lt : n.val * X < P := hLX ▸ Nat.mul_lt_mul_of_pos_right n.isLt hX
    have h_sub_X : (L - n.val) * X = P - n.val * X := by { rw [Nat.sub_mul, hLX] }
    dsimp only
    rw [Nat.mod_eq_of_lt hn_lt, h_sub_X]
    congr 1
    omega
  }
  have h_orb_card : orb.card = L := by {
    haveI : NeZero P := ⟨by { omega }⟩
    have hinj : Function.Injective (fun n : Fin L =>
        (⟨(k0.val + P - (n.val * X) % P) % P, Nat.mod_lt _ hP⟩ : Fin P)) :=
      fun n1 n2 heq => Fin.eq_of_val_eq (orbit_inj P k0.val X n1.val n2.val n1.isLt n2.isLt
        (congrArg Fin.val heq))
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  }
  exact Finset.eq_of_subset_of_card_le h_sub
    (h_orb_card.symm ▸ forward_ap_filter_card_le P X L hP hL_pos hLX k0)
}

open Classical in
/-- **Upgraded Combinatorial Squeeze (No `2`-Free Hypothesis Needed!)**:
Any cyclic exact-cover system `v` on `Fin P` (`P ≥ 4`) satisfying `h_recent` and `h_no_intermediate`
must have `v (k.val + 1) = 1` for EVERY `k : Fin P` — even if `2` is allowed! -/
theorem combinatorial_squeeze_all_moduli (P : ℕ) (hP : 4 ≤ P)
    (v : ℕ → ℕ) (disp : Fin P → Fin P)
    (hv1 : ∀ k : Fin P, 1 ≤ v (k.val + 1)) (hvP : ∀ k : Fin P, v (k.val + 1) ≤ P)
    (h_not_const_one : ∃ k : Fin P, v (k.val + 1) ≠ 1)
    (hf : ∀ k : Fin P, (disp k).val = (k.val + P - v (k.val + 1)) % P)
    (hbij : Function.Bijective disp)
    (h_recent : ∀ k : Fin P, v ((disp k).val + 1) = v (k.val + 1))
    (h_no_intermediate : ∀ k : Fin P, ∀ i < v (k.val + 1), 0 < i →
      v ((k.val + P - i) % P + 1) ≠ v (k.val + 1)) :
    False := by {
  let S : Finset ℕ := Finset.univ.image (fun k : Fin P => v (k.val + 1))
  let cover : ℕ → Finset (Fin P) := fun X => Finset.univ.filter (fun k => v (k.val + 1) = X)
  have h_pos : ∀ X ∈ S, 1 ≤ X := fun X hX => by {
    rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
    exact hv1 k
  }
  have h_ge2 : ∃ X ∈ S, 2 ≤ X := by {
    rcases h_not_const_one with ⟨k, hk⟩
    have hk1 := hv1 k
    exact ⟨v (k.val + 1), Finset.mem_image_of_mem _ (Finset.mem_univ k), by { omega }⟩
  }
  have h_div : ∀ X ∈ S, X ∣ P := fun X hX => by {
    rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
    have hsum := vanEck_fiber_sum P hP v disp hf hbij h_recent (v (k.val + 1))
      (hv1 k) (hvP k) ⟨k, rfl⟩
      (fun k' hk' i hi hip => hk' ▸ h_no_intermediate k' i (hk'.symm ▸ hi) hip)
    refine ⟨(cover (v (k.val + 1))).card, ?_⟩
    change P = v (k.val + 1) * (Finset.univ.filter (fun u : Fin P =>
      v (u.val + 1) = v (k.val + 1))).card
    linarith
  }
  have h_part : ∀ k : Fin P, ∃! X, X ∈ S ∧ k ∈ cover X := fun k =>
    ⟨v (k.val + 1), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k),
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩,
      fun _ hY => (Finset.mem_filter.mp hY.2).2.symm⟩
  have h_ap : ∀ X ∈ S, ∃ start : Fin P,
      cover X = Finset.filter (fun k : Fin P => ∃ i : ℕ, k.val = (start.val + i * X) % P)
        Finset.univ := fun X hX => by {
    rcases Finset.mem_image.mp hX with ⟨k, _, hk_eq⟩
    have hin : ∃ u : Fin P, v (u.val + 1) = X := ⟨k, hk_eq⟩
    refine ⟨Classical.choose hin, (vanEck_fiber_is_ap P hP v disp hf hbij h_recent X
      (hk_eq ▸ hv1 k) (hk_eq ▸ hvP k) hin
      (fun k' hk' i hi hip => hk' ▸ h_no_intermediate k' i (hk'.symm ▸ hi) hip)).trans ?_⟩
    exact backward_orbit_eq_forward_ap_filter P X (by { omega }) (hk_eq ▸ hv1 k) (h_div X hX)
      (Classical.choose hin)
  }
  exact mirsky_newman_distinct_moduli_ge_two P (by { omega }) S h_pos h_ge2 h_div cover h_part h_ap
}

/-!
## Section 3. Exact Periodic Sum Law & Unconditional Elimination of Small Value Sets / Periods
-/

/-- No zeros occur in the second period window `[k + P, k + 2 * P)` of a `P`-periodic tail. -/
lemma isVanEckFrom_periodic_zeroIdx_empty (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    fromZeroIdx f (k + P) (k + 2 * P) = ∅ := by {
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun m hm => ?_)
  have hmf := Finset.mem_filter.mp hm
  have hmi := Finset.mem_Ico.mp hmf.1
  have hb := isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per (m + 1 - k)
  have hm_eq : k + (m + 1 - k) = m + 1 := by { omega }
  rw [hm_eq, hmf.2] at hb
  omega
}

/-- Across `[k + P, k + 2 * P)`, subtracting `P` maps `fromLastIdx` into `fromPreAnchorIdx`. -/
lemma isVanEckFrom_periodic_last_sub_mem_pre (f : ℕ → ℕ) (k P : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (p : ℕ) (hp : p ∈ fromLastIdx f (k + P) (k + 2 * P)) :
    p - P ∈ fromPreAnchorIdx f (k + P) (k + 2 * P) := by {
  have hpf := Finset.mem_filter.mp hp
  have hpi := Finset.mem_Ico.mp hpf.1
  have hfp_eq : f (p - P) = f p := by {
    have hp0 := h_per (p - k - P)
    have ha1 : k + (p - k - P) = p - P := by { omega }
    have ha2 : k + P + (p - k - P) = p := by { omega }
    rw [ha1, ha2] at hp0
    exact hp0
  }
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by { omega }), ?_, ⟨p, hpf.1, hfp_eq.symm⟩⟩
  intro q hq
  have hqi := Finset.mem_Ioo.mp hq
  have hq_per : f q = f (q + P) := by {
    have hp0 := h_per (q - k)
    have ha1 : k + (q - k) = q := by { omega }
    have ha2 : k + P + (q - k) = q + P := by { omega }
    rw [ha1, ha2] at hp0
    exact hp0
  }
  rw [hq_per, hfp_eq]
  exact hpf.2 (q + P) (Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩)
}

/-- Every pre-cut anchor of `[k + P, k + 2 * P)` lies in `[k, k + P)` and shifts by `+ P` into
`fromLastIdx`. -/
lemma isVanEckFrom_periodic_pre_add_mem_last (f : ℕ → ℕ) (k P : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (q : ℕ) (hq : q ∈ fromPreAnchorIdx f (k + P) (k + 2 * P)) :
    k ≤ q ∧ q + P ∈ fromLastIdx f (k + P) (k + 2 * P) := by {
  have hqf := Finset.mem_filter.mp hq
  have hqr := Finset.mem_range.mp hqf.1
  rcases hqf.2.2 with ⟨r, hr_mem, hr_eq⟩
  have hri := Finset.mem_Ico.mp hr_mem
  have hr_prev : f (r - P) = f q := by {
    have hp0 := h_per (r - k - P)
    have ha1 : k + (r - k - P) = r - P := by { omega }
    have ha2 : k + P + (r - k - P) = r := by { omega }
    rw [ha1, ha2] at hp0
    exact hp0.trans hr_eq
  }
  have hkq : k ≤ q := by {
    by_contra hlt
    exact hqf.2.1 (r - P) (Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩) hr_prev
  }
  have hqp_eq : f (q + P) = f q := by {
    have hp0 := h_per (q - k)
    have ha1 : k + (q - k) = q := by { omega }
    have ha2 : k + P + (q - k) = q + P := by { omega }
    rw [ha1, ha2] at hp0
    exact hp0.symm
  }
  refine ⟨hkq, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, ?_⟩⟩
  intro u hu
  have hui := Finset.mem_Ioo.mp hu
  have hu_prev : f (u - P) = f u := by {
    have hp0 := h_per (u - k - P)
    have ha1 : k + (u - k - P) = u - P := by { omega }
    have ha2 : k + P + (u - k - P) = u := by { omega }
    rw [ha1, ha2] at hp0
    exact hp0
  }
  rw [← hu_prev, hqp_eq]
  exact hqf.2.1 (u - P) (Finset.mem_Ioo.mpr ⟨by { omega }, by { omega }⟩)
}

/-- Reindexing `∑ m ∈ Ico (k + P) (k + 2 * P), f (m + 1)` to `∑ i ∈ range P, f (k + i)`. -/
lemma periodic_ico_sum_succ_eq_range (f : ℕ → ℕ) (k P : ℕ) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∑ m ∈ Finset.Ico (k + P) (k + 2 * P), f (m + 1) = ∑ i ∈ Finset.range P, f (k + i) := by {
  have h_ico : k + 2 * P = (k + P) + P := by { omega }
  rw [h_ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h_per_rng : ∑ i ∈ Finset.range P, f (k + P + i + 1) =
      ∑ i ∈ Finset.range P, f (k + (i + 1)) := by {
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have ha : k + P + i + 1 = k + P + (i + 1) := by { omega }
    rw [ha, ← h_per (i + 1)]
  }
  rw [h_per_rng]
  have hP_eq : P = (P - 1) + 1 := by { omega }
  rw [hP_eq, Finset.sum_range_succ (fun i => f (k + (i + 1))) (P - 1),
    Finset.sum_range_succ' (fun i => f (k + i)) (P - 1)]
  have h_end : f (k + (P - 1 + 1)) = f (k + 0) := by {
    have hs : P - 1 + 1 = P := by { omega }
    rw [hs]
    have hp0 := h_per 0
    simp only [Nat.add_zero] at hp0 ⊢
    exact hp0.symm
  }
  rw [h_end]
}

lemma periodic_ico_image_eq_range (f : ℕ → ℕ) (k P : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    (Finset.Ico (k + P) (k + 2 * P)).image f = (Finset.range P).image (fun i => f (k + i)) := by {
  ext v
  simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m - (k + P), by { omega }, ?_⟩
    have hp0 := h_per (m - (k + P))
    have ha : k + P + (m - (k + P)) = m := by { omega }
    rw [ha] at hp0
    exact hp0
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k + P + i, ⟨by { omega }, by { omega }⟩, (h_per i).symm⟩
}

/-- **Exact Periodic Sum Law**: in any `P`-periodic tail (`M_0 ≤ k`, `1 ≤ P`) of `IsVanEckFrom`,
the sum of `f` over one period equals `(number of distinct values in the period) * P`. -/
theorem isVanEckFrom_periodic_sum_eq_card_mul_period (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∑ i ∈ Finset.range P, f (k + i) =
      ((Finset.range P).image (fun i => f (k + i))).card * P := by {
  let A := k + P
  let N := k + 2 * P
  have hcons := isVanEckFrom_sum_succ_eq f M_0 A N h_rec (by { omega })
  rw [isVanEckFrom_periodic_zeroIdx_empty f M_0 k P h_rec hk hP h_per, Finset.sum_empty,
    add_zero] at hcons
  have hpre_eq : ∑ q ∈ fromPreAnchorIdx f A N, q = ∑ p ∈ fromLastIdx f A N, (p - P) := by {
    symm
    refine Finset.sum_nbij (fun p => p - P) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun p hp => isVanEckFrom_periodic_last_sub_mem_pre f k P h_per p hp
    · intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
      change p1 - P = p2 - P at heq
      change k + P ≤ p1 ∧ p1 < k + 2 * P at h1
      change k + P ≤ p2 ∧ p2 < k + 2 * P at h2
      omega
    · intro q hq
      have hqp := isVanEckFrom_periodic_pre_add_mem_last f k P h_per q (Finset.mem_coe.mp hq)
      refine ⟨q + P, Finset.mem_coe.mpr hqp.2, ?_⟩
      change (q + P) - P = q
      omega
  }
  have hbij_sum : ∑ q ∈ fromPreAnchorIdx f A N, q + (fromLastIdx f A N).card * P =
      ∑ p ∈ fromLastIdx f A N, p := by {
    rw [hpre_eq]
    have hconst : (fromLastIdx f A N).card * P = ∑ _p ∈ fromLastIdx f A N, P := by {
      rw [Finset.sum_const, smul_eq_mul]
    }
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    change k + P ≤ p ∧ p < k + 2 * P at hpi
    omega
  }
  rw [← periodic_ico_sum_succ_eq_range f k P hP h_per]
  have hsum_ico : ∑ m ∈ Finset.Ico A N, f (m + 1) = (fromLastIdx f A N).card * P := by { omega }
  rw [hsum_ico, fromLastIdx_card_eq_image_card, periodic_ico_image_eq_range f k P h_per]
}

/-- Every periodic tail taking at most `1` distinct value (e.g. `P = 1`) is constant `1`. -/
theorem isVanEckFrom_periodic_card_le_one_is_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hcard : ((Finset.range P).image (fun i => f (k + i))).card ≤ 1) :
    ∀ t, f (k + t) = 1 := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  change S.card ≤ 1 at hcard
  have h0_mem : f (k + 0) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hP)
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨f (k + 0), h0_mem⟩
  have hS_eq1 : S.card = 1 := by { omega }
  rcases Finset.card_eq_one.mp hS_eq1 with ⟨c, hc⟩
  have hall_rng : ∀ i < P, f (k + i) = c := by {
    intro i hi
    have hmem : f (k + i) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    rw [hc] at hmem
    exact Finset.mem_singleton.mp hmem
  }
  have hsum := isVanEckFrom_periodic_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per
  have hsum_c : ∑ i ∈ Finset.range P, f (k + i) = P * c := by {
    rw [Finset.sum_congr rfl (fun i hi => hall_rng i (Finset.mem_range.mp hi)),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  }
  change ∑ i ∈ Finset.range P, f (k + i) = S.card * P at hsum
  rw [hsum_c, hS_eq1, one_mul] at hsum
  have hc1 : c = 1 := by { nlinarith }
  intro t
  have hdiv := isVanEckFrom_periodic_shift_mul f k P h_per (t / P) (t % P)
  have ht_eq : k + (t / P) * P + t % P = k + t := by {
    have hd := Nat.div_add_mod t P
    linarith
  }
  rw [← ht_eq, ← hdiv, hall_rng (t % P) (Nat.mod_lt t hP), hc1]
}

lemma periodic_min_lt_card_helper (f : ℕ → ℕ) (k P : ℕ)
    (hS : ((Finset.range P).image (fun i => f (k + i))).Nonempty)
    (hcard2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card)
    (hsum : ∑ i ∈ Finset.range P, f (k + i) =
      ((Finset.range P).image (fun i => f (k + i))).card * P) :
    ((Finset.range P).image (fun i => f (k + i))).min' hS <
      ((Finset.range P).image (fun i => f (k + i))).card := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  change S.min' hS < S.card
  change 2 ≤ S.card at hcard2
  change ∑ i ∈ Finset.range P, f (k + i) = S.card * P at hsum
  by_contra hge
  have hex_gt : ∃ v ∈ S, S.card < v := by {
    by_contra hall_le
    have hsub : S ⊆ {S.card} := fun v hv => by {
      have h1 : S.min' hS ≤ v := Finset.min'_le S v hv
      have h2 : v ≤ S.card := Nat.le_of_not_lt (fun hlt => hall_le ⟨v, hv, hlt⟩)
      exact Finset.mem_singleton.mpr (by { omega })
    }
    have hc1 := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc1
    omega
  }
  rcases hex_gt with ⟨v, hv_mem, hv_gt⟩
  rcases Finset.mem_image.mp hv_mem with ⟨i0, hi0_mem, hi0_eq⟩
  have hlt_sum : ∑ _i ∈ Finset.range P, S.card < ∑ i ∈ Finset.range P, f (k + i) :=
    Finset.sum_lt_sum (fun i hi => by {
      have hm := Finset.min'_le S (f (k + i)) (Finset.mem_image_of_mem _ hi)
      omega
    }) ⟨i0, hi0_mem, by { omega }⟩
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hlt_sum
  omega
}

/-- **Mean-Value Sandwich for Non-Constant Periodic Tails**: if a `P`-periodic tail takes `s ≥ 2`
distinct values `S`, then `S.min' < s < S.max'` (and hence `s < P`). -/
theorem isVanEckFrom_periodic_min_lt_card_lt_max (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hS : ((Finset.range P).image (fun i => f (k + i))).Nonempty)
    (hcard2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card) :
    let S := (Finset.range P).image (fun i => f (k + i))
    S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P := by {
  intro S
  have hsum := isVanEckFrom_periodic_sum_eq_card_mul_period f M_0 k P h_rec hk hP h_per
  have hmin_lt := periodic_min_lt_card_helper f k P hS hcard2 hsum
  change 2 ≤ S.card at hcard2
  change ∑ i ∈ Finset.range P, f (k + i) = S.card * P at hsum
  have hmax_gt : S.card < S.max' hS := by {
    by_contra hle
    have hsub : S ⊆ Finset.Icc 1 S.card := fun v hv => by {
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hb := isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per i
      have hm := Finset.le_max' S (f (k + i)) hv
      exact Finset.mem_Icc.mpr ⟨hb.1, by { omega }⟩
    }
    have heq_icc : S = Finset.Icc 1 S.card :=
      Finset.eq_of_subset_of_card_le hsub (by { simp })
    have h1_in : 1 ∈ S := heq_icc ▸ Finset.mem_Icc.mpr ⟨le_refl 1, by { omega }⟩
    rcases Finset.mem_image.mp h1_in with ⟨i0, hi0_mem, hi0_eq⟩
    have hlt_sum : ∑ i ∈ Finset.range P, f (k + i) < ∑ _i ∈ Finset.range P, S.card :=
      Finset.sum_lt_sum (fun i hi => by {
        have hm := Finset.le_max' S (f (k + i)) (Finset.mem_image_of_mem _ hi)
        omega
      }) ⟨i0, hi0_mem, by { omega }⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hlt_sum
    omega
  }
  have hmax_le_P : S.max' hS ≤ P := by {
    rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨i, _, heq⟩
    exact heq ▸ (isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per i).2
  }
  exact ⟨hmin_lt, hmax_gt, lt_of_lt_of_le hmax_gt hmax_le_P⟩
}

/-- Any periodic tail of `IsVanEckFrom f M_0` bounded above by `2` is identically `1`. -/
theorem isVanEckFrom_periodic_bounded_two_is_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hbnd : ∀ t, f (k + t) ≤ 2) :
    ∀ t, f (k + t) = 1 := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  have hcard : S.card ≤ 1 := by {
    by_contra hgt
    have hS : S.Nonempty := ⟨f (k + 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hP)⟩
    have h2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card := by {
      change 2 ≤ S.card
      omega
    }
    have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P h_rec hk hP h_per hS h2
    change S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P at hsw
    rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨i, _, hi_eq⟩
    have hi2 := hbnd i
    omega
  }
  exact isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk hP h_per hcard
}

/-- Helper: in any sequence taking only two values `{1, b}` (`b ≠ 1`) that both repeat infinitely,
there exists a contiguous non-empty block of `b`s flanked by `1`s after `k`. -/
lemma exists_flanked_block_of_two_values (f : ℕ → ℕ) (k P b : ℕ)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) (h_vals : ∀ t, f (k + t) = 1 ∨ f (k + t) = b)
    (h1_in : ∃ i < P, f (k + i) = 1) (hb_in : ∃ j < P, f (k + j) = b) :
    ∃ u r, k ≤ u ∧ 1 ≤ r ∧ f u = 1 ∧ f (u + r + 1) = 1 ∧
      ∀ j, 1 ≤ j → j ≤ r → f (u + j) = b := by {
  classical
  rcases h1_in with ⟨i1, hi1, hfi1⟩
  rcases hb_in with ⟨ib, hib, hfib⟩
  have hfib_per : f (k + (P + ib)) = b := (by { omega } : k + (P + ib) = k + P + ib).symm ▸
    ((h_per ib).symm.trans hfib)
  have hex_b : ∃ t, i1 < t ∧ f (k + t) = b := ⟨P + ib, by { omega }, hfib_per⟩
  let tb := Nat.find hex_b
  have htb := Nat.find_spec hex_b
  have htb_le : tb ≤ P + ib := Nat.find_min' hex_b ⟨by { omega }, hfib_per⟩
  have htb_gt : i1 < tb := htb.1
  have hu_one : f (k + (tb - 1)) = 1 := by {
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt htb_gt) with heq | hgt
    · exact heq ▸ hfi1
    · exact (h_vals (tb - 1)).resolve_right (fun hb_eq =>
        Nat.find_min hex_b (by { omega }) ⟨hgt, hb_eq⟩)
  }
  have hex_next1 : ∃ d, 1 ≤ d ∧ f (k + (tb - 1) + (d + 1)) = 1 := by {
    refine ⟨2 * P + i1 - tb, by { omega }, ?_⟩
    have ha : k + (tb - 1) + (2 * P + i1 - tb + 1) = k + 2 * P + i1 := by { omega }
    rw [ha, ← isVanEckFrom_periodic_shift_mul f k P h_per 2 i1]
    exact hfi1
  }
  let r := Nat.find hex_next1
  have hr := Nat.find_spec hex_next1
  refine ⟨k + (tb - 1), r, by { omega }, hr.1, hu_one, hr.2, fun j hj1 hjr => ?_⟩
  rcases eq_or_lt_of_le hj1 with rfl | hj_gt1
  · exact (by { omega } : k + (tb - 1) + 1 = k + tb).symm ▸ htb.2
  · have ha : k + (tb - 1) + j = k + (tb - 1 + j) := by { omega }
    refine ha.symm ▸ (h_vals (tb - 1 + j)).resolve_left (fun h1 => ?_)
    have ha2 : k + (tb - 1) + ((j - 1) + 1) = k + (tb - 1 + j) := by { omega }
    exact Nat.find_min hex_next1 (by { omega }) ⟨by { omega }, ha2.symm ▸ h1⟩
}

/-- Helper extracting `S = {1, b}` (`b ≥ 3`) when a `P`-periodic tail takes `2` distinct values. -/
lemma periodic_two_values_structure (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hcard2 : ((Finset.range P).image (fun i => f (k + i))).card = 2) :
    ∃ b, 3 ≤ b ∧ (∀ t, f (k + t) = 1 ∨ f (k + t) = b) ∧
      (∃ i < P, f (k + i) = 1) ∧ (∃ j < P, f (k + j) = b) := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  have hS : S.Nonempty := ⟨f (k + 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hP)⟩
  have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P h_rec hk hP h_per hS
    (by { omega })
  change S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P at hsw
  change S.card = 2 at hcard2
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨im, him_mem, him_eq⟩
  have hmin_ge1 := (isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per im).1
  have hmin1 : S.min' hS = 1 := by { omega }
  let b := S.max' hS
  have hb_ge3 : 3 ≤ b := by { omega }
  have hS_eq : S = {1, b} := by {
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · rw [← hmin1]
        exact Finset.min'_mem S hS
      · rw [Finset.mem_singleton.mp hxb]
        exact Finset.max'_mem S hS
    · rw [hcard2, Finset.card_pair (by { omega })]
  }
  rcases Finset.mem_image.mp (hmin1 ▸ Finset.min'_mem S hS) with ⟨i1, hi1, hfi1⟩
  rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨ib, hib, hfib⟩
  refine ⟨b, hb_ge3, ?_, ⟨i1, Finset.mem_range.mp hi1, hfi1⟩,
    ⟨ib, Finset.mem_range.mp hib, hfib⟩⟩
  intro t
  have hdiv := isVanEckFrom_periodic_shift_mul f k P h_per (t / P) (t % P)
  have ht_eq : k + (t / P) * P + t % P = k + t := by {
    have hd := Nat.div_add_mod t P
    linarith
  }
  have hmem : f (k + t % P) ∈ S := Finset.mem_image_of_mem _
    (Finset.mem_range.mpr (Nat.mod_lt t hP))
  rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [← ht_eq, ← hdiv]
  exact hmem
}

lemma flanked_two_value_block_impossible (f : ℕ → ℕ) (M_0 k b u r : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hb_ge3 : 3 ≤ b)
    (h_vals : ∀ t, f (k + t) = 1 ∨ f (k + t) = b)
    (hu_ge : k ≤ u) (hr1 : 1 ≤ r) (hfu1 : f u = 1) (hfur1 : f (u + r + 1) = 1)
    (hrun : ∀ j, 1 ≤ j → j ≤ r → f (u + j) = b) : False := by {
  have hgap1 := isVanEckFrom_eq_gap_of_consec f M_0 u (u + r + 1) h_rec (by { omega })
    (by { omega }) (hfu1.trans hfur1.symm) (fun x hx1 hx2 => by {
      have hxb := (by { omega } : u + (x - u) = x) ▸ hrun (x - u) (by { omega }) (by { omega })
      rw [hxb, hfur1]
      omega
    })
  have hval_r2 : f (u + r + 2) = 1 ∨ f (u + r + 2) = b :=
    (by { omega } : k + (u + r + 2 - k) = u + r + 2) ▸ h_vals (u + r + 2 - k)
  have hrb : r + 1 = b := by {
    rw [show u + r + 1 + 1 = u + r + 2 from by { omega }] at hgap1
    omega
  }
  have hfu1_b : f (u + 1) = b := hrun 1 (le_refl 1) (by { omega })
  have hfu2_b : f (u + 2) = b := hrun 2 (by { omega }) (by { omega })
  have hgap_adj := isVanEckFrom_eq_gap_of_consec f M_0 (u + 1) (u + 2) h_rec (by { omega })
    (by { omega }) (hfu1_b.trans hfu2_b.symm) (fun _ hx1 hx2 => by { omega })
  have hfu3_1 : f (u + 3) = 1 := by {
    rw [show u + 2 + 1 = u + 3 from by { omega }] at hgap_adj
    omega
  }
  have hr_eq2 : r = 2 := by {
    by_contra hr_ne2
    have hfu3_b := hrun 3 (by { omega }) (by { omega })
    omega
  }
  have hfu4_3 : f (u + 4) = 3 := by {
    rw [show u + r + 1 + 1 = u + 4 from by { omega }] at hgap1
    omega
  }
  have hgap_two := isVanEckFrom_eq_gap_of_consec f M_0 (u + 2) (u + 4) h_rec (by { omega })
    (by { omega }) ((hfu2_b.trans (by { omega } : b = 3)).trans hfu4_3.symm) (fun x hx1 hx2 => by {
      rw [show x = u + 3 from by { omega }, hfu3_1, hfu4_3]
      decide
    })
  have hval_u5 : f (u + 5) = 1 ∨ f (u + 5) = b :=
    (by { omega } : k + (u + 5 - k) = u + 5) ▸ h_vals (u + 5 - k)
  rw [show u + 4 + 1 = u + 5 from by { omega }] at hgap_two
  omega
}

/-- **No Two-Value Periodic Orbit Theorem**: for EVERY period `P ≥ 1`, no `P`-periodic tail of
`IsVanEckFrom f M_0` can take exactly `2` distinct values (`S = {1, b}` forces a flanked `b`-run
of length `b - 1 = 2`, emitting `2 ∉ {1, 3}`). -/
theorem isVanEckFrom_periodic_two_values_impossible (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ((Finset.range P).image (fun i => f (k + i))).card ≠ 2 := by {
  intro hcard2
  rcases periodic_two_values_structure f M_0 k P h_rec hk hP h_per hcard2 with
    ⟨b, hb_ge3, h_vals, h1_in, hb_in⟩
  rcases exists_flanked_block_of_two_values f k P b h_per h_vals h1_in hb_in with
    ⟨u, r, hu_ge, hr1, hfu1, hfur1, hrun⟩
  exact flanked_two_value_block_impossible f M_0 k b u r h_rec hk hb_ge3 h_vals
    hu_ge hr1 hfu1 hfur1 hrun
}

/-- **Unconditional Rigidity for Periods `1 ≤ P ≤ 3`**: every `P`-periodic tail (`1 ≤ P ≤ 3`) of
`IsVanEckFrom f M_0` (`M_0 ≤ k`) is identically `1`, proved purely algebraically without search! -/
theorem isVanEckFrom_periodic_le_three_is_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP3 : P ≤ 3)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  have hcard1 : S.card ≤ 1 := by {
    by_contra hgt1
    have hS : S.Nonempty := ⟨f (k + 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hP1)⟩
    have h2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card := by {
      change 2 ≤ S.card
      omega
    }
    have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P h_rec hk hP1 h_per hS h2
    change S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P at hsw
    have hne2 := isVanEckFrom_periodic_two_values_impossible f M_0 k P h_rec hk hP1 h_per
    change S.card ≠ 2 at hne2
    omega
  }
  exact isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk hP1 h_per hcard1
}




/-!
### Section 3B. Certified Constraint-Propagated Elimination of Periodic Tails (`1 ≤ P ≤ 8`)
-/

/-- 1-indexed distance to the first occurrence of `w` in a reversed prefix list, or `none`. -/
def findDist (w : ℕ) : List ℕ → Option ℕ
  | [] => none
  | x :: xs => if x = w then some 1 else (findDist w xs).map (· + 1)

/-- Reversed prefix `[g (n - 1), ..., g 0]` of length `n`. -/
def revInit : ℕ → (ℕ → ℕ) → List ℕ
  | 0, _ => []
  | n + 1, g => g n :: revInit n g

lemma findDist_revInit_none (n w : ℕ) (g : ℕ → ℕ) :
    findDist w (revInit n g) = none ↔ ∀ j < n, g j ≠ w := by {
  induction n with
  | zero => simp [revInit, findDist]
  | succ m ih =>
    simp only [revInit, findDist]
    by_cases hgm : g m = w
    · rw [if_pos hgm]
      refine ⟨fun h => by { nomatch h }, fun hall => False.elim (hall m (Nat.lt_succ_self m) hgm)⟩
    · rw [if_neg hgm, Option.map_eq_none_iff, ih]
      refine ⟨?_, ?_⟩
      · intro h j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact h j hlt
        · exact hgm
      · exact fun h j hj => h j (Nat.lt_succ_of_lt hj)
}

lemma findDist_revInit_eq_some_of_consec (n w d : ℕ) (g : ℕ → ℕ)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (heq : g (n - d) = w)
    (hno : ∀ j, n - d < j → j < n → g j ≠ w) :
    findDist w (revInit n g) = some d := by {
  induction n generalizing d with
  | zero => omega
  | succ m ih =>
    simp only [revInit, findDist]
    rcases eq_or_lt_of_le hd1 with rfl | hd2
    · have hsub : m + 1 - 1 = m := by { omega }
      rw [hsub] at heq
      rw [if_pos heq]
    · have hgm_ne : g m ≠ w := hno m (by { omega }) (by { omega })
      rw [if_neg hgm_ne]
      have hsub : m + 1 - d = m - (d - 1) := by { omega }
      have h_ih := ih (d - 1) (by { omega }) (by { omega }) (hsub ▸ heq)
        (fun j hj1 hj2 => hno j (by { omega }) (by { omega }))
      rw [h_ih]
      simp only [Option.map, Option.some.injEq]
      omega
}

lemma revInit_add_period (P n : ℕ) (g : ℕ → ℕ) (hper : ∀ t, g t = g (P + t)) :
    revInit (P + n) g = revInit n g ++ revInit P g := by {
  induction n with
  | zero =>
    have hz : P + 0 = P := by { omega }
    rw [hz]
    rfl
  | succ m ih =>
    have hs : P + (m + 1) = (P + m) + 1 := by { omega }
    rw [hs, revInit, ih, ← hper m]
    rfl
}

/-- Verify `r` consecutive Van Eck lookback transitions at the head of a reversed trace. -/
def verifyCycleSteps : ℕ → List ℕ → Bool
  | 0, _ => true
  | r + 1, d :: w :: rest => (findDist w rest == some d) && verifyCycleSteps r (w :: rest)
  | _, _ => false

lemma verifyCycleSteps_revInit_true (P base r : ℕ) (g : ℕ → ℕ)
    (hbase : P ≤ base)
    (hg : ∀ m ≥ base, ∃ d, 1 ≤ d ∧ d ≤ P ∧ g (m + 1) = d ∧ g (m - d) = g m ∧
      ∀ j, m - d < j → j < m → g j ≠ g m) :
    verifyCycleSteps r (revInit (base + r + 1) g) = true := by {
  induction r with
  | zero => rfl
  | succ s ih =>
    have ha1 : base + (s + 1) + 1 = (base + s + 1) + 1 := by { omega }
    have ha2 : base + s + 1 = (base + s) + 1 := by { omega }
    rw [ha1, revInit, ha2, revInit]
    dsimp only [verifyCycleSteps]
    rcases hg (base + s) (by { omega }) with ⟨d, hd1, hdP, hgd, hgprev, hgno⟩
    have hf := findDist_revInit_eq_some_of_consec (base + s) (g (base + s)) d g
      hd1 (by { omega }) hgprev hgno
    rw [← ha2] at ih
    rw [hgd, hf, beq_self_eq_true, Bool.true_and]
    exact ih
}

lemma revInit_any_ne_one (n : ℕ) (g : ℕ → ℕ) (i : ℕ) (hi : i < n) (hne : g i ≠ 1) :
    (revInit n g).any (· != 1) = true := by {
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [revInit, List.any_cons, Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl (bne_iff_ne.mpr hne)
}

/-- Constraint-propagated search refuting any non-constant `P`-periodic Van Eck cycle with
minimum element `minV = g 0`. -/
def noCycleSearch (P minV : ℕ) : ℕ → List ℕ → Bool
  | 0, revPref =>
    Bool.not (revPref.any (· != 1) && verifyCycleSteps P (revPref ++ revPref ++ revPref))
  | rem + 1, revPref =>
    match revPref with
    | [] => true
    | w :: prev =>
      match findDist w prev with
      | some d =>
        if d < minV then true else noCycleSearch P minV rem (d :: revPref)
      | none =>
        let lo := max minV (P - (rem + 1))
        (List.range (P + 1 - lo)).all (fun off =>
          noCycleSearch P minV rem ((lo + off) :: revPref))

/-- Check all candidate minimum values `minV ∈ [1, P - 2]` for period `P`. -/
def checkNoNonConstCycle (P : ℕ) : Bool :=
  (List.range (P - 2)).all (fun off => noCycleSearch P (off + 1) (P - 1) [off + 1])

lemma noCycleSearch_base_contra (P : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P)
    (hper : ∀ t, g t = g (P + t))
    (hg : ∀ m ≥ P, ∃ d, 1 ≤ d ∧ d ≤ P ∧ g (m + 1) = d ∧ g (m - d) = g m ∧
      ∀ j, m - d < j → j < m → g j ≠ g m)
    (h_nonconst : ∃ i < P, g i ≠ 1)
    (hok : Bool.not ((revInit P g).any (· != 1) &&
      verifyCycleSteps P (revInit P g ++ revInit P g ++ revInit P g)) = true) : False := by {
  rcases h_nonconst with ⟨i, hi, hne⟩
  have hany := revInit_any_ne_one P g i hi hne
  have h3P : revInit P g ++ revInit P g ++ revInit P g = revInit (3 * P) g := by {
    have h2 := revInit_add_period P P g hper
    have h3 := revInit_add_period P (P + P) g hper
    have ha1 : P + (P + P) = 3 * P := by { omega }
    rw [ha1, h2] at h3
    exact h3.symm
  }
  have hbase_eq : (2 * P - 1) + P + 1 = 3 * P := by { omega }
  have hver := verifyCycleSteps_revInit_true P (2 * P - 1) P g (by { omega })
    (fun m hm => hg m (by { omega }))
  rw [hbase_eq, ← h3P] at hver
  rw [hany, hver] at hok
  nomatch hok
}

lemma noCycleSearch_step_findDist (P idx d : ℕ) (g : ℕ → ℕ)
    (hidx_pos : 1 ≤ idx) (hper : ∀ t, g t = g (P + t)) (hd1 : 1 ≤ d) (hdP : d ≤ P)
    (hgprev : g (P + (idx - 1) - d) = g (P + (idx - 1)))
    (hgno : ∀ j, P + (idx - 1) - d < j → j < P + (idx - 1) → g j ≠ g (P + (idx - 1))) :
    (d ≤ idx - 1 → findDist (g (idx - 1)) (revInit (idx - 1) g) = some d) ∧
      (¬ d ≤ idx - 1 → idx ≤ d ∧ findDist (g (idx - 1)) (revInit (idx - 1) g) = none) := by {
  refine ⟨fun hd_le => ?_, fun hnot_le => ⟨?_, ?_⟩⟩
  · exact findDist_revInit_eq_some_of_consec (idx - 1) (g (idx - 1)) d g hd1 hd_le
      (by {
        have ha : P + (idx - 1) - d = P + (idx - 1 - d) := by { omega }
        rw [ha, ← hper (idx - 1 - d), ← hper (idx - 1)] at hgprev
        exact hgprev
      })
      (fun j hj1 hj2 => by {
        have hj_ne := hgno (P + j) (by { omega }) (by { omega })
        rw [← hper j, ← hper (idx - 1)] at hj_ne
        exact hj_ne
      })
  · omega
  · exact (findDist_revInit_none (idx - 1) (g (idx - 1)) g).mpr (fun j hj => by {
      have hj_ne := hgno (P + j) (by { omega }) (by { omega })
      rw [← hper j, ← hper (idx - 1)] at hj_ne
      exact hj_ne
    })
}

lemma noCycleSearch_sound (P minV rem : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P)
    (hrem : rem < P) (hper : ∀ t, g t = g (P + t)) (hmin : ∀ t, minV ≤ g t)
    (hg : ∀ m ≥ P, ∃ d, 1 ≤ d ∧ d ≤ P ∧ g (m + 1) = d ∧ g (m - d) = g m ∧
      ∀ j, m - d < j → j < m → g j ≠ g m)
    (h_nonconst : ∃ i < P, g i ≠ 1)
    (hok : noCycleSearch P minV rem (revInit (P - rem) g) = true) : False := by {
  induction rem with
  | zero =>
    simp only [Nat.sub_zero, noCycleSearch] at hok
    exact noCycleSearch_base_contra P g hP hper hg h_nonconst hok
  | succ r ih =>
    let idx := P - (r + 1)
    have hrev : revInit (P - (r + 1)) g = g (idx - 1) :: revInit (idx - 1) g := by {
      rw [show P - (r + 1) = (idx - 1) + 1 from by { omega }, revInit]
    }
    have hnext_rev : g idx :: revInit (P - (r + 1)) g = revInit (P - r) g := by {
      rw [show P - r = (P - (r + 1)) + 1 from by { omega }, revInit]
    }
    unfold noCycleSearch at hok
    rw [hrev] at hok
    dsimp only at hok
    rcases hg (P + (idx - 1)) (by { omega }) with ⟨d, hd1, hdP, hgd, hgprev, hgno⟩
    have hgd_idx : g idx = d := by {
      rw [show P + (idx - 1) + 1 = P + idx from by { omega }, ← hper idx] at hgd
      exact hgd
    }
    have hd_ge_min : minV ≤ d := hgd_idx ▸ hmin idx
    have hstep := noCycleSearch_step_findDist P idx d g (by { omega }) hper hd1 hdP hgprev hgno
    by_cases hd_le : d ≤ idx - 1
    · rw [hstep.1 hd_le] at hok
      dsimp only at hok
      rw [if_neg (by { omega }), ← hgd_idx, ← hrev, hnext_rev] at hok
      exact ih (by { omega }) hok
    · have hnone := hstep.2 hd_le
      rw [hnone.2] at hok
      dsimp only at hok
      let lo := max minV (P - (r + 1))
      have hlo_le : lo ≤ d := by {
        have hidx_le := hnone.1
        change max minV idx ≤ d
        omega
      }
      have hall := List.all_eq_true.mp hok (d - lo) (List.mem_range.mpr (by { omega }))
      rw [show lo + (d - lo) = g idx from by { omega }, ← hrev, hnext_rev] at hall
      exact ih (by { omega }) hall
}

/-- Shifted periodic sequence helper extracting cyclic Van Eck transitions from `IsVanEckFrom`. -/
lemma shifted_periodic_step_spec (f : ℕ → ℕ) (M_0 k P i_min : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ m ≥ P, ∃ d, 1 ≤ d ∧ d ≤ P ∧
      f (k + i_min + (m + 1)) = d ∧ f (k + i_min + (m - d)) = f (k + i_min + m) ∧
      ∀ j, m - d < j → j < m → f (k + i_min + j) ≠ f (k + i_min + m) := by {
  intro m hm
  have hb := isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per (i_min + m + 1)
  have ha1 : k + (i_min + m + 1) = (k + i_min + m) + 1 := by { omega }
  have ha_m1 : k + i_min + (m + 1) = (k + i_min + m) + 1 := by { omega }
  rw [ha1] at hb
  have hl := isVanEckFrom_pos_link f M_0 (k + i_min + m) h_rec (by { omega }) hb.1
  refine ⟨f ((k + i_min + m) + 1), hb.1, hb.2, congrArg f ha_m1, ?_, ?_⟩
  · have ha2 : k + i_min + (m - f ((k + i_min + m) + 1)) =
        (k + i_min + m) - f ((k + i_min + m) + 1) := by { omega }
    rw [ha2]
    exact hl.2.1
  · intro j hj1 hj2
    exact hl.2.2 (k + i_min + j) (by { omega }) (by { omega })
}

lemma shifted_periodic_exists_ne_one (f : ℕ → ℕ) (k P i_min imax : ℕ)
    (hP : 1 ≤ P) (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hi_lt : i_min < P) (himax_lt : imax < P) (himax_ne1 : f (k + imax) ≠ 1) :
    ∃ i < P, f (k + i_min + i) ≠ 1 := by {
  refine ⟨(imax + P - i_min) % P, Nat.mod_lt _ hP, ?_⟩
  by_cases hge : i_min ≤ imax
  · have hm : (imax + P - i_min) % P = imax - i_min := by {
      have ha : imax + P - i_min = (imax - i_min) + P := by { omega }
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by { omega })]
    }
    have ha : k + i_min + (imax + P - i_min) % P = k + imax := by {
      rw [hm]
      omega
    }
    rw [ha]
    exact himax_ne1
  · have hm : (imax + P - i_min) % P = imax + P - i_min := Nat.mod_eq_of_lt (by { omega })
    have ha : k + i_min + (imax + P - i_min) % P = k + P + imax := by {
      rw [hm]
      omega
    }
    rw [ha, ← h_per imax]
    exact himax_ne1
}

lemma shifted_periodic_min_bound (f : ℕ → ℕ) (k P i_min : ℕ) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hS : ((Finset.range P).image (fun i => f (k + i))).Nonempty) :
    ∀ t, ((Finset.range P).image (fun i => f (k + i))).min' hS ≤ f (k + i_min + t) := by {
  intro t
  have hdiv := isVanEckFrom_periodic_shift_mul f k P h_per ((i_min + t) / P) ((i_min + t) % P)
  have ht_eq : k + ((i_min + t) / P) * P + (i_min + t) % P = k + i_min + t := by {
    have hd := Nat.div_add_mod (i_min + t) P
    linarith
  }
  rw [← ht_eq, ← hdiv]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hP)))
}

/-- Soundness of `checkNoNonConstCycle P`: if it returns `true` (`P ≥ 4`), then every `P`-periodic
tail of `IsVanEckFrom f M_0` (`M_0 ≤ k`) is identically `1`. -/
theorem isVanEckFrom_periodic_const_one_of_cert (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 4 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hcert : checkNoNonConstCycle P = true) :
    ∀ t, f (k + t) = 1 := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  by_cases hcard : S.card ≤ 1
  · exact isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk (by { omega })
      h_per hcard
  · exfalso
    have hS : S.Nonempty := ⟨f (k + 0), Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (by { omega }))⟩
    have h2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card := by {
      change 2 ≤ S.card
      omega
    }
    have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P h_rec hk (by { omega })
      h_per hS h2
    change S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P at hsw
    rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨i_min, hi_min_mem, hi_min_eq⟩
    rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨imax, himax_mem, himax_eq⟩
    let g : ℕ → ℕ := fun t => f (k + i_min + t)
    have hg_per : ∀ t, g t = g (P + t) := fun t => by {
      change f (k + i_min + t) = f (k + i_min + (P + t))
      rw [show k + i_min + t = k + (i_min + t) from by { omega },
        show k + i_min + (P + t) = k + P + (i_min + t) from by { omega }]
      exact h_per (i_min + t)
    }
    have hmin_ge1 : 1 ≤ S.min' hS := hi_min_eq ▸ (isVanEckFrom_periodic_pos_and_le f M_0 k P
      h_rec hk (by { omega }) h_per i_min).1
    have hoff := List.all_eq_true.mp hcert (S.min' hS - 1) (List.mem_range.mpr (by { omega }))
    have hrev1 : revInit (P - (P - 1)) g = [S.min' hS] := by {
      rw [show P - (P - 1) = 1 from by { omega }, revInit, revInit]
      exact congrArg (· :: []) hi_min_eq
    }
    rw [show S.min' hS - 1 + 1 = S.min' hS from by { omega }, ← hrev1] at hoff
    exact noCycleSearch_sound P (S.min' hS) (P - 1) g hP (by { omega }) hg_per
      (shifted_periodic_min_bound f k P i_min (by { omega }) h_per hS)
      (shifted_periodic_step_spec f M_0 k P i_min h_rec hk (by { omega }) h_per)
      (shifted_periodic_exists_ne_one f k P i_min imax (by { omega }) h_per
        (Finset.mem_range.mp hi_min_mem) (Finset.mem_range.mp himax_mem) (by { omega })) hoff
}

set_option maxRecDepth 100000 in
lemma checkNoNonConstCycle_four_to_seven :
    checkNoNonConstCycle 4 = true ∧ checkNoNonConstCycle 5 = true ∧
      checkNoNonConstCycle 6 = true ∧ checkNoNonConstCycle 7 = true := by {
  exact ⟨rfl, rfl, rfl, rfl⟩
}

/-- **Certified Periodic-Tail Rigidity for `1 ≤ P ≤ 7` (`[D3]` up to Period `7`)**:
Every `P`-periodic tail (`1 ≤ P ≤ 7`, `M_0 ≤ k`) of `IsVanEckFrom f M_0` is identically `1`! -/
theorem isVanEckFrom_periodic_le_seven_is_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP7 : P ≤ 7)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  by_cases hle3 : P ≤ 3
  · exact isVanEckFrom_periodic_le_three_is_const_one f M_0 k P h_rec hk hP1 hle3 h_per
  · have hc := checkNoNonConstCycle_four_to_seven
    interval_cases P
    · exact isVanEckFrom_periodic_const_one_of_cert f M_0 k 4 h_rec hk (by { decide }) h_per hc.1
    · exact isVanEckFrom_periodic_const_one_of_cert f M_0 k 5 h_rec hk (by { decide }) h_per hc.2.1
    · exact isVanEckFrom_periodic_const_one_of_cert f M_0 k 6 h_rec hk (by { decide }) h_per
        hc.2.2.1
    · exact isVanEckFrom_periodic_const_one_of_cert f M_0 k 7 h_rec hk (by { decide }) h_per
        hc.2.2.2
}


/-!
## Section 4. Zero-Free Post-Cut Windows: Prefix Confinement, Finite Horizon & Zero-Density Bridges
-/

/-- **Prefix Value Confinement in Zero-Free Windows**: if `(A, A + W]` (`M_0 ≤ A`) contains no
zeros of `IsVanEckFrom g M_0`, then EVERY value `g k` (`k < A + W`) already appeared strictly
before `A` (`∃ j < A, g j = g k`). -/
theorem isVanEckFrom_zero_free_window_mem_prefix (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_zf : ∀ n, A < n → n ≤ A + W → g n ≠ 0) :
    ∀ k < A + W, ∃ j < A, g j = g k := by {
  intro k
  refine Nat.strong_induction_on k (fun m ih hm_lt => ?_)
  by_cases hmA : m < A
  · exact ⟨m, hmA, rfl⟩
  · have hnz : g (m + 1) ≠ 0 := h_zf (m + 1) (by { omega }) (by { omega })
    rcases (isVanEckFrom_pos_iff_seen g M_0 m h_rec (by { omega })).mp
        (Nat.pos_of_ne_zero hnz) with ⟨p, hp_lt, hp_eq⟩
    rcases ih p hp_lt (by { omega }) with ⟨j, hjA, hj_eq⟩
    exact ⟨j, hjA, hj_eq.trans hp_eq⟩
}

/-- Every interior element `A < k < A + W` of a post-cut zero-free window `(A, A + W]` satisfies
`1 ≤ g k ≤ prefixMaxFn g A`, and distinct values in `[A, A + W)` are bounded by pre-cut values. -/
theorem isVanEckFrom_zero_free_window_bounds (g : ℕ → ℕ) (M_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_zf : ∀ n, A < n → n ≤ A + W → g n ≠ 0) :
    (∀ k, A < k → k < A + W → 1 ≤ g k ∧ g k ≤ prefixMaxFn g A) ∧
      ((Finset.Ico A (A + W)).image g).card ≤ ((Finset.range A).image g).card := by {
  have hpm := le_prefixMaxFn_and_mono g
  refine ⟨?_, ?_⟩
  · intro k hkA hkW
    rcases isVanEckFrom_zero_free_window_mem_prefix g M_0 A W h_rec hA h_zf k hkW with
      ⟨j, hjA, hj_eq⟩
    refine ⟨Nat.pos_of_ne_zero (h_zf k hkA (by { omega })), ?_⟩
    rw [← hj_eq]
    exact le_trans (hpm.1 j) (hpm.2 j A (by { omega }))
  · refine Finset.card_le_card (fun v hv => ?_)
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hk_ico := Finset.mem_Ico.mp hk
    rcases isVanEckFrom_zero_free_window_mem_prefix g M_0 A W h_rec hA h_zf k hk_ico.2 with
      ⟨j, hjA, hj_eq⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjA, hj_eq⟩
}

/-- Finite-horizon forward determinism of clamped ages inside a positive `[1, B]`-bounded window. -/
lemma isVanEckFrom_local_periodic_of_clamped_eq (g : ℕ → ℕ) (M_0 B U k_1 k_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hk1 : M_0 ≤ k_1) (hk2 : M_0 ≤ k_2)
    (h_bnd : ∀ m, k_1 ≤ m → m ≤ U → 1 ≤ g m ∧ g m ≤ B)
    (h_cur : g k_1 = g k_2)
    (h_st : ∀ w ≤ B, clampedAgeFn g B k_1 w = clampedAgeFn g B k_2 w) :
    ∀ t, k_1 ≤ k_2 → k_2 + t ≤ U →
      g (k_1 + t) = g (k_2 + t) ∧
        ∀ w ≤ B, clampedAgeFn g B (k_1 + t) w = clampedAgeFn g B (k_2 + t) w := by {
  intro t h12
  induction t with
  | zero => exact fun _ => ⟨h_cur, h_st⟩
  | succ s ih =>
    intro hleU
    have ihs := ih (by { omega })
    have hb1s := h_bnd (k_1 + s) (by { omega }) (by { omega })
    have hb1 := h_bnd (k_1 + s + 1) (by { omega }) (by { omega })
    have hb2 := h_bnd (k_2 + s + 1) (by { omega }) (by { omega })
    have hout1 := clampedAgeFn_output_of_pos_bounded g M_0 B (k_1 + s) h_rec
      (by { omega }) hb1.1 hb1.2
    have hout2 := clampedAgeFn_output_of_pos_bounded g M_0 B (k_2 + s) h_rec
      (by { omega }) hb2.1 hb2.2
    have ha1 : k_1 + (s + 1) = k_1 + s + 1 := by { omega }
    have ha2 : k_2 + (s + 1) = k_2 + s + 1 := by { omega }
    refine ⟨?_, ?_⟩
    · rw [ha1, ha2, hout1, hout2, ihs.1, ihs.2 (g (k_2 + s)) (ihs.1 ▸ hb1s.2)]
    · intro w hw
      rw [ha1, ha2, clampedAgeFn_step, clampedAgeFn_step, ihs.1]
      unfold stepClampedAge
      rw [ihs.2 w hw]
}

lemma clamped_state_collision_in_window (g : ℕ → ℕ) (A W B : ℕ)
    (hgt_S : 2 * (B + 1) ^ (B + 2) + 2 ≤ W)
    (hbnd_win : ∀ k, A < k → k < A + W → 1 ≤ g k ∧ g k ≤ B) :
    ∃ k1 k2, A + 1 ≤ k1 ∧ k1 < k2 ∧ k2 ≤ A + 1 + (B + 1) ^ (B + 2) ∧
      g k1 = g k2 ∧ ∀ w ≤ B, clampedAgeFn g B k1 w = clampedAgeFn g B k2 w := by {
  classical
  let S_card := (B + 1) ^ (B + 2)
  let State := Fin (B + 1) × (Fin (B + 1) → Fin (B + 1))
  have hcard_st : Fintype.card State = S_card := by {
    simp only [State, S_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  }
  let enc : Fin (S_card + 1) → State := fun i =>
    (⟨g (A + 1 + i.val), Nat.lt_succ_of_le
      (hbnd_win (A + 1 + i.val) (by { omega }) (by {
        have hi := i.isLt
        omega
      })).2⟩,
      fun w => ⟨clampedAgeFn g B (A + 1 + i.val) w.val,
        Nat.lt_succ_of_le (clampedAgeFn_le g B (A + 1 + i.val) w.val)⟩)
  have hnot_inj : ¬ Function.Injective enc := fun hinj => by {
    have hle := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_fin, hcard_st] at hle
    omega
  }
  rcases Function.not_injective_iff.mp hnot_inj with ⟨i1, i2, henc_eq, hne⟩
  have extract_pair : ∀ a b : Fin (S_card + 1), a.val < b.val → enc a = enc b →
      ∃ k1 k2, A + 1 ≤ k1 ∧ k1 < k2 ∧ k2 ≤ A + 1 + S_card ∧
        g k1 = g k2 ∧ ∀ w ≤ B, clampedAgeFn g B k1 w = clampedAgeFn g B k2 w := by {
    intro a b hab heq
    have hb_lt := b.isLt
    exact ⟨A + 1 + a.val, A + 1 + b.val, by { omega }, by { omega }, by { omega },
      congrArg (fun s => s.1.val) heq,
      fun w hw => congrArg Fin.val (congrFun (congrArg Prod.snd heq) ⟨w, Nat.lt_succ_of_le hw⟩)⟩
  }
  rcases lt_trichotomy i1.val i2.val with hlt | hval_eq | hgt_v
  · exact extract_pair i1 i2 hlt henc_eq
  · exact False.elim (hne (Fin.ext hval_eq))
  · exact extract_pair i2 i1 hgt_v henc_eq.symm
}

/-- **Finite Upper Bound on Post-Zero Zero-Free Windows (`IsVanEckFrom`)**:
For ANY `IsVanEckFrom g M_0` (no `2`-freeness assumed!) containing a zero `g z_0 = 0` at
`M_0 < z_0 ≤ A`, every zero-free window `(A, A + W]` satisfies
`W ≤ 2 * (prefixMaxFn g A + 1) ^ (prefixMaxFn g A + 2) + 1`. -/
theorem isVanEckFrom_zero_free_window_length_bound (g : ℕ → ℕ) (M_0 z_0 A W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz_gt : M_0 < z_0) (hz0 : g z_0 = 0) (hzA : z_0 ≤ A)
    (h_zf : ∀ n, A < n → n ≤ A + W → g n ≠ 0) :
    W ≤ 2 * (prefixMaxFn g A + 1) ^ (prefixMaxFn g A + 2) + 1 := by {
  by_contra hgt
  let B := prefixMaxFn g A
  let S_card := (B + 1) ^ (B + 2)
  have hgt_S : 2 * S_card + 2 ≤ W := by {
    change ¬ W ≤ 2 * S_card + 1 at hgt
    omega
  }
  have hbnd_win := (isVanEckFrom_zero_free_window_bounds g M_0 A W h_rec (by { omega }) h_zf).1
  rcases clamped_state_collision_in_window g A W B hgt_S hbnd_win with
    ⟨k1, k2, hk1_ge, hk_lt, hk2_le, hcur, hst⟩
  have hper := isVanEckFrom_local_periodic_of_clamped_eq g M_0 B (A + W - 1) k1 k2 h_rec
    (by { omega }) (by { omega })
    (fun m hm1 hm2 => hbnd_win m (by { omega }) (by { omega })) hcur hst
  exact isVanEckFrom_local_period_impossible_of_zero g M_0 z_0 (k1 - (z_0 - 1))
    h_rec hz_gt hz0 k2 (k2 - k1) (by { omega }) (by { omega }) (by { omega })
    (fun j hj => by {
      have ha_j : z_0 - 1 + (k1 - (z_0 - 1)) + j = k1 + j := by { omega }
      rw [ha_j]
      exact (hper j (by { omega }) (by { omega })).1
    })
}

/-- **Unconditional Finite Upper Bound on Every Zero-Free Window in Van Eck**:
For every `a ≥ 1`, any zero-free window `(a, a + W]` of `vanEckNthTerm` satisfies
`W ≤ 2 * (prefixMaxFn vanEckNthTerm a + 1) ^ (prefixMaxFn vanEckNthTerm a + 2) + 1`. -/
theorem vanEck_zero_free_window_upper_bound (a W : ℕ) (ha : 1 ≤ a)
    (h_zf : ∀ n, a < n → n ≤ a + W → vanEckNthTerm n ≠ 0) :
    W ≤ 2 * (prefixMaxFn vanEckNthTerm a + 1) ^ (prefixMaxFn vanEckNthTerm a + 2) + 1 := by {
  have hz1 : vanEckNthTerm 1 = 0 := rfl
  exact isVanEckFrom_zero_free_window_length_bound vanEckNthTerm 0 1 a W
    (vanEckNthTerm_isVanEckFrom 0) (by { decide }) hz1 ha h_zf
}

/-- Bounded post-cut zero-free windows force a linear lower bound on zero count: if every
window `(a, a + W]` (`M ≤ a`) contains a zero, then `(M, M + K * W]` contains at least `K` zeros. -/
theorem bounded_zero_gaps_lower_bounds_zero_count (g : ℕ → ℕ) (M W : ℕ)
    (h_hit : ∀ a ≥ M, ∃ n, a < n ∧ n ≤ a + W ∧ g n = 0) (K : ℕ) :
    K ≤ ((Finset.Ioc M (M + K * W)).filter (fun n => g n = 0)).card := by {
  induction K with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rcases h_hit (M + k * W) (by { omega }) with ⟨n0, hn0_gt, hn0_le, hn0_z⟩
    let prev := (Finset.Ioc M (M + k * W)).filter (fun n => g n = 0)
    let curr := (Finset.Ioc M (M + (k + 1) * W)).filter (fun n => g n = 0)
    have hnot : n0 ∉ prev := by {
      intro hmem
      have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1
      omega
    }
    have hsub : insert n0 prev ⊆ curr := by {
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxp
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by { omega }, ?_⟩, hn0_z⟩
        have hmul : M + (k + 1) * W = M + k * W + W := by { ring }
        omega
      · have hxf := Finset.mem_filter.mp hxp
        have hxi := Finset.mem_Ioc.mp hxf.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxi.1, ?_⟩, hxf.2⟩
        have hmul : M + (k + 1) * W = M + k * W + W := by { ring }
        omega
    }
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    change k ≤ prev.card at ih
    change k + 1 ≤ curr.card
    omega
}

/-- **Sublinear Zeros Force Arbitrarily Long Post-Cut Zero-Free Windows**:
If for every block size `W ≥ 1` and cut `M`, some multiple `K * W` has fewer than `K` zeros in
`(M, M + K * W]` (automatic whenever `zeros(N) / N → 0`), then `g` admits zero-free windows
`(a, a + W]` of EVERY length `W` beyond EVERY threshold `M`. -/
theorem sublinear_zeros_implies_unbounded_zero_free_windows (g : ℕ → ℕ)
    (h_sublin : ∀ W ≥ 1, ∀ M, ∃ K,
      ((Finset.Ioc M (M + K * W)).filter (fun n => g n = 0)).card < K)
    (M W : ℕ) :
    ∃ a ≥ M, ∀ n, a < n → n ≤ a + W → g n ≠ 0 := by {
  by_cases hW0 : W = 0
  · refine ⟨M, le_refl M, fun n hn1 hn2 => ?_⟩
    omega
  · by_contra h_none
    have h_hit : ∀ a ≥ M, ∃ n, a < n ∧ n ≤ a + W ∧ g n = 0 := by {
      intro a ha
      by_contra h_zf
      exact h_none ⟨a, ha, fun n hn1 hn2 hz => h_zf ⟨n, hn1, hn2, hz⟩⟩
    }
    rcases h_sublin W (by { omega }) M with ⟨K, hK_lt⟩
    have hK_le := bounded_zero_gaps_lower_bounds_zero_count g M W h_hit K
    omega
}

/-!
## Section 5. Surjectivity, Recurrence (`NoDeadIndices ↔ AllSeenRecur`) & Record Zero-Gap Bridges
-/

/-- Surjectivity of `vanEckNthTerm` onto `ℕ` (open conjecture on OEIS A181391). -/
def VanEckSurjective : Prop :=
  ∀ v : ℕ, ∃ m : ℕ, vanEckNthTerm m = v

/-- Strong (tail) surjectivity: every natural number appears infinitely often in `vanEckNthTerm`. -/
def VanEckTailSurjective : Prop :=
  ∀ v N : ℕ, ∃ m > N, vanEckNthTerm m = v

/-- Universal recurrence of seen values: every value appearing once appears infinitely often. -/
def VanEckAllSeenRecur : Prop :=
  ∀ v : ℕ, (∃ k : ℕ, vanEckNthTerm k = v) → ∀ N : ℕ, ∃ m > N, vanEckNthTerm m = v

/-- No-dead-indices property: every occurrence at index `m` eventually recurs at some `q > m`. -/
def VanEckNoDeadIndices : Prop :=
  ∀ m : ℕ, ∃ q > m, vanEckNthTerm q = vanEckNthTerm m

/-- **Equivalence of `VanEckNoDeadIndices` and `VanEckAllSeenRecur`**. -/
theorem vanEckNoDeadIndices_iff_allSeenRecur :
    VanEckNoDeadIndices ↔ VanEckAllSeenRecur := by {
  constructor
  · intro h_nd v hv N
    rcases hv with ⟨k, hk⟩
    have step_ge : ∀ d, ∃ m ≥ k + d, vanEckNthTerm m = v := by {
      intro d
      induction d with
      | zero => exact ⟨k, le_refl k, hk⟩
      | succ d ih =>
        rcases ih with ⟨m, hm_ge, hm_eq⟩
        rcases h_nd m with ⟨q, hq_gt, hq_eq⟩
        exact ⟨q, by { omega }, hq_eq.trans hm_eq⟩
    }
    rcases step_ge (N + 1) with ⟨m, hm_ge, hm_eq⟩
    exact ⟨m, by { omega }, hm_eq⟩
  · intro h_rec m
    exact h_rec (vanEckNthTerm m) ⟨m, rfl⟩ m
}

/-- **Decomposition of Tail Surjectivity**: `VanEckTailSurjective` holds iff `vanEckNthTerm` is
surjective AND every seen value recurs infinitely often. -/
theorem vanEckTailSurjective_iff_surjective_and_allSeenRecur :
    VanEckTailSurjective ↔ (VanEckSurjective ∧ VanEckAllSeenRecur) := by {
  constructor
  · intro h_tail
    refine ⟨fun v => ?_, fun v _ N => h_tail v N⟩
    rcases h_tail v 0 with ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨h_surj, h_rec⟩ v N
    exact h_rec v (h_surj v) N
}

/-- **Bridge (`AllSeenRecur → InfiniteTwos`)**: since `vanEckNthTerm 4 = 2`, universal recurrence
of seen values unconditionally implies `InfiniteTwos`. -/
theorem allSeenRecur_implies_infinite_twos (h : VanEckAllSeenRecur) : InfiniteTwos := by {
  have h4 : vanEckNthTerm 4 = 2 := rfl
  exact h 2 ⟨4, h4⟩
}

/-- **Bridge (`NoDeadIndices → InfiniteTwos ∧ InfiniteOnes`)**: if no index is permanently last
for its value, then both `2` and `1` occur infinitely often. -/
theorem noDeadIndices_implies_infinite_twos_and_ones (h : VanEckNoDeadIndices) :
    InfiniteTwos ∧ ∀ N, ∃ m > N, vanEckNthTerm m = 1 := by {
  have h_all := vanEckNoDeadIndices_iff_allSeenRecur.mp h
  have h2 : vanEckNthTerm 2 = 1 := rfl
  exact ⟨allSeenRecur_implies_infinite_twos h_all, h_all 1 ⟨2, h2⟩⟩
}

/-- Explicit witness sequence `[0, 0, 1, 0, 2, 3, 3, 0, 4, 4, 0, 5, 5, 0, ...]` for static
independence of `VanEckSurjective` from `InfiniteTwos`. -/
def staticSurjTwoFreeSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | k + 5 => if k % 3 = 2 then 0 else k / 3 + 3

lemma staticSurjTwoFreeSeq_no_step_two (i : ℕ) (hi : 2 ≤ i) :
    staticSurjTwoFreeSeq i ≠ staticSurjTwoFreeSeq (i + 2) := by {
  by_cases hi4 : i ≤ 4
  · interval_cases i
    · decide
    · decide
    · decide
  · let k := i - 5
    have hi2_eq : i + 2 = (k + 2) + 5 := by { omega }
    have hi_eq : i = k + 5 := by { omega }
    rw [hi2_eq, hi_eq]
    change (if k % 3 = 2 then 0 else k / 3 + 3) ≠
      (if (k + 2) % 3 = 2 then 0 else (k + 2) / 3 + 3)
    split_ifs with h1 h2 h2'
    · omega
    · omega
    · omega
    · omega
}

/-- **Static Surjectivity Independence Theorem**: without post-cut `IsVanEckFrom` dynamics,
`staticSurjTwoFreeSeq` agrees with `vanEckNthTerm` on `0..4`, is surjective onto `ℕ`, has
infinitely many `0`s, is `2`-free after `4`, and avoids all step-`2` repeats `f i = f (i + 2)`
from `i = 2` onward. -/
theorem static_surjective_two_free_tail_exists :
    (∀ n ≤ 4, staticSurjTwoFreeSeq n = vanEckNthTerm n) ∧
      (∀ v : ℕ, ∃ m : ℕ, staticSurjTwoFreeSeq m = v) ∧
      (∀ K : ℕ, ∃ z > K, staticSurjTwoFreeSeq z = 0) ∧
      (∀ m > 4, staticSurjTwoFreeSeq m ≠ 2) ∧
      (∀ i ≥ 2, staticSurjTwoFreeSeq i ≠ staticSurjTwoFreeSeq (i + 2)) := by {
  refine ⟨?_, ?_, ?_, ?_, staticSurjTwoFreeSeq_no_step_two⟩
  · intro n hn
    interval_cases n
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · intro v
    match v with
    | 0 => exact ⟨0, rfl⟩
    | 1 => exact ⟨2, rfl⟩
    | 2 => exact ⟨4, rfl⟩
    | w + 3 =>
      refine ⟨3 * w + 5, ?_⟩
      change (if (3 * w) % 3 = 2 then 0 else (3 * w) / 3 + 3) = w + 3
      split_ifs with hmod
      · omega
      · omega
  · intro K
    refine ⟨3 * K + 7, by { omega }, ?_⟩
    change (if (3 * K + 2) % 3 = 2 then 0 else (3 * K + 2) / 3 + 3) = 0
    split_ifs with hmod
    · rfl
    · omega
  · intro m hm
    let k := m - 5
    have hm_eq : m = k + 5 := by { omega }
    rw [hm_eq]
    change (if k % 3 = 2 then 0 else k / 3 + 3) ≠ 2
    split_ifs with hmod
    · decide
    · omega
}

/-- **No-Twos Consecutive-Zero Gap Confinement**: in a `2`-free tail (`∀ m > N_0, a(m) ≠ 2`),
every consecutive-zero gap `z - z_prev` (`N_0 < z + 3`) MUST have already appeared in `[0, z]`,
and therefore cannot exceed `prefixMaxFn vanEckNthTerm z`. -/
theorem no_twos_consec_zero_gap_seen_and_bounded (N_0 z_prev z : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2)
    (hz_prev : vanEckNthTerm z_prev = 0) (hz : vanEckNthTerm z = 0)
    (h_lt : z_prev < z) (h_gap : ∀ k, z_prev < k → k < z → vanEckNthTerm k ≠ 0)
    (hN : N_0 < z + 3) :
    (∃ j ≤ z, vanEckNthTerm j = z - z_prev) ∧ z - z_prev ≤ prefixMaxFn vanEckNthTerm z := by {
  have hdist := gap_between_zeros z z_prev hz (by { omega }) hz_prev h_lt h_gap
  have hex : ∃ j ≤ z, vanEckNthTerm j = z - z_prev := by {
    by_contra h_none
    have hz2 : vanEckNthTerm (z + 2) = 0 := (vanEck_mth_term_eq_zero_iff_prev_term_new z).mpr
      (fun j hj heq => h_none ⟨j, by { omega }, heq.trans hdist⟩)
    have htwo : vanEckNthTerm (z + 3) = 2 := eq_add_two_implies_next_two z (hz.trans hz2.symm)
    exact h_no_twos (z + 3) hN htwo
  }
  rcases hex with ⟨j, hj_le, hj_eq⟩
  have hpm := le_prefixMaxFn_and_mono vanEckNthTerm
  refine ⟨⟨j, hj_le, hj_eq⟩, ?_⟩
  rw [← hj_eq]
  exact le_trans (hpm.1 j) (hpm.2 j z hj_le)
}

/-- **Bridge (`InfiniteRecordZeroGaps → InfiniteTwos`)**: if infinitely many consecutive-zero gaps
exceed the running prefix maximum at `z`, then `InfiniteTwos` holds unconditionally. -/
theorem infinite_record_zero_gaps_implies_infinite_twos
    (h_rec_zg : ∀ N, ∃ z_prev z, N < z ∧ z_prev < z ∧
      vanEckNthTerm z_prev = 0 ∧ vanEckNthTerm z = 0 ∧
      (∀ k, z_prev < k → k < z → vanEckNthTerm k ≠ 0) ∧
      prefixMaxFn vanEckNthTerm z < z - z_prev) :
    InfiniteTwos := by {
  intro N
  by_contra h_not
  push Not at h_not
  rcases h_rec_zg N with ⟨z_prev, z, hz_gt, h_lt, hzp, hz, h_gap, h_gt_pm⟩
  have hb := (no_twos_consec_zero_gap_seen_and_bounded N z_prev z h_not hzp hz h_lt h_gap
    (by { omega })).2
  omega
}

/-!
## Section 6. Value-Recurrence, Short-Gap Bridges & Sliding-Window Characterizations
-/

/-- Since `(1, 1)` is unconditionally impossible in Van Eck, any two occurrences of `1` at
distance `≤ 2` (`p < q ≤ p + 2`) have exact distance `2` and emit `vanEckNthTerm (q + 1) = 2`. -/
theorem one_dist_le_two_emits_two (p q : ℕ) (hpq : p < q) (hle : q - p ≤ 2)
    (hp : vanEckNthTerm p = 1) (hq : vanEckNthTerm q = 1) :
    q = p + 2 ∧ vanEckNthTerm (q + 1) = 2 := by {
  have hne1 : q ≠ p + 1 := by {
    intro heq
    rw [heq] at hq
    exact vanEck_no_consecutive_ones p ⟨hp, hq⟩
  }
  have hq_eq : q = p + 2 := by { omega }
  refine ⟨hq_eq, ?_⟩
  rw [hq_eq] at hq ⊢
  exact eq_add_two_implies_next_two p (hp.trans hq.symm)
}

/-- **Bridge**: infinitely many pairs of `1`s within distance `≤ 2` forces `InfiniteTwos`. -/
theorem infinite_short_one_returns_implies_infinite_twos
    (h : ∀ N, ∃ p q, N < p ∧ p < q ∧ q - p ≤ 2 ∧ vanEckNthTerm p = 1 ∧ vanEckNthTerm q = 1) :
    InfiniteTwos := by {
  intro N
  rcases h N with ⟨p, q, hpN, hpq, hle, hp1, hq1⟩
  have h2 := (one_dist_le_two_emits_two p q hpq hle hp1 hq1).2
  exact ⟨q + 1, by { omega }, h2⟩
}

/-- **Bridge**: infinitely many pairs of `0`s (`p ≥ 1`) within distance `≤ 2` forces `InfiniteTwos`
(since consecutive zeros after index `1` are impossible). -/
theorem zero_dist_le_two_emits_two (p q : ℕ) (hp1 : 1 ≤ p) (hpq : p < q) (hle : q - p ≤ 2)
    (hp : vanEckNthTerm p = 0) (hq : vanEckNthTerm q = 0) :
    q = p + 2 ∧ vanEckNthTerm (q + 1) = 2 := by {
  have hne1 : q ≠ p + 1 := by {
    intro heq
    have hdist := vanEck_distance_to_prev_zero (p - 1) (by {
      have hs : p - 1 + 1 = p := by { omega }
      rw [hs]
      exact hp
    })
    have hs2 : p - 1 + 2 = q := by { omega }
    have hs1 : p - 1 + 1 = p := by { omega }
    rw [hs2, hs1, hq] at hdist
    have hle_lz : lastZero (p - 1) ≤ p - 1 := lastZero_le (p - 1)
    omega
  }
  have hq_eq : q = p + 2 := by { omega }
  refine ⟨hq_eq, ?_⟩
  rw [hq_eq] at hq ⊢
  exact eq_add_two_implies_next_two p (hp.trans hq.symm)
}

/-- **Sliding-Window Non-Injectivity Equivalence (`1 ≤ K`)**:
`vanEckNthTerm` takes values in `[1, K]` infinitely often iff infinitely many windows `[i, i + K]`
of length `K + 1` contain a repeated value! -/
theorem infinite_le_K_iff_noninjective_windows (K : ℕ) :
    (∀ N, ∃ m > N, 1 ≤ vanEckNthTerm m ∧ vanEckNthTerm m ≤ K) ↔
      (∀ N, ∃ i > N, ∃ x y, i ≤ x ∧ x < y ∧ y ≤ i + K ∧
        vanEckNthTerm x = vanEckNthTerm y) := by {
  classical
  constructor
  · intro h N
    rcases h (N + K + 2) with ⟨m, hm_gt, hm1, hmK⟩
    have hc := isConsecOcc_of_pos_term m hm1
    let x := m - 1 - vanEckNthTerm m
    let y := m - 1
    exact ⟨x, by { omega }, x, y, le_refl x, hc.2.2.1.1, by { omega }, hc.2.2.1.2.1⟩
  · intro h N
    rcases h N with ⟨i, hi_gt, x, y, hix, hxy, hyK, heq⟩
    have hex : ∃ q, x < q ∧ vanEckNthTerm q = vanEckNthTerm x := ⟨y, hxy, heq.symm⟩
    let y' := Nat.find hex
    have hy'_sp := Nat.find_spec hex
    have hy'_le : y' ≤ y := Nat.find_min' hex ⟨hxy, heq.symm⟩
    have hgap := collision_next_eq_gap_of_consec x y' hy'_sp.1 hy'_sp.2.symm
      (fun k hk1 hk2 hk_eq => Nat.find_min hex hk2 ⟨hk1, hk_eq.trans hy'_sp.2⟩)
    refine ⟨y' + 1, by { omega }, ?_, ?_⟩
    · rw [hgap]
      have hlt := hy'_sp.1
      omega
    · rw [hgap]
      have hlt := hy'_sp.1
      omega
}

/-- **`{1, 2}` Non-Injective Triple Equivalence**: `1` or `2` appears infinitely often in Van Eck
iff infinitely many length-`3` windows `[i, i + 2]` are non-injective. -/
theorem infinite_ones_or_twos_iff_noninjective_triples :
    (∀ N, ∃ m > N, vanEckNthTerm m = 1 ∨ vanEckNthTerm m = 2) ↔
      (∀ N, ∃ i > N, ∃ x y, i ≤ x ∧ x < y ∧ y ≤ i + 2 ∧
        vanEckNthTerm x = vanEckNthTerm y) := by {
  rw [← infinite_le_K_iff_noninjective_windows 2]
  constructor
  · intro h N
    rcases h N with ⟨m, hm_gt, h12⟩
    exact ⟨m, hm_gt, by { omega }, by { omega }⟩
  · intro h N
    rcases h N with ⟨m, hm_gt, h1, h2⟩
    exact ⟨m, hm_gt, by { omega }⟩
}

/-- **Pigeonhole Bridge from Bounded Windows**: if infinitely many windows `[i, i + B + 1]` take
values `≤ B`, then `vanEckNthTerm` hits `[1, B + 1]` infinitely often. -/
theorem bounded_windows_imply_infinite_small_terms (B : ℕ)
    (h_win : ∀ N, ∃ i > N, ∀ u ≤ B + 1, vanEckNthTerm (i + u) ≤ B) :
    ∀ N, ∃ m > N, 1 ≤ vanEckNthTerm m ∧ vanEckNthTerm m ≤ B + 1 := by {
  rw [infinite_le_K_iff_noninjective_windows (B + 1)]
  intro N
  rcases h_win N with ⟨i, hi_gt, hbnd⟩
  let fn : Fin (B + 2) → Fin (B + 1) := fun u =>
    ⟨vanEckNthTerm (i + u.val), Nat.lt_succ_of_le (hbnd u.val (by {
      have hu := u.isLt
      omega
    }))⟩
  have hnot_inj : ¬ Function.Injective fn := by {
    intro hinj
    have hle := Fintype.card_le_of_injective fn hinj
    simp only [Fintype.card_fin] at hle
    omega
  }
  rcases Function.not_injective_iff.mp hnot_inj with ⟨u1, u2, heq, hne⟩
  have hval : vanEckNthTerm (i + u1.val) = vanEckNthTerm (i + u2.val) := congrArg Fin.val heq
  have hu1 := u1.isLt
  have hu2 := u2.isLt
  rcases lt_trichotomy u1.val u2.val with hlt | hveq | hgt
  · exact ⟨i, hi_gt, i + u1.val, i + u2.val, by { omega }, by { omega }, by { omega }, hval⟩
  · exact False.elim (hne (Fin.ext hveq))
  · exact ⟨i, hi_gt, i + u2.val, i + u1.val, by { omega }, by { omega }, by { omega }, hval.symm⟩
}

/-- **Master Equivalence Theorem (`Road 10`)**: four exact dynamical reformulations of
`InfiniteTwos`, paired with the sufficient post-cut `2`-free tail / zero-cut refutation bridge. -/
theorem road10_infinite_twos_equivalences :
    (InfiniteTwos ↔ ∀ N, ∃ i > N, vanEckNthTerm i = vanEckNthTerm (i + 2)) ∧
      (InfiniteTwos ↔ ∀ N, ∃ p q, N < q + 1 ∧ IsConsecOcc p q ∧ q - p = 2) ∧
      (InfiniteTwos ↔ InfinitelyManyResonances ∨ InfiniteNewZeroGaps) ∧
      ((∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) → InfiniteTwos) := by {
  exact ⟨infiniteTwos_iff_infinite_step_two_repeats,
    infinite_twos_iff_infinite_len_two_links,
    infiniteTwos_iff_resonances_or_new_zero_gaps,
    infinite_twos_of_zero_cut_refuted⟩
}
