/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 07.03: `{2, 4, ..., 2K}`-Free Same-Parity Return Spacing (`≥ 2K + 2`),
`(K + 1)`-Window Subtrack Injectivity, and Sharp Run-Span Bounds.
-/
import Roads.Road07_ParityCascadeAndEvens

namespace R07Sub03

/-- Post-`A` avoidance of the first `K` positive even integers `{2, 4, ..., 2 * K}`. -/
def NoSmallPosEvensFrom (g : ℕ → ℕ) (A K : ℕ) : Prop :=
  ∀ m ≥ A, ∀ j, 1 ≤ j → j ≤ K → g m ≠ 2 * j

/-- Equivalence of `NoSmallPosEvensFrom g A K` with `2 * K + 2 ≤ g m` on positive evens,
monotonicity in `(A, K)`, and embedding of `OnlyOddsAndZerosFrom`. -/
lemma noSmallPosEvensFrom_iff_even_floor (g : ℕ → ℕ) (A K : ℕ) :
    (NoSmallPosEvensFrom g A K ↔ ∀ m ≥ A, 0 < g m → g m % 2 = 0 → 2 * K + 2 ≤ g m) ∧
      (∀ A' K', A ≤ A' → K' ≤ K → NoSmallPosEvensFrom g A K → NoSmallPosEvensFrom g A' K') ∧
      (∀ N_0, OnlyOddsAndZerosFrom g N_0 → NoSmallPosEvensFrom g (N_0 + 1) K) := by {
  refine ⟨⟨fun h m hm hpos hev => ?_, fun h m hm j hj1 hjK heq => ?_⟩,
    fun A' K' hA hK h m hm j hj1 hjK => h m (by { omega }) j hj1 (by { omega }),
    fun N_0 hodds m hm j hj1 _ heq => ?_⟩
  · by_contra hlt
    exact h m hm (g m / 2) (by { omega }) (by { omega }) (by { omega })
  · have hge := h m hm (by { omega }) (by { omega })
    omega
  · rcases hodds m (by { omega }) with h0 | h1
    · omega
    · omega
}

/-- **Same-Parity Return Spacing (`≥ 2 * K + 2`)**: same-parity consecutive occurrences `(p, q)`
have distance `≥ 2 * K + 2`, and same-parity positive links satisfy `2 * K + 2 ≤ g (m + 1)`. -/
theorem isVanEckFrom_same_parity_consec_dist_ge (g : ℕ → ℕ) (M_0 A K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_noev : NoSmallPosEvensFrom g A K) :
    (∀ p q, M_0 ≤ q → A ≤ q + 1 → p < q → p % 2 = q % 2 → g p = g q →
        (∀ k, p < k → k < q → g k ≠ g q) → g (q + 1) = q - p ∧ 2 * K + 2 ≤ q - p) ∧
      (∀ m, M_0 ≤ m → A ≤ m + 1 → 0 < g (m + 1) →
        (m - g (m + 1)) % 2 = m % 2 → 2 * K + 2 ≤ g (m + 1)) := by {
  have hfl := (noSmallPosEvensFrom_iff_even_floor g A K).1.mp h_noev
  refine ⟨fun p q hqM hqA hlt hpar heq hno => ?_, fun m hmM hmA hpos hpar => ?_⟩
  · have hg := isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec hqM hlt heq hno
    have hge := hfl (q + 1) hqA (by { omega }) (by { omega })
    exact ⟨hg, by { omega }⟩
  · have hle := (isVanEckFrom_pos_link g M_0 m h_rec hmM hpos).1
    exact hfl (m + 1) hmA hpos (by { omega })
}

/-- **Opposite-Parity Shield Dichotomy**: for same-parity `p < q` (`max M_0 A ≤ p`, `g p = g q`),
either `2 * K + 2 ≤ q - p` or opposite-parity shields `r_1 ≤ r_2` split `q - p` into odd gaps. -/
theorem isVanEckFrom_same_parity_shield_dichotomy (g : ℕ → ℕ) (M_0 A K p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_noev : NoSmallPosEvensFrom g A K)
    (hp : max M_0 A ≤ p) (hlt : p < q) (hpar : p % 2 = q % 2) (heq : g p = g q) :
    2 * K + 2 ≤ q - p ∨
      ∃ r_1 r_2, p < r_1 ∧ r_1 ≤ r_2 ∧ r_2 < q ∧ r_1 % 2 ≠ p % 2 ∧ r_2 % 2 ≠ q % 2 ∧
        g r_1 = g p ∧ g r_2 = g q ∧ g (r_1 + 1) = r_1 - p ∧ g (q + 1) = q - r_2 ∧
        g (r_1 + 1) % 2 = 1 ∧ g (q + 1) % 2 = 1 ∧
        g (r_1 + 1) + g (q + 1) ≤ q - p ∧ q - p ≤ 2 * K := by {
  classical
  by_cases hge : 2 * K + 2 ≤ q - p
  · exact Or.inl hge
  · right
    have h_ex : ∃ r, p < r ∧ r ≤ q ∧ g r = g p := ⟨q, hlt, le_rfl, heq.symm⟩
    let r_1 := Nat.find h_ex
    have hr1_sp := Nat.find_spec h_ex
    have hr1_no : ∀ k, p < k → k < r_1 → g k ≠ g r_1 := fun k hpk hkr hk =>
      Nat.find_min h_ex hkr ⟨hpk, by { omega }, hk.trans hr1_sp.2.2⟩
    have hg_r1 := isVanEckFrom_eq_gap_of_consec g M_0 p r_1 h_rec
      (by { omega }) hr1_sp.1 hr1_sp.2.2.symm hr1_no
    have hr1_par : r_1 % 2 ≠ p % 2 := fun hsame => hge (le_trans
      ((isVanEckFrom_same_parity_consec_dist_ge g M_0 A K h_rec h_noev).1 p r_1
        (by { omega }) (by { omega }) hr1_sp.1 hsame.symm hr1_sp.2.2.symm hr1_no).2 (by { omega }))
    have hr1_lt_q : r_1 < q := lt_of_le_of_ne hr1_sp.2.1 (fun h => hr1_par (h ▸ hpar.symm))
    have hq_pos : 0 < g (q + 1) :=
      (isVanEckFrom_pos_iff_seen g M_0 q h_rec (by { omega })).mpr ⟨p, hlt, heq⟩
    have hq_lk := isVanEckFrom_pos_link g M_0 q h_rec (by { omega }) hq_pos
    have hr1_le_r2 : r_1 ≤ q - g (q + 1) :=
      not_lt.mp (fun hgt => hq_lk.2.2 r_1 hgt hr1_lt_q (hr1_sp.2.2.trans heq))
    have hfl := (noSmallPosEvensFrom_iff_even_floor g A K).1.mp h_noev (q + 1) (by { omega }) hq_pos
    exact ⟨r_1, q - g (q + 1), hr1_sp.1, hr1_le_r2, by { omega }, hr1_par, by { omega },
      hr1_sp.2.2, hq_lk.2.1, hg_r1, by { omega }, by { omega }, by { omega },
      by { omega }, by { omega }⟩
}

/-- **Unshielded & Odd-Floor Same-Parity Spacing (`≥ 2 * K + 2`)**: same-parity `p < q` with
`g p = g q` satisfy `2 * K + 2 ≤ q - p` when unshielded, odd-floored (`> K`), or `2*K ≤ g(q+1)`. -/
theorem isVanEckFrom_same_parity_dist_ge_of_unshielded (g : ℕ → ℕ) (M_0 A K p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_noev : NoSmallPosEvensFrom g A K)
    (hp : max M_0 A ≤ p) (hlt : p < q) (hpar : p % 2 = q % 2) (heq : g p = g q)
    (h_cond : (∀ r, p < r → r < q → r % 2 ≠ p % 2 → g r ≠ g p) ∨
      (∀ m, p + 2 ≤ m → m ≤ q + 1 → g m % 2 = 1 → K < g m) ∨ 2 * K ≤ g (q + 1)) :
    2 * K + 2 ≤ q - p := by {
  rcases isVanEckFrom_same_parity_shield_dichotomy g M_0 A K p q h_rec h_noev hp hlt hpar heq with
    hge | ⟨r_1, r_2, hpr1, hr12, hr2q, hr1p, _, hgr1, _, hgap1, hgap2, hodd1, hodd2, hsum, hle2K⟩
  · exact hge
  · exfalso
    rcases h_cond with h_nosh | h_oddf | h_bigq
    · exact h_nosh r_1 hpr1 (lt_of_le_of_lt hr12 hr2q) hr1p hgr1
    · have hk1 := h_oddf (r_1 + 1) (by { omega }) (by { omega }) hodd1
      have hk2 := h_oddf (q + 1) (by { omega }) le_rfl hodd2
      omega
    · omega
}

/-- **`(K + 1)`-Window Subtrack Injectivity**: `K + 1` consecutive even-subtrack or odd-subtrack
terms are pairwise distinct whenever unshielded by the opposite subtrack or odd gaps exceed `K`. -/
theorem isVanEckFrom_subtracks_window_injective (g : ℕ → ℕ) (M_0 A K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_noev : NoSmallPosEvensFrom g A K) :
    (∀ k, max M_0 A ≤ 2 * k →
      ((∀ t ≤ K, ∀ s < K, g (2 * (k + s) + 1) ≠ g (2 * (k + t))) ∨
        (∀ m, 2 * k + 2 ≤ m → m ≤ 2 * (k + K) + 1 → g m % 2 = 1 → K < g m)) →
      Function.Injective (fun t : Fin (K + 1) => g (2 * (k + t.val))) ∧
        ((Finset.range (K + 1)).image (fun t => g (2 * (k + t)))).card = K + 1) ∧
    (∀ k, max M_0 A ≤ 2 * k + 1 →
      ((∀ t ≤ K, ∀ s < K, g (2 * (k + s + 1)) ≠ g (2 * (k + t) + 1)) ∨
        (∀ m, 2 * k + 3 ≤ m → m ≤ 2 * (k + K) + 2 → g m % 2 = 1 → K < g m)) →
      Function.Injective (fun t : Fin (K + 1) => g (2 * (k + t.val) + 1)) ∧
        ((Finset.range (K + 1)).image (fun t => g (2 * (k + t) + 1))).card = K + 1) := by {
  have hmk : ∀ f : ℕ → ℕ, (∀ a b, a < b → b ≤ K → f a ≠ f b) →
      Function.Injective (fun t : Fin (K + 1) => f t.val) ∧
        ((Finset.range (K + 1)).image f).card = K + 1 := fun f hne => by {
    have hinj : Function.Injective (fun t : Fin (K + 1) => f t.val) := fun a b hab => by {
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact False.elim (hne a.val b.val hlt (by { omega }) hab)
      · exact Fin.ext heq
      · exact False.elim (hne b.val a.val hgt (by { omega }) hab.symm)
    }
    refine ⟨hinj, ?_⟩
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => congrArg Fin.val
      (hinj (a₁ := ⟨a, Finset.mem_range.mp ha⟩) (a₂ := ⟨b, Finset.mem_range.mp hb⟩) hab)),
      Finset.card_range]
  }
  refine ⟨fun k hk hcond => hmk (fun t => g (2 * (k + t))) (fun a b hlt hbK hab => ?_),
    fun k hk hcond => hmk (fun t => g (2 * (k + t) + 1)) (fun a b hlt hbK hab => ?_)⟩
  · have hd := isVanEckFrom_same_parity_dist_ge_of_unshielded g M_0 A K (2 * (k + a)) (2 * (k + b))
      h_rec h_noev (by { omega }) (by { omega }) (by { omega }) hab
      (hcond.imp (fun h1 r hpr hrq hrp => (by { omega } : r = 2 * (k + (r / 2 - k)) + 1) ▸
        h1 a (by { omega }) (r / 2 - k) (by { omega }))
        (fun h2 => Or.inl (fun m hm1 hm2 => h2 m (by { omega }) (by { omega }))))
    omega
  · have hd := isVanEckFrom_same_parity_dist_ge_of_unshielded g M_0 A K (2 * (k + a) + 1)
      (2 * (k + b) + 1) h_rec h_noev (by { omega }) (by { omega }) (by { omega }) hab
      (hcond.imp (fun h1 r hpr hrq hrp => (by { omega } : r = 2 * (k + (r / 2 - k - 1) + 1)) ▸
        h1 a (by { omega }) (r / 2 - k - 1) (by { omega }))
        (fun h2 => Or.inl (fun m hm1 hm2 => h2 m (by { omega }) (by { omega }))))
    omega
}

/-- **Parity-Forced Even-Gap Run Span**: across `2 * s + 2` consecutive occurrences of `v` with
`q (2 * s + 1) % 2 = q 0 % 2` and step floor `c`, at least one step preserves parity. -/
theorem isVanEckFrom_odd_steps_consec_same_parity_span (g : ℕ → ℕ) (M_0 A K v c s : ℕ)
    (q : ℕ → ℕ) (h_rec : IsVanEckFrom g M_0) (h_noev : NoSmallPosEvensFrom g A K)
    (hq0 : max M_0 A ≤ q 0) (h_val : ∀ t ≤ 2 * s + 1, g (q t) = v)
    (h_consec : ∀ t ≤ 2 * s, q t < q (t + 1) ∧ c ≤ q (t + 1) - q t ∧
      ∀ k, q t < k → k < q (t + 1) → g k ≠ v)
    (h_par : q (2 * s + 1) % 2 = q 0 % 2) :
    (2 * K + 2) + 2 * c * s ≤ q (2 * s + 1) - q 0 := by {
  have h_all_c : ∀ n ≤ 2 * s + 1, q 0 ≤ q n ∧ c * n ≤ q n - q 0 := fun n hn => by {
    induction n with
    | zero => exact ⟨le_rfl, by { simp }⟩
    | succ n' ih =>
      have h1 := ih (by { omega })
      have h2 := h_consec n' (by { omega })
      rw [Nat.mul_succ]
      exact ⟨by { omega }, by { omega }⟩
  }
  have h_ev : ∀ t ≤ 2 * s, q t % 2 = q (t + 1) % 2 → 2 * K + 2 ≤ q (t + 1) - q t := fun t ht hp =>
    have h0 := (h_all_c t (by { omega })).1
    have hlt := (h_consec t ht).1
    ((isVanEckFrom_same_parity_consec_dist_ge g M_0 A K h_rec h_noev).1 (q t) (q (t + 1))
      (by { omega }) (by { omega }) hlt hp
      ((h_val t (by { omega })).trans (h_val (t + 1) (by { omega })).symm)
      (fun k hk1 hk2 => (h_val (t + 1) (by { omega })).symm ▸ (h_consec t ht).2.2 k hk1 hk2)).2
  induction s with
  | zero => exact Nat.add_zero _ ▸ h_ev 0 le_rfl h_par.symm
  | succ s' ih =>
    have hc1 := h_consec (2 * s' + 1) (by { omega })
    have hc2 := h_consec (2 * s' + 2) (by { omega })
    change q (2 * s' + 1) < q (2 * s' + 2) ∧ c ≤ q (2 * s' + 2) - q (2 * s' + 1) ∧ _ at hc1
    change q (2 * s' + 2) < q (2 * s' + 3) ∧ c ≤ q (2 * s' + 3) - q (2 * s' + 2) ∧ _ at hc2
    change q (2 * s' + 3) % 2 = q 0 % 2 at h_par
    have hb1 := h_all_c (2 * s' + 1) (by { omega })
    rw [(by { ring } : c * (2 * s' + 1) = 2 * c * s' + c)] at hb1
    change (2 * K + 2) + 2 * c * (s' + 1) ≤ q (2 * s' + 3) - q 0
    rw [(by { ring } : 2 * c * (s' + 1) = 2 * c * s' + 2 * c)]
    by_cases hp1 : q (2 * s' + 1) % 2 = q 0 % 2
    · have hp := ih (fun t ht => h_val t (by { omega })) (fun t ht => h_consec t (by { omega }))
        hp1 (fun n hn => h_all_c n (by { omega })) (fun t ht => h_ev t (by { omega }))
      omega
    · by_cases hp2 : q (2 * s' + 1) % 2 = q (2 * s' + 2) % 2
      · have hd1 : 2 * K + 2 ≤ q (2 * s' + 2) - q (2 * s' + 1) :=
          h_ev (2 * s' + 1) (by { omega }) hp2
        omega
      · have hp23 : q (2 * s' + 2) % 2 = q (2 * s' + 3) % 2 := by { omega }
        have hd2 : 2 * K + 2 ≤ q (2 * s' + 3) - q (2 * s' + 2) :=
          h_ev (2 * s' + 2) (by { omega }) hp23
        omega
}

/-- **Unconditional Fixed-Symbol Run-Span Bound**: for any `(r + 1)`-element run of a fixed symbol
`v` under `1 ≤ K` and `(1, 1)`-freeness, `4 * (r / 2) + r % 2 ≤ q r - q 0` (sharp at `r = 1, 2`). -/
theorem isVanEckFrom_fixed_symbol_run_span (g : ℕ → ℕ) (M_0 A K v r : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_noev : NoSmallPosEvensFrom g A K) (hK1 : 1 ≤ K) (hq0 : max M_0 A ≤ q 0)
    (h_inc : ∀ a b, a < b → b ≤ r → q a < q b) (h_val : ∀ t ≤ r, g (q t) = v) :
    4 * (r / 2) + r % 2 ≤ q r - q 0 := by {
  have h_no2 : ∀ j > A - 1, g j ≠ 2 := fun j hj => h_noev j (by { omega }) 1 le_rfl hK1
  induction r using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have h01 := h_inc 0 1 (by { omega }) le_rfl
      omega
    | n' + 2 =>
      have h_ih := ih n' (by { omega }) (fun a b hab hb => h_inc a b hab (by { omega }))
        (fun t ht => h_val t (by { omega }))
      have h0n : q 0 ≤ q n' :=
        if hn0 : n' = 0 then hn0 ▸ le_rfl else le_of_lt (h_inc 0 n' (by { omega }) (by { omega }))
      have h01 := h_inc n' (n' + 1) (by { omega }) (by { omega })
      have h12 := h_inc (n' + 1) (n' + 2) (by { omega }) le_rfl
      have hne0 := isVanEckFrom_no_step_two_repeat g M_0 (A - 1) (q n') h_rec h_no11 h_no2
        (by { omega })
      have hne1 := isVanEckFrom_no_step_two_repeat g M_0 (A - 1) (q (n' + 1)) h_rec h_no11 h_no2
        (by { omega })
      have hstep4 : 4 ≤ q (n' + 2) - q n' := not_lt.mp (fun hlt4 => by {
        rcases (by { omega } : q (n' + 2) = q n' + 2 ∨ q (n' + 1) = q n' + 2 ∨
          q (n' + 2) = q (n' + 1) + 2) with hc1 | hc2 | hc3
        · exact hne0 ((h_val n' (by { omega })).trans (hc1 ▸ h_val (n' + 2) le_rfl).symm)
        · exact hne0 ((h_val n' (by { omega })).trans (hc2 ▸ h_val (n' + 1) (by { omega })).symm)
        · exact hne1 ((h_val (n' + 1) (by { omega })).trans (hc3 ▸ h_val (n' + 2) le_rfl).symm)
      })
      omega
}

/-- **Unshielded Same-Parity Run Span (`≥ r * (2 * K + 2)`)**: any `(r + 1)`-element same-parity
run of `v` avoiding opposite-parity `v` in `(q 0, q r)` satisfies `r * (2 * K + 2) ≤ q r - q 0`. -/
theorem isVanEckFrom_unshielded_same_parity_run_span (g : ℕ → ℕ) (M_0 A K v r : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_noev : NoSmallPosEvensFrom g A K) (hq0 : max M_0 A ≤ q 0)
    (h_inc : ∀ a b, a < b → b ≤ r → q a < q b) (h_val : ∀ t ≤ r, g (q t) = v)
    (hpar : ∀ t ≤ r, q t % 2 = q 0 % 2)
    (hnosh : ∀ s, q 0 < s → s < q r → s % 2 ≠ q 0 % 2 → g s ≠ v) :
    r * (2 * K + 2) ≤ q r - q 0 := by {
  induction r with
  | zero => simp
  | succ r' ih =>
    have hrr := h_inc r' (r' + 1) (by { omega }) le_rfl
    have h_prev := ih (fun a b hab hb => h_inc a b hab (by { omega }))
      (fun t ht => h_val t (by { omega })) (fun t ht => hpar t (by { omega }))
      (fun s hs1 hs2 => hnosh s hs1 (lt_trans hs2 hrr))
    have h0r : q 0 ≤ q r' :=
      if hr0 : r' = 0 then hr0 ▸ le_rfl else le_of_lt (h_inc 0 r' (by { omega }) (by { omega }))
    have hd := isVanEckFrom_same_parity_dist_ge_of_unshielded g M_0 A K (q r') (q (r' + 1))
      h_rec h_noev (by { omega }) hrr ((hpar r' (by { omega })).trans (hpar (r' + 1) le_rfl).symm)
      ((h_val r' (by { omega })).trans (h_val (r' + 1) le_rfl).symm)
      (Or.inl (fun s hs1 hs2 hsp => (h_val r' (by { omega })).symm ▸
        hnosh s (lt_of_le_of_lt h0r hs1) hs2 ((hpar r' (by { omega })) ▸ hsp)))
    rw [Nat.succ_mul]
    omega
}

/-- **Step-3 `1`s Predecessor-Gap Identity**: whenever `q_0 < q_1 < q_2` (`M_0 ≤ q_1`) are
consecutive `1`s and `g (q_2 + 3) = 1`, the preceding `1`-gaps satisfy `q_2 - q_1 = q_1 - q_0`. -/
lemma isVanEckFrom_step_three_ones_pred_gaps_eq (g : ℕ → ℕ) (M_0 q_0 q_1 q_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hq1 : M_0 ≤ q_1) (h01 : q_0 < q_1) (h12 : q_1 < q_2)
    (ho0 : g q_0 = 1) (ho1 : g q_1 = 1) (ho2 : g q_2 = 1)
    (hno01 : ∀ k, q_0 < k → k < q_1 → g k ≠ 1) (hno12 : ∀ k, q_1 < k → k < q_2 → g k ≠ 1)
    (ho3 : g (q_2 + 3) = 1) :
    q_2 - q_1 = q_1 - q_0 := by {
  have hg1 := isVanEckFrom_eq_gap_of_consec g M_0 q_0 q_1 h_rec hq1 h01 (ho0.trans ho1.symm)
    (fun k hk1 hk2 => ho1.symm ▸ hno01 k hk1 hk2)
  have hg2 := isVanEckFrom_eq_gap_of_consec g M_0 q_1 q_2 h_rec (by { omega }) h12
    (ho1.trans ho2.symm) (fun k hk1 hk2 => ho2.symm ▸ hno12 k hk1 hk2)
  have hpos3 : 0 < g (q_2 + 2 + 1) := by {
    change 0 < g (q_2 + 3)
    omega
  }
  have hlk3 := isVanEckFrom_pos_link g M_0 (q_2 + 2) h_rec (by { omega }) hpos3
  have hidx3 : q_2 + 2 - g (q_2 + 2 + 1) = q_2 + 1 := by {
    change q_2 + 2 - g (q_2 + 3) = q_2 + 1
    omega
  }
  rw [hidx3] at hlk3
  have hstut : g (q_2 + 1 + 1) = q_2 - q_1 := by {
    change g (q_2 + 2) = q_2 - q_1
    exact hlk3.2.1.symm.trans hg2
  }
  have hlk2 := isVanEckFrom_pos_link g M_0 (q_2 + 1) h_rec (by { omega }) (by { omega })
  have hidx2 : q_2 + 1 - g (q_2 + 1 + 1) = q_1 + 1 := by { omega }
  rw [hidx2] at hlk2
  omega
}

/-- **Sharp Four-`1`s Span Theorem**: any four `1`s `q_0 < q_1 < q_2 < q_3` (`max M_0 A ≤ q_0`)
satisfy `11 ≤ q_3 - q_0` for `1 ≤ K` and `13 ≤ q_3 - q_0` for `2 ≤ K` (both sharp). -/
theorem isVanEckFrom_four_ones_sharp_span (g : ℕ → ℕ) (M_0 A K q_0 q_1 q_2 q_3 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_noev : NoSmallPosEvensFrom g A K) (hq0 : max M_0 A ≤ q_0)
    (h01 : q_0 < q_1) (h12 : q_1 < q_2) (h23 : q_2 < q_3)
    (ho0 : g q_0 = 1) (ho1 : g q_1 = 1) (ho2 : g q_2 = 1) (ho3 : g q_3 = 1) :
    (1 ≤ K → 11 ≤ q_3 - q_0) ∧ (2 ≤ K → 13 ≤ q_3 - q_0) := by {
  have h_main : 1 ≤ K → 11 ≤ q_3 - q_0 ∧ (2 ≤ K → 13 ≤ q_3 - q_0) := fun hK1 => by {
    have h_no2 : ∀ j > A - 1, g j ≠ 2 := fun j hj => h_noev j (by { omega }) 1 le_rfl hK1
    have hsp3 : ∀ a b c, max M_0 A ≤ a → a < b → b < c → g a = 1 → g b = 1 → g c = 1 →
        7 ≤ c - a := fun a b c ha hab hbc ha1 hb1 hc1 =>
      parity_three_ones_span_ge_seven g M_0 (A - 1) a b c h_rec h_no11 h_no2 (by { omega })
        hab hbc ha1 hb1 hc1
    by_cases hex : (∃ k, q_0 < k ∧ k < q_1 ∧ g k = 1) ∨ (∃ k, q_1 < k ∧ k < q_2 ∧ g k = 1) ∨
        (∃ k, q_2 < k ∧ k < q_3 ∧ g k = 1)
    · rcases hex with ⟨k, ha, hb, hk⟩ | ⟨k, ha, hb, hk⟩ | ⟨k, ha, hb, hk⟩
      · have h1 : _ ∧ _ := ⟨hsp3 q_0 k q_1 hq0 ha hb ho0 hk ho1,
          hsp3 q_1 q_2 q_3 (by { omega }) h12 h23 ho1 ho2 ho3⟩
        exact ⟨by { omega }, fun _ => by { omega }⟩
      · have h1 : _ ∧ _ := ⟨hsp3 q_0 q_1 k hq0 h01 ha ho0 ho1 hk,
          hsp3 k q_2 q_3 (by { omega }) hb h23 hk ho2 ho3⟩
        exact ⟨by { omega }, fun _ => by { omega }⟩
      · have h1 : _ ∧ _ := ⟨hsp3 q_0 q_1 q_2 hq0 h01 h12 ho0 ho1 ho2,
          hsp3 q_2 k q_3 (by { omega }) ha hb ho2 hk ho3⟩
        exact ⟨by { omega }, fun _ => by { omega }⟩
    · have hd3 := isVanEckFrom_one_gap_ge_three g M_0 (A - 1) q_2 q_3 h_rec h_no11 h_no2
        (by { omega }) h23 ho2 ho3
      have h02_7 := hsp3 q_0 q_1 q_2 hq0 h01 h12 ho0 ho1 ho2
      by_cases heq3 : q_3 = q_2 + 3
      · have hpeq := isVanEckFrom_step_three_ones_pred_gaps_eq g M_0 q_0 q_1 q_2 h_rec
          (by { omega }) h01 h12 ho0 ho1 ho2 (fun k ha hb hk => hex (Or.inl ⟨k, ha, hb, hk⟩))
          (fun k ha hb hk => hex (Or.inr (Or.inl ⟨k, ha, hb, hk⟩))) (heq3 ▸ ho3)
        refine ⟨by { omega }, fun hK2 => ?_⟩
        have hg1 := isVanEckFrom_eq_gap_of_consec g M_0 q_0 q_1 h_rec (by { omega }) h01
          (ho0.trans ho1.symm) (fun k ha hb hk => hex (Or.inl ⟨k, ha, hb, hk.trans ho1⟩))
        have hne4 : q_1 - q_0 ≠ 4 := hg1 ▸ h_noev (q_1 + 1) (by { omega }) 2 (by { omega }) hK2
        omega
      · refine ⟨by { omega }, fun hK2 => ?_⟩
        have h02_8 := isVanEckFrom_no_two_four_three_ones_span_ge_eight g M_0 (A - 1)
          q_0 q_1 q_2 h_rec h_no11 (fun j hj => ⟨h_no2 j hj,
            h_noev j (by { omega }) 2 (by { omega }) hK2⟩) (by { omega }) h01 h12 ho0 ho1 ho2
        have hg3 := isVanEckFrom_eq_gap_of_consec g M_0 q_2 q_3 h_rec (by { omega }) h23
          (ho2.trans ho3.symm) (fun k ha hb hk => hex (Or.inr (Or.inr ⟨k, ha, hb, hk.trans ho3⟩)))
        have hne4 : q_3 - q_2 ≠ 4 := hg3 ▸ h_noev (q_3 + 1) (by { omega }) 2 (by { omega }) hK2
        omega
  }
  exact ⟨fun hK1 => (h_main hK1).1, fun hK2 => (h_main (by { omega })).2 hK2⟩
}

/-- **`{2, 4, 6}`-Free Same-Parity `1`s Spacing (`≥ 8`)**: when `3 ≤ K`, ANY two same-parity `1`s
`p < q` (`max M_0 A ≤ p`, even if shielded!) satisfy `8 ≤ q - p`. -/
theorem isVanEckFrom_no_two_four_six_ones_same_parity (g : ℕ → ℕ) (M_0 A K p q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_noev : NoSmallPosEvensFrom g A K) (hK3 : 3 ≤ K) (hp : max M_0 A ≤ p)
    (hlt : p < q) (hpar : p % 2 = q % 2) (ho1 : g p = 1) (ho2 : g q = 1) :
    8 ≤ q - p := by {
  have h_no2 : ∀ j > A - 1, g j ≠ 2 := fun j hj => h_noev j (by { omega }) 1 le_rfl (by { omega })
  have hge4 := isVanEckFrom_same_parity_eq_dist_ge_four g M_0 (A - 1) p q h_rec h_no11 h_no2
    (by { omega }) hlt hpar (ho1.trans ho2.symm)
  by_contra hlt8
  rcases (by { omega } : q = p + 4 ∨ q = p + 6) with rfl | rfl
  · exact h_noev (p + 5) (by { omega }) 2 (by { omega }) (by { omega })
      (isVanEckFrom_one_step_four_forces_four g M_0 (A - 1) p h_rec h_no11 h_no2
        (by { omega }) ho1 ho2)
  · by_cases hex : ∃ k, p < k ∧ k < p + 6 ∧ g k = 1
    · rcases hex with ⟨k, hpk, hkq, hko⟩
      have hd1 := isVanEckFrom_one_gap_ge_three g M_0 (A - 1) p k h_rec h_no11 h_no2
        (by { omega }) hpk ho1 hko
      have hd2 := isVanEckFrom_one_gap_ge_three g M_0 (A - 1) k (p + 6) h_rec h_no11 h_no2
        (by { omega }) hkq hko ho2
      exact isVanEckFrom_no_triple_step_three_ones g M_0 (A - 1) p h_rec h_no11 h_no2
        (by { omega }) ⟨ho1, (by { omega } : k = p + 3) ▸ hko, ho2⟩
    · have hg := isVanEckFrom_eq_gap_of_consec g M_0 p (p + 6) h_rec (by { omega }) (by { omega })
        (ho1.trans ho2.symm) (fun k hk1 hk2 hk => hex ⟨k, hk1, hk2, hk.trans ho2⟩)
      change g (p + 7) = (p + 6) - p at hg
      exact h_noev (p + 7) (by { omega }) 3 (by { omega }) hK3 (by { omega })
}

/-- **Sharp `13 / 3`-Slope `1`-Run Asymptotic Span**: under `2 ≤ K` and `(1, 1)`-freeness, every
`(r + 1)`-element run of `1`s satisfies `13 * (r / 3) + rem ≤ q r - q 0`. -/
theorem isVanEckFrom_ones_run_asymptotic_span (g : ℕ → ℕ) (M_0 A K r : ℕ) (q : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_noev : NoSmallPosEvensFrom g A K) (hK2 : 2 ≤ K) (hq0 : max M_0 A ≤ q 0)
    (h_inc : ∀ a b, a < b → b ≤ r → q a < q b) (h_one : ∀ t ≤ r, g (q t) = 1) :
    13 * (r / 3) + (if r % 3 = 2 then 8 else 3 * (r % 3)) ≤ q r - q 0 := by {
  have h_no2 : ∀ j > A - 1, g j ≠ 2 := fun j hj => h_noev j (by { omega }) 1 le_rfl (by { omega })
  induction r using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      exact isVanEckFrom_one_gap_ge_three g M_0 (A - 1) (q 0) (q 1) h_rec h_no11 h_no2
        (by { omega }) (h_inc 0 1 (by { omega }) le_rfl) (h_one 0 (by { omega })) (h_one 1 le_rfl)
    | 2 =>
      exact isVanEckFrom_no_two_four_three_ones_span_ge_eight g M_0 (A - 1) (q 0) (q 1) (q 2)
        h_rec h_no11 (fun j hj => ⟨h_no2 j hj, h_noev j (by { omega }) 2 (by { omega }) hK2⟩)
        (by { omega }) (h_inc 0 1 (by { omega }) (by { omega }))
        (h_inc 1 2 (by { omega }) le_rfl) (h_one 0 (by { omega })) (h_one 1 (by { omega }))
        (h_one 2 le_rfl)
    | n' + 3 =>
      have h_ih := ih n' (by { omega }) (fun a b hab hb => h_inc a b hab (by { omega }))
        (fun t ht => h_one t (by { omega }))
      have h0n : q 0 ≤ q n' :=
        if hn0 : n' = 0 then hn0 ▸ le_rfl else le_of_lt (h_inc 0 n' (by { omega }) (by { omega }))
      have hs13 := (isVanEckFrom_four_ones_sharp_span g M_0 A K (q n') (q (n' + 1)) (q (n' + 2))
        (q (n' + 3)) h_rec h_no11 h_noev (by { omega })
        (h_inc n' (n' + 1) (by { omega }) (by { omega }))
        (h_inc (n' + 1) (n' + 2) (by { omega }) (by { omega }))
        (h_inc (n' + 2) (n' + 3) (by { omega }) le_rfl) (h_one n' (by { omega }))
        (h_one (n' + 1) (by { omega })) (h_one (n' + 2) (by { omega }))
        (h_one (n' + 3) le_rfl)).2 hK2
      rw [(by { omega } : (n' + 3) / 3 = n' / 3 + 1), (by { omega } : (n' + 3) % 3 = n' % 3)]
      omega
}

end R07Sub03
