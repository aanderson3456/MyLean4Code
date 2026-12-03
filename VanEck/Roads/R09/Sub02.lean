/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 09.02 — Horizon H = 7 Zero-Gap Collisions and the 4 / 15 Zero-Density Bound.
-/
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R09Sub02

open Road09

/-- Consecutive occurrences `p < q` of `0` in `g`. -/
def IsConsecZeros (g : ℕ → ℕ) (p q : ℕ) : Prop :=
  p < q ∧ g p = 0 ∧ g q = 0 ∧ ∀ k, p < k → k < q → g k ≠ 0

/-- Segment `z s < ... < z (s + n)` of consecutive zeros (`2`-free to `+ 4`, post-`≤ 7` births). -/
def ZeroSeg (g : ℕ → ℕ) (M_0 : ℕ) (z : ℕ → ℕ) (s n : ℕ) : Prop :=
  M_0 ≤ z s ∧ (∀ i < n, IsConsecZeros g (z (s + i)) (z (s + (i + 1)))) ∧
    (∀ j, z s + 1 ≤ j → j ≤ z (s + n) + 4 → g j ≠ 2) ∧
    ∀ m, z s ≤ m → m < z (s + n) → g m ≤ 7 → g (m + 1) ≠ 0

lemma zeroSeg_sub {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s N : ℕ} (k n : ℕ)
    (hz : ZeroSeg g M_0 z s N) (hkn : k + n ≤ N) : ZeroSeg g M_0 z (s + k) n := by {
  rcases hz with ⟨hM, hch, hno2, hpost⟩
  rcases chain_strict_mono_bounds N (fun r => z (s + r)) (fun r hr => (hch r hr).1) with ⟨hlo, hhi⟩
  have h0 : z s ≤ z (s + k) := by { simpa only [Nat.add_zero] using hlo k (by { omega }) }
  have h1 : z (s + k + n) ≤ z (s + N) := by {
    have ha : s + (k + n) = s + k + n := by { omega }
    simpa only [ha] using hhi (k + n) hkn
  }
  refine ⟨by { omega }, fun i hi => ?_, fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }),
    fun m hm1 hm2 => hpost m (by { omega }) (by { omega })⟩
  have ha : s + k + i = s + (k + i) := by { omega }
  have hb : s + k + (i + 1) = s + (k + i + 1) := by { omega }
  rw [ha, hb]
  exact hch (k + i) (by { omega })
}

lemma zeroSeg_take {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s N : ℕ} (n : ℕ)
    (hz : ZeroSeg g M_0 z s N) (hn : n ≤ N) : ZeroSeg g M_0 z s n := by {
  simpa only [Nat.add_zero] using zeroSeg_sub 0 n hz (by { omega })
}

lemma pre_zero_ne_at {g : ℕ → ℕ} {M_0 p a c v : ℕ} (b : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ p + b) (hab : a < b) (ha : g (p + a) = v) (hz : g (p + c) = 0)
    (hc : c = b + 1 := by { rfl }) : g (p + b) ≠ v := fun heq => by {
  have hidx : p + b + 1 = p + c := by { omega }
  exact (isVanEckFrom_zero_iff_first_occ g M_0 (p + b) h_rec hm).mp (hidx.symm ▸ hz) (p + a)
    (by { omega }) (ha.trans heq.symm)
}

lemma adj_eq_at_one {g : ℕ → ℕ} {M_0 p a b : ℕ} (c : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ p + a) (heq : g (p + a) = g (p + b))
    (hb : b = a + 1 := by { rfl }) (hc : c = a + 2 := by { rfl }) : g (p + c) = 1 := by {
  have h1 : p + a + 1 = p + b := by { omega }
  have h := isVanEckFrom_eq_gap_of_consec g M_0 (p + a) (p + a + 1) h_rec (by { omega })
    (by { omega }) (h1.symm ▸ heq) (fun _ hk1 hk2 => by { omega })
  have h2 : p + a + 1 + 1 = p + c := by { omega }
  rw [h2] at h
  omega
}

lemma consec_at_offset {g : ℕ → ℕ} {M_0 p a b v : ℕ} (c d : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ p + b) (hab : a < b) (ha : g (p + a) = v) (hb : g (p + b) = v)
    (hno : ∀ i, a < i → i < b → g (p + i) ≠ v)
    (hc : c = b + 1 := by { rfl }) (hd : d = b - a := by { rfl }) : g (p + c) = d := by {
  have h := isVanEckFrom_eq_gap_of_consec g M_0 (p + a) (p + b) h_rec hm (by { omega })
    (ha.trans hb.symm) (fun k hk1 hk2 hk => hno (k - p) (by { omega }) (by { omega }) (by {
      have hkp : p + (k - p) = k := by { omega }
      rw [hkp]
      exact hk.trans hb
    }))
  have hidx : p + b + 1 = p + c := by { omega }
  rw [hidx] at h
  omega
}

lemma consec_4 {g : ℕ → ℕ} {M_0 p a b v : ℕ} (c : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ p + b) (ha : g (p + a) = v) (hb : g (p + b) = v)
    (h1 : g (p + (a + 1)) ≠ v) (h2 : g (p + (a + 2)) ≠ v) (h3 : g (p + (a + 3)) ≠ v)
    (hb4 : b = a + 4 := by { rfl }) (hc : c = b + 1 := by { rfl }) : g (p + c) = 4 := by {
  refine consec_at_offset c 4 h_rec hm (by { omega }) ha hb (fun i hi1 hi2 => ?_) hc (by { omega })
  rcases (by { omega } : i = a + 1 ∨ i = a + 2 ∨ i = a + 3) with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
}

lemma consec_7 {g : ℕ → ℕ} {M_0 p a b v : ℕ} (c : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ p + b) (ha : g (p + a) = v) (hb : g (p + b) = v)
    (h1 : g (p + (a + 1)) ≠ v) (h2 : g (p + (a + 2)) ≠ v) (h3 : g (p + (a + 3)) ≠ v)
    (h4 : g (p + (a + 4)) ≠ v) (h5 : g (p + (a + 5)) ≠ v) (h6 : g (p + (a + 6)) ≠ v)
    (hb7 : b = a + 7 := by { rfl }) (hc : c = b + 1 := by { rfl }) : g (p + c) = 7 := by {
  refine consec_at_offset c 7 h_rec hm (by { omega }) ha hb (fun i hi1 hi2 => ?_) hc (by { omega })
  rcases (by { omega } : i = a + 1 ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨ i = a + 5 ∨ i = a + 6)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
}

lemma zero_seg_step {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s n : ℕ} (i k : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s n) (hi : i < n)
    (hk : k = i + 1 := by { rfl }) :
    z (s + i) < z (s + k) ∧ g (z (s + k)) = 0 ∧
      g (z (s + k) + 1) = z (s + k) - z (s + i) ∧ 3 ≤ z (s + k) - z (s + i) := by {
  subst hk
  rcases hz with ⟨hM, hch, hno2, hpost⟩
  rcases chain_strict_mono_bounds n (fun r => z (s + r)) (fun r hr => (hch r hr).1) with ⟨hlo, hhi⟩
  have hsi : z s ≤ z (s + i) := by { simpa only [Nat.add_zero] using hlo i (by { omega }) }
  have hsi1 : z (s + (i + 1)) ≤ z (s + n) := hhi (i + 1) (by { omega })
  rcases hch i hi with ⟨hpq, hp0, hq0, hno⟩
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (z (s + i)) (z (s + (i + 1))) h_rec
    (by { omega }) hpq (hp0.trans hq0.symm) (fun r hr1 hr2 hr => hno r hr1 hr2 (hr.trans hq0))
  have hne1 : z (s + (i + 1)) - z (s + i) ≠ 1 := fun h1 => by {
    have hqp : z (s + (i + 1)) = z (s + i) + 1 := by { omega }
    exact hpost (z (s + i)) hsi (lt_of_lt_of_le hpq hsi1) (by { omega }) (hqp ▸ hq0)
  }
  have hne2 : z (s + (i + 1)) - z (s + i) ≠ 2 := fun h2 =>
    hno2 (z (s + (i + 1)) + 1) (by { omega }) (by { omega }) (hgap.trans h2)
  exact ⟨hpq, hq0, hgap, by { omega }⟩
}

lemma zero_at {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s n i a d : ℕ} (k b c : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s n) (hi : i < n)
    (ha : z (s + i) = z s + a) (hd : z (s + k) - z (s + i) = d)
    (hk : k = i + 1 := by { rfl }) (hb : b = a + d := by { rfl }) (hc : c = b + 1 := by { rfl }) :
    z (s + k) = z s + b ∧ g (z s + c) = d ∧ g (z s + b) = 0 := by {
  rcases zero_seg_step i k h_rec hz hi hk with ⟨hlt, hz0, hgap, _⟩
  have hzb : z (s + k) = z s + b := by { omega }
  have hzc : z (s + k) + 1 = z s + c := by { omega }
  rw [hzc, hd] at hgap
  rw [hzb] at hz0
  exact ⟨hzb, hgap, hz0⟩
}

lemma consec_zeros_33_emit {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 2)
    (hd0 : z (s + 1) - z s = 3) (hd1 : z (s + 2) - z (s + 1) = 3) :
    z (s + 2) = z s + 6 ∧ g (z s + 8) = 3 ∧ g (z s + 9) = 1 := by {
  have hM := hz.1
  have hs0 : z (s + 0) = z s + 0 := by { simp }
  rcases zero_at 1 3 4 h_rec hz (by { omega }) hs0 (by { omega } : z (s + 1) - z (s + 0) = 3) with
    ⟨hz1, hg4, _⟩
  rcases zero_at 2 6 7 h_rec hz (by { omega }) hz1 hd1 with ⟨hz2, hg7, hz6⟩
  have hne5 := pre_zero_ne_at 5 h_rec (by { omega }) (by { omega }) hg4 hz6
  have hg8 := consec_at_offset 8 3 h_rec (by { omega }) (by { omega }) hg4 hg7
    (fun i hi1 hi2 => by {
      interval_cases i
      · exact hne5
      · omega
    })
  exact ⟨hz2, hg8, adj_eq_at_one 9 h_rec (by { omega }) (hg7.trans hg8.symm)⟩
}

lemma consec_zeros_dd_next_ge_five {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s : ℕ} (d : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 3) (hd : d = 3 ∨ d = 4)
    (hd0 : z (s + 1) - z s = d) (hd1 : z (s + 2) - z (s + 1) = d) :
    5 ≤ z (s + 3) - z (s + 2) := by {
  have hM := hz.1
  have hs0 : z (s + 0) = z s + 0 := by { simp }
  rcases zero_seg_step 2 3 h_rec hz (by { omega }) with ⟨hp2, hz30, _, hge3⟩
  rcases hd with rfl | rfl
  · rcases consec_zeros_33_emit h_rec (zeroSeg_take 2 hz (by { omega })) hd0 hd1 with ⟨hz2, _, hg9⟩
    by_contra hlt5
    rcases (by { omega } : z (s + 3) = z s + 9 ∨ z (s + 3) = z s + 10) with h9 | h10
    · rw [h9] at hz30
      omega
    · exact hz.2.2.2 (z s + 9) (by { omega }) (by { omega }) (by { omega }) (h10 ▸ hz30)
  · rcases zero_at 1 4 5 h_rec hz (by { omega }) hs0 (by { omega } : z (s + 1) - z (s + 0) = 4)
      with ⟨hz1, hg5, _⟩
    rcases zero_at 2 8 9 h_rec hz (by { omega }) hz1 hd1 with ⟨hz2, hg9, hz8⟩
    have hne6 : g (z s + 6) ≠ 4 := fun h6 => by {
      have hg7 := adj_eq_at_one 7 h_rec (by { omega }) (hg5.trans h6.symm)
      exact hz.2.2.2 (z s + 7) (by { omega }) (by { omega }) (by { omega }) hz8
    }
    have hne7 := pre_zero_ne_at 7 h_rec (by { omega }) (by { omega }) hg5 hz8
    have hg10 := consec_4 10 h_rec (by { omega }) hg5 hg9 hne6 hne7 (hz8.trans_ne (by { decide }))
    have hg11 := adj_eq_at_one 11 h_rec (by { omega }) (hg9.trans hg10.symm)
    by_contra hlt5
    rcases (by { omega } : z (s + 3) = z s + 11 ∨ z (s + 3) = z s + 12) with h11 | h12
    · rw [h11] at hz30
      omega
    · exact hz.2.2.2 (z s + 11) (by { omega }) (by { omega }) (by { omega }) (h12 ▸ hz30)
}

/-- **Horizon `H = 7` Primary Obstruction (`(4, 3, 4, 3)` Forbidden)**:
zero-gaps `(4, 3, 4)` place consecutive `4`s at `z s + 5` and `z s + 12` (`3 + 4 = 7`), forcing
`g(z s + 13) = 7`, which cannot emit `0` at `z s + 14` post-birth. -/
theorem no_4343_consec_zeros (g : ℕ → ℕ) (M_0 : ℕ) (z : ℕ → ℕ) (s : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 4)
    (hd0 : z (s + 1) - z s = 4) (hd1 : z (s + 2) - z (s + 1) = 3)
    (hd2 : z (s + 3) - z (s + 2) = 4) (hd3 : z (s + 4) - z (s + 3) = 3) : False := by {
  have hM := hz.1
  have hs0 : z (s + 0) = z s + 0 := by { simp }
  rcases zero_at 1 4 5 h_rec hz (by { omega }) hs0 (by { omega } : z (s + 1) - z (s + 0) = 4) with
    ⟨hz1, hg5, _⟩
  rcases zero_at 2 7 8 h_rec hz (by { omega }) hz1 hd1 with ⟨hz2, hg8, hz7⟩
  rcases zero_at 3 11 12 h_rec hz (by { omega }) hz2 hd2 with ⟨hz3, hg12, hz11⟩
  rcases zero_at 4 14 15 h_rec hz (by { omega }) hz3 hd3 with ⟨hz4, _, hz14⟩
  have hne6 := pre_zero_ne_at 6 h_rec (by { omega }) (by { omega }) hg5 hz7
  have hne10 := pre_zero_ne_at 10 h_rec (by { omega }) (by { omega }) hg5 hz11
  have hne9 : g (z s + 9) ≠ 4 := fun h9 => hne10 (consec_4 10 h_rec (by { omega }) hg5 h9
    hne6 (hz7.trans_ne (by { decide })) (hg8.trans_ne (by { decide })))
  have hg13 := consec_7 13 h_rec (by { omega }) hg5 hg12 hne6 (hz7.trans_ne (by { decide }))
    (hg8.trans_ne (by { decide })) hne9 hne10 (hz11.trans_ne (by { decide }))
  exact hz.2.2.2 (z s + 13) (by { omega }) (by { omega }) (by { omega }) hz14
}

lemma consec_zeros_343_seven {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 3)
    (hd0 : z (s + 1) - z s = 3) (hd1 : z (s + 2) - z (s + 1) = 4)
    (hd2 : z (s + 3) - z (s + 2) = 3) :
    z (s + 3) = z s + 10 ∧ g (z s + 8) = 4 ∧ g (z s + 11) = 3 ∧ g (z s + 12) = 7 := by {
  have hM := hz.1
  have hs0 : z (s + 0) = z s + 0 := by { simp }
  rcases zero_at 1 3 4 h_rec hz (by { omega }) hs0 (by { omega } : z (s + 1) - z (s + 0) = 3) with
    ⟨hz1, hg4, _⟩
  rcases zero_at 2 7 8 h_rec hz (by { omega }) hz1 hd1 with ⟨hz2, hg8, hz7⟩
  rcases zero_at 3 10 11 h_rec hz (by { omega }) hz2 hd2 with ⟨hz3, hg11, hz10⟩
  have hne5 : g (z s + 5) ≠ 3 := fun h5 => by {
    have hg6 := adj_eq_at_one 6 h_rec (by { omega }) (hg4.trans h5.symm)
    exact hz.2.2.2 (z s + 6) (by { omega }) (by { omega }) (by { omega }) hz7
  }
  have hne6 := pre_zero_ne_at 6 h_rec (by { omega }) (by { omega }) hg4 hz7
  have hne9 := pre_zero_ne_at 9 h_rec (by { omega }) (by { omega }) hg4 hz10
  have hg12 := consec_7 12 h_rec (by { omega }) hg4 hg11 hne5 hne6 (hz7.trans_ne (by { decide }))
    (hg8.trans_ne (by { decide })) hne9 (hz10.trans_ne (by { decide }))
  exact ⟨hz3, hg8, hg11, hg12⟩
}

/-- **Horizon `H = 7` Dual Obstruction (`(3, 4, 3)` Forces Next Zero-Gap `≥ 5`)**:
`(3, 4, 3)` forces `g(z s + 12) = 7` (`d_3 ≠ 3`), and `d_3 = 4` (`(3, 4, 3, 4)`) forces
`g(z s + 16) = 7 ⇒ g(z s + 17) = 4 = g(z s + 15) ⇒ g(z s + 18) = 2`. -/
theorem consec_zeros_343_next_ge_five (g : ℕ → ℕ) (M_0 : ℕ) (z : ℕ → ℕ) (s : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 4)
    (hd0 : z (s + 1) - z s = 3) (hd1 : z (s + 2) - z (s + 1) = 4)
    (hd2 : z (s + 3) - z (s + 2) = 3) : 5 ≤ z (s + 4) - z (s + 3) := by {
  have hM := hz.1
  rcases zero_seg_step 3 4 h_rec hz (by { omega }) with ⟨hp3, hz40, _, hge3⟩
  rcases consec_zeros_343_seven h_rec (zeroSeg_take 3 hz (by { omega })) hd0 hd1 hd2 with
    ⟨hz3, hg8, hg11, hg12⟩
  have hz10 : g (z s + 10) = 0 := hz3 ▸ (hz.2.1 2 (by { omega })).2.2.1
  by_contra hlt5
  rcases (by { omega } : z (s + 4) = z s + 13 ∨ z (s + 4) = z s + 14) with h13 | h14
  · exact hz.2.2.2 (z s + 12) (by { omega }) (by { omega }) (by { omega }) (h13 ▸ hz40)
  · rcases zero_at 4 14 15 h_rec hz (by { omega }) hz3 (by { omega } : z (s + 4) - z (s + 3) = 4)
      with ⟨_, hg15, hz14⟩
    have hne9 := pre_zero_ne_at 9 h_rec (by { omega }) (by { omega }) hg8 hz10
    have hne13_4 := pre_zero_ne_at 13 h_rec (by { omega }) (by { omega }) hg8 hz14
    have hne13_7 := pre_zero_ne_at 13 h_rec (by { omega }) (by { omega }) hg12 hz14
    have hg16 := consec_7 16 h_rec (by { omega }) hg8 hg15 hne9 (hz10.trans_ne (by { decide }))
      (hg11.trans_ne (by { decide })) (hg12.trans_ne (by { decide })) hne13_4
      (hz14.trans_ne (by { decide }))
    have hg17 := consec_4 17 h_rec (by { omega }) hg12 hg16 hne13_7
      (hz14.trans_ne (by { decide })) (hg15.trans_ne (by { decide }))
    have hg18 := consec_at_offset 18 2 h_rec (by { omega }) (by { omega }) hg15 hg17
      (fun i hi1 hi2 => by {
        interval_cases i
        omega
      })
    exact hz.2.2.1 (z s + 18) (by { omega }) (by { omega }) hg18
}

lemma consec_zeros_3353_seven {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 4)
    (hd0 : z (s + 1) - z s = 3) (hd1 : z (s + 2) - z (s + 1) = 3)
    (hd2 : z (s + 3) - z (s + 2) = 5) (hd3 : z (s + 4) - z (s + 3) = 3) :
    z (s + 4) = z s + 14 ∧ g (z s + 16) = 7 := by {
  have hM := hz.1
  rcases consec_zeros_33_emit h_rec (zeroSeg_take 2 hz (by { omega })) hd0 hd1 with ⟨hz2, hg8, hg9⟩
  rcases zero_at 3 11 12 h_rec hz (by { omega }) hz2 hd2 with ⟨hz3, hg12, hz11⟩
  rcases zero_at 4 14 15 h_rec hz (by { omega }) hz3 hd3 with ⟨hz4, hg15, hz14⟩
  have hne10 := pre_zero_ne_at 10 h_rec (by { omega }) (by { omega }) hg8 hz11
  have hne13 := pre_zero_ne_at 13 h_rec (by { omega }) (by { omega }) hg8 hz14
  exact ⟨hz4, consec_7 16 h_rec (by { omega }) hg8 hg15 (hg9.trans_ne (by { decide })) hne10
    (hz11.trans_ne (by { decide })) (hg12.trans_ne (by { decide })) hne13
    (hz14.trans_ne (by { decide }))⟩
}

lemma no_33533_consec_zeros {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 5)
    (hd0 : z (s + 1) - z s = 3) (hd1 : z (s + 2) - z (s + 1) = 3)
    (hd2 : z (s + 3) - z (s + 2) = 5) (hd3 : z (s + 4) - z (s + 3) = 3)
    (hd4 : z (s + 5) - z (s + 4) = 3) : False := by {
  have hM := hz.1
  rcases consec_zeros_3353_seven h_rec (zeroSeg_take 4 hz (by { omega })) hd0 hd1 hd2 hd3 with
    ⟨hz4, hg16⟩
  rcases zero_at 5 17 18 h_rec hz (by { omega }) hz4 hd4 with ⟨hz5, _, hz17⟩
  exact hz.2.2.2 (z s + 16) (by { omega }) (by { omega }) (by { omega }) hz17
}

lemma consec_zeros_335343_next_ge_six {g : ℕ → ℕ} {M_0 : ℕ} {z : ℕ → ℕ} {s : ℕ}
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z s 7)
    (hd : z (s + 1) - z s = 3 ∧ z (s + 2) - z (s + 1) = 3 ∧ z (s + 3) - z (s + 2) = 5 ∧
      z (s + 4) - z (s + 3) = 3 ∧ z (s + 5) - z (s + 4) = 4 ∧ z (s + 6) - z (s + 5) = 3) :
    6 ≤ z (s + 7) - z (s + 6) := by {
  have hM := hz.1
  rcases zero_seg_step 6 7 h_rec hz (by { omega }) with ⟨hp6, hz70, _, hge3⟩
  rcases consec_zeros_3353_seven h_rec (zeroSeg_take 4 hz (by { omega })) hd.1 hd.2.1 hd.2.2.1
    hd.2.2.2.1 with ⟨hz4, hg16⟩
  rcases zero_at 5 18 19 h_rec hz (by { omega }) hz4 hd.2.2.2.2.1 with ⟨hz5, hg19, hz18⟩
  rcases zero_at 6 21 22 h_rec hz (by { omega }) hz5 hd.2.2.2.2.2 with ⟨hz6, hg22, hz21⟩
  have i4 : s + 3 + 1 = s + 4 := by { omega }
  have i5 : s + 3 + 2 = s + 5 := by { omega }
  have i6 : s + 3 + 3 = s + 6 := by { omega }
  rcases consec_zeros_343_seven h_rec (zeroSeg_sub 3 3 hz (by { omega }))
    (i4.symm ▸ hd.2.2.2.1) (i5.symm ▸ i4.symm ▸ hd.2.2.2.2.1)
    (i6.symm ▸ i5.symm ▸ hd.2.2.2.2.2) with ⟨_, _, _, hg23⟩
  have h23_idx : z (s + 3) + 12 = z s + 23 := by { omega }
  rw [h23_idx] at hg23
  have hne17 := pre_zero_ne_at 17 h_rec (by { omega }) (by { omega }) hg16 hz18
  have hne20 := pre_zero_ne_at 20 h_rec (by { omega }) (by { omega }) hg16 hz21
  have hg24 := consec_7 24 h_rec (by { omega }) hg16 hg23 hne17 (hz18.trans_ne (by { decide }))
    (hg19.trans_ne (by { decide })) hne20 (hz21.trans_ne (by { decide }))
    (hg22.trans_ne (by { decide }))
  have hg25 := adj_eq_at_one 25 h_rec (by { omega }) (hg23.trans hg24.symm)
  by_contra hlt6
  rcases (by { omega } : z (s + 7) = z s + 24 ∨ z (s + 7) = z s + 25 ∨ z (s + 7) = z s + 26) with
    h24 | h25 | h26
  · rw [h24] at hz70
    omega
  · rw [h25] at hz70
    omega
  · exact hz.2.2.2 (z s + 25) (by { omega }) (by { omega }) (by { omega }) (h26 ▸ hz70)
}

def clampGap (x : ℕ) : Fin 7 :=
  ⟨min x 6, Nat.lt_succ_of_le (Nat.min_le_right x 6)⟩

def gapPot (s : Fin 13) : ℕ :=
  [0, 3, 6, 1, 4, 3, 6, 2, 5, 0, 3, 5, 5].getD s.val 0

def nextGapSt (s : Fin 13) (b : Fin 7) : Fin 13 :=
  if b.val = 3 then ![1, 2, 0, 4, 0, 6, 0, 8, 0, 10, 2, 0, 0] s
  else if b.val = 4 then ![9, 7, 0, 9, 5, 12, 0, 12, 0, 12, 11, 12, 0] s
  else if b.val = 5 ∧ s.val = 2 then 3 else 0

def okGapEdge (s : Fin 13) (b : Fin 7) : Bool :=
  decide (3 ≤ b.val ∧ ¬ (b.val ≤ 4 ∧ s.val ∈ [2, 6, 8, 12]) ∧
    ¬ (b.val = 3 ∧ s.val ∈ [4, 11]) ∧ ¬ (b.val = 5 ∧ s.val = 6))

lemma gap_dfa_ok : (∀ s : Fin 13, gapPot s ≤ 6) ∧
    ∀ (s : Fin 13) (b : Fin 7), okGapEdge s b = true →
      15 + gapPot s ≤ 4 * b.val + gapPot (nextGapSt s b) := by {
  decide
}

def gapStInv (z : ℕ → ℕ) (r : ℕ) (s : Fin 13) : Prop :=
  let d := fun i => z (i + 1) - z i
  match s.val with
  | 1 => ∃ p, r = p + 1 ∧ d p = 3
  | 2 => ∃ p, r = p + 2 ∧ d p = 3 ∧ d (p + 1) = 3
  | 3 => ∃ p, r = p + 3 ∧ d p = 3 ∧ d (p + 1) = 3 ∧ d (p + 2) = 5
  | 4 => ∃ p, r = p + 4 ∧ d p = 3 ∧ d (p + 1) = 3 ∧ d (p + 2) = 5 ∧ d (p + 3) = 3
  | 5 => ∃ p, r = p + 5 ∧ d p = 3 ∧ d (p + 1) = 3 ∧ d (p + 2) = 5 ∧ d (p + 3) = 3 ∧ d (p + 4) = 4
  | 6 => ∃ p, r = p + 6 ∧ d p = 3 ∧ d (p + 1) = 3 ∧ d (p + 2) = 5 ∧ d (p + 3) = 3 ∧ d (p + 4) = 4 ∧
      d (p + 5) = 3
  | 7 => ∃ p, r = p + 2 ∧ d p = 3 ∧ d (p + 1) = 4
  | 8 => ∃ p, r = p + 3 ∧ d p = 3 ∧ d (p + 1) = 4 ∧ d (p + 2) = 3
  | 9 => ∃ p, r = p + 1 ∧ d p = 4
  | 10 => ∃ p, r = p + 2 ∧ d p = 4 ∧ d (p + 1) = 3
  | 11 => ∃ p, r = p + 3 ∧ d p = 4 ∧ d (p + 1) = 3 ∧ d (p + 2) = 4
  | 12 => ∃ p, r = p + 2 ∧ d p = 4 ∧ d (p + 1) = 4
  | _ => True

lemma gapStInv_not_le_four {g : ℕ → ℕ} {M_0 K r : ℕ} {z : ℕ → ℕ} (s : Fin 13)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z 0 K) (hr : r < K)
    (hinv : gapStInv z r s) :
    ¬ (min (z (r + 1) - z r) 6 ≤ 4 ∧ (s.val = 2 ∨ s.val = 6 ∨ s.val = 8 ∨ s.val = 12)) := by {
  have hsub : ∀ p n, p + n ≤ K → ZeroSeg g M_0 z p n := fun p n hpn => by {
    simpa only [Nat.zero_add] using zeroSeg_sub p n hz hpn
  }
  rintro ⟨hle4, hs2 | hs6 | hs8 | hs12⟩
  · rw [gapStInv, hs2] at hinv
    rcases hinv with ⟨p, rfl, h0, h1⟩
    have h5 := consec_zeros_dd_next_ge_five 3 h_rec (hsub p 3 (by { omega })) (Or.inl rfl) h0 h1
    have e3 : z (p + 2 + 1) = z (p + 3) := congrArg z (by { omega })
    rw [e3] at hle4
    omega
  · rw [gapStInv, hs6] at hinv
    rcases hinv with ⟨p, rfl, h0, h1, h2, h3, h4, h5⟩
    have h6 := consec_zeros_335343_next_ge_six h_rec (hsub p 7 (by { omega }))
      ⟨h0, h1, h2, h3, h4, h5⟩
    have e7 : z (p + 6 + 1) = z (p + 7) := congrArg z (by { omega })
    rw [e7] at hle4
    omega
  · rw [gapStInv, hs8] at hinv
    rcases hinv with ⟨p, rfl, h0, h1, h2⟩
    have h5 := consec_zeros_343_next_ge_five g M_0 z p h_rec (hsub p 4 (by { omega })) h0 h1 h2
    have e4 : z (p + 3 + 1) = z (p + 4) := congrArg z (by { omega })
    rw [e4] at hle4
    omega
  · rw [gapStInv, hs12] at hinv
    rcases hinv with ⟨p, rfl, h0, h1⟩
    have h5 := consec_zeros_dd_next_ge_five 4 h_rec (hsub p 3 (by { omega })) (Or.inr rfl) h0 h1
    have e3 : z (p + 2 + 1) = z (p + 3) := congrArg z (by { omega })
    rw [e3] at hle4
    omega
}

lemma gapStInv_okEdge {g : ℕ → ℕ} {M_0 K r : ℕ} {z : ℕ → ℕ} (s : Fin 13)
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z 0 K) (hr : r < K)
    (hinv : gapStInv z r s) : okGapEdge s (clampGap (z (r + 1) - z r)) = true := by {
  have hge3 : 3 ≤ z (r + 1) - z r := by {
    have h := (zero_seg_step r (r + 1) h_rec hz hr).2.2.2
    simpa only [Nat.zero_add] using h
  }
  have hsub : ∀ p n, p + n ≤ K → ZeroSeg g M_0 z p n := fun p n hpn => by {
    simpa only [Nat.zero_add] using zeroSeg_sub p n hz hpn
  }
  unfold okGapEdge clampGap
  simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨by { omega }, gapStInv_not_le_four s h_rec hz hr hinv, ?_, ?_⟩
  · rintro ⟨heq3, hs4 | hs11⟩
    · rw [gapStInv, hs4] at hinv
      rcases hinv with ⟨p, rfl, h0, h1, h2, h3⟩
      have e5 : z (p + 4 + 1) = z (p + 5) := congrArg z (by { omega })
      have hd4 : z (p + 5) - z (p + 4) = 3 := by {
        rw [← e5]
        omega
      }
      exact no_33533_consec_zeros h_rec (hsub p 5 (by { omega })) h0 h1 h2 h3 hd4
    · rw [gapStInv, hs11] at hinv
      rcases hinv with ⟨p, rfl, h0, h1, h2⟩
      have e4 : z (p + 3 + 1) = z (p + 4) := congrArg z (by { omega })
      have hd3 : z (p + 4) - z (p + 3) = 3 := by {
        rw [← e4]
        omega
      }
      exact no_4343_consec_zeros g M_0 z p h_rec (hsub p 4 (by { omega })) h0 h1 h2 hd3
  · rintro ⟨heq5, hs6⟩
    rw [gapStInv, hs6] at hinv
    rcases hinv with ⟨p, rfl, h0, h1, h2, h3, h4, h5⟩
    have h6 := consec_zeros_335343_next_ge_six h_rec (hsub p 7 (by { omega }))
      ⟨h0, h1, h2, h3, h4, h5⟩
    have e7 : z (p + 6 + 1) = z (p + 7) := congrArg z (by { omega })
    rw [e7] at heq5
    omega
}

lemma gapStInv_next_three (z : ℕ → ℕ) (r : ℕ) (s : Fin 13)
    (hinv : gapStInv z r s) (hd3 : z (r + 1) - z r = 3)
    (hok : okGapEdge s ⟨3, by { omega }⟩ = true) :
    gapStInv z (r + 1) (![1, 2, 0, 4, 0, 6, 0, 8, 0, 10, 2, 0, 0] s) := by {
  fin_cases s
  · exact ⟨r, rfl, hd3⟩
  · rcases hinv with ⟨p, rfl, h0⟩
    exact ⟨p, rfl, h0, hd3⟩
  · simp [okGapEdge] at hok
  · rcases hinv with ⟨p, rfl, h0, h1, h2⟩
    exact ⟨p, rfl, h0, h1, h2, hd3⟩
  · simp [okGapEdge] at hok
  · rcases hinv with ⟨p, rfl, h0, h1, h2, h3, h4⟩
    exact ⟨p, rfl, h0, h1, h2, h3, h4, hd3⟩
  · simp [okGapEdge] at hok
  · rcases hinv with ⟨p, rfl, h0, h1⟩
    exact ⟨p, rfl, h0, h1, hd3⟩
  · simp [okGapEdge] at hok
  · rcases hinv with ⟨p, rfl, h0⟩
    exact ⟨p, rfl, h0, hd3⟩
  · rcases hinv with ⟨p, rfl, _, h1⟩
    exact ⟨p + 1, by { omega }, h1, hd3⟩
  · simp [okGapEdge] at hok
  · simp [okGapEdge] at hok
}

lemma gapStInv_next_four (z : ℕ → ℕ) (r : ℕ) (s : Fin 13)
    (hinv : gapStInv z r s) (hd4 : z (r + 1) - z r = 4)
    (hok : okGapEdge s ⟨4, by { omega }⟩ = true) :
    gapStInv z (r + 1) (![9, 7, 0, 9, 5, 12, 0, 12, 0, 12, 11, 12, 0] s) := by {
  fin_cases s
  · exact ⟨r, rfl, hd4⟩
  · rcases hinv with ⟨p, rfl, h0⟩
    exact ⟨p, rfl, h0, hd4⟩
  · simp [okGapEdge] at hok
  · exact ⟨r, rfl, hd4⟩
  · rcases hinv with ⟨p, rfl, h0, h1, h2, h3⟩
    exact ⟨p, rfl, h0, h1, h2, h3, hd4⟩
  · rcases hinv with ⟨p, rfl, _, _, _, _, h4⟩
    exact ⟨p + 4, by { omega }, h4, hd4⟩
  · simp [okGapEdge] at hok
  · rcases hinv with ⟨p, rfl, _, h1⟩
    exact ⟨p + 1, by { omega }, h1, hd4⟩
  · simp [okGapEdge] at hok
  · rcases hinv with ⟨p, rfl, h0⟩
    exact ⟨p, rfl, h0, hd4⟩
  · rcases hinv with ⟨p, rfl, h0, h1⟩
    exact ⟨p, rfl, h0, h1, hd4⟩
  · rcases hinv with ⟨p, rfl, _, _, h2⟩
    exact ⟨p + 2, by { omega }, h2, hd4⟩
  · simp [okGapEdge] at hok
}

lemma gapStInv_next (z : ℕ → ℕ) (r : ℕ) (s : Fin 13)
    (hinv : gapStInv z r s) (hok : okGapEdge s (clampGap (z (r + 1) - z r)) = true) :
    gapStInv z (r + 1) (nextGapSt s (clampGap (z (r + 1) - z r))) := by {
  set b := clampGap (z (r + 1) - z r)
  have hb_val : b.val = min (z (r + 1) - z r) 6 := rfl
  unfold nextGapSt
  split_ifs with hb3 hb4 hb5
  · have hb_eq : b = ⟨3, by { omega }⟩ := Fin.ext hb3
    exact gapStInv_next_three z r s hinv (by { omega }) (hb_eq ▸ hok)
  · have hb_eq : b = ⟨4, by { omega }⟩ := Fin.ext hb4
    exact gapStInv_next_four z r s hinv (by { omega }) (hb_eq ▸ hok)
  · have hd5 : z (r + 1) - z r = 5 := by { omega }
    have hs2 : s = 2 := Fin.ext hb5.2
    subst hs2
    rcases hinv with ⟨p, rfl, h0, h1⟩
    exact ⟨p, rfl, h0, h1, hd5⟩
  · trivial
}

def runGapSt (z : ℕ → ℕ) : ℕ → Fin 13
  | 0 => 0
  | r + 1 => nextGapSt (runGapSt z r) (clampGap (z (r + 1) - z r))

lemma runGapSt_inv {g : ℕ → ℕ} {M_0 K : ℕ} {z : ℕ → ℕ}
    (h_rec : IsVanEckFrom g M_0) (hz : ZeroSeg g M_0 z 0 K) :
    ∀ r ≤ K, gapStInv z r (runGapSt z r) := by {
  intro r hr
  induction r with
  | zero => trivial
  | succ n ih =>
    have hprev := ih (by { omega })
    have hok := gapStInv_okEdge (runGapSt z n) h_rec hz (by { omega }) hprev
    exact gapStInv_next z n (runGapSt z n) hprev hok
}

/-- **Sharp `K`-Gap Consecutive-Zero Span Theorem (`15 * K ≤ 4 * (z_K - z_0) + 6`)**:
along ANY `2`-free, post-birth (`≤ 7`) `IsVanEckFrom g M_0` chain `z_0 < z_1 < ... < z_K` of
consecutive zeros, `15 * K ≤ 4 * (z_K - z_0) + 6` (sharp for every `K ≡ 2 (mod 4)`). -/
theorem consec_zeros_span_ge_fifteen_quarter (g : ℕ → ℕ) (M_0 K : ℕ) (z : ℕ → ℕ)
    (h_rec : IsVanEckFrom g M_0) (hM : M_0 ≤ z 0)
    (hch : ∀ r < K, IsConsecZeros g (z r) (z (r + 1)))
    (hno2 : ∀ j, z 0 + 1 ≤ j → j ≤ z K + 4 → g j ≠ 2)
    (hpost : ∀ m, z 0 ≤ m → m < z K → g m ≤ 7 → g (m + 1) ≠ 0) :
    15 * K ≤ 4 * (z K - z 0) + 6 := by {
  have hz : ZeroSeg g M_0 z 0 K := ⟨hM, fun i hi => by { simpa only [Nat.zero_add] using hch i hi },
    fun j hj1 hj2 => hno2 j hj1 (by { simpa only [Nat.zero_add] using hj2 }),
    fun m hm1 hm2 => hpost m hm1 (by { simpa only [Nat.zero_add] using hm2 })⟩
  have hinv := runGapSt_inv h_rec hz
  let d := fun r => z (r + 1) - z r
  have hpot := potential_lower_bound_walk
    (fun s a s' => ∃ r < K, s = runGapSt z r ∧ a = d r ∧ s' = runGapSt z (r + 1))
    gapPot 6 15 4 (fun x => x) (runGapSt z) d K gap_dfa_ok.1
    (fun s a s' ⟨r, hr, hs, ha, hs'⟩ => by {
      subst hs ha hs'
      have hok := gapStInv_okEdge (runGapSt z r) h_rec hz hr (hinv r (by { omega }))
      have hedge := gap_dfa_ok.2 (runGapSt z r) (clampGap (d r)) hok
      change 15 + gapPot (runGapSt z r) ≤ 4 * d r + gapPot (runGapSt z (r + 1))
      rw [runGapSt]
      exact le_trans hedge (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.min_le_left _ _)) _)
    }) (fun t ht => ⟨t, ht, rfl, rfl, rfl⟩)
  have htel := chain_diff_telescope z K (fun r hr => Nat.le_of_lt (hch r hr).1)
  dsimp only at hpot
  rw [htel] at hpot
  omega
}

lemma zeros_ico_span_bound (g : ℕ → ℕ) (M_0 p q : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hpM : M_0 ≤ p) (hno2 : ∀ j, p + 1 ≤ j → j ≤ q + 3 → g j ≠ 2)
    (hpost : ∀ m, p ≤ m → m < q → g m ≤ 7 → g (m + 1) ≠ 0) :
    15 * ((Finset.Ico p q).filter (fun n => g n = 0)).card ≤ 4 * (q - p) + 17 := by {
  set S := (Finset.Ico p q).filter (fun n => g n = 0)
  by_cases hne : 0 < S.card
  · let e := S.orderEmbOfFin rfl
    let z : ℕ → ℕ := fun r => if hr : r < S.card then e ⟨r, hr⟩ else 0
    have hmem : ∀ r (hr : r < S.card), p ≤ z r ∧ z r < q ∧ g (z r) = 0 := fun r hr => by {
      have hm := Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨r, hr⟩)
      have hi := Finset.mem_Ico.mp hm.1
      simp only [z, dif_pos hr]
      exact ⟨hi.1, hi.2, hm.2⟩
    }
    have hb0 := hmem 0 hne
    have hbK := hmem (S.card - 1) (by { omega })
    have hch : ∀ r < S.card - 1, IsConsecZeros g (z r) (z (r + 1)) := fun r hr => by {
      have hr0 : r < S.card := by { omega }
      have hr1 : r + 1 < S.card := by { omega }
      have hb_r := hmem r hr0
      have hb_r1 := hmem (r + 1) hr1
      have hlt : z r < z (r + 1) := by {
        simp only [z, dif_pos hr0, dif_pos hr1]
        exact e.strictMono (Nat.lt_succ_self r)
      }
      refine ⟨hlt, hb_r.2.2, hb_r1.2.2, fun k hk1 hk2 hk0 => ?_⟩
      have hkS : k ∈ (S : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hk0⟩)
      rw [← Finset.range_orderEmbOfFin S rfl] at hkS
      rcases hkS with ⟨j, rfl⟩
      simp only [z, dif_pos hr0, dif_pos hr1] at hk1 hk2
      have hj1 : r < j.val := e.lt_iff_lt.mp hk1
      have hj2 : j.val < r + 1 := e.lt_iff_lt.mp hk2
      omega
    }
    have hspan := consec_zeros_span_ge_fifteen_quarter g M_0 (S.card - 1) z h_rec
      (by { omega }) hch (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      (fun m hm1 hm2 => hpost m (by { omega }) (by { omega }))
    omega
  · omega
}

lemma three_pt_zeros_card_le_one (g : ℕ → ℕ) (M_0 q : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hqM : M_0 ≤ q) (hno2 : g (q + 3) ≠ 2)
    (hpost : ∀ m, q ≤ m → m < q + 2 → g m ≤ 7 → g (m + 1) ≠ 0) :
    ((Finset.Ico q (q + 3)).filter (fun n => g n = 0)).card ≤ 1 := by {
  set S := (Finset.Ico q (q + 3)).filter (fun n => g n = 0)
  have hno_adj : ∀ m, q ≤ m → m < q + 2 → ¬ (g m = 0 ∧ g (m + 1) = 0) :=
    fun m hm1 hm2 ⟨hz1, hz2⟩ => hpost m hm1 hm2 (by { omega }) hz2
  by_contra hgt
  have hlt1 : 1 < S.card := by { omega }
  rcases Finset.one_lt_card_iff.mp hlt1 with ⟨x, y, hx, hy, hxy⟩
  rcases Finset.mem_filter.mp hx with ⟨hxi, hxz⟩
  rcases Finset.mem_filter.mp hy with ⟨hyi, hyz⟩
  rcases Finset.mem_Ico.mp hxi with ⟨hx1, hx2⟩
  rcases Finset.mem_Ico.mp hyi with ⟨hy1, hy2⟩
  have hgap2 : g q = 0 → g (q + 2) = 0 → False := fun h0 h2 => by {
    by_cases h1 : g (q + 1) = 0
    · exact hno_adj q le_rfl (by { omega }) ⟨h0, h1⟩
    · have hg3 := isVanEckFrom_eq_gap_of_consec g M_0 q (q + 2) h_rec (by { omega }) (by { omega })
        (h0.trans h2.symm) (fun k hk1 hk2 hk => by {
          have hkq1 : k = q + 1 := by { omega }
          exact h1 (hkq1 ▸ hk.trans h2)
        })
      have hq3 : q + 2 + 1 = q + 3 := by { omega }
      rw [hq3] at hg3
      exact hno2 (by { omega })
  }
  rcases (by { omega } : y = x + 1 ∨ x = y + 1 ∨ (x = q ∧ y = q + 2) ∨ (y = q ∧ x = q + 2)) with
    rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hno_adj x hx1 (by { omega }) ⟨hxz, hyz⟩
  · exact hno_adj y hy1 (by { omega }) ⟨hyz, hxz⟩
  · exact hgap2 hxz hyz
  · exact hgap2 hyz hxz
}

lemma zeros_small_window_le_one (g : ℕ → ℕ) (M_0 A L : ℕ) (hL : L ≤ 2)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hp_m : ∀ m, A ≤ m → m < A + L → g m ≤ 7 → g (m + 1) ≠ 0) :
    ((Finset.Ioc A (A + L)).filter (fun n => g n = 0)).card ≤ 1 := by {
  interval_cases L
  · simp
  · have hle : ((Finset.Ioc A (A + 1)).filter (fun n => g n = 0)).card ≤
        (Finset.Ioc A (A + 1)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioc] at hle
    omega
  · have hsub2 : (Finset.Ioc A (A + 2)).filter (fun n => g n = 0) ⊆
        (Finset.Ico A (A + 3)).filter (fun n => g n = 0) := fun n hn => by {
      rcases Finset.mem_filter.mp hn with ⟨hi, hz⟩
      rcases Finset.mem_Ioc.mp hi with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hz⟩
    }
    exact le_trans (Finset.card_le_card hsub2)
      (three_pt_zeros_card_le_one g M_0 A h_rec hA (hno2 (A + 3) (by { omega }) (by { omega }))
        (fun m hm1 hm2 => hp_m m hm1 (by { omega })))
}

/-- **Upgraded Horizon `H = 7` Window Zero-Density Bound (`15 * #0s ≤ 4 * L + 20`, `4/15 < 2/7`)**:
along ANY `2`-free, post-birth (`≤ 7`) `IsVanEckFrom g M_0` window `[A, A + L + 1]` (`M_0 ≤ A`),
at most `(4 * L + 20) / 15` steps emit `0` (strictly improving Road 09's `H = 3` cap `2 / 7`). -/
theorem post_birth_zeros_four_fifteenths_window_bound (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hpost : ∀ t < L, g (A + t) ≤ 7 → g (A + t + 1) ≠ 0) :
    15 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 4 * L + 20 := by {
  change 15 * (fromZeroIdx g A (A + L)).card ≤ 4 * L + 20
  rw [fromZeroIdx_card_eq g A (A + L)]
  have hp_m : ∀ m, A ≤ m → m < A + L → g m ≤ 7 → g (m + 1) ≠ 0 := fun m hm1 hm2 hle => by {
    have hm_eq : A + (m - A) = m := by { omega }
    have hm1_eq : A + (m - A) + 1 = m + 1 := by { omega }
    have hle' : g (A + (m - A)) ≤ 7 := by { rwa [hm_eq] }
    have hp := hpost (m - A) (by { omega }) hle'
    rwa [hm1_eq] at hp
  }
  by_cases hL3 : L ≤ 2
  · have hc := zeros_small_window_le_one g M_0 A L hL3 h_rec hA hno2 hp_m
    omega
  · let q := A + L - 2
    let S1 := (Finset.Ico (A + 1) q).filter (fun n => g n = 0)
    let S2 := (Finset.Ico q (q + 3)).filter (fun n => g n = 0)
    have hsub : (Finset.Ioc A (A + L)).filter (fun n => g n = 0) ⊆ S1 ∪ S2 := fun n hn => by {
      rcases Finset.mem_filter.mp hn with ⟨hi, hz⟩
      rcases Finset.mem_Ioc.mp hi with ⟨h1, h2⟩
      by_cases hnq : n < q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by { omega }, hnq⟩, hz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hz⟩)
    }
    have hc_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le S1 S2)
    have hS1 := zeros_ico_span_bound g M_0 (A + 1) q h_rec (by { omega })
      (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
      (fun m hm1 hm2 => hp_m m (by { omega }) (by { omega }))
    have hS2 := three_pt_zeros_card_le_one g M_0 q h_rec (by { omega })
      (hno2 (q + 3) (by { omega }) (by { omega }))
      (fun m hm1 hm2 => hp_m m (by { omega }) (by { omega }))
    change 15 * S1.card ≤ 4 * (q - (A + 1)) + 17 at hS1
    change S2.card ≤ 1 at hS2
    omega
}

/-- **Unconditional Post-Cut `IsVanEckFrom` `4 / 15` Zero-Density Bound (Without `hpost`)**:
every `IsVanEckFrom g M_0` sequence admits a uniform constant `C` such that EVERY `2`-free window
`[A, A + L + 1]` (`M_0 ≤ A`) satisfies `15 * #0s ≤ 4 * L + C`. -/
theorem isVanEckFrom_unconditional_zeros_four_fifteenths (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ∃ C, ∀ A L, M_0 ≤ A → (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2) →
      15 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 4 * L + C := by {
  rcases exists_post_small_births_cut g M_0 7 h_rec with ⟨M_7, hM7, hpost7⟩
  refine ⟨11 * (M_7 - M_0) + 20, fun A L hA hno2 => ?_⟩
  by_cases hAM : M_7 ≤ A
  · have hb := post_birth_zeros_four_fifteenths_window_bound g M_0 A L h_rec hA hno2
      (fun t _ => hpost7 (A + t) (by { omega }))
    omega
  · by_cases hAL : A + L ≤ M_7
    · have hle : ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤
          (Finset.Ico A (A + L)).card := Finset.card_filter_le _ _
      rw [Nat.card_Ico] at hle
      omega
    · let S1 := Finset.Ico A M_7
      let S2 := (Finset.Ico M_7 (M_7 + (A + L - M_7))).filter (fun m => g (m + 1) = 0)
      have hsub : (Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0) ⊆ S1 ∪ S2 :=
        fun m hm => by {
          rcases Finset.mem_filter.mp hm with ⟨hi, hz⟩
          rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
          by_cases hm7 : m < M_7
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨h1, hm7⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hz⟩)
        }
      have hcu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le S1 S2)
      have hc1 : S1.card = M_7 - A := Nat.card_Ico A M_7
      have hc2 := post_birth_zeros_four_fifteenths_window_bound g M_0 M_7 (A + L - M_7) h_rec hM7
        (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
        (fun t _ => hpost7 (M_7 + t) (by { omega }))
      change 15 * S2.card ≤ 4 * (A + L - M_7) + 20 at hc2
      omega
}

/-- **Unconditional `4 / 15` Zero-Density Bound on `2`-Free `vanEckNthTerm` Windows (`A ≥ 66`)**:
holds on EVERY `2`-free interval `[A, A + L + 1]` of the true Van Eck sequence (`A ≥ 66`). -/
theorem vanEck_two_free_window_zeros_four_fifteenths (A L : ℕ) (hA : 66 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2) :
    15 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤
      4 * L + 20 := by {
  refine post_birth_zeros_four_fifteenths_window_bound vanEckNthTerm 0 A L
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) hno2 (fun t _ hle => ?_)
  exact vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega }) (by { omega })
}

/-- **Global `vanEckNthTerm` `2`-Free Tail Zero-Density & Distinct-Value Cap (`4 / 15`)**:
under `∀ m > N_0, a(m) ≠ 2`, both `(posZeroIndices N).card` and `(seenValues N).card` are bounded
above by `(4 * N + 11 * (max N_0 66 + 1) + 20) / 15` for ALL `N`. -/
theorem vanEck_no_twos_global_zeros_four_fifteenths (N_0 N : ℕ)
    (h_no_twos : ∀ m > N_0, vanEckNthTerm m ≠ 2) :
    let A := max N_0 66 + 1
    15 * (posZeroIndices N).card ≤ 4 * N + 11 * A + 20 ∧
      15 * (seenValues N).card ≤ 4 * N + 11 * A + 20 := by {
  intro A
  have hmain : 15 * (posZeroIndices N).card ≤ 4 * N + 11 * A + 20 := by {
    by_cases hNA : N ≤ A
    · have hle : (posZeroIndices N).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hle
      omega
    · let S_pre := Finset.Icc 1 A
      let S_post := (Finset.Ioc A N).filter (fun n => vanEckNthTerm n = 0)
      have hsub : posZeroIndices N ⊆ S_pre ∪ S_post := fun n hn => by {
        rcases Finset.mem_filter.mp hn with ⟨hi, hz⟩
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        by_cases hnA : n ≤ A
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, hnA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by { omega }, h2⟩, hz⟩)
      }
      have hcu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le S_pre S_post)
      have hc_pre : S_pre.card = A := by { simp [S_pre] }
      have hAL : A + (N - A) = N := by { omega }
      have hwin := vanEck_two_free_window_zeros_four_fifteenths A (N - A) (by { omega })
        (fun j hj1 _ => h_no_twos j (by { omega }))
      have hceq : ((Finset.Ico A (A + (N - A))).filter
          (fun m => vanEckNthTerm (m + 1) = 0)).card = S_post.card := by {
        change (fromZeroIdx vanEckNthTerm A (A + (N - A))).card = S_post.card
        rw [fromZeroIdx_card_eq vanEckNthTerm A (A + (N - A)), hAL]
      }
      rw [hceq] at hwin
      omega
  }
  exact ⟨hmain, by { rwa [seenValues_card_eq_posZeroIndices_card N] }⟩
}

/-- **Window Excess-Zero `InfiniteTwos` Bridge (`4 * L + 20 < 15 * #0s` Forces a `2`)**:
any post-`66` window `[A, A + L)` exceeding `4 * L + 20` contains a `2` in `[A, A + L + 1]`, so
infinitely many `4 / 15`-excess windows imply `InfiniteTwos`. -/
theorem four_fifteenths_zero_excess_forces_two :
    (∀ A L, 66 ≤ A →
      4 * L + 20 < 15 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card →
        ∃ j, A ≤ j ∧ j ≤ A + L + 1 ∧ vanEckNthTerm j = 2) ∧
    ((∀ N, ∃ A > N, ∃ L,
        4 * L + 20 <
          15 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card) →
      InfiniteTwos) := by {
  have hloc : ∀ A L, 66 ≤ A →
      4 * L + 20 < 15 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card →
        ∃ j, A ≤ j ∧ j ≤ A + L + 1 ∧ vanEckNthTerm j = 2 := by {
    intro A L hA hgt
    by_contra hno
    push Not at hno
    have hbnd := vanEck_two_free_window_zeros_four_fifteenths A L hA hno
    omega
  }
  refine ⟨hloc, fun hinf N => ?_⟩
  rcases hinf (max N 66) with ⟨A, hA_gt, L, hgt⟩
  rcases hloc A L (by { omega }) hgt with ⟨j, hj1, _, hj2⟩
  exact ⟨j, by { omega }, hj2⟩
}

end R09Sub02
