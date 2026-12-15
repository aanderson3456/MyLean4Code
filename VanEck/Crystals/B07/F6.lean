import Crystals.B07.F3
import Crystals.B07.F4
import Crystals.B07.F5

/-! # Crystal B07 / Facet F6 — Universal `2`-Free Zero-Cut Frontier (`z_0 ≤ 13`) -/

/-- Unconditional `(1, 1)`-stutter exclusion at every `j ≥ M` for `IsVanEckFrom f M` hitting a
zero `f z = 0` (`M ≤ z`), unifying `F5`'s post-zero bound with forward propagation to `z`. -/
theorem b07_f6_no_stutter_from_zero {f : ℕ → ℕ} {M z : ℕ}
    (hfz : f z = 0) (hr : IsVanEckFrom f M) (hMz : M ≤ z) :
    ∀ j, M ≤ j → ¬ (f j = 1 ∧ f (j + 1) = 1) := by {
  intro j hMj h11
  rcases le_or_gt z j with hzj | hjz
  · exact (b07_f5_stutter_and_odd_bound hfz hr hMz).1 (j - z)
      ((congrArg (fun x => f x = 1 ∧ f (x + 1) = 1) (Nat.add_sub_of_le hzj)).mpr h11)
  · have h_all : ∀ n, f (j + n) = 1 ∧ f (j + n + 1) = 1 := by {
      intro n
      induction n with
      | zero => exact h11
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hstep := hr (j + k + 1) (Nat.le_trans hMj (Nat.le_add_right j (k + 1)))
        simp only [ih.2, lastOccBeforeFn, ih.1, ↓reduceIte] at hstep
        exact hstep.trans (Nat.add_sub_cancel_left (j + k) 1)
    }
    exact Nat.noConfusion (hfz.symm.trans
      ((congrArg f (Nat.add_sub_of_le (Nat.le_of_lt hjz))).symm.trans (h_all (z - j)).1))
}

/-- Stutter-hypothesis-free wrapper for `b07_f4_twoFreePreCut_sound`: any `IsVanEckFrom f M`
(`M = z_0 - (steps + 1)`) with `f 0 = f 1 = f z_0 = 0` emits `2` on `[M, z_0 + 1 + fuel]`. -/
theorem b07_f6_twoFreePreCut_sound_uncond (f : ℕ → ℕ) (d steps z_0 fuel : ℕ)
    (h_le : steps + 2 ≤ z_0) (hfl1 : 1 ≤ fuel) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - (steps + 1)))
    (h_cert : b07_f4_refuteTwoFreePreCut d steps z_0 fuel = true) :
    ∃ k, z_0 - (steps + 1) ≤ k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 :=
  b07_f4_twoFreePreCut_sound f d steps z_0 fuel h_le hfl1 hbnd hf0 hf1 hfz0 h_rec
    (fun j hj _ => b07_f6_no_stutter_from_zero hfz0 h_rec (Nat.sub_le z_0 _) j hj) h_cert

/-- Uniform `M_0 = 4` zero cuts at `z_0 = 5` and `z_0 = 8` certified via `F3`'s
`b07_f3_unifiedPreCutCheck_sound` with no external stutter hypothesis. -/
theorem b07_f6_universal_twoFree_z0_eq_5_and_8 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (h_rec : IsVanEckFrom f 4) :
    (f 5 = 0 → ∃ k, 4 ≤ k ∧ k ≤ 154 ∧ f k = 2) ∧
      (f 8 = 0 → ∃ k, 4 ≤ k ∧ k ≤ 207 ∧ f k = 2) := by {
  refine ⟨fun h5 => ?_, fun h8 => ?_⟩
  · exact (b07_f3_unifiedPreCutCheck_sound (Nat.beq · 2) true f 8 149 0 5 (by { decide })
      (by { decide }) (by { decide }) hf0 hf1 h5 h_rec (fun j hj _ =>
        b07_f6_no_stutter_from_zero h5 h_rec (by { decide }) j (Nat.le_trans (by { decide }) hj))
      (by { decide +kernel })).imp fun _ hk => ⟨hk.1, hk.2.1, Nat.beq_eq.mp hk.2.2⟩
  · exact (b07_f3_unifiedPreCutCheck_sound (Nat.beq · 2) true f 8 199 3 8 (by { decide })
      (by { decide }) (by { decide }) hf0 hf1 h8 h_rec (fun j hj _ =>
        b07_f6_no_stutter_from_zero h8 h_rec (by { decide }) j (Nat.le_trans (by { decide }) hj))
      (by { decide +kernel })).imp fun _ hk => ⟨hk.1, hk.2.1, Nat.beq_eq.mp hk.2.2⟩
}

/-- Universal `2`-Free Zero Cut at `z_0 = 11` (`M_0 = 4`, stutter-free hypothesis eliminated):
every `IsVanEckFrom f 4` with `f 0 = f 1 = f 11 = 0` emits `f k = 2` on `[4, 155]`. -/
theorem b07_f6_universal_twoFree_z0_eq_11 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf11 : f 11 = 0) (h_rec : IsVanEckFrom f 4) : ∃ k, 4 ≤ k ∧ k ≤ 155 ∧ f k = 2 :=
  b07_f6_twoFreePreCut_sound_uncond f 8 6 11 143 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf11 h_rec (by { decide +kernel })

/-- Universal `2`-Free Zero Cut at `z_0 = 12` (`M_0 = 4`, sharp `fuel = 14`, `d = 5`):
every `IsVanEckFrom f 4` with `f 0 = f 1 = f 12 = 0` emits `f k = 2` on `[4, 27]`. -/
theorem b07_f6_universal_twoFree_z0_eq_12 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf12 : f 12 = 0) (h_rec : IsVanEckFrom f 4) : ∃ k, 4 ≤ k ∧ k ≤ 27 ∧ f k = 2 :=
  b07_f6_twoFreePreCut_sound_uncond f 5 7 12 14 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf12 h_rec (by { decide +kernel })

/-- Universal `2`-Free Zero Cut at `z_0 = 13` (`M_0 = 4`, sharp `fuel = 178`, `d = 8`):
every `IsVanEckFrom f 4` with `f 0 = f 1 = f 13 = 0` emits `f k = 2` on `[4, 192]`. -/
theorem b07_f6_universal_twoFree_z0_eq_13 (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf13 : f 13 = 0) (h_rec : IsVanEckFrom f 4) : ∃ k, 4 ≤ k ∧ k ≤ 192 ∧ f k = 2 :=
  b07_f6_twoFreePreCut_sound_uncond f 8 8 13 178 (by { decide }) (by { decide }) (by { decide })
    hf0 hf1 hf13 h_rec (by { decide +kernel })

/-- **Unified Universal `2`-Free Zero-Cut Frontier (`z_0 ≤ 13`)**: merges `Road01` (`z_0 ≤ 7`),
`F3` (`z_0 = 5, 8`), `F4` (`z_0 = 9, 10`), `F5` (stutter elimination), and `F6` (`z_0 = 11..13`)
for uniform `M_0 = 4` (`5 ≤ z_0 ≤ 13`), full `3 ≤ z_0 ≤ 13`, and the `14 ≤ z_0` zero push. -/
theorem b07_f6_universal_twoFree_frontier (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∀ z_0, 5 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f 4 →
      ∃ k, 4 ≤ k ∧ k ≤ 385 ∧ f k = 2) ∧
    (∀ z_0, 3 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f (min 4 (z_0 - 2)) →
      ∃ k, min 4 (z_0 - 2) ≤ k ∧ k ≤ 385 ∧ f k = 2) ∧
    ((∀ k, 4 ≤ k → k ≤ 385 → f k ≠ 2) → IsVanEckFrom f 4 →
      ∀ z_0, 5 ≤ z_0 → f z_0 = 0 → 14 ≤ z_0) := by {
  have up {a b : ℕ} (hb : b ≤ 385) (h : ∃ k, a ≤ k ∧ k ≤ b ∧ f k = 2) :=
    h.imp fun _ hk => And.intro hk.1 (And.intro (Nat.le_trans hk.2.1 hb) hk.2.2)
  have w2 {z fl} (h3 : 3 ≤ z) (hz : f z = 0) (hr : IsVanEckFrom f (z - 2))
      (hc : trieRefuteW2Z0 9 z fl = true) (h385 : z + 1 + fl ≤ 385) :=
    (trieRefuteW2Z0_sound f 9 z fl h3 (Nat.le_trans h385 (by { decide })) hf0 hf1 hz hr hc).imp
      fun _ hk => And.intro (Nat.le_of_lt hk.1) (And.intro (Nat.le_trans hk.2.1 h385) hk.2.2)
  have h5_13 : ∀ z_0, 5 ≤ z_0 → z_0 ≤ 13 → f z_0 = 0 → IsVanEckFrom f 4 →
      ∃ k, 4 ≤ k ∧ k ≤ 385 ∧ f k = 2 := fun z_0 h5 h13 hfz hr =>
    let h58 := b07_f6_universal_twoFree_z0_eq_5_and_8 f hf0 hf1 hr
    match z_0, h5, h13, hfz with
    | 0, h, _, _ | 1, h, _, _ | 2, h, _, _ | 3, h, _, _ | 4, h, _, _ => absurd h (by { decide })
    | 5, _, _, hz => up (by { decide }) (h58.1 hz)
    | 6, _, _, hz => w2 (by { decide }) hz hr trieRefuteW2Z0_six_cert (by { decide })
    | 7, _, _, hz => (z0_seven_w2_universal_no_twos_obstruction f hf0 hf1 hz (fun m hm =>
        hr m (Nat.le_trans (Nat.le_succ 4) hm))).imp fun _ hk =>
          ⟨Nat.le_trans (Nat.le_succ 4) (Nat.le_of_lt hk.1), hk.2.1, hk.2.2⟩
    | 8, _, _, hz => up (by { decide }) (h58.2 hz)
    | 9, _, _, hz => up (by { decide }) (b07_f4_universal_twoFree_z0_eq_9 f hf0 hf1 hz hr
        fun j hj _ => b07_f6_no_stutter_from_zero hz hr (by { decide }) j hj)
    | 10, _, _, hz => up (by { decide }) (b07_f4_universal_twoFree_z0_eq_10 f hf0 hf1 hz hr
        fun j hj _ => b07_f6_no_stutter_from_zero hz hr (by { decide }) j hj)
    | 11, _, _, hz => up (by { decide }) (b07_f6_universal_twoFree_z0_eq_11 f hf0 hf1 hz hr)
    | 12, _, _, hz => up (by { decide }) (b07_f6_universal_twoFree_z0_eq_12 f hf0 hf1 hz hr)
    | 13, _, _, hz => up (by { decide }) (b07_f6_universal_twoFree_z0_eq_13 f hf0 hf1 hz hr)
    | n + 14, _, hle, _ => absurd (Nat.le_trans (Nat.le_add_left 14 n) hle) (by { decide })
  refine ⟨h5_13, fun z_0 h3 h13 hfz hr => ?_, fun hno2 hr z_0 h5 hz =>
    (Nat.lt_or_ge z_0 14).elim (fun hlt => False.elim ((h5_13 z_0 h5 (Nat.le_of_lt_succ hlt) hz hr
      ).elim fun _ hk => hno2 _ hk.1 hk.2.1 hk.2.2)) id⟩
  match z_0, h3, h13, hfz, hr with
  | 0, h, _, _, _ | 1, h, _, _, _ | 2, h, _, _, _ => exact absurd h (by { decide })
  | 3, _, _, hz, hr3 => exact w2 (by { decide }) hz hr3 trieRefuteW2Z0_three_cert (by { decide })
  | 4, _, _, hz, hr4 => exact w2 (by { decide }) hz hr4 trieRefuteW2Z0_four_cert (by { decide })
  | n + 5, _, h13, hz, hr5 =>
    have hm : min 4 (n + 5 - 2) ≤ 4 := Nat.min_le_left 4 _
    exact (h5_13 (n + 5) (Nat.le_add_left 5 n) h13 hz (fun m h => hr5 m (Nat.le_trans hm h))).imp
      fun _ hk => ⟨Nat.le_trans hm hk.1, hk.2.1, hk.2.2⟩
}
