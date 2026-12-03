/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.03 — Generalized `s`-Shift Periodic Orbits (`gap_i = c_{(i + s) % P}`):
Counterexamples at `gcd(s, P) > 1` and Coprime Shift Invariants.
-/
import Roads.Road10_RecurrenceToTwosBridge

namespace R10Sub03

/-- Cyclic forward `+s` shift `(i + s) % P` and backward `-d` shift `(i + P - d) % P` on `Fin P`. -/
def shiftIdx {P : ℕ} (s : ℕ) (i : Fin P) : Fin P := ⟨(i.val + s) % P, Nat.mod_lt _ (Fin.pos i)⟩
def backIdx {P : ℕ} (d : ℕ) (i : Fin P) : Fin P := ⟨(i.val + P - d) % P, Nat.mod_lt _ (Fin.pos i)⟩

/-- Generalized `s`-shift periodic Van Eck condition on `Fin P → ℕ`: `0 < P` and at every `i`,
`g = c (shiftIdx s i)` lies in `[1, P]` and is the exact distance back to the most recent `c i`. -/
def IsShiftVanEckCycle (P s : ℕ) (c : Fin P → ℕ) : Prop :=
  0 < P ∧ ∀ i : Fin P,
    let g := c (shiftIdx s i)
    1 ≤ g ∧ g ≤ P ∧ c (backIdx g i) = c i ∧ ∀ d < g, 1 ≤ d → c (backIdx d i) ≠ c i

instance instDecidableIsShiftVanEckCycle (P s : ℕ) (c : Fin P → ℕ) :
    Decidable (IsShiftVanEckCycle P s c) := by {
  unfold IsShiftVanEckCycle
  infer_instance
}

def cycle4Shift2 : Fin 4 → ℕ := ![4, 4, 3, 1]
def cycle6Shift3 : Fin 6 → ℕ := ![2, 6, 3, 6, 4, 3]
def repeatCycle {P : ℕ} (m : ℕ) (hP : 0 < P) (c : Fin P → ℕ) (i : Fin (m * P)) : ℕ :=
  c ⟨i.val % P, Nat.mod_lt _ hP⟩
def shadow {P : ℕ} (s : ℕ) (c : Fin P → ℕ) (i : Fin P) : Finset (Fin P) :=
  Finset.univ.image (fun d : Fin (c (shiftIdx s i)) => backIdx d.val i)

lemma zmod_shift_back_and_bij (P s : ℕ) :
    (∀ {i j : Fin P}, (i.val : ZMod P) = (j.val : ZMod P) → i = j) ∧
    (∀ (i : Fin P) (t d : ℕ), d ≤ P →
      ((shiftIdx t i).val : ZMod P) = (i.val : ZMod P) + (t : ZMod P) ∧
      ((backIdx d i).val : ZMod P) = (i.val : ZMod P) - (d : ZMod P)) ∧
    Function.Bijective (shiftIdx (P := P) s) ∧
    ∀ (k1 k2 : Fin P) (d1 d2 : ℕ), d2 ≤ d1 → d1 ≤ P →
      backIdx d1 k1 = backIdx d2 k2 → k2 = backIdx (d1 - d2) k1 := by {
  have hfe : ∀ {i j : Fin P}, (i.val : ZMod P) = (j.val : ZMod P) → i = j := fun {i j} h => by {
    haveI : NeZero P := ⟨Nat.ne_of_gt (Fin.pos i)⟩
    have hm := (zmod_eq P i.val j.val).mp h
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hm
    exact Fin.ext hm
  }
  have hsb : ∀ (i : Fin P) (t d : ℕ), d ≤ P →
      ((shiftIdx t i).val : ZMod P) = (i.val : ZMod P) + (t : ZMod P) ∧
      ((backIdx d i).val : ZMod P) = (i.val : ZMod P) - (d : ZMod P) := fun i t d _ => ⟨by {
    dsimp only [shiftIdx]
    rw [ZMod.natCast_mod, Nat.cast_add]
  }, by {
    dsimp only [backIdx]
    rw [ZMod.natCast_mod, Nat.cast_sub (by { omega }), Nat.cast_add, ZMod.natCast_self]
    ring
  }⟩
  refine ⟨hfe, hsb, Finite.surjective_iff_bijective.mp (fun j => ?_),
    fun k1 k2 d1 d2 hle hd1 h => ?_⟩
  · refine ⟨backIdx (s % P) j, hfe ?_⟩
    rw [(hsb _ s 0 (Nat.zero_le P)).1,
      (hsb j 0 (s % P) (le_of_lt (Nat.mod_lt s (Fin.pos j)))).2, ZMod.natCast_mod]
    ring
  · apply hfe
    have hz : ((backIdx d1 k1).val : ZMod P) = ((backIdx d2 k2).val : ZMod P) := by { rw [h] }
    rw [(hsb k1 0 d1 hd1).2, (hsb k2 0 d2 (le_trans hle hd1)).2] at hz
    rw [(hsb k1 0 (d1 - d2) (by { omega })).2, Nat.cast_sub hle]
    linear_combination -hz
}

lemma fin4_coprime_rigidity_aux :
    ∀ a b d e : Fin 4,
      (IsShiftVanEckCycle 4 1 ![a.val + 1, b.val + 1, d.val + 1, e.val + 1] →
        a.val = 0 ∧ b.val = 0 ∧ d.val = 0 ∧ e.val = 0) ∧
      (IsShiftVanEckCycle 4 3 ![a.val + 1, b.val + 1, d.val + 1, e.val + 1] →
        a.val = 0 ∧ b.val = 0 ∧ d.val = 0 ∧ e.val = 0) := by { decide }

/-- **Period-`4` Sharp Coprimality Dichotomy**: `c = ![4, 4, 3, 1]` (`P = 4, s = 2`) is a valid
non-constant `2`-shift periodic cycle (`gcd(2, 4) = 2 > 1`), whereas for EVERY coprime shift `s`
(`Nat.Coprime s 4`), every `s`-shift periodic cycle on `Fin 4` collapses to constant `1`. -/
theorem cycle4_shift_dichotomy :
    (IsShiftVanEckCycle 4 2 cycle4Shift2 ∧ cycle4Shift2 0 ≠ cycle4Shift2 3 ∧ ¬ Nat.Coprime 2 4) ∧
      ∀ s, Nat.Coprime s 4 →
        ∀ c : Fin 4 → ℕ, IsShiftVanEckCycle 4 s c → ∀ i : Fin 4, c i = 1 := by {
  refine ⟨⟨by { decide }, by { decide }, by { decide }⟩, fun s hcop c hc => ?_⟩
  have hzb := zmod_shift_back_and_bij 4 s
  have hsh : shiftIdx (P := 4) s = shiftIdx (s % 4) := funext (fun i => hzb.1 (by {
    rw [(hzb.2.1 i s 0 (Nat.zero_le 4)).1,
      (hzb.2.1 i (s % 4) 0 (Nat.zero_le 4)).1, ZMod.natCast_mod]
  }))
  have hb : ∀ j : Fin 4, 1 ≤ c j ∧ c j ≤ 4 := fun j => by {
    rcases hzb.2.2.1.2 j with ⟨i, rfl⟩
    exact ⟨(hc.2 i).1, (hc.2 i).2.1⟩
  }
  let f : Fin 4 → Fin 4 := fun j => ⟨c j - 1,
    Nat.sub_lt_left_of_lt_add (hb j).1 (Nat.lt_succ_of_le (hb j).2)⟩
  have hvec : c = ![(f 0).val + 1, (f 1).val + 1, (f 2).val + 1, (f 3).val + 1] :=
    funext (fun j => by {
      fin_cases j
      · exact (Nat.sub_add_cancel (hb 0).1).symm
      · exact (Nat.sub_add_cancel (hb 1).1).symm
      · exact (Nat.sub_add_cancel (hb 2).1).symm
      · exact (Nat.sub_add_cancel (hb 3).1).symm
    })
  simp only [IsShiftVanEckCycle, hsh, hvec] at hc
  have hnot2 : ¬ 2 ∣ s := fun hd2 => by {
    have hd : 2 ∣ Nat.gcd s 4 := Nat.dvd_gcd hd2 ⟨2, rfl⟩
    rw [hcop] at hd
    omega
  }
  have hz : (f 0).val = 0 ∧ (f 1).val = 0 ∧ (f 2).val = 0 ∧ (f 3).val = 0 := by {
    rcases (by { omega } : s % 4 = 1 ∨ s % 4 = 3) with h1 | h3
    · rw [h1] at hc
      exact (fin4_coprime_rigidity_aux (f 0) (f 1) (f 2) (f 3)).1 hc
    · rw [h3] at hc
      exact (fin4_coprime_rigidity_aux (f 0) (f 1) (f 2) (f 3)).2 hc
  }
  intro i
  rw [hvec]
  fin_cases i
  · exact congrArg (· + 1) hz.1
  · exact congrArg (· + 1) hz.2.1
  · exact congrArg (· + 1) hz.2.2.1
  · exact congrArg (· + 1) hz.2.2.2
}

/-- Period-multiplication lifting: repeating any `(P, s)`-shift cycle `m ≥ 1` times yields a
valid `(m * P, s)`-shift Van Eck cycle on `Fin (m * P)`. -/
theorem repeatCycle_isShiftVanEckCycle {P s m : ℕ} (hP : 0 < P) (hm : 1 ≤ m) (c : Fin P → ℕ)
    (hc : IsShiftVanEckCycle P s c) :
    IsShiftVanEckCycle (m * P) s (repeatCycle m hP c) := by {
  refine ⟨Nat.mul_pos hm hP, fun i => ?_⟩
  let i0 : Fin P := ⟨i.val % P, Nat.mod_lt _ hP⟩
  have hsh : repeatCycle m hP c (shiftIdx s i) = c (shiftIdx s i0) := congrArg c (Fin.ext (by {
    dsimp only [shiftIdx, i0]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left P m), Nat.add_mod i.val s,
      Nat.add_mod (i.val % P) s, Nat.mod_mod]
  }))
  have hbk : ∀ d ≤ P, repeatCycle m hP c (backIdx d i) = c (backIdx d i0) := fun d hd =>
    congrArg c (Fin.ext (by {
      dsimp only [backIdx, i0]
      have hm1 : m * P = P + (m - 1) * P := by {
        cases m with
        | zero => omega
        | succ n =>
          simp only [Nat.add_sub_cancel]
          ring
      }
      have hdiv : i.val + m * P - d =
          (i.val % P + P - d) + (P * (i.val / P) + (m - 1) * P) := by {
        have hd0 := Nat.div_add_mod i.val P
        omega
      }
      have hmul : P * (i.val / P) + (m - 1) * P = (i.val / P + (m - 1)) * P := by { ring }
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left P m), hdiv, hmul, Nat.add_mul_mod_self_right]
    }))
  have hi0 := hc.2 i0
  refine ⟨hsh.symm ▸ hi0.1, le_trans (hsh.symm ▸ hi0.2.1) (Nat.le_mul_of_pos_left P hm),
    hsh ▸ hbk _ hi0.2.1 ▸ hi0.2.2.1, fun d hd1 hd2 => ?_⟩
  rw [hsh] at hd1
  rw [hbk d (le_trans (Nat.le_of_lt hd1) hi0.2.1)]
  exact hi0.2.2.2 d hd1 hd2
}

/-- **Infinite Even-Period `gcd(s, P) > 1` Counterexample Families**: explicit non-constant
`s = 2` cycles for `P = m * 4` (`m ≥ 1`) and `s = 3` cycles for `P = m * 6` (`![2, 6, 3, 6, 4, 3]`),
proving `[D3]` fails infinitely often whenever coprimality is dropped. -/
theorem even_noncoprime_infinite_families :
    (∀ m ≥ 1, IsShiftVanEckCycle (m * 4) 2 (repeatCycle m (by { decide }) cycle4Shift2) ∧
      ¬ Nat.Coprime 2 (m * 4) ∧ ∃ i j : Fin (m * 4),
        repeatCycle m (by { decide }) cycle4Shift2 i ≠
          repeatCycle m (by { decide }) cycle4Shift2 j) ∧
    (∀ m ≥ 1, IsShiftVanEckCycle (m * 6) 3 (repeatCycle m (by { decide }) cycle6Shift3) ∧
      ¬ Nat.Coprime 3 (m * 6) ∧ ∃ i j : Fin (m * 6),
        repeatCycle m (by { decide }) cycle6Shift3 i ≠
          repeatCycle m (by { decide }) cycle6Shift3 j) := by {
  refine ⟨fun m hm =>
    ⟨repeatCycle_isShiftVanEckCycle (by { decide }) hm cycle4Shift2 (by { decide }),
      fun hcop => ?_, ⟨0, by { omega }⟩, ⟨3, by { omega }⟩, by {
        dsimp only [repeatCycle]
        exact (by { decide } : cycle4Shift2 0 ≠ cycle4Shift2 3)
      }⟩,
    fun m hm =>
      ⟨repeatCycle_isShiftVanEckCycle (by { decide }) hm cycle6Shift3 (by { decide }),
        fun hcop => ?_, ⟨0, by { omega }⟩, ⟨1, by { omega }⟩, by {
          dsimp only [repeatCycle]
          exact (by { decide } : cycle6Shift3 0 ≠ cycle6Shift3 1)
        }⟩⟩
  · have hd : 2 ∣ Nat.gcd 2 (m * 4) := Nat.dvd_gcd (dvd_refl 2) ⟨2 * m, by { ring }⟩
    rw [hcop] at hd
    omega
  · have hd : 3 ∣ Nat.gcd 3 (m * 6) := Nat.dvd_gcd (dvd_refl 3) ⟨2 * m, by { ring }⟩
    rw [hcop] at hd
    omega
}

lemma shadow_card_and_disjoint {P s : ℕ} {c : Fin P → ℕ} (hc : IsShiftVanEckCycle P s c) :
    (∀ i : Fin P, (shadow s c i).card = c (shiftIdx s i)) ∧
    ∀ (i1 i2 : Fin P), c i1 = c i2 → i1 ≠ i2 → Disjoint (shadow s c i1) (shadow s c i2) := by {
  have hzb := zmod_shift_back_and_bij P s
  refine ⟨fun i => ?_, fun i1 i2 hceq hne => Finset.disjoint_left.mpr (fun y hy1 hy2 => ?_)⟩
  · haveI : NeZero P := ⟨Nat.ne_of_gt hc.1⟩
    have hinj : Function.Injective (fun d : Fin (c (shiftIdx s i)) => backIdx d.val i) :=
      fun d1 d2 heq => Fin.ext (mod_sub_inj P i.val (c (shiftIdx s i)) (hc.2 i).2.1
        d1.val d2.val d1.isLt d2.isLt (congrArg Fin.val heq))
    rw [shadow, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  · rcases Finset.mem_image.mp hy1 with ⟨d1, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨d2, _, heq⟩
    have h1 := d1.isLt
    have h2 := d2.isLt
    have hg1 := (hc.2 i1).2.1
    have hg2 := (hc.2 i2).2.1
    rcases le_or_gt d1.val d2.val with hle | hgt
    · have hk := hzb.2.2.2 i2 i1 d2.val d1.val hle (by { omega }) heq
      rcases eq_or_lt_of_le hle with hd_eq | hd_lt
      · have h0 : backIdx (d2.val - d1.val) i2 = i2 := hzb.1 (by {
          rw [Nat.sub_eq_zero_of_le (le_of_eq hd_eq.symm), (hzb.2.1 i2 0 0 (Nat.zero_le P)).2]
          ring
        })
        exact hne (hk.trans h0)
      · exact (hc.2 i2).2.2.2 (d2.val - d1.val) (by { omega }) (by { omega }) (hk ▸ hceq)
    · have hk := hzb.2.2.2 i1 i2 d1.val d2.val (by { omega }) (by { omega }) heq.symm
      exact (hc.2 i1).2.2.2 (d1.val - d2.val) (by { omega }) (by { omega }) (hk ▸ hceq.symm)
}

lemma fiber_gap_sum_eq_period {P s : ℕ} {c : Fin P → ℕ} (hc : IsShiftVanEckCycle P s c)
    (v : ℕ) (hv : v ∈ Finset.univ.image c) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin P => c i = v), c (shiftIdx s i) = P := by {
  have hzb := zmod_shift_back_and_bij P s
  have hsd := shadow_card_and_disjoint hc
  let F := Finset.univ.filter (fun i : Fin P => c i = v)
  have hcov : F.biUnion (shadow s c) = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun x => by {
    rcases Finset.mem_image.mp hv with ⟨i0, _, rfl⟩
    have hex : ∃ t, t < P ∧ c (shiftIdx t x) = c i0 := ⟨(backIdx x.val i0).val,
      (backIdx x.val i0).isLt, congrArg c (hzb.1 (by {
        rw [(hzb.2.1 x _ 0 (Nat.zero_le P)).1, (hzb.2.1 i0 0 x.val (le_of_lt x.isLt)).2]
        ring
      }))⟩
    classical
    let t := Nat.find hex
    have ht := Nat.find_spec hex
    let i := shiftIdx t x
    have hbk_x : backIdx t i = x := hzb.1 (by {
      rw [(hzb.2.1 i 0 t (le_of_lt ht.1)).2, (hzb.2.1 x t 0 (Nat.zero_le P)).1]
      ring
    })
    have ht_lt : t < c (shiftIdx s i) := by {
      by_contra hge
      let g := c (shiftIdx s i)
      have hg := hc.2 i
      have hfg : shiftIdx (t - g) x = backIdx g i := hzb.1 (by {
        rw [(hzb.2.1 x (t - g) 0 (Nat.zero_le P)).1, (hzb.2.1 i 0 g hg.2.1).2,
          (hzb.2.1 x t 0 (Nat.zero_le P)).1, Nat.cast_sub (by { omega })]
        ring
      })
      exact Nat.find_min hex (by { omega })
        ⟨by { omega }, (congrArg c hfg).trans (hg.2.2.1.trans ht.2)⟩
    }
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht.2⟩,
      Finset.mem_image.mpr ⟨⟨t, ht_lt⟩, Finset.mem_univ _, hbk_x⟩⟩
  })
  have hc_eq := congrArg Finset.card hcov
  rw [Finset.card_biUnion (fun i1 hi1 i2 hi2 hne =>
    hsd.2 i1 i2 ((Finset.mem_filter.mp hi1).2.trans (Finset.mem_filter.mp hi2).2.symm) hne),
    Finset.card_univ, Fintype.card_fin] at hc_eq
  exact (Finset.sum_congr rfl (fun i _ => (hsd.1 i).symm)).trans hc_eq
}

/-- **Exact `s`-Shift Periodic Sum Law & Singleton-Multiplicity Characterization**:
for every `s`-shift periodic cycle, `∑ c_i = |S| * P` and `c (shiftIdx s i) = P ↔ mult(c i) = 1`. -/
theorem shift_cycle_sum_and_singleton_iff {P s : ℕ} {c : Fin P → ℕ}
    (hc : IsShiftVanEckCycle P s c) :
    ∑ i : Fin P, c i = (Finset.univ.image c).card * P ∧
      ∀ i : Fin P, c (shiftIdx s i) = P ↔
        (Finset.univ.filter (fun j : Fin P => c j = c i)).card = 1 := by {
  refine ⟨?_, fun i => ?_⟩
  · have hbij : ∑ i : Fin P, c (shiftIdx s i) = ∑ i : Fin P, c i :=
      Fintype.sum_bijective (shiftIdx s) (zmod_shift_back_and_bij P s).2.2.1
        (fun i => c (shiftIdx s i)) c (fun _ => rfl)
    rw [← hbij, ← Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i)),
      Finset.sum_congr rfl (fun v hv => fiber_gap_sum_eq_period hc v hv),
      Finset.sum_const, smul_eq_mul]
  · let F := Finset.univ.filter (fun j : Fin P => c j = c i)
    change c (shiftIdx s i) = P ↔ F.card = 1
    have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hsum : ∑ j ∈ F, c (shiftIdx s j) = P :=
      fiber_gap_sum_eq_period hc (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))
    constructor
    · intro hgP
      by_contra hne1
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨i, hiF⟩
      have her_pos : 0 < (F.erase i).card := by {
        rw [Finset.card_erase_of_mem hiF]
        omega
      }
      rcases Finset.card_pos.mp her_pos with ⟨j, hj⟩
      have hsplit := Finset.add_sum_erase F (fun u => c (shiftIdx s u)) hiF
      dsimp only at hsplit
      have hj_le : c (shiftIdx s j) ≤ ∑ u ∈ F.erase i, c (shiftIdx s u) :=
        Finset.single_le_sum (f := fun u => c (shiftIdx s u)) (fun _ _ => Nat.zero_le _) hj
      have hj1 := (hc.2 j).1
      omega
    · intro hc1
      rcases Finset.card_eq_one.mp hc1 with ⟨u, hu⟩
      have hiu : i = u := Finset.mem_singleton.mp (hu ▸ hiF)
      rw [hu, Finset.sum_singleton, ← hiu] at hsum
      exact hsum
}

/-- **Singleton-Multiplicity Identity (`#{v ∈ S | mult(v) = 1} = mult(P)`)**:
in any `s`-shift periodic cycle, the count of singleton symbols equals the multiplicity of `P`. -/
theorem singleton_mult_eq_period_mult {P s : ℕ} {c : Fin P → ℕ} (hc : IsShiftVanEckCycle P s c) :
    let mult := fun v => (Finset.univ.filter (fun j : Fin P => c j = v)).card
    ((Finset.univ.image c).filter (fun v => mult v = 1)).card = mult P := by {
  intro mult
  have hsiff := (shift_cycle_sum_and_singleton_iff hc).2
  let S1 := (Finset.univ.image c).filter (fun v => mult v = 1)
  let I1 := Finset.univ.filter (fun i : Fin P => mult (c i) = 1)
  have hS1_I1 : I1.card = S1.card := Finset.card_bij (fun i _ => c i)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem c (Finset.mem_univ i),
      (Finset.mem_filter.mp hi).2⟩)
    (fun i1 hi1 i2 _ heq => Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp hi1).2)
      i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, rfl⟩)
      i2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i2, heq.symm⟩))
    (fun v hv => by {
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    })
  have hI1_eq : I1 = Finset.univ.filter (fun i : Fin P => c (shiftIdx s i) = P) := by {
    ext i
    simp only [I1, mult, Finset.mem_filter, Finset.mem_univ, true_and, hsiff i]
  }
  have hsh_bij := (zmod_shift_back_and_bij P s).2.2.1
  have hcard_P : (Finset.univ.filter (fun i : Fin P => c (shiftIdx s i) = P)).card = mult P :=
    Finset.card_bij (fun i _ => shiftIdx s i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => hsh_bij.1 h)
      (fun j hj => by {
        rcases hsh_bij.2 j with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hj).2⟩, rfl⟩
      })
  exact hS1_I1.symm.trans (congrArg Finset.card hI1_eq |>.trans hcard_P)
}

/-- **Half-Period Alphabet Cap (`2 * |S| ≤ P + 2`)**: partitioning `S` into `u = mult(P)` singletons
and multiplicity-`≥ 2` symbols bounds `2 * |S| ≤ P + 2` for every `s`-shift periodic cycle. -/
theorem alphabet_double_card_le_period_add_two {P s : ℕ} {c : Fin P → ℕ}
    (hc : IsShiftVanEckCycle P s c) :
    2 * (Finset.univ.image c).card ≤ P + 2 := by {
  let S := Finset.univ.image c
  let mult := fun v => (Finset.univ.filter (fun j : Fin P => c j = v)).card
  let S1 := S.filter (fun v => mult v = 1)
  let S2 := S.filter (fun v => ¬ mult v = 1)
  have hu_eq : S1.card = mult P := singleton_mult_eq_period_mult hc
  have hScard : S1.card + S2.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun v => mult v = 1)
  have hP_sum : P = ∑ v ∈ S1, mult v + ∑ v ∈ S2, mult v := by {
    have hc_u := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := S)
      (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i))
    rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_filter_add_sum_filter_not S
      (fun v => mult v = 1) mult] at hc_u
    exact hc_u
  }
  have hsum1 : ∑ v ∈ S1, mult v = S1.card := by {
    rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
      Finset.sum_const, smul_eq_mul, mul_one]
  }
  have hS2_ge2 : ∀ v ∈ S2, 2 ≤ mult v := fun v hv => by {
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨i, _, rfl⟩
    have hpos : 1 ≤ mult (c i) := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hne1 := (Finset.mem_filter.mp hv).2
    omega
  }
  by_cases hu2 : 2 ≤ mult P
  · rcases Finset.card_pos.mp (lt_of_lt_of_le (by { decide } : 0 < 2) hu2) with ⟨j0, hj0⟩
    have hPin : P ∈ S2 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj0).2 ▸
      Finset.mem_image_of_mem c (Finset.mem_univ j0), by { omega }⟩
    rw [← Finset.add_sum_erase S2 mult hPin] at hP_sum
    have her_ge : 2 * (S2.card - 1) ≤ ∑ v ∈ S2.erase P, mult v := by {
      have hge := Finset.sum_le_sum (s := S2.erase P)
        (fun v hv => hS2_ge2 v (Finset.mem_of_mem_erase hv))
      rw [Finset.sum_const, Finset.card_erase_of_mem hPin, smul_eq_mul] at hge
      linarith
    }
    change 2 * S.card ≤ P + 2
    omega
  · have hge := Finset.sum_le_sum (s := S2) hS2_ge2
    rw [Finset.sum_const, smul_eq_mul] at hge
    change 2 * S.card ≤ P + 2
    omega
}

lemma shift_cycle_card_le_one_const_one {P s : ℕ} {c : Fin P → ℕ}
    (hc : IsShiftVanEckCycle P s c) (hcard1 : (Finset.univ.image c).card ≤ 1) :
    ∀ i : Fin P, c i = 1 := by {
  intro i
  let S := Finset.univ.image c
  have hsum := (shift_cycle_sum_and_singleton_iff hc).1
  change ∑ j : Fin P, c j = S.card * P at hsum
  have hi0 : Fin P := ⟨0, hc.1⟩
  have hall : ∀ j : Fin P, c j = c hi0 := fun j => Finset.card_le_one.mp hcard1
    (c j) (Finset.mem_image_of_mem c (Finset.mem_univ j))
    (c hi0) (Finset.mem_image_of_mem c (Finset.mem_univ hi0))
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr
    ⟨c hi0, Finset.mem_image_of_mem c (Finset.mem_univ hi0)⟩
  rw [Finset.sum_congr rfl (fun j _ => hall j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  have hp := hc.1
  exact (hall i).trans (by { nlinarith })
}

lemma fin3_sum_six_card_ne_two (c : Fin 3 → ℕ)
    (hb : ∀ j : Fin 3, 1 ≤ c j ∧ c j ≤ 3) (hsum : c 0 + c 1 + c 2 = 2 * 3) :
    (Finset.univ.image c).card ≠ 2 := by {
  intro hSc2
  let S := Finset.univ.image c
  have h012 : 1 ≤ c 0 ∧ c 0 ≤ 3 ∧ 1 ≤ c 1 ∧ c 1 ≤ 3 ∧ 1 ≤ c 2 ∧ c 2 ≤ 3 :=
    ⟨(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2⟩
  by_cases h222 : c 0 = 2 ∧ c 1 = 2 ∧ c 2 = 2
  · have hsub : S ⊆ {2} := Finset.image_subset_iff.mpr (fun j _ => by {
      fin_cases j
      · exact Finset.mem_singleton.mpr h222.1
      · exact Finset.mem_singleton.mpr h222.2.1
      · exact Finset.mem_singleton.mpr h222.2.2
    })
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton, hSc2] at hle
    omega
  · have h123 : {1, 2, 3} ⊆ S := fun x hx => by {
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases (by { omega } : c 0 = x ∨ c 1 = x ∨ c 2 = x) with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem c (Finset.mem_univ 0)
      · exact Finset.mem_image_of_mem c (Finset.mem_univ 1)
      · exact Finset.mem_image_of_mem c (Finset.mem_univ 2)
    }
    have hge := Finset.card_le_card h123
    have hc3 : ({1, 2, 3} : Finset ℕ).card = 3 := by { decide }
    rw [hc3, hSc2] at hge
    omega
}

/-- **Unconditional Small-Period Rigidity (`1 ≤ P ≤ 3`)**: for EVERY shift `s` (even non-coprime!),
every `s`-shift periodic cycle of period `1 ≤ P ≤ 3` collapses to constant `1`, establishing
`P = 4, s = 2` (`![4, 4, 3, 1]`) as the sharp minimum period of any non-constant `s`-shift cycle. -/
theorem shift_cycle_le_three_const_one {P s : ℕ} {c : Fin P → ℕ}
    (hP3 : P ≤ 3) (hc : IsShiftVanEckCycle P s c) :
    ∀ i : Fin P, c i = 1 := by {
  let S := Finset.univ.image c
  by_cases hcard1 : S.card ≤ 1
  · exact shift_cycle_card_le_one_const_one hc hcard1
  · exfalso
    have hsum := (shift_cycle_sum_and_singleton_iff hc).1
    change ∑ i : Fin P, c i = S.card * P at hsum
    have hcap : 2 * S.card ≤ P + 2 := alphabet_double_card_le_period_add_two hc
    have hSc2 : S.card = 2 := by { omega }
    have hb : ∀ j : Fin P, 1 ≤ c j ∧ c j ≤ P := fun j => by {
      rcases (zmod_shift_back_and_bij P s).2.2.1.2 j with ⟨i, rfl⟩
      exact ⟨(hc.2 i).1, (hc.2 i).2.1⟩
    }
    have hp := hc.1
    rcases (by { omega } : P = 2 ∨ P = 3) with rfl | rfl
    · rw [Fin.sum_univ_two, hSc2] at hsum
      have h01 : 1 ≤ c 0 ∧ c 0 ≤ 2 ∧ 1 ≤ c 1 ∧ c 1 ≤ 2 := ⟨(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2⟩
      have hsub : S ⊆ {2} := Finset.image_subset_iff.mpr (fun j _ => by {
        fin_cases j
        · refine Finset.mem_singleton.mpr ?_
          change c 0 = 2
          omega
        · refine Finset.mem_singleton.mpr ?_
          change c 1 = 2
          omega
      })
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton, hSc2] at hle
      omega
    · rw [Fin.sum_univ_three, hSc2] at hsum
      exact fin3_sum_six_card_ne_two c hb hsum hSc2
}

lemma uniform_gap_inj {P s : ℕ} {c : Fin P → ℕ}
    (h_unif : ∀ i j : Fin P, c i = c j → c (shiftIdx s i) = c (shiftIdx s j)) :
    ∀ i j : Fin P, c (shiftIdx s i) = c (shiftIdx s j) → c i = c j := by {
  intro i j hge
  by_contra hne
  classical
  let S := Finset.univ.image c
  let phi : ℕ → ℕ := fun v => if h : ∃ u : Fin P, c u = v then
    c (shiftIdx s (Classical.choose h)) else 0
  have hphi : ∀ u : Fin P, phi (c u) = c (shiftIdx s u) := fun u => by {
    have hex : ∃ w : Fin P, c w = c u := ⟨u, rfl⟩
    dsimp only [phi]
    rw [dif_pos hex]
    exact h_unif (Classical.choose hex) u (Classical.choose_spec hex)
  }
  have himg_eq : S.image phi = S := by {
    ext w
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨shiftIdx s u, (hphi u).symm⟩
    · rintro ⟨v, rfl⟩
      rcases (zmod_shift_back_and_bij P s).2.2.1.2 v with ⟨u, rfl⟩
      exact ⟨c u, ⟨u, rfl⟩, hphi u⟩
  }
  have hsub : S.image phi ⊆ (S.erase (c j)).image phi := fun w hw => by {
    rcases Finset.mem_image.mp hw with ⟨v, hvS, rfl⟩
    by_cases hvj : v = c j
    · refine Finset.mem_image.mpr ⟨c i, Finset.mem_erase.mpr ⟨hne,
        Finset.mem_image_of_mem c (Finset.mem_univ i)⟩, ?_⟩
      rw [hvj, hphi i, hphi j, hge]
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvj, hvS⟩, rfl⟩
  }
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_image_le (f := phi) (s := S.erase (c j))
  have hcj : c j ∈ S := Finset.mem_image_of_mem c (Finset.mem_univ j)
  rw [himg_eq] at hc1
  rw [Finset.card_erase_of_mem hcj] at hc2
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c j, hcj⟩
  omega
}

/-- **Mirsky–Newman Uniform-Gap Rigidity for `s`-Shift Periodic Cycles**:
every `s`-shift periodic Van Eck cycle with symbol-uniform gaps collapses to constant `1`. -/
theorem uniform_gap_rigidity_all_periods {P s : ℕ} {c : Fin P → ℕ} (hc : IsShiftVanEckCycle P s c)
    (h_unif : ∀ i j : Fin P, c i = c j → c (shiftIdx s i) = c (shiftIdx s j)) :
    ∀ i : Fin P, c i = 1 := by {
  by_cases hP3 : P ≤ 3
  · exact shift_cycle_le_three_const_one hP3 hc
  · have hP4 : 4 ≤ P := by { omega }
    have hzb := zmod_shift_back_and_bij P s
    let disp : Fin P → Fin P := fun k => backIdx (c (shiftIdx s k)) k
    have hbij_d : Function.Bijective disp :=
      Finite.injective_iff_bijective.mp (fun i1 i2 heq => by {
        have hci : c i1 = c i2 :=
          (hc.2 i1).2.2.1.symm.trans ((congrArg c heq).trans (hc.2 i2).2.2.1)
        change backIdx (c (shiftIdx s i1)) i1 = backIdx (c (shiftIdx s i2)) i2 at heq
        rw [h_unif i1 i2 hci] at heq
        have hk := hzb.2.2.2 i1 i2 _ _ (le_refl _) (hc.2 i2).2.1 heq
        rw [Nat.sub_self] at hk
        exact (hk.trans (hzb.1 (by {
          rw [(hzb.2.1 i1 0 0 (Nat.zero_le P)).2]
          ring
        }))).symm
      })
    let v : ℕ → ℕ := fun n => if h : 0 < n ∧ n - 1 < P then
      c (shiftIdx s ⟨n - 1, h.2⟩) else 1
    have hv_eq : ∀ k : Fin P, v (k.val + 1) = c (shiftIdx s k) := fun k =>
      dif_pos ⟨by { omega }, k.isLt⟩
    by_contra hnot_all1
    push Not at hnot_all1
    rcases hnot_all1 with ⟨j0, hj0⟩
    rcases hzb.2.2.1.2 j0 with ⟨k0, rfl⟩
    exact combinatorial_squeeze_all_moduli P hP4 v disp
      (fun k => (hv_eq k).symm ▸ (hc.2 k).1) (fun k => (hv_eq k).symm ▸ (hc.2 k).2.1)
      ⟨k0, (hv_eq k0).symm ▸ hj0⟩
      (fun k => (hv_eq k).symm ▸ rfl) hbij_d
      (fun k => (hv_eq (disp k)).trans ((h_unif (disp k) k (hc.2 k).2.2.1).trans (hv_eq k).symm))
      (fun k d hd_lt hd_pos hveq => by {
        rw [hv_eq k] at hd_lt hveq
        change v ((backIdx d k).val + 1) = c (shiftIdx s k) at hveq
        rw [hv_eq (backIdx d k)] at hveq
        exact (hc.2 k).2.2.2 d hd_lt hd_pos (uniform_gap_inj h_unif (backIdx d k) k hveq)
      })
}

/-- **Master Coprime-Shift Invariants Theorem**: for EVERY coprime shift (`Nat.Coprime s P`) and
every `s`-shift periodic Van Eck cycle `c : Fin P → ℕ`:
(1) `t ↦ (t * s) % P` is bijective on `Fin P` (single transitive `s`-orbit),
(2) `∑ c_i = |S| * P`,
(3) Mirsky–Newman uniform-gap rigidity (`c_i = c_j → gap_i = gap_j` forces `c ≡ 1`), and
(4) `#{v ∈ S | mult(v) = 1} = mult(P)` with `2 * |S| ≤ P + 2`. -/
theorem coprime_shift_invariants {P s : ℕ} {c : Fin P → ℕ}
    (hcop : Nat.Coprime s P) (hc : IsShiftVanEckCycle P s c) :
    Function.Bijective (fun t : Fin P =>
      (⟨(t.val * s) % P, Nat.mod_lt _ hc.1⟩ : Fin P)) ∧
    ∑ i : Fin P, c i = (Finset.univ.image c).card * P ∧
    ((∀ i j : Fin P, c i = c j → c (shiftIdx s i) = c (shiftIdx s j)) → ∀ i : Fin P, c i = 1) ∧
    (((Finset.univ.image c).filter (fun v =>
      (Finset.univ.filter (fun j : Fin P => c j = v)).card = 1)).card =
        (Finset.univ.filter (fun j : Fin P => c j = P)).card ∧
      2 * (Finset.univ.image c).card ≤ P + 2) := by {
  haveI : NeZero P := ⟨Nat.ne_of_gt hc.1⟩
  have hgcd : P / Nat.gcd P s = P := by {
    rw [Nat.gcd_comm, hcop.gcd_eq_one, Nat.div_one]
  }
  have horb : Function.Bijective (fun t : Fin P =>
      (⟨(t.val * s) % P, Nat.mod_lt _ hc.1⟩ : Fin P)) :=
    Finite.injective_iff_bijective.mp (fun t1 t2 heq => by {
      have ht1 : t1.val < P / Nat.gcd P s := by {
        rw [hgcd]
        exact t1.isLt
      }
      have ht2 : t2.val < P / Nat.gcd P s := by {
        rw [hgcd]
        exact t2.isLt
      }
      exact Fin.ext (cycle_injectivity P s t1.val t2.val ht1 ht2 (congrArg Fin.val heq))
    })
  exact ⟨horb, (shift_cycle_sum_and_singleton_iff hc).1, uniform_gap_rigidity_all_periods hc,
    singleton_mult_eq_period_mult hc, alphabet_double_card_le_period_add_two hc⟩
}

end R10Sub03
