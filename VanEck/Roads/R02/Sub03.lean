/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.03: Iterated Stutter Cascade `(X, X, 1, 3, U)` & Sharpness at `(8, 8, 1, 3, 5)`.
Proves post-anchor `U ∉ {0, 1, 2, 3, 4, 6} ∪ {X - 1, X, X + 2, X + 3, X + 4}`, `U ≠ 5` for
`X ∈ {4, 5, 6, 7, 9, 10}`, and builds a `(1, 1)`-free `IsVanEckFrom` witness for `(8, 8, 1, 3, 5)`.
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub03

/-- `g (i + 4) = 0` after `g (i + 3) = 3` holds iff `3` was unseen before `i + 3` (at most once). -/
lemma stutter_three_zero_iff_unseen_and_unique (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 ≤ i + 3) (hW : g (i + 3) = 3) :
    (g (i + 4) = 0 ↔ ∀ r < i + 3, g r ≠ 3) ∧
      ∀ j, i < j → g (j + 3) = 3 → g (j + 4) ≠ 0 := by {
  have hz := isVanEckFrom_zero_iff_first_occ g M_0 (i + 3) h_rec hi
  rw [(by { omega } : i + 3 + 1 = i + 4), hW] at hz
  refine ⟨hz, fun j hj hjW hj0 => ?_⟩
  have hzj := isVanEckFrom_zero_iff_first_occ g M_0 (j + 3) h_rec (by { omega })
  rw [(by { omega } : j + 3 + 1 = j + 4), hjW] at hzj
  exact hzj.mp hj0 (i + 3) (by { omega }) hW
}

/-- Exact Double-Stutter Equivalence: in `(X, X, 1, 3, U)` (`4 ≤ g i`, `M_0 + 3 ≤ i`),
`g (i + 4) = 5 ↔ g (i - 3) = 3 ∧ g (i - 2) = 3` (`(3, 3, 1, X, X, 1, 3, 5)`). -/
theorem stutter_three_eq_five_iff_double_stutter (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 3 ≤ i) (hX : 4 ≤ g i)
    (heq : g i = g (i + 1)) (hW : g (i + 3) = 3) :
    g (i + 4) = 5 ↔ g (i - 3) = 3 ∧ g (i - 2) = 3 := by {
  have hb := isVanEckFrom_stutter_step3_eq_three_back g M_0 i h_rec hi heq hW
  have hs4 : i + 3 + 1 = i + 4 := by { omega }
  constructor
  · intro h5
    have hl := isVanEckFrom_pos_link g M_0 (i + 3) h_rec (by { omega })
      (hs4.symm ▸ (by { omega } : 0 < g (i + 4)))
    rw [hs4, hW, (by { omega } : i + 3 - g (i + 4) = i - 2)] at hl
    exact ⟨hb.2.2.trans hl.2.1, hl.2.1⟩
  · rintro ⟨_, h32⟩
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (i - 2) (i + 3) h_rec
      (by { omega }) (by { omega }) (h32.trans hW.symm) (fun k hk1 hk2 => by {
        rw [hW]
        rcases (by { omega } : k = i - 1 ∨ k = i ∨ k = i + 1 ∨ k = i + 2) with
          rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
      })
    rw [hs4] at hgap
    omega
}

/-- Back-pointer collision helper: `4 ≤ g (m + 1)` forbids `g (m + 4 - g (m + 1)) = 3`. -/
lemma isVanEckFrom_ne_three_at_add_four_sub (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 + g (m + 1) ≤ m + 3) (h4 : 4 ≤ g (m + 1)) :
    g (m + 4 - g (m + 1)) ≠ 3 := by {
  intro h3
  let m' := m + 3 - g (m + 1)
  have hm'_s : m' + 1 = m + 4 - g (m + 1) := by { omega }
  have hptr : m' - g (m' + 1) = m - g (m + 1) := by {
    rw [hm'_s, h3]
    change m + 3 - g (m + 1) - 3 = m - g (m + 1)
    omega
  }
  have hinj := isVanEckFrom_backPtr_inj g M_0 m' m h_rec (by { omega }) (by { omega })
    (hm'_s.symm ▸ h3.symm ▸ (by { decide } : 0 < 3)) (by { omega }) hptr
  change m + 3 - g (m + 1) = m at hinj
  omega
}

/-- Parametric `X`-Shifted Obstruction Family: in `(X, X, 1, 3, U)` (`4 ≤ g i`,
`M_0 + 3 + g i ≤ i`), `g (i + 4)` avoids `{X - 1, X, X + 2, X + 3, X + 4}`. -/
theorem stutter_three_shifted_forbidden_family (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 3 + g i ≤ i) (hX : 4 ≤ g i)
    (heq : g i = g (i + 1)) (hW : g (i + 3) = 3) :
    g (i + 4) ≠ g i - 1 ∧ g (i + 4) ≠ g i ∧ g (i + 4) ≠ g i + 2 ∧
      g (i + 4) ≠ g i + 3 ∧ g (i + 4) ≠ g i + 4 := by {
  have hs4 : i + 3 + 1 = i + 4 := by { omega }
  have hback : 0 < g (i + 4) → g (i + 3 - g (i + 4)) = 3 := fun hpos => by {
    have hl := isVanEckFrom_pos_link g M_0 (i + 3) h_rec (by { omega }) (hs4.symm ▸ hpos)
    rw [hs4, hW] at hl
    exact hl.2.1
  }
  have hne_pred : g (i + 4) ≠ g i - 1 := fun hp => by {
    have hno := isVanEckFrom_ne_three_at_add_four_sub g M_0 i h_rec (by { omega }) (by { omega })
    rw [(by { omega } : i + 4 - g (i + 1) = i + 3 - g (i + 4))] at hno
    exact hno (hback (by { omega }))
  }
  have hne_self : g (i + 4) ≠ g i := fun hs_eq => by {
    have hg_im1 : g (i - 1 + 1) = g i := congrArg g (by { omega } : i - 1 + 1 = i)
    have hno := isVanEckFrom_ne_three_at_add_four_sub g M_0 (i - 1) h_rec
      (by { omega }) (by { omega })
    rw [(by { omega } : i - 1 + 4 - g (i - 1 + 1) = i + 3 - g (i + 4))] at hno
    exact hno (hback (by { omega }))
  }
  have hne_add2 : g (i + 4) ≠ g i + 2 := fun h2 => by {
    have hf := isVanEckFrom_stutter_first_echo g M_0 i h_rec (by { omega }) (by { omega }) heq
    have hb := isVanEckFrom_stutter_step3_eq_three_back g M_0 i h_rec (by { omega }) heq hW
    have hno := isVanEckFrom_one_skip_three_impossible g M_0 (i - 1 - g i) h_rec (by { omega })
      (hf.2.2.2.1.trans hb.2.1)
    rw [(by { omega } : i - 1 - g i + 2 = i + 3 - g (i + 4))] at hno
    exact hno (hback (by { omega }))
  }
  refine ⟨hne_pred, hne_self, hne_add2, ?_,
    isVanEckFrom_pos_shift_forbidden g M_0 i 4 h_rec (by { omega }) (by { omega }) (by { omega })⟩
  rw [← (by { omega } : i + 1 + 3 = i + 4), heq]
  exact isVanEckFrom_pos_shift_forbidden g M_0 (i + 1) 3 h_rec
    (by { omega }) (by { omega }) (by { omega })
}

/-- Post-Anchor Iterated Stutter Cascade: for `(X, X, 1, 3, U)` (`4 ≤ X`, `M_0 + 11 ≤ i`, `3` seen
before `i + 3`), `U ∉ {0, 1, 2, 3, 4, 6}` and `U ≠ 5` whenever `X ∈ {4, 5, 6, 7, 9, 10}`. -/
theorem stutter_three_post_anchor_master (g : ℕ → ℕ) (M_0 i : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hi : M_0 + 11 ≤ i) (hX : 4 ≤ g i)
    (heq : g i = g (i + 1)) (hW : g (i + 3) = 3) (h_seen3 : ∃ r < i + 3, g r = 3) :
    g (i + 2) = 1 ∧ g (i + 4) ∉ ({0, 1, 2, 3, 4, 6} : Finset ℕ) ∧
      (g i ∈ ({4, 5, 6, 7, 9, 10} : Finset ℕ) → g (i + 4) ≠ 5 ∧ 7 ≤ g (i + 4)) := by {
  have hcas := isVanEckFrom_stutter_three_cascade g M_0 i h_rec hi hX heq hW
  have hz := (stutter_three_zero_iff_unseen_and_unique g M_0 i h_rec (by { omega }) hW).1
  have hne0 : g (i + 4) ≠ 0 := fun h0 => Exists.elim h_seen3 fun r hr => hz.mp h0 r hr.1 hr.2
  have hnotMem : g (i + 4) ∉ ({0, 1, 2, 3, 4, 6} : Finset ℕ) := by {
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  }
  refine ⟨isVanEckFrom_consec_eq_emits_one g M_0 i h_rec (by { omega }) heq, hnotMem, fun hm => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hne5 : g (i + 4) ≠ 5 := fun h5 => by {
    rcases eq_or_ne (g i) 10 with h10 | hne10
    · have hd := (stutter_three_eq_five_iff_double_stutter g M_0 i h_rec
        (by { omega }) hX heq hW).mp h5
      have h3r := isVanEckFrom_stutter_three_rung_echo g M_0 (i - 3) h_rec (by { omega })
        (by { omega }) (by { rw [(by { omega } : i - 3 + 1 = i - 2), hd.1, hd.2] })
      have hf10 := isVanEckFrom_stutter_first_echo g M_0 i h_rec (by { omega }) (by { omega }) heq
      have heq10 := h3r.2.2.2.2.1
      rw [(by { omega } : i - 3 - 1 - 2 * g (i - 3) = i - g i),
        (by { omega } : i - 3 - 1 = i - 4), hf10.1] at heq10
      exact hf10.2.1 (i - 4) (by { omega }) (by { omega }) heq10.symm
    · have h7 := hcas.2.2 (by { omega })
      omega
  }
  exact ⟨hne5, by { omega }⟩
}

/-- Unconditional Global Specialization to `vanEckNthTerm` (zero index or anchor hypotheses). -/
theorem vanEck_stutter_three_cascade_global (i : ℕ) (hX : 4 ≤ vanEckNthTerm i)
    (heq : vanEckNthTerm i = vanEckNthTerm (i + 1)) (hW : vanEckNthTerm (i + 3) = 3) :
    vanEckNthTerm (i + 2) = 1 ∧ vanEckNthTerm (i + 4) ∉ ({0, 1, 2, 3, 4, 6} : Finset ℕ) ∧
      (vanEckNthTerm i ∈ ({4, 5, 6, 7, 9, 10} : Finset ℕ) →
        vanEckNthTerm (i + 4) ≠ 5 ∧ 7 ≤ vanEckNthTerm (i + 4)) := by {
  have hno20 : ∀ k : Fin 20,
      ¬ (4 ≤ vanEckNthTerm k.val ∧ vanEckNthTerm k.val = vanEckNthTerm (k.val + 1)) := by { decide }
  have hi20 : 20 ≤ i := by {
    by_contra hlt
    exact hno20 ⟨i, by { omega }⟩ ⟨hX, heq⟩
  }
  exact stutter_three_post_anchor_master vanEckNthTerm 0 i (vanEckNthTerm_isVanEckFrom 0)
    (by { omega }) hX heq hW ⟨19, by { omega }, by { decide }⟩
}

/-- Most recent index (from the tail end) of `v` in a reversed prefix `xs`. -/
def revLastOcc : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | x :: xs, v => if x = v then some xs.length else revLastOcc xs v

/-- Read index `j` (from the tail end) of a reversed prefix list. -/
def revGetFromEnd : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, j => if j = xs.length then x else revGetFromEnd xs j

/-- Iterate `k` deterministic Van Eck steps onto a reversed prefix `rev0`. -/
def revRun (rev0 : List ℕ) : ℕ → List ℕ
  | 0 => rev0
  | k + 1 =>
    let cur := revRun rev0 k
    let nxt := match cur with
      | [] => 0
      | x :: xs => match revLastOcc xs x with | none => 0 | some p => xs.length - p
    nxt :: cur

/-- Infinite sequence extending a reversed prefix `rev0` by the Van Eck rule. -/
def seqOfRev (rev0 : List ℕ) (n : ℕ) : ℕ :=
  revGetFromEnd (revRun rev0 (n + 1 - rev0.length)) n

/-- `revLastOcc` matches `lastOccBeforeFn` whenever `revGetFromEnd` agrees with `f`. -/
lemma revLastOcc_eq_lastOccBeforeFn (f : ℕ → ℕ) (xs : List ℕ)
    (h_eq : ∀ j < xs.length, revGetFromEnd xs j = f j) (v : ℕ) :
    revLastOcc xs v = lastOccBeforeFn f xs.length v := by {
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have h0 := h_eq tl.length (Nat.lt_succ_self tl.length)
    rw [revGetFromEnd, if_pos rfl] at h0
    have htl : ∀ j < tl.length, revGetFromEnd tl j = f j := fun j hj => by {
      have h1 := h_eq j (Nat.lt_succ_of_lt hj)
      rw [revGetFromEnd, if_neg (by { omega } : j ≠ tl.length)] at h1
      exact h1
    }
    simp only [List.length_cons, revLastOcc, lastOccBeforeFn, h0, ih htl]
}

/-- Length and index-stability invariant of `revRun rev0 k`. -/
lemma revRun_len_and_get (rev0 : List ℕ) (k : ℕ) :
    (revRun rev0 k).length = rev0.length + k ∧
      ∀ j < rev0.length + k, revGetFromEnd (revRun rev0 k) j = seqOfRev rev0 j := by {
  have hlen : ∀ n, (revRun rev0 n).length = rev0.length + n := fun n => by {
    induction n with
    | zero => simp [revRun]
    | succ m ih => simp [revRun, ih, Nat.add_assoc]
  }
  have hstab : ∀ a d j, j < rev0.length + a →
      revGetFromEnd (revRun rev0 (a + d)) j = revGetFromEnd (revRun rev0 a) j := by {
    intro a d
    induction d with
    | zero => exact fun _ _ => rfl
    | succ d ih =>
      intro j hj
      rw [(by { omega } : a + (d + 1) = (a + d) + 1), revRun]
      have hne : j ≠ (revRun rev0 (a + d)).length := by {
        rw [hlen (a + d)]
        omega
      }
      simp only [revGetFromEnd, if_neg hne]
      exact ih j hj
  }
  refine ⟨hlen k, fun j hj => ?_⟩
  by_cases hj0 : j < rev0.length
  · unfold seqOfRev
    rw [(by { omega } : j + 1 - rev0.length = 0), ← Nat.zero_add k]
    exact hstab 0 k j (by { omega })
  · let s := j + 1 - rev0.length
    unfold seqOfRev
    change revGetFromEnd (revRun rev0 k) j = revGetFromEnd (revRun rev0 s) j
    rw [(by { omega } : k = s + (k - s))]
    exact hstab s (k - s) j (by { omega })
}

/-- Every non-empty reversed prefix `rev0` generates a valid `IsVanEckFrom` sequence. -/
theorem seqOfRev_isVanEckFrom (rev0 : List ℕ) (h_ne : 1 ≤ rev0.length) :
    IsVanEckFrom (seqOfRev rev0) (rev0.length - 1) := by {
  intro m hm
  let k := m + 1 - rev0.length
  have hinv := revRun_len_and_get rev0 k
  cases hcur : revRun rev0 k with
  | nil =>
    rw [hcur, List.length_nil] at hinv
    omega
  | cons x xs =>
    have hl := hinv.1
    rw [hcur, List.length_cons] at hl
    have hxs_len : xs.length = m := by { omega }
    have hm_get := hinv.2 m (by { omega })
    rw [hcur, revGetFromEnd, if_pos hxs_len.symm] at hm_get
    have hxs_get : ∀ j < xs.length, revGetFromEnd xs j = seqOfRev rev0 j := fun j hj => by {
      have hj_get := hinv.2 j (by { omega })
      rw [hcur, revGetFromEnd, if_neg (by { omega } : j ≠ xs.length)] at hj_get
      exact hj_get
    }
    have hocc := revLastOcc_eq_lastOccBeforeFn (seqOfRev rev0) xs hxs_get x
    rw [hxs_len, hm_get] at hocc
    change revGetFromEnd (revRun rev0 (m + 1 + 1 - rev0.length)) (m + 1) = _
    rw [(by { omega } : m + 1 + 1 - rev0.length = k + 1), revRun, revGetFromEnd,
      if_pos (by { omega } : m + 1 = (revRun rev0 k).length)]
    simp only [hcur, hxs_len, hm_get, hocc]
    rfl
}

/-- Explicit `IsVanEckFrom` sequence from seed `[0, 10, 4, 5, 8, 1, 6, 0, 7, 9, 11, 10]`. -/
def witness88135 : ℕ → ℕ := seqOfRev [10, 11, 9, 7, 0, 6, 1, 8, 5, 4, 10, 0]

/-- Constructive Sharpness at `X = 8`: `witness88135` obeys `IsVanEckFrom witness88135 11`,
`(1, 1)`-freeness, `2`-freeness on `[0, 61]`, `3` at `16`, and `(8, 8, 1, 3, 5)` at `[22, 26]`. -/
theorem witness88135_sharpness :
    IsVanEckFrom witness88135 11 ∧ witness88135 0 = 0 ∧ (∃ r < 22 + 3, witness88135 r = 3) ∧
      (∀ j ≤ 61, witness88135 j ≠ 2) ∧ (∀ j, ¬ (witness88135 j = 1 ∧ witness88135 (j + 1) = 1)) ∧
      witness88135 22 = 8 ∧ witness88135 23 = 8 ∧ witness88135 24 = 1 ∧
      witness88135 25 = 3 ∧ witness88135 26 = 5 := by {
  have hrec : IsVanEckFrom witness88135 11 :=
    seqOfRev_isVanEckFrom [10, 11, 9, 7, 0, 6, 1, 8, 5, 4, 10, 0] (by { decide })
  have hno2_fin : ∀ k : Fin 62, witness88135 k.val ≠ 2 := by { decide }
  have hno11_fin : ∀ k : Fin 12, ¬ (witness88135 k.val = 1 ∧ witness88135 (k.val + 1) = 1) :=
    by { decide }
  have hno11 : ∀ j, ¬ (witness88135 j = 1 ∧ witness88135 (j + 1) = 1) := fun j => by {
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj11 : j < 12
      · exact hno11_fin ⟨j, hj11⟩
      · rintro ⟨hj1, hj2⟩
        have hprev := (isVanEckFrom_eq_one_iff_consec_eq witness88135 11 (j - 1) hrec
          (by { omega })).mp ((by { omega } : j - 1 + 2 = j + 1).symm ▸ hj2)
        rw [(by { omega } : j - 1 + 1 = j)] at hprev
        exact ih (j - 1) (by { omega }) ⟨hprev.trans hj1, (by { omega } : j - 1 + 1 = j).symm ▸ hj1⟩
  }
  exact ⟨hrec, rfl, ⟨16, by { omega }, rfl⟩, fun j hj => hno2_fin ⟨j, by { omega }⟩,
    hno11, rfl, rfl, rfl, rfl, rfl⟩
}

end R02Sub03
