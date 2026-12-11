/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KulkarniKiyavash

open B List.Vector Finset BigOperators

/-!
# Closed-Form Kulkarni–Kiyavash Upper Bound & Endpoint-Sharpened Potentials

Evaluates the Kulkarni–Kiyavash harmonic-run LYM shadow sum in closed form across all block
lengths `n` and establishes endpoint-sharpened closed-form improvements for `4 ≤ n`
(completely axiom-free):

1. **Pascal Run-Stratum Distribution & Exact Harmonic-Run Sum (`∀ m : Nat`):**
   - `kkRunStratum_card_eq_two_mul_choose`:
     `#{y ∈ {0,1}^{m+1} | |dS y| = k + 1} = 2 * m.choose k`.
   - `harmonic_run_sum_closed_form`:
     `∑ y : List.Vector B (m + 1), 1 / |dS y| = (2 ^ (m + 2) - 2) / (m + 1)`.
   - `kulkarni_kiyavash_closed_form`:
     Unconditionally for all `2 ≤ n` and every single-deletion-correcting code `C`,
     `(n - 1) * C.card ≤ 2 ^ n - 2`.
2. **Alternating-Endpoint & Monopole-Separated Closed-Form Improvements (`∀ 4 ≤ n`):**
   - `kulkarni_kiyavash_endpoint_sharpened`:
     Zeroing shadow weight on the two alternating endpoint shadows (`|dS y| = n - 1`) proves
     `(n - 1) * C.card ≤ 2 ^ n - 4` unconditionally for all `4 ≤ n` (exact `|C| ≤ 4` at `n = 4`).
   - `kulkarni_kiyavash_nonmonopole_closed_form` & `kulkarni_kiyavash_monopole_separated`:
     Tightening constant shadows (`|dS y| = 1`) from `1` to `1 / 2` bounds non-monopole codewords
     by `(n - 1) * #{x ∈ C | 2 ≤ |dS x|} ≤ 2 ^ n - n - 3`.
-/

private def kkFlipBit : B → B
  | B.O => B.I
  | B.I => B.O

private lemma kkFlipBit_ne (b : B) : kkFlipBit b ≠ b := by
  cases b <;> decide

private lemma eq_kkFlipBit_of_ne {a b : B} (h : a ≠ b) : a = kkFlipBit b := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private lemma runsList_le_length : ∀ (l : List B), runsList l ≤ l.length
  | [] => by simp [runsList]
  | [_] => by simp [runsList]
  | a :: b :: xs => by
    have ih := runsList_le_length (b :: xs)
    have h_r : runsList (a :: b :: xs) =
        (if a = b then 0 else 1) + runsList (b :: xs) := rfl
    rw [h_r]
    simp only [List.length_cons] at ih ⊢
    split_ifs <;> omega

lemma dS_card_le_vec_length {m : Nat} (y : List.Vector B (m + 1)) :
    (dS y).card ≤ m + 1 := by
  rw [dS_card_eq_runsList y]
  exact le_trans (runsList_le_length y.val) (by rw [y.2])

private lemma dS_card_cons_vec {m : Nat} (a : B) (z : List.Vector B (m + 1)) :
    (dS (a ::ᵥ z)).card = (if a = z.head then 0 else 1) + (dS z).card := by
  rw [dS_card_eq_runsList (a ::ᵥ z), dS_card_eq_runsList z]
  rcases z with ⟨_ | ⟨b, zs⟩, hlen⟩
  · simp at hlen
  · rfl

private def extendSame {m : Nat} (z : List.Vector B (m + 1)) : List.Vector B (m + 2) :=
  z.head ::ᵥ z

private def extendFlip {m : Nat} (z : List.Vector B (m + 1)) : List.Vector B (m + 2) :=
  (kkFlipBit z.head) ::ᵥ z

private lemma extendSame_inj {m : Nat} : Function.Injective (@extendSame m) := by
  intro z₁ z₂ h
  have h_tl := congrArg List.Vector.tail h
  simpa [extendSame] using h_tl

private lemma extendFlip_inj {m : Nat} : Function.Injective (@extendFlip m) := by
  intro z₁ z₂ h
  have h_tl := congrArg List.Vector.tail h
  simpa [extendFlip] using h_tl

/-- Stratum of binary vectors `y ∈ {0, 1}^{m + 1}` with `(dS y).card = k + 1` runs. -/
def kkRunStratum (m k : Nat) : Finset (List.Vector B (m + 1)) :=
  Finset.univ.filter (fun y : List.Vector B (m + 1) => (dS y).card = k + 1)

private lemma dS_card_len_one (y : List.Vector B 1) : (dS y).card = 1 := by
  rw [dS_card_eq_runsList y]
  rcases y with ⟨_ | ⟨a, _ | _⟩, hlen⟩
  · simp at hlen
  · rfl
  · simp at hlen

private lemma exists_cons_vec {m : Nat} (y : List.Vector B (m + 1)) :
    ∃ (a : B) (z : List.Vector B m), y = a ::ᵥ z := by
  rcases y with ⟨_ | ⟨a, xs⟩, hlen⟩
  · simp at hlen
  · have hxs : xs.length = m := by
      simp only [List.length_cons] at hlen
      omega
    exact ⟨a, ⟨xs, hxs⟩, rfl⟩

private lemma kkRunStratum_succ_zero (m : Nat) :
    kkRunStratum (m + 1) 0 = (kkRunStratum m 0).image extendSame := by
  ext y
  simp only [kkRunStratum, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨a, z, rfl⟩ := exists_cons_vec y
    rw [dS_card_cons_vec a z] at hy
    have h_pos : 0 < (dS z).card := dS_card_pos z
    split_ifs at hy with h_eq
    · refine ⟨z, by omega, ?_⟩
      simp [extendSame, h_eq]
    · omega
  · rintro ⟨z, hz, rfl⟩
    rw [extendSame, dS_card_cons_vec]
    split_ifs with h_eq
    · omega
    · exact absurd rfl h_eq

private lemma kkRunStratum_succ_succ (m j : Nat) :
    kkRunStratum (m + 1) (j + 1) =
      (kkRunStratum m (j + 1)).image extendSame ∪ (kkRunStratum m j).image extendFlip := by
  ext y
  simp only [kkRunStratum, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨a, z, rfl⟩ := exists_cons_vec y
    rw [dS_card_cons_vec a z] at hy
    split_ifs at hy with h_eq
    · left
      exact ⟨z, by omega, by simp [extendSame, h_eq]⟩
    · right
      have h_fl : a = kkFlipBit z.head := eq_kkFlipBit_of_ne h_eq
      exact ⟨z, by omega, by simp [extendFlip, h_fl]⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [extendSame, dS_card_cons_vec]
      split_ifs with h_eq
      · omega
      · exact absurd rfl h_eq
    · have h_ne : kkFlipBit z.head ≠ z.head := kkFlipBit_ne z.head
      rw [extendFlip, dS_card_cons_vec]
      split_ifs with h_eq
      · exact absurd h_eq h_ne
      · omega

private lemma disjoint_extendSame_extendFlip (m j : Nat) :
    Disjoint ((kkRunStratum m (j + 1)).image extendSame)
      ((kkRunStratum m j).image extendFlip) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [Finset.mem_image] at hy₁ hy₂
  rcases hy₁ with ⟨z₁, _, rfl⟩
  rcases hy₂ with ⟨z₂, _, h_eq⟩
  have h_tl : z₂ = z₁ := by
    have h := congrArg List.Vector.tail h_eq
    simpa [extendSame, extendFlip] using h
  subst h_tl
  have h_hd : kkFlipBit z₂.head = z₂.head := by
    have h := congrArg List.Vector.head h_eq
    simpa [extendSame, extendFlip] using h
  exact kkFlipBit_ne z₂.head h_hd

/-- **Exact Binomial Run-Stratum Cardinality (`∀ m k : Nat`):**
Exactly `2 * m.choose k` binary vectors in `{0, 1}^{m + 1}` have `k + 1` runs. -/
theorem kkRunStratum_card_eq_two_mul_choose :
    ∀ (m k : Nat), (kkRunStratum m k).card = 2 * Nat.choose m k
  | 0, 0 => by decide
  | 0, j + 1 => by
    have h_empty : kkRunStratum 0 (j + 1) = ∅ := by
      ext y
      simp [kkRunStratum, dS_card_len_one y]
    simp [h_empty]
  | m + 1, 0 => by
    rw [kkRunStratum_succ_zero m, Finset.card_image_of_injective _ extendSame_inj,
      kkRunStratum_card_eq_two_mul_choose m 0]
    simp
  | m + 1, j + 1 => by
    rw [kkRunStratum_succ_succ m j,
      Finset.card_union_of_disjoint (disjoint_extendSame_extendFlip m j),
      Finset.card_image_of_injective _ extendSame_inj,
      Finset.card_image_of_injective _ extendFlip_inj,
      kkRunStratum_card_eq_two_mul_choose m (j + 1),
      kkRunStratum_card_eq_two_mul_choose m j,
      Nat.choose_succ_succ m j]
    ring

private lemma pairwiseDisjoint_kkRunStratum (m : Nat) :
    (↑(Finset.range (m + 1)) : Set Nat).PairwiseDisjoint (kkRunStratum m) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (kkRunStratum m k₁) (kkRunStratum m k₂)
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  simp only [kkRunStratum, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
  omega

private lemma biUnion_kkRunStratum_eq_univ (m : Nat) :
    (Finset.range (m + 1)).biUnion (kkRunStratum m) = Finset.univ := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_range, kkRunStratum,
    Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have h_pos : 0 < (dS y).card := dS_card_pos y
  have h_le : (dS y).card ≤ m + 1 := dS_card_le_vec_length y
  exact ⟨(dS y).card - 1, by omega, by omega⟩

private lemma sum_two_mul_choose_succ (m : Nat) :
    (∑ k ∈ Finset.range (m + 1), 2 * (m + 1).choose (k + 1)) = 2 ^ (m + 2) - 2 := by
  have h_tot : (∑ j ∈ Finset.range (m + 2), (m + 1).choose j) = 2 ^ (m + 1) :=
    Nat.sum_range_choose (m + 1)
  rw [Finset.sum_range_succ' (fun j => (m + 1).choose j) (m + 1), Nat.choose_zero_right] at h_tot
  have h_pos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
  have h_sub : (∑ k ∈ Finset.range (m + 1), (m + 1).choose (k + 1)) = 2 ^ (m + 1) - 1 := by
    omega
  rw [← Finset.mul_sum, h_sub]
  have h_pow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ]
    omega
  omega

/-- **Exact Closed-Form Evaluation of the Harmonic-Run Sum (`∀ m : Nat`):**
`∑_{y ∈ {0,1}^{m+1}} 1 / |dS y| = (2^(m + 2) - 2) / (m + 1)`. -/
theorem harmonic_run_sum_closed_form (m : Nat) :
    (∑ y : List.Vector B (m + 1), (1 : Rat) / ((dS y).card : Rat)) =
      ((2 ^ (m + 2) - 2 : Nat) : Rat) / ((m + 1 : Nat) : Rat) := by
  have hm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := by positivity
  have hm_ne : ((m + 1 : Nat) : Rat) ≠ 0 := ne_of_gt hm_pos
  rw [eq_div_iff hm_ne]
  have h_part :
      (∑ y : List.Vector B (m + 1), (1 : Rat) / ((dS y).card : Rat)) =
        ∑ k ∈ Finset.range (m + 1),
          ((2 * m.choose k : Nat) : Rat) * ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
    conv_lhs => rw [← biUnion_kkRunStratum_eq_univ m]
    rw [Finset.sum_biUnion (pairwiseDisjoint_kkRunStratum m)]
    apply Finset.sum_congr rfl
    intro k _
    have h_inner :
        (∑ y ∈ kkRunStratum m k, (1 : Rat) / ((dS y).card : Rat)) =
          ∑ _y ∈ kkRunStratum m k, (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [kkRunStratum, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [hy]
    rw [h_inner, Finset.sum_const, nsmul_eq_mul, kkRunStratum_card_eq_two_mul_choose m k]
  rw [h_part, Finset.sum_mul]
  have h_absorb :
      (∑ k ∈ Finset.range (m + 1),
        ((2 * m.choose k : Nat) : Rat) * ((1 : Rat) / ((k + 1 : Nat) : Rat)) *
          ((m + 1 : Nat) : Rat)) =
        ∑ k ∈ Finset.range (m + 1), ((2 * (m + 1).choose (k + 1) : Nat) : Rat) := by
    apply Finset.sum_congr rfl
    intro k _
    have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := by positivity
    have h_nat : (m + 1) * (2 * m.choose k) = 2 * (m + 1).choose (k + 1) * (k + 1) := by
      calc
        (m + 1) * (2 * m.choose k) = 2 * ((m + 1) * m.choose k) := by ring
        _ = 2 * ((m + 1).choose (k + 1) * (k + 1)) := by rw [Nat.add_one_mul_choose_eq]
        _ = 2 * (m + 1).choose (k + 1) * (k + 1) := by ring
    have h_rat :
        ((m + 1 : Nat) : Rat) * ((2 * m.choose k : Nat) : Rat) =
          ((2 * (m + 1).choose (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat) := by
      exact_mod_cast h_nat
    calc
      ((2 * m.choose k : Nat) : Rat) * ((1 : Rat) / ((k + 1 : Nat) : Rat)) *
          ((m + 1 : Nat) : Rat)
        = (((m + 1 : Nat) : Rat) * ((2 * m.choose k : Nat) : Rat)) /
            ((k + 1 : Nat) : Rat) := by ring
      _ = (((2 * (m + 1).choose (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat)) /
            ((k + 1 : Nat) : Rat) := by rw [h_rat]
      _ = ((2 * (m + 1).choose (k + 1) : Nat) : Rat) := mul_div_cancel_right₀ _ hk_ne
  rw [h_absorb, ← Nat.cast_sum, sum_two_mul_choose_succ m]

/-- **Kulkarni–Kiyavash (2013) Explicit All-`n` Closed-Form Upper Bound (`∀ 2 ≤ n`):**
Every binary single-deletion-correcting code `C ⊆ {0, 1}^n` (`2 ≤ n`) satisfies
`(n - 1) * C.card ≤ 2 ^ n - 2`. -/
theorem kulkarni_kiyavash_closed_form {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n - 1) * C.card ≤ 2 ^ n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 2 := ⟨n - 2, by omega⟩
  have h_kk := kulkarni_kiyavash_upper_bound (by omega : 0 < m + 2) C hC
  change (C.card : Rat) ≤ ∑ y : List.Vector B (m + 1), (1 : Rat) / ((dS y).card : Rat) at h_kk
  rw [harmonic_run_sum_closed_form m] at h_kk
  have hm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := by positivity
  have h_mul : ((m + 1 : Nat) : Rat) * (C.card : Rat) ≤ ((2 ^ (m + 2) - 2 : Nat) : Rat) := by
    have h1 := (le_div_iff₀ hm_pos).mp h_kk
    linarith
  have h_nat : (m + 1) * C.card ≤ 2 ^ (m + 2) - 2 := by
    exact_mod_cast h_mul
  exact h_nat

/-! ### Endpoint-Sharpened & Monopole-Separated Closed-Form Improvements (`4 ≤ n`) -/

private lemma eq_of_runsList_eq_length :
    ∀ (l₁ l₂ : List B),
      l₁.length = l₂.length →
      runsList l₁ = l₁.length →
      runsList l₂ = l₂.length →
      l₁.head? = l₂.head? →
      l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [a₁], [b₁], _, _, _, hhd => by
    injection hhd with h_eq
    rw [h_eq]
  | [_], _ :: _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _, _ => by simp at hlen
  | a₁ :: a₂ :: xs, b₁ :: b₂ :: ys, hlen, hr₁, hr₂, hhd => by
    have h_ab1 : a₁ = b₁ := by simpa using hhd
    subst h_ab1
    have h_le₁ := runsList_le_length (a₂ :: xs)
    have h_le₂ := runsList_le_length (b₂ :: ys)
    have hr₁' : (if a₁ = a₂ then 0 else 1) + runsList (a₂ :: xs) =
        (a₂ :: xs).length + 1 := by
      simpa [runsList] using hr₁
    have hr₂' : (if a₁ = b₂ then 0 else 1) + runsList (b₂ :: ys) =
        (b₂ :: ys).length + 1 := by
      simpa [runsList] using hr₂
    have h_ne₁ : a₁ ≠ a₂ := by
      split_ifs at hr₁' with h_eq
      · omega
      · exact h_eq
    have h_ne₂ : a₁ ≠ b₂ := by
      split_ifs at hr₂' with h_eq
      · omega
      · exact h_eq
    have h_ab2 : a₂ = b₂ := by
      have ha : a₂ = kkFlipBit a₁ := eq_kkFlipBit_of_ne h_ne₁.symm
      have hb : b₂ = kkFlipBit a₁ := eq_kkFlipBit_of_ne h_ne₂.symm
      rw [ha, hb]
    subst h_ab2
    have hr₁'' : runsList (a₂ :: xs) = (a₂ :: xs).length := by
      split_ifs at hr₁' <;> omega
    have hr₂'' : runsList (a₂ :: ys) = (a₂ :: ys).length := by
      split_ifs at hr₂' <;> omega
    have h_tl := eq_of_runsList_eq_length (a₂ :: xs) (a₂ :: ys)
      (by simp at hlen ⊢; omega) hr₁'' hr₂'' rfl
    exact congrArg (List.cons a₁) h_tl

private lemma card_alt_shadows_le_one_of_le {m : Nat} (x : List.Vector B (m + 2))
    (hx : (dS x).card ≤ m + 1) :
    ((dS x).filter (fun y : List.Vector B (m + 1) => (dS y).card = m + 1)).card ≤ 1 := by
  rcases x with ⟨_ | ⟨a, _ | ⟨b, xs⟩⟩, hxlen⟩
  · simp at hxlen
  · simp at hxlen
  · rw [Finset.card_le_one_iff]
    intro y₁ y₂ hy₁ hy₂
    simp only [Finset.mem_filter] at hy₁ hy₂
    rcases hy₁ with ⟨hmem₁, hcard₁⟩
    rcases hy₂ with ⟨hmem₂, hcard₂⟩
    have head_eq : ∀ y : List.Vector B (m + 1),
        (y : List.Vector B ((m + 2) - 1)) ∈
          dS (⟨a :: b :: xs, hxlen⟩ : List.Vector B (m + 2)) →
        (dS y).card = m + 1 → y.val.head? = some a := by
      intro y hmem hcard
      rcases (List.Vector.mem_dS
        (⟨a :: b :: xs, hxlen⟩ : List.Vector B (m + 2)) y).mp hmem with ⟨i, _, h_sdel⟩
      have h_val : List.sDel (a :: b :: xs) i = y.val :=
        congrArg Subtype.val h_sdel.symm
      cases i with
      | zero =>
        have h_y : b :: xs = y.val := h_val
        have h_rx : (dS (⟨a :: b :: xs, hxlen⟩ : List.Vector B (m + 2))).card =
            (if a = b then 0 else 1) + runsList (b :: xs) := by
          rw [dS_card_eq_runsList]
          rfl
        have h_ry : runsList (b :: xs) = m + 1 := by
          rw [h_y, ← dS_card_eq_runsList y, hcard]
        split_ifs at h_rx with hab
        · rw [← h_y, hab]
          rfl
        · omega
      | succ j =>
        have h_y : a :: List.sDel (b :: xs) j = y.val := h_val
        rw [← h_y]
        rfl
    have h_hd₁ := head_eq y₁ hmem₁ hcard₁
    have h_hd₂ := head_eq y₂ hmem₂ hcard₂
    apply Subtype.ext
    apply eq_of_runsList_eq_length y₁.val y₂.val
    · rw [y₁.2, y₂.2]
    · rw [← dS_card_eq_runsList y₁, hcard₁, y₁.2]
    · rw [← dS_card_eq_runsList y₂, hcard₂, y₂.2]
    · rw [h_hd₁, h_hd₂]

private lemma card_nonalt_shadows_ge {m : Nat} (x : List.Vector B (m + 2))
    (hx : m + 1 ≤ (dS x).card) :
    m ≤ ((dS x).filter (fun y : List.Vector B (m + 1) => ¬ (dS y).card = m + 1)).card := by
  let A := (dS x).filter (fun y : List.Vector B (m + 1) => (dS y).card = m + 1)
  let G := (dS x).filter (fun y : List.Vector B (m + 1) => ¬ (dS y).card = m + 1)
  change m ≤ G.card
  have h_part : A.card + G.card = (dS x).card :=
    Finset.card_filter_add_card_filter_not _
  by_cases h_eq : (dS x).card = m + 1
  · have hA : A.card ≤ 1 := card_alt_shadows_le_one_of_le x (by omega)
    omega
  · have h_ge : m + 2 ≤ (dS x).card := by omega
    have h_sub : A ⊆ kkRunStratum m m := by
      intro y hy
      simp only [A, kkRunStratum, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.2
    have hA : A.card ≤ 2 := by
      have h1 := Finset.card_le_card h_sub
      rw [kkRunStratum_card_eq_two_mul_choose m m, Nat.choose_self] at h1
      omega
    omega

/-- **Endpoint-Sharpened Harmonic Shadow Potential:**
Zeroes out the two maximal-run alternating shadows (`|dS y| = m + 1`) and assigns `1 / |dS y|`
to all remaining shadows `y ∈ {0, 1}^{m + 1}`. -/
def kkEndpointSharpPotential (m : Nat) (y : List.Vector B (m + 1)) : Rat :=
  if (dS y).card = m + 1 then 0 else (1 : Rat) / ((dS y).card : Rat)

private lemma four_le_two_pow_add_two (m : Nat) (hm : 2 ≤ m) :
    4 ≤ 2 ^ (m + 2) := by
  have h_split : 2 ^ (m + 2) = 2 ^ (m - 2) * 16 := by
    rw [show m + 2 = (m - 2) + 4 by omega, Nat.pow_add]
  have h_pos : 0 < 2 ^ (m - 2) := Nat.two_pow_pos (m - 2)
  omega

/-- Exact closed-form sum of `kkEndpointSharpPotential m` over `{0, 1}^{m + 1}` (`2 ≤ m`). -/
theorem sum_kkEndpointSharpPotential (m : Nat) (hm : 2 ≤ m) :
    (∑ y : List.Vector B (m + 1), kkEndpointSharpPotential m y) =
      ((2 ^ (m + 2) - 4 : Nat) : Rat) / ((m + 1 : Nat) : Rat) := by
  have h_diff :
      (∑ y : List.Vector B (m + 1), (1 : Rat) / ((dS y).card : Rat)) =
        (∑ y : List.Vector B (m + 1), kkEndpointSharpPotential m y) +
          ∑ y : List.Vector B (m + 1),
            (if (dS y).card = m + 1 then (1 : Rat) / ((m + 1 : Nat) : Rat) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    dsimp [kkEndpointSharpPotential]
    split_ifs with hy
    · rw [hy]
      ring
    · ring
  have h_alt :
      (∑ y : List.Vector B (m + 1),
        (if (dS y).card = m + 1 then (1 : Rat) / ((m + 1 : Nat) : Rat) else 0)) =
        (2 : Rat) / ((m + 1 : Nat) : Rat) := by
    rw [← Finset.sum_filter]
    change (∑ _y ∈ kkRunStratum m m, (1 : Rat) / ((m + 1 : Nat) : Rat)) =
      (2 : Rat) / ((m + 1 : Nat) : Rat)
    rw [Finset.sum_const, nsmul_eq_mul, kkRunStratum_card_eq_two_mul_choose m m, Nat.choose_self]
    push_cast
    ring
  rw [harmonic_run_sum_closed_form m, h_alt] at h_diff
  have h4 : 4 ≤ 2 ^ (m + 2) := four_le_two_pow_add_two m hm
  have h2 : 2 ≤ 2 ^ (m + 2) := by omega
  have h_sub_rat :
      ((2 ^ (m + 2) - 2 : Nat) : Rat) - 2 = ((2 ^ (m + 2) - 4 : Nat) : Rat) := by
    rw [Nat.cast_sub h2, Nat.cast_sub h4]
    push_cast
    ring
  have hm_ne : ((m + 1 : Nat) : Rat) ≠ 0 := by positivity
  calc
    (∑ y : List.Vector B (m + 1), kkEndpointSharpPotential m y)
      = ((2 ^ (m + 2) - 2 : Nat) : Rat) / ((m + 1 : Nat) : Rat) -
          (2 : Rat) / ((m + 1 : Nat) : Rat) := by linarith
    _ = (((2 ^ (m + 2) - 2 : Nat) : Rat) - 2) / ((m + 1 : Nat) : Rat) := by
        rw [← sub_div]
    _ = ((2 ^ (m + 2) - 4 : Nat) : Rat) / ((m + 1 : Nat) : Rat) := by
        rw [h_sub_rat]

private lemma kkEndpointSharpPotential_nonneg (m : Nat) (y : List.Vector B (m + 1)) :
    0 ≤ kkEndpointSharpPotential m y := by
  dsimp [kkEndpointSharpPotential]
  split_ifs
  · exact le_rfl
  · positivity

private lemma kkEndpointSharpPotential_cover (m : Nat) (hm : 2 ≤ m)
    (x : List.Vector B (m + 2)) :
    (1 : Rat) ≤ ∑ y ∈ dS x, kkEndpointSharpPotential m y := by
  by_cases hx : (dS x).card ≤ m
  · have hx_pos : (0 : Rat) < ((dS x).card : Rat) := by exact_mod_cast dS_card_pos x
    have hx_ne : ((dS x).card : Rat) ≠ 0 := ne_of_gt hx_pos
    have h_each : ∀ y ∈ dS x,
        (1 : Rat) / ((dS x).card : Rat) ≤ kkEndpointSharpPotential m y := by
      intro y hy
      let y' : List.Vector B (m + 1) := y
      have h_le : (dS y').card ≤ (dS x).card := dS_card_le_of_mem_dS x hy
      change (1 : Rat) / ((dS x).card : Rat) ≤ kkEndpointSharpPotential m y'
      dsimp [kkEndpointSharpPotential]
      split_ifs with h_bad
      · have h_abs : m + 1 ≤ (dS x).card := h_bad ▸ h_le
        omega
      · have hy_pos : (0 : Rat) < ((dS y').card : Rat) := by exact_mod_cast dS_card_pos y'
        exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast h_le)
    calc
      (1 : Rat) = ((dS x).card : Rat) * ((1 : Rat) / ((dS x).card : Rat)) := by
        field_simp [hx_ne]
      _ = ∑ _y ∈ dS x, (1 : Rat) / ((dS x).card : Rat) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ dS x, kkEndpointSharpPotential m y := Finset.sum_le_sum h_each
  · let G := (dS x).filter (fun y : List.Vector B (m + 1) => ¬ (dS y).card = m + 1)
    have hG_sub : G ⊆ dS x := Finset.filter_subset _ _
    have hG_card : m ≤ G.card := card_nonalt_shadows_ge x (by omega)
    have hm_pos : (0 : Rat) < (m : Rat) := by
      have : 0 < m := by omega
      exact_mod_cast this
    have hm_ne : (m : Rat) ≠ 0 := ne_of_gt hm_pos
    have h_each : ∀ y ∈ G, (1 : Rat) / (m : Rat) ≤ kkEndpointSharpPotential m y := by
      intro y hy
      simp only [G, Finset.mem_filter] at hy
      have h_top : (dS y).card ≤ m + 1 := dS_card_le_vec_length y
      have h_le_m : (dS y).card ≤ m := by omega
      dsimp [kkEndpointSharpPotential]
      split_ifs with h_bad
      · exact absurd h_bad hy.2
      · have hy_pos : (0 : Rat) < ((dS y).card : Rat) := by exact_mod_cast dS_card_pos y
        exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast h_le_m)
    calc
      (1 : Rat) = (m : Rat) * ((1 : Rat) / (m : Rat)) := by field_simp [hm_ne]
      _ ≤ (G.card : Rat) * ((1 : Rat) / (m : Rat)) := by
        have hG_rat : (m : Rat) ≤ (G.card : Rat) := by exact_mod_cast hG_card
        exact mul_le_mul_of_nonneg_right hG_rat (by positivity)
      _ = ∑ _y ∈ G, (1 : Rat) / (m : Rat) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ G, kkEndpointSharpPotential m y := Finset.sum_le_sum h_each
      _ ≤ ∑ y ∈ dS x, kkEndpointSharpPotential m y :=
        Finset.sum_le_sum_of_subset_of_nonneg hG_sub
          (fun y _ _ => kkEndpointSharpPotential_nonneg m y)

/-- **Endpoint-Sharpened Closed-Form Kulkarni–Kiyavash Bound (`∀ 4 ≤ n`):**
Zeroing the two alternating shadows (`|dS y| = n - 1`) strictly improves the all-`n` closed-form
bound from `2 ^ n - 2` to `(n - 1) * C.card ≤ 2 ^ n - 4` for every SDECC `C` (`4 ≤ n`). -/
theorem kulkarni_kiyavash_endpoint_sharpened {n : Nat} (hn : 4 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n - 1) * C.card ≤ 2 ^ n - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have h_lp := lp_fractional_cover_bound C hC (kkEndpointSharpPotential m)
    (kkEndpointSharpPotential_nonneg m) (kkEndpointSharpPotential_cover m hm)
  change (C.card : Rat) ≤ ∑ y : List.Vector B (m + 1), kkEndpointSharpPotential m y at h_lp
  rw [sum_kkEndpointSharpPotential m hm] at h_lp
  have hm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := by positivity
  have h_mul : ((m + 1 : Nat) : Rat) * (C.card : Rat) ≤ ((2 ^ (m + 2) - 4 : Nat) : Rat) := by
    have h1 := (le_div_iff₀ hm_pos).mp h_lp
    linarith
  have h_nat : (m + 1) * C.card ≤ 2 ^ (m + 2) - 4 := by
    exact_mod_cast h_mul
  exact h_nat

/-- **Monopole-Capped & Alternating-Zeroed Shadow Potential (`4 ≤ n`):**
Assigns `0` to alternating shadows (`|dS y| = m + 1`), `1 / 2` to constant shadows
(`|dS y| = 1`), and `1 / |dS y|` to interior shadows (`2 ≤ |dS y| ≤ m`). -/
def kkMonopoleCapPotential (m : Nat) (y : List.Vector B (m + 1)) : Rat :=
  if (dS y).card = m + 1 then 0
  else if (dS y).card = 1 then (1 : Rat) / 2
  else (1 : Rat) / ((dS y).card : Rat)

private lemma add_five_le_two_pow_add_two : ∀ m : Nat, 2 ≤ m → m + 5 ≤ 2 ^ (m + 2)
  | 0, hm => by omega
  | 1, hm => by omega
  | m + 1, hm => by
    by_cases hm2 : m = 1
    · subst hm2
      decide
    · have ih := add_five_le_two_pow_add_two m (by omega)
      have h_pow : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 := Nat.pow_succ 2 (m + 2)
      omega

/-- Exact closed-form sum of `kkMonopoleCapPotential m` over `{0, 1}^{m + 1}` (`2 ≤ m`). -/
theorem sum_kkMonopoleCapPotential (m : Nat) (hm : 2 ≤ m) :
    (∑ y : List.Vector B (m + 1), kkMonopoleCapPotential m y) =
      ((2 ^ (m + 2) - (m + 2) - 3 : Nat) : Rat) / ((m + 1 : Nat) : Rat) := by
  have h_diff :
      (∑ y : List.Vector B (m + 1), kkEndpointSharpPotential m y) =
        (∑ y : List.Vector B (m + 1), kkMonopoleCapPotential m y) +
          ∑ y : List.Vector B (m + 1),
            (if (dS y).card = 1 then (1 : Rat) / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    dsimp [kkEndpointSharpPotential, kkMonopoleCapPotential]
    split_ifs with htop h1 h1'
    · omega
    · ring
    · rw [h1']
      norm_num
    · ring
  have h_const :
      (∑ y : List.Vector B (m + 1), (if (dS y).card = 1 then (1 : Rat) / 2 else 0)) = 1 := by
    rw [← Finset.sum_filter]
    change (∑ _y ∈ kkRunStratum m 0, (1 : Rat) / 2) = 1
    rw [Finset.sum_const, nsmul_eq_mul, kkRunStratum_card_eq_two_mul_choose m 0,
      Nat.choose_zero_right]
    norm_num
  rw [sum_kkEndpointSharpPotential m hm, h_const] at h_diff
  have h_le5 : m + 5 ≤ 2 ^ (m + 2) := add_five_le_two_pow_add_two m hm
  have h4 : 4 ≤ 2 ^ (m + 2) := by omega
  have h_sub_eq : 2 ^ (m + 2) - (m + 2) - 3 = 2 ^ (m + 2) - (m + 5) := by omega
  have h_num :
      ((2 ^ (m + 2) - 4 : Nat) : Rat) - ((m + 1 : Nat) : Rat) =
        ((2 ^ (m + 2) - (m + 2) - 3 : Nat) : Rat) := by
    rw [h_sub_eq, Nat.cast_sub h4, Nat.cast_sub h_le5]
    push_cast
    ring
  have hm_ne : ((m + 1 : Nat) : Rat) ≠ 0 := by positivity
  calc
    (∑ y : List.Vector B (m + 1), kkMonopoleCapPotential m y)
      = ((2 ^ (m + 2) - 4 : Nat) : Rat) / ((m + 1 : Nat) : Rat) - 1 := by linarith
    _ = (((2 ^ (m + 2) - 4 : Nat) : Rat) - ((m + 1 : Nat) : Rat)) /
          ((m + 1 : Nat) : Rat) := by field_simp [hm_ne]
    _ = ((2 ^ (m + 2) - (m + 2) - 3 : Nat) : Rat) / ((m + 1 : Nat) : Rat) := by
        rw [h_num]

private lemma kkMonopoleCapPotential_nonneg (m : Nat) (y : List.Vector B (m + 1)) :
    0 ≤ kkMonopoleCapPotential m y := by
  dsimp [kkMonopoleCapPotential]
  split_ifs <;> positivity

private lemma kkMonopoleCapPotential_cover_nonmonopole (m : Nat) (hm : 2 ≤ m)
    (x : List.Vector B (m + 2)) (hx2 : 2 ≤ (dS x).card) :
    (1 : Rat) ≤ ∑ y ∈ dS x, kkMonopoleCapPotential m y := by
  by_cases hx : (dS x).card ≤ m
  · have hx_pos : (0 : Rat) < ((dS x).card : Rat) := by exact_mod_cast dS_card_pos x
    have hx_ne : ((dS x).card : Rat) ≠ 0 := ne_of_gt hx_pos
    have h_each : ∀ y ∈ dS x,
        (1 : Rat) / ((dS x).card : Rat) ≤ kkMonopoleCapPotential m y := by
      intro y hy
      let y' : List.Vector B (m + 1) := y
      have h_le : (dS y').card ≤ (dS x).card := dS_card_le_of_mem_dS x hy
      change (1 : Rat) / ((dS x).card : Rat) ≤ kkMonopoleCapPotential m y'
      dsimp [kkMonopoleCapPotential]
      split_ifs with h_bad h1
      · have h_abs : m + 1 ≤ (dS x).card := h_bad ▸ h_le
        omega
      · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hx2)
      · have hy_pos : (0 : Rat) < ((dS y').card : Rat) := by exact_mod_cast dS_card_pos y'
        exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast h_le)
    calc
      (1 : Rat) = ((dS x).card : Rat) * ((1 : Rat) / ((dS x).card : Rat)) := by
        field_simp [hx_ne]
      _ = ∑ _y ∈ dS x, (1 : Rat) / ((dS x).card : Rat) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ dS x, kkMonopoleCapPotential m y := Finset.sum_le_sum h_each
  · let G := (dS x).filter (fun y : List.Vector B (m + 1) => ¬ (dS y).card = m + 1)
    have hG_sub : G ⊆ dS x := Finset.filter_subset _ _
    have hG_card : m ≤ G.card := card_nonalt_shadows_ge x (by omega)
    have hm_pos : (0 : Rat) < (m : Rat) := by
      have : 0 < m := by omega
      exact_mod_cast this
    have hm_ne : (m : Rat) ≠ 0 := ne_of_gt hm_pos
    have h_each : ∀ y ∈ G, (1 : Rat) / (m : Rat) ≤ kkMonopoleCapPotential m y := by
      intro y hy
      simp only [G, Finset.mem_filter] at hy
      have h_top : (dS y).card ≤ m + 1 := dS_card_le_vec_length y
      have h_le_m : (dS y).card ≤ m := by omega
      dsimp [kkMonopoleCapPotential]
      split_ifs with h_bad h1
      · exact absurd h_bad hy.2
      · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
      · have hy_pos : (0 : Rat) < ((dS y).card : Rat) := by exact_mod_cast dS_card_pos y
        exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast h_le_m)
    calc
      (1 : Rat) = (m : Rat) * ((1 : Rat) / (m : Rat)) := by field_simp [hm_ne]
      _ ≤ (G.card : Rat) * ((1 : Rat) / (m : Rat)) := by
        have hG_rat : (m : Rat) ≤ (G.card : Rat) := by exact_mod_cast hG_card
        exact mul_le_mul_of_nonneg_right hG_rat (by positivity)
      _ = ∑ _y ∈ G, (1 : Rat) / (m : Rat) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ G, kkMonopoleCapPotential m y := Finset.sum_le_sum h_each
      _ ≤ ∑ y ∈ dS x, kkMonopoleCapPotential m y :=
        Finset.sum_le_sum_of_subset_of_nonneg hG_sub
          (fun y _ _ => kkMonopoleCapPotential_nonneg m y)

private lemma lp_cover_bound_on_subcode {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (u : List.Vector B (n - 1) → Rat) (hu_nonneg : ∀ y, 0 ≤ u y)
    (h_cover_on : ∀ x ∈ C, 1 ≤ ∑ y ∈ dS x, u y) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u y := by
  have h_pw : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by
    intro x hx y hy hne
    exact hC x hx y hy hne
  calc
    (C.card : Rat) = ∑ _x ∈ C, (1 : Rat) := by simp
    _ ≤ ∑ x ∈ C, ∑ y ∈ dS x, u y := Finset.sum_le_sum h_cover_on
    _ = ∑ y ∈ C.biUnion dS, u y := (Finset.sum_biUnion h_pw).symm
    _ ≤ ∑ y : List.Vector B (n - 1), u y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => hu_nonneg y)

/-- **Non-Monopole Subcode Closed-Form Bound (`∀ 4 ≤ n`):**
Tightening constant shadows (`|dS y| = 1`) to `1 / 2` and alternating shadows (`|dS y| = n - 1`)
to `0` bounds the non-monopole codewords (`2 ≤ |dS x|`) of any SDECC `C` by
`(n - 1) * #{x ∈ C | 2 ≤ |dS x|} ≤ 2 ^ n - n - 3`. -/
theorem kulkarni_kiyavash_nonmonopole_closed_form {n : Nat} (hn : 4 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n - 1) * (C.filter (fun x => 2 ≤ (dS x).card)).card ≤ 2 ^ n - n - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  let C₂ := C.filter (fun x : List.Vector B (m + 2) => 2 ≤ (dS x).card)
  have hC₂ : is_OptimalCodeCandidate C₂ := by
    intro x hx y hy hne
    exact hC x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) hne
  have h_lp := lp_cover_bound_on_subcode C₂ hC₂ (kkMonopoleCapPotential m)
    (kkMonopoleCapPotential_nonneg m)
    (fun x hx => kkMonopoleCapPotential_cover_nonmonopole m hm x (Finset.mem_filter.mp hx).2)
  change (C₂.card : Rat) ≤ ∑ y : List.Vector B (m + 1), kkMonopoleCapPotential m y at h_lp
  rw [sum_kkMonopoleCapPotential m hm] at h_lp
  have hm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := by positivity
  have h_mul :
      ((m + 1 : Nat) : Rat) * (C₂.card : Rat) ≤
        ((2 ^ (m + 2) - (m + 2) - 3 : Nat) : Rat) := by
    have h1 := (le_div_iff₀ hm_pos).mp h_lp
    linarith
  have h_nat : (m + 1) * C₂.card ≤ 2 ^ (m + 2) - (m + 2) - 3 := by
    exact_mod_cast h_mul
  exact h_nat

/-- **Monopole-Separated Closed-Form Kulkarni–Kiyavash Bound (`∀ 4 ≤ n`):**
Decomposes any SDECC `C` (`4 ≤ n`) into non-monopoles (`2 ≤ |dS x|`) and `1`-run monopoles
(`|dS x| = 1`), yielding `(n - 1) * C.card ≤ (2 ^ n - n - 3) + (n - 1) * |C₁|`. -/
theorem kulkarni_kiyavash_monopole_separated {n : Nat} (hn : 4 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (n - 1) * C.card ≤
      (2 ^ n - n - 3) + (n - 1) * (C.filter (fun x => (dS x).card = 1)).card := by
  have h_non := kulkarni_kiyavash_nonmonopole_closed_form hn C hC
  have h_split :
      (C.filter (fun x => 2 ≤ (dS x).card)).card +
        (C.filter (fun x => ¬ (2 ≤ (dS x).card))).card = C.card :=
    Finset.card_filter_add_card_filter_not _
  have h_mono :
      C.filter (fun x => ¬ (2 ≤ (dS x).card)) = C.filter (fun x => (dS x).card = 1) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    have h_pos : 0 < (dS x).card := dS_card_pos x
    omega
  rw [h_mono] at h_split
  calc
    (n - 1) * C.card
      = (n - 1) * ((C.filter (fun x => 2 ≤ (dS x).card)).card +
          (C.filter (fun x => (dS x).card = 1)).card) := by rw [h_split]
    _ = (n - 1) * (C.filter (fun x => 2 ≤ (dS x).card)).card +
          (n - 1) * (C.filter (fun x => (dS x).card = 1)).card := by rw [Nat.mul_add]
    _ ≤ (2 ^ n - n - 3) + (n - 1) * (C.filter (fun x => (dS x).card = 1)).card :=
        Nat.add_le_add_right h_non _
