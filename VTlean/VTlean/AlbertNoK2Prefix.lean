/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.PrefixShadowClosure

open B List.Vector Finset BigOperators

/-!
# Second-Order (`k = 2`) Prefix Partition & Two-Bit Prefix Shadow Closure (`Pillar 5`, Round 4)

This module extends `VTlean.PrefixShadowClosure` along two complementary second-order axes:

1. **Two-Bit Prefix Shadow Closure (`00`, `11`, and Alternating `01/10` Strata, `2 ≤ n`):**
   - Partition `{0,1}^n` (`2 ≤ n`) into `prefix00Words n`, `prefix11Words n`, and
     `prefixAltWords n`.
   - Prove exact disjoint shadow closure onto the `0`-head and `1`-head shadow half-cubes:
     `(prefix00Words n).biUnion dS = shadowZeroHead n`,
     `(prefix11Words n).biUnion dS = shadowOneHead n`,
     `Disjoint ((prefix00Words n).biUnion dS) ((prefix11Words n).biUnion dS)`,
     and `(prefixAltWords n).biUnion dS = Finset.univ`, where every alternating word
     `x ∈ prefixAltWords n` contributes at least one shadow to each half-cube.
   - Deduce coupled half-cube shadow-volume bounds for every `is_OptimalCodeCandidate C`.

2. **Second-Order (`k = 2`) VT-Moment Shell Partition & Split-Collision Insertion Flow:**
   - Partition `vt0PrefixWords n 2` into disjoint moment slices `vt0SliceWords n 0`,
     `vt0SliceWords n 1`, and `vt0SliceWords n 2`, and prove incremental shadow-shell
     closure `(vt0SliceWords n k).biUnion dS = momentShadowShell n k` for all `0 < n, 0 < k`.
   - Lift the second moment shell `(n + 1) < moment x ≤ (n + 1) * 2` via Levenshtein's
     insertion operator `decoding_alg (n + 1) ((n + 1) * 2) x` into `IS x` at exact
     moment `(n + 1) * 2`, proving `albert_no_second_shell_bound`,
     `albert_no_k2_split_collision_bound`, and `albert_no_k2_of_no_split_collision`.
-/

/-! ## Part 1: Two-Bit Prefix Strata (`00`, `11`, `01/10`) & Disjoint Shadow Closure -/

/-- Length-`n` binary vectors starting with `00`. -/
def prefix00Words (n : Nat) : Finset (List.Vector B n) :=
  (Finset.univ : Finset (List.Vector B n)).filter
    (fun x => x.val.getD 0 B.O = B.O ∧ x.val.getD 1 B.O = B.O)

/-- Length-`n` binary vectors starting with `11`. -/
def prefix11Words (n : Nat) : Finset (List.Vector B n) :=
  (Finset.univ : Finset (List.Vector B n)).filter
    (fun x => x.val.getD 0 B.O = B.I ∧ x.val.getD 1 B.O = B.I)

/-- Length-`n` binary vectors starting with alternating prefix `01` or `10`. -/
def prefixAltWords (n : Nat) : Finset (List.Vector B n) :=
  (Finset.univ : Finset (List.Vector B n)).filter
    (fun x => x.val.getD 0 B.O ≠ x.val.getD 1 B.O)

/-- Length-`(n - 1)` deletion shadows starting with `0`. -/
def shadowZeroHead (n : Nat) : Finset (List.Vector B (n - 1)) :=
  (Finset.univ : Finset (List.Vector B (n - 1))).filter
    (fun y => y.val.getD 0 B.O = B.O)

/-- Length-`(n - 1)` deletion shadows starting with `1`. -/
def shadowOneHead (n : Nat) : Finset (List.Vector B (n - 1)) :=
  (Finset.univ : Finset (List.Vector B (n - 1))).filter
    (fun y => y.val.getD 0 B.O = B.I)

@[simp]
lemma mem_prefix00Words {n : Nat} {x : List.Vector B n} :
    x ∈ prefix00Words n ↔ x.val.getD 0 B.O = B.O ∧ x.val.getD 1 B.O = B.O := by
  simp [prefix00Words]

@[simp]
lemma mem_prefix11Words {n : Nat} {x : List.Vector B n} :
    x ∈ prefix11Words n ↔ x.val.getD 0 B.O = B.I ∧ x.val.getD 1 B.O = B.I := by
  simp [prefix11Words]

@[simp]
lemma mem_prefixAltWords {n : Nat} {x : List.Vector B n} :
    x ∈ prefixAltWords n ↔ x.val.getD 0 B.O ≠ x.val.getD 1 B.O := by
  simp [prefixAltWords]

@[simp]
lemma mem_shadowZeroHead {n : Nat} {y : List.Vector B (n - 1)} :
    y ∈ shadowZeroHead n ↔ y.val.getD 0 B.O = B.O := by
  simp [shadowZeroHead]

@[simp]
lemma mem_shadowOneHead {n : Nat} {y : List.Vector B (n - 1)} :
    y ∈ shadowOneHead n ↔ y.val.getD 0 B.O = B.I := by
  simp [shadowOneHead]

/-- The three two-bit prefix strata `00`, `11`, and `01/10` are pairwise disjoint and
exhaust `(Finset.univ : Finset (List.Vector B n))`. -/
theorem two_bit_prefix_strata_partition (n : Nat) :
    Disjoint (prefix00Words n) (prefix11Words n) ∧
      Disjoint (prefix00Words n ∪ prefix11Words n) (prefixAltWords n) ∧
      (prefix00Words n ∪ prefix11Words n) ∪ prefixAltWords n = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [mem_prefix00Words] at hx0
    rw [mem_prefix11Words] at hx1
    have h : B.O = B.I := hx0.1.symm.trans hx1.1
    cases h
  · rw [Finset.disjoint_left]
    intro x hx01 hxAlt
    rw [Finset.mem_union, mem_prefix00Words, mem_prefix11Words] at hx01
    rw [mem_prefixAltWords] at hxAlt
    rcases hx01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hxAlt (h0.trans h1.symm)
    · exact hxAlt (h0.trans h1.symm)
  · ext x
    simp only [Finset.mem_union, mem_prefix00Words, mem_prefix11Words,
      mem_prefixAltWords, Finset.mem_univ, iff_true]
    cases h0 : x.val.getD 0 B.O <;> cases h1 : x.val.getD 1 B.O
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)

/-- Every code `C` decomposes additively across the `00`, `11`, and `01/10` strata. -/
theorem code_two_bit_prefix_card_split {n : Nat} (C : Finset (List.Vector B n)) :
    C.card =
      (C.filter (fun x => x ∈ prefix00Words n)).card +
      (C.filter (fun x => x ∈ prefix11Words n)).card +
      (C.filter (fun x => x ∈ prefixAltWords n)).card := by
  rcases two_bit_prefix_strata_partition n with ⟨hd01, hdAlt, huniv⟩
  have hC01 : Disjoint (C.filter (· ∈ prefix00Words n)) (C.filter (· ∈ prefix11Words n)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    exact Finset.disjoint_left.mp hd01 (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hx1).2
  have hCAlt : Disjoint
      (C.filter (· ∈ prefix00Words n) ∪ C.filter (· ∈ prefix11Words n))
      (C.filter (· ∈ prefixAltWords n)) := by
    rw [Finset.disjoint_left]
    intro x hx01 hxA
    rw [Finset.mem_union] at hx01
    have hmem : x ∈ prefix00Words n ∪ prefix11Words n := by
      rcases hx01 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h0).2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp h1).2
    exact Finset.disjoint_left.mp hdAlt hmem (Finset.mem_filter.mp hxA).2
  have hCeq : (C.filter (· ∈ prefix00Words n) ∪ C.filter (· ∈ prefix11Words n)) ∪
      C.filter (· ∈ prefixAltWords n) = C := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hu : x ∈ (prefix00Words n ∪ prefix11Words n) ∪ prefixAltWords n := by
        rw [huniv]; exact Finset.mem_univ x
      simp only [Finset.mem_union] at hu
      rcases hu with (h0 | h1) | hA
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, hA⟩
  calc
    C.card = ((C.filter (· ∈ prefix00Words n) ∪ C.filter (· ∈ prefix11Words n)) ∪
        C.filter (· ∈ prefixAltWords n)).card := by rw [hCeq]
    _ = (C.filter (· ∈ prefix00Words n) ∪ C.filter (· ∈ prefix11Words n)).card +
        (C.filter (· ∈ prefixAltWords n)).card := Finset.card_union_of_disjoint hCAlt
    _ = (C.filter (· ∈ prefix00Words n)).card +
        (C.filter (· ∈ prefix11Words n)).card +
        (C.filter (· ∈ prefixAltWords n)).card := by
      rw [Finset.card_union_of_disjoint hC01]

/-- The `0`-head and `1`-head shadow half-cubes form an exact disjoint partition of
`List.Vector B (n - 1)`. -/
theorem shadow_head_disjoint_and_partition (n : Nat) :
    Disjoint (shadowZeroHead n) (shadowOneHead n) ∧
      shadowZeroHead n ∪ shadowOneHead n = Finset.univ := by
  constructor
  · rw [Finset.disjoint_left]
    intro y hy0 hy1
    rw [mem_shadowZeroHead] at hy0
    rw [mem_shadowOneHead] at hy1
    have h : B.O = B.I := hy0.symm.trans hy1
    cases h
  · ext y
    simp only [Finset.mem_union, mem_shadowZeroHead, mem_shadowOneHead,
      Finset.mem_univ, iff_true]
    cases y.val.getD 0 B.O
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma unpack_vec_ge2 {n : Nat} (hn : 2 ≤ n) (x : List.Vector B n) :
    ∃ (b₀ b₁ : B) (rest : List B) (hlen : (b₀ :: b₁ :: rest).length = n),
      x = ⟨b₀ :: b₁ :: rest, hlen⟩ := by
  rcases x with ⟨l, hl⟩
  rcases l with _ | ⟨b₀, _ | ⟨b₁, rest⟩⟩
  · simp at hl; omega
  · simp at hl; omega
  · exact ⟨b₀, b₁, rest, hl, rfl⟩

private lemma unpack_shadow_ge2 {n : Nat} (hn : 2 ≤ n) (y : List.Vector B (n - 1)) :
    ∃ (b : B) (rest : List B) (hlen : (b :: rest).length = n - 1),
      y = ⟨b :: rest, hlen⟩ := by
  rcases y with ⟨l, hl⟩
  rcases l with _ | ⟨b, rest⟩
  · simp at hl; omega
  · exact ⟨b, rest, hl, rfl⟩

/-- Exact Two-Bit Shadow Closure (`00` stratum): for `2 ≤ n`, the deletion spheres of
`prefix00Words n` cover `shadowZeroHead n` identically. -/
theorem prefix00Words_biUnion_dS {n : Nat} (hn : 2 ≤ n) :
    (prefix00Words n).biUnion dS = shadowZeroHead n := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨x, hx, hy_dS⟩
    rcases unpack_vec_ge2 hn x with ⟨b₀, b₁, rest, hlen, rfl⟩
    rw [mem_prefix00Words] at hx
    rcases hx with ⟨rfl, rfl⟩
    have hd := (List.Vector.mem_dS ⟨B.O :: B.O :: rest, hlen⟩ y).mp hy_dS
    rcases hd with ⟨i, _, rfl⟩
    rw [mem_shadowZeroHead]
    cases i <;> rfl
  · intro y hy
    rcases unpack_shadow_ge2 hn y with ⟨b, rest, hlen, rfl⟩
    rw [mem_shadowZeroHead] at hy
    dsimp [List.getD] at hy
    subst hy
    have hlen_x : (B.O :: B.O :: rest).length = n := by
      simp at hlen ⊢
      omega
    let x : List.Vector B n := ⟨B.O :: B.O :: rest, hlen_x⟩
    rw [Finset.mem_biUnion]
    refine ⟨x, ?_, ?_⟩
    · rw [mem_prefix00Words]; exact ⟨rfl, rfl⟩
    · rw [List.Vector.mem_dS]
      refine ⟨0, Nat.zero_le _, ?_⟩
      apply Subtype.ext
      rfl

/-- Exact Two-Bit Shadow Closure (`11` stratum): for `2 ≤ n`, the deletion spheres of
`prefix11Words n` cover `shadowOneHead n` identically. -/
theorem prefix11Words_biUnion_dS {n : Nat} (hn : 2 ≤ n) :
    (prefix11Words n).biUnion dS = shadowOneHead n := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨x, hx, hy_dS⟩
    rcases unpack_vec_ge2 hn x with ⟨b₀, b₁, rest, hlen, rfl⟩
    rw [mem_prefix11Words] at hx
    rcases hx with ⟨rfl, rfl⟩
    have hd := (List.Vector.mem_dS ⟨B.I :: B.I :: rest, hlen⟩ y).mp hy_dS
    rcases hd with ⟨i, _, rfl⟩
    rw [mem_shadowOneHead]
    cases i <;> rfl
  · intro y hy
    rcases unpack_shadow_ge2 hn y with ⟨b, rest, hlen, rfl⟩
    rw [mem_shadowOneHead] at hy
    dsimp [List.getD] at hy
    subst hy
    have hlen_x : (B.I :: B.I :: rest).length = n := by
      simp at hlen ⊢
      omega
    let x : List.Vector B n := ⟨B.I :: B.I :: rest, hlen_x⟩
    rw [Finset.mem_biUnion]
    refine ⟨x, ?_, ?_⟩
    · rw [mem_prefix11Words]; exact ⟨rfl, rfl⟩
    · rw [List.Vector.mem_dS]
      refine ⟨0, Nat.zero_le _, ?_⟩
      apply Subtype.ext
      rfl

/-- The `00` and `11` two-bit prefix strata have strictly disjoint shadow footprints
whose union is the entire `(n - 1)`-shadow space (`2 ≤ n`). -/
theorem disjoint_prefix00_prefix11_shadows {n : Nat} (hn : 2 ≤ n) :
    Disjoint ((prefix00Words n).biUnion dS) ((prefix11Words n).biUnion dS) ∧
      ((prefix00Words n).biUnion dS) ∪ ((prefix11Words n).biUnion dS) = Finset.univ := by
  rw [prefix00Words_biUnion_dS hn, prefix11Words_biUnion_dS hn]
  exact shadow_head_disjoint_and_partition n

/-- Every alternating-prefix word `x ∈ prefixAltWords n` (`2 ≤ n`) straddles both
half-cubes, contributing at least one deletion shadow to `shadowZeroHead n` and at
least one deletion shadow to `shadowOneHead n`. -/
theorem prefixAlt_hits_both_shadow_halves {n : Nat} (hn : 2 ≤ n)
    (x : List.Vector B n) (hx : x ∈ prefixAltWords n) :
    (∃ y₀ ∈ dS x, y₀ ∈ shadowZeroHead n) ∧ (∃ y₁ ∈ dS x, y₁ ∈ shadowOneHead n) := by
  rcases unpack_vec_ge2 hn x with ⟨b₀, b₁, rest, hlen, rfl⟩
  rw [mem_prefixAltWords] at hx
  dsimp [List.getD] at hx
  have h0_mem : sDel ⟨b₀ :: b₁ :: rest, hlen⟩ 0 ∈ dS ⟨b₀ :: b₁ :: rest, hlen⟩ := by
    rw [List.Vector.mem_dS]
    exact ⟨0, Nat.zero_le _, rfl⟩
  have h1_mem : sDel ⟨b₀ :: b₁ :: rest, hlen⟩ 1 ∈ dS ⟨b₀ :: b₁ :: rest, hlen⟩ := by
    rw [List.Vector.mem_dS]
    exact ⟨1, by omega, rfl⟩
  cases b₀ <;> cases b₁
  · exact absurd rfl hx
  · refine ⟨⟨sDel ⟨B.O :: B.I :: rest, hlen⟩ 1, h1_mem, ?_⟩,
        ⟨sDel ⟨B.O :: B.I :: rest, hlen⟩ 0, h0_mem, ?_⟩⟩
    · rw [mem_shadowZeroHead]; rfl
    · rw [mem_shadowOneHead]; rfl
  · refine ⟨⟨sDel ⟨B.I :: B.O :: rest, hlen⟩ 0, h0_mem, ?_⟩,
        ⟨sDel ⟨B.I :: B.O :: rest, hlen⟩ 1, h1_mem, ?_⟩⟩
    · rw [mem_shadowZeroHead]; rfl
    · rw [mem_shadowOneHead]; rfl
  · exact absurd rfl hx

/-- Exact Two-Bit Shadow Closure (`01/10` alternating stratum): for `2 ≤ n`, the
deletion spheres of `prefixAltWords n` cover all of `List.Vector B (n - 1)`. -/
theorem prefixAltWords_biUnion_dS {n : Nat} (hn : 2 ≤ n) :
    (prefixAltWords n).biUnion dS = Finset.univ := by
  apply Finset.Subset.antisymm
  · exact Finset.subset_univ _
  · intro y _
    rcases unpack_shadow_ge2 hn y with ⟨b, rest, hlen, rfl⟩
    cases b
    · have hlen_x : (B.I :: B.O :: rest).length = n := by simp at hlen ⊢; omega
      rw [Finset.mem_biUnion]
      refine ⟨⟨B.I :: B.O :: rest, hlen_x⟩, ?_, ?_⟩
      · rw [mem_prefixAltWords]; intro h; cases h
      · rw [List.Vector.mem_dS]; exact ⟨0, Nat.zero_le _, by apply Subtype.ext; rfl⟩
    · have hlen_x : (B.O :: B.I :: rest).length = n := by simp at hlen ⊢; omega
      rw [Finset.mem_biUnion]
      refine ⟨⟨B.O :: B.I :: rest, hlen_x⟩, ?_, ?_⟩
      · rw [mem_prefixAltWords]; intro h; cases h
      · rw [List.Vector.mem_dS]; exact ⟨0, Nat.zero_le _, by apply Subtype.ext; rfl⟩

/-- Coupled Half-Cube Shadow-Volume Domination (`2 ≤ n`): in any single-deletion code `C`,
every `01/10` codeword taxes at least `1` shadow from `shadowZeroHead n` and at least `1`
shadow from `shadowOneHead n` disjointly from `C ∩ prefix00Words n` and `C ∩ prefix11Words n`. -/
theorem two_bit_stratum_half_shadow_bounds {n : Nat} (hn : 2 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (∑ x ∈ C.filter (· ∈ prefix00Words n), (dS x).card) +
        (C.filter (· ∈ prefixAltWords n)).card ≤ (shadowZeroHead n).card ∧
      (∑ x ∈ C.filter (· ∈ prefix11Words n), (dS x).card) +
        (C.filter (· ∈ prefixAltWords n)).card ≤ (shadowOneHead n).card := by
  have h_disjC : (C : Set (List.Vector B n)).PairwiseDisjoint
      (fun x => dS x ∩ shadowZeroHead n) := by
    intro x hx y hy hne
    exact Disjoint.mono inf_le_left inf_le_left (hC x hx y hy hne)
  have h_disjC1 : (C : Set (List.Vector B n)).PairwiseDisjoint
      (fun x => dS x ∩ shadowOneHead n) := by
    intro x hx y hy hne
    exact Disjoint.mono inf_le_left inf_le_left (hC x hx y hy hne)
  rcases two_bit_prefix_strata_partition n with ⟨_, hdAlt, _⟩
  let C00 := C.filter (· ∈ prefix00Words n)
  let C11 := C.filter (· ∈ prefix11Words n)
  let CAlt := C.filter (· ∈ prefixAltWords n)
  have hd0A : Disjoint C00 CAlt := by
    rw [Finset.disjoint_left]
    intro x hx0 hxA
    exact Finset.disjoint_left.mp hdAlt
      (Finset.mem_union_left _ (Finset.mem_filter.mp hx0).2) (Finset.mem_filter.mp hxA).2
  have hd1A : Disjoint C11 CAlt := by
    rw [Finset.disjoint_left]
    intro x hx1 hxA
    exact Finset.disjoint_left.mp hdAlt
      (Finset.mem_union_right _ (Finset.mem_filter.mp hx1).2) (Finset.mem_filter.mp hxA).2
  constructor
  · have h_sub0 : C00 ∪ CAlt ⊆ C :=
      Finset.union_subset (Finset.filter_subset _ C) (Finset.filter_subset _ C)
    have h_pd0 : ((C00 ∪ CAlt : Finset _) : Set _).PairwiseDisjoint
        (fun x => dS x ∩ shadowZeroHead n) := h_disjC.subset h_sub0
    have h_bi0 : (C00 ∪ CAlt).biUnion (fun x => dS x ∩ shadowZeroHead n) ⊆
        shadowZeroHead n := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨x, _, hyx⟩
      exact (Finset.mem_inter.mp hyx).2
    have h_sum0 : ∑ x ∈ C00 ∪ CAlt, (dS x ∩ shadowZeroHead n).card ≤
        (shadowZeroHead n).card := by
      rw [← Finset.card_biUnion h_pd0]
      exact Finset.card_le_card h_bi0
    rw [Finset.sum_union hd0A] at h_sum0
    have h_eq00 : ∑ x ∈ C00, (dS x ∩ shadowZeroHead n).card =
        ∑ x ∈ C00, (dS x).card := by
      apply Finset.sum_congr rfl
      intro x hx
      have hdS_sub : dS x ⊆ shadowZeroHead n := by
        rw [← prefix00Words_biUnion_dS hn]
        intro y hy
        rw [Finset.mem_biUnion]
        exact ⟨x, (Finset.mem_filter.mp hx).2, hy⟩
      rw [Finset.inter_eq_left.mpr hdS_sub]
    have h_geA0 : CAlt.card ≤ ∑ x ∈ CAlt, (dS x ∩ shadowZeroHead n).card := by
      calc
        CAlt.card = ∑ _x ∈ CAlt, 1 := by simp
        _ ≤ ∑ x ∈ CAlt, (dS x ∩ shadowZeroHead n).card := by
          apply Finset.sum_le_sum
          intro x hx
          rcases (prefixAlt_hits_both_shadow_halves hn x (Finset.mem_filter.mp hx).2).1 with
            ⟨y₀, hy₀_dS, hy₀_h⟩
          exact Finset.card_pos.mpr ⟨y₀, Finset.mem_inter.mpr ⟨hy₀_dS, hy₀_h⟩⟩
    change (∑ x ∈ C00, (dS x).card) + CAlt.card ≤ (shadowZeroHead n).card
    omega
  · have h_sub1 : C11 ∪ CAlt ⊆ C :=
      Finset.union_subset (Finset.filter_subset _ C) (Finset.filter_subset _ C)
    have h_pd1 : ((C11 ∪ CAlt : Finset _) : Set _).PairwiseDisjoint
        (fun x => dS x ∩ shadowOneHead n) := h_disjC1.subset h_sub1
    have h_bi1 : (C11 ∪ CAlt).biUnion (fun x => dS x ∩ shadowOneHead n) ⊆
        shadowOneHead n := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨x, _, hyx⟩
      exact (Finset.mem_inter.mp hyx).2
    have h_sum1 : ∑ x ∈ C11 ∪ CAlt, (dS x ∩ shadowOneHead n).card ≤
        (shadowOneHead n).card := by
      rw [← Finset.card_biUnion h_pd1]
      exact Finset.card_le_card h_bi1
    rw [Finset.sum_union hd1A] at h_sum1
    have h_eq11 : ∑ x ∈ C11, (dS x ∩ shadowOneHead n).card =
        ∑ x ∈ C11, (dS x).card := by
      apply Finset.sum_congr rfl
      intro x hx
      have hdS_sub : dS x ⊆ shadowOneHead n := by
        rw [← prefix11Words_biUnion_dS hn]
        intro y hy
        rw [Finset.mem_biUnion]
        exact ⟨x, (Finset.mem_filter.mp hx).2, hy⟩
      rw [Finset.inter_eq_left.mpr hdS_sub]
    have h_geA1 : CAlt.card ≤ ∑ x ∈ CAlt, (dS x ∩ shadowOneHead n).card := by
      calc
        CAlt.card = ∑ _x ∈ CAlt, 1 := by simp
        _ ≤ ∑ x ∈ CAlt, (dS x ∩ shadowOneHead n).card := by
          apply Finset.sum_le_sum
          intro x hx
          rcases (prefixAlt_hits_both_shadow_halves hn x (Finset.mem_filter.mp hx).2).2 with
            ⟨y₁, hy₁_dS, hy₁_h⟩
          exact Finset.card_pos.mpr ⟨y₁, Finset.mem_inter.mpr ⟨hy₁_dS, hy₁_h⟩⟩
    change (∑ x ∈ C11, (dS x).card) + CAlt.card ≤ (shadowOneHead n).card
    omega

/-! ## Part 2: Second-Order (`k = 2`) Moment Shell Closure & Insertion-Ball Decomposition -/

/-- Exact `j`-th `VT_0(n)` moment slice `S_{n, (n+1)j} = {x | moment x = (n + 1) * j}`. -/
def vt0SliceWords (n j : Nat) : Finset (List.Vector B n) :=
  (Finset.univ : Finset (List.Vector B n)).filter (fun x => moment x = (n + 1) * j)

/-- Incremental `k`-th shadow shell `W_{n-1, k} \ W_{n-1, k-1}`. -/
def momentShadowShell (n k : Nat) : Finset (List.Vector B (n - 1)) :=
  momentPrefixWords (n - 1) ((n + 1) * k) \ momentPrefixWords (n - 1) ((n + 1) * (k - 1))

@[simp]
lemma mem_vt0SliceWords {n j : Nat} {x : List.Vector B n} :
    x ∈ vt0SliceWords n j ↔ moment x = (n + 1) * j := by
  simp [vt0SliceWords]

@[simp]
lemma mem_momentShadowShell {n k : Nat} {y : List.Vector B (n - 1)} :
    y ∈ momentShadowShell n k ↔
      moment y ≤ (n + 1) * k ∧ ¬ moment y ≤ (n + 1) * (k - 1) := by
  simp [momentShadowShell]

lemma vt0SliceWords_disjoint {n j₁ j₂ : Nat} (hne : j₁ ≠ j₂) :
    Disjoint (vt0SliceWords n j₁) (vt0SliceWords n j₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_vt0SliceWords] at hx₁ hx₂
  have hmul : (n + 1) * j₁ = (n + 1) * j₂ := hx₁.symm.trans hx₂
  exact hne (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul)

/-- Second-Order `VT_0(n)` Prefix Partition (`k = 2`): `vt0PrefixWords n 2` decomposes
into the three disjoint moment slices `j = 0, 1, 2`. -/
theorem vt0PrefixWords_k2_partition (n : Nat) :
    vt0PrefixWords n 2 =
      (vt0SliceWords n 0 ∪ vt0SliceWords n 1) ∪ vt0SliceWords n 2 ∧
    (vt0PrefixWords n 2).card =
      (vt0SliceWords n 0).card + (vt0SliceWords n 1).card + (vt0SliceWords n 2).card := by
  have heq : vt0PrefixWords n 2 =
      (vt0SliceWords n 0 ∪ vt0SliceWords n 1) ∪ vt0SliceWords n 2 := by
    ext x
    simp only [mem_vt0PrefixWords, Finset.mem_VTCode, _root_.mem_VTCode,
      Finset.mem_union, mem_vt0SliceWords, Nat.zero_mod]
    constructor
    · rintro ⟨hmod, hle⟩
      have hd := Nat.div_add_mod (moment x) (n + 1)
      rw [hmod, Nat.add_zero] at hd
      have hq_lt3 : moment x / (n + 1) < 3 := by
        apply Nat.lt_of_mul_lt_mul_left (a := n + 1)
        rw [hd]
        omega
      rcases hq : moment x / (n + 1) with _ | _ | _ | q'
      · left; left; rw [← hd, hq]
      · left; right; rw [← hd, hq]
      · right; rw [← hd, hq]
      · rw [hq] at hq_lt3; omega
    · rintro ((h0 | h1) | h2)
      · rw [h0, Nat.mul_zero]; exact ⟨Nat.zero_mod _, Nat.zero_le _⟩
      · rw [h1, Nat.mul_one]; exact ⟨Nat.mod_self _, by omega⟩
      · rw [h2]
        exact ⟨Nat.mul_mod_right (n + 1) 2, Nat.le_refl _⟩
  refine ⟨heq, ?_⟩
  have hd01 : Disjoint (vt0SliceWords n 0) (vt0SliceWords n 1) :=
    vt0SliceWords_disjoint (by decide)
  have hd01_2 : Disjoint (vt0SliceWords n 0 ∪ vt0SliceWords n 1) (vt0SliceWords n 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨vt0SliceWords_disjoint (by decide), vt0SliceWords_disjoint (by decide)⟩
  rw [heq, Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01]

/-- Incremental Shadow-Shell Closure: for every `0 < n` and `0 < k`, the deletion spheres
of the `k`-th `VT_0` slice `vt0SliceWords n k` cover `momentShadowShell n k` identically. -/
theorem vt0SliceWords_biUnion_dS_eq_shell {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    (vt0SliceWords n k).biUnion dS = momentShadowShell n k := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨v, hv, hy_dS⟩
    rw [mem_vt0SliceWords] at hv
    rcases (List.Vector.mem_dS v y).mp hy_dS with ⟨i, _, rfl⟩
    have hle : moment (sDel v i) ≤ moment v := moment_sDel_le v i
    have hsub : moment v - moment (sDel v i) ≤ n :=
      List.Vector.moment_sub_sDel_le (i := i) v
    have hk_eq : (n + 1) * k = (n + 1) * (k - 1) + (n + 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rewrite 1 [hk1]
      rw [Nat.mul_succ]
    rw [mem_momentShadowShell]
    omega
  · intro y hy
    rw [mem_momentShadowShell] at hy
    have hy_pref : y ∈ (vt0PrefixWords n k).biUnion dS := by
      rw [vt0PrefixWords_biUnion_dS hn k, mem_momentPrefixWords]
      exact hy.1
    rw [Finset.mem_biUnion] at hy_pref ⊢
    rcases hy_pref with ⟨v, hv, hy_dS⟩
    refine ⟨v, ?_, hy_dS⟩
    rw [mem_vt0PrefixWords, Finset.mem_VTCode, _root_.mem_VTCode, Nat.zero_mod] at hv
    rw [mem_vt0SliceWords]
    have hd := Nat.div_add_mod (moment v) (n + 1)
    rw [hv.1, Nat.add_zero] at hd
    rcases (List.Vector.mem_dS v y).mp hy_dS with ⟨i, _, rfl⟩
    have hle_yv : moment (sDel v i) ≤ moment v := moment_sDel_le v i
    by_contra hne
    have hq_lt : moment v / (n + 1) < k := by
      by_contra hge
      have hq_ge : k ≤ moment v / (n + 1) := Nat.le_of_not_lt hge
      have hm_ge : (n + 1) * k ≤ (n + 1) * (moment v / (n + 1)) :=
        Nat.mul_le_mul_left (n + 1) hq_ge
      omega
    have hq_le : moment v / (n + 1) ≤ k - 1 := by omega
    have hm_le : (n + 1) * (moment v / (n + 1)) ≤ (n + 1) * (k - 1) :=
      Nat.mul_le_mul_left (n + 1) hq_le
    omega

/-- Second-Order (`k = 2`) Three-Shell Shadow Partition (`0 < n`): the `k = 2` shadow
prefix `momentPrefixWords (n - 1) ((n + 1) * 2)` splits into three pairwise-disjoint
`VT_0` slice shadow footprints `j = 0, 1, 2`. -/
theorem k2_shadow_three_shell_partition {n : Nat} (hn : 0 < n) :
    Disjoint ((vt0SliceWords n 0).biUnion dS) ((vt0SliceWords n 1).biUnion dS) ∧
    Disjoint
      (((vt0SliceWords n 0).biUnion dS) ∪ ((vt0SliceWords n 1).biUnion dS))
      ((vt0SliceWords n 2).biUnion dS) ∧
    (((vt0SliceWords n 0).biUnion dS) ∪ ((vt0SliceWords n 1).biUnion dS)) ∪
      ((vt0SliceWords n 2).biUnion dS) =
        momentPrefixWords (n - 1) ((n + 1) * 2) := by
  have hs0 : vt0SliceWords n 0 = vt0PrefixWords n 0 := by
    ext x
    simp only [mem_vt0SliceWords, mem_vt0PrefixWords, Finset.mem_VTCode,
      _root_.mem_VTCode, Nat.mul_zero, Nat.zero_mod]
    constructor
    · intro h; rw [h]; exact ⟨Nat.zero_mod _, Nat.le_refl 0⟩
    · rintro ⟨_, hle⟩; exact Nat.eq_zero_of_le_zero hle
  rw [hs0, vt0PrefixWords_biUnion_dS hn 0,
    vt0SliceWords_biUnion_dS_eq_shell hn (by decide : 0 < 1),
    vt0SliceWords_biUnion_dS_eq_shell hn (by decide : 0 < 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hy0 hy1
    rw [mem_momentPrefixWords] at hy0
    rw [mem_momentShadowShell] at hy1
    exact hy1.2 hy0
  · rw [Finset.disjoint_left]
    intro y hy01 hy2
    rw [Finset.mem_union, mem_momentPrefixWords, mem_momentShadowShell] at hy01
    rw [mem_momentShadowShell] at hy2
    rcases hy01 with h0 | ⟨h1, _⟩
    · exact hy2.2 (by omega)
    · exact hy2.2 h1
  · ext y
    simp only [Finset.mem_union, mem_momentPrefixWords, mem_momentShadowShell]
    omega

private lemma k2_mod_helper (n : Nat) :
    ((n + 1) * 2) % (n + 2) = n := by
  have h_eq : (n + 1) * 2 = n + (n + 2) * 1 := by omega
  rw [h_eq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every word `x` in the second moment shell `n + 1 ≤ moment x ≤ (n + 1) * 2` (`0 < n`)
lifts via `decoding_alg (n + 1) ((n + 1) * 2) x` into `IS x` with exact moment
`(n + 1) * 2`. -/
lemma decoding_alg_k2_shell_mem_IS_and_moment_eq {n : Nat} (_hn : 0 < n)
    (x : List.Vector B n) (hx_lo : n + 1 ≤ moment x) (hx_hi : moment x ≤ (n + 1) * 2) :
    decoding_alg (n + 1) ((n + 1) * 2) x ∈ IS x ∧
      moment (decoding_alg (n + 1) ((n + 1) * 2) x) = (n + 1) * 2 := by
  set z := decoding_alg (n + 1) ((n + 1) * 2) x
  have h_dS : x ∈ dS z := by
    apply (List.Vector.mem_dS z x).mpr
    cases Decidable.em (List.length x.val = n + 1) with
    | inl hlen => have hl : List.length x.val = n := x.property; omega
    | inr hnlen =>
      cases Decidable.em (List.sub_mod (n + 2) ((n + 1) * 2) x.val ≤ List.num_Is x.val) with
      | inl hle =>
        refine ⟨List.max_num_RIs x.val (List.sub_mod (n + 2) ((n + 1) * 2) x.val), ?_, ?_⟩
        · have hb : List.max_num_RIs x.val
              (List.sub_mod (n + 2) ((n + 1) * 2) x.val) ≤ x.val.length := by
            generalize List.sub_mod (n + 2) ((n + 1) * 2) x.val = idx
            clear * -
            induction x.val generalizing idx with
            | nil => unfold List.max_num_RIs; exact Nat.le_refl 0
            | cons b bs ih =>
              unfold List.max_num_RIs
              cases b <;> split <;> (have h := ih idx; simp; omega)
          rw [x.property] at hb; omega
        · apply Subtype.ext
          change x.val = List.sDel (List.decoding_alg (n + 1) ((n + 1) * 2) x.val) _
          unfold List.decoding_alg
          rw [if_neg hnlen, if_pos hle]
          exact (List.sDel_sIns_id _ _ _).symm
      | inr hnle =>
        let idx := List.sub_mod (n + 2) ((n + 1) * 2) x.val - List.num_Is x.val - 1
        refine ⟨List.min_num_LOs x.val idx, ?_, ?_⟩
        · have hb : List.min_num_LOs x.val idx ≤ x.val.length := by
            generalize idx = m
            clear * -
            induction x.val generalizing m with
            | nil => unfold List.min_num_LOs; exact Nat.zero_le 0
            | cons b bs ih =>
              cases b with
              | O =>
                cases m with
                | zero => exact Nat.zero_le _
                | succ m' => unfold List.min_num_LOs; have h := ih m'; simp; omega
              | I =>
                cases m with
                | zero => exact Nat.zero_le _
                | succ m' => unfold List.min_num_LOs; have h := ih (m' + 1); simp; omega
          rw [x.property] at hb; omega
        · apply Subtype.ext
          change x.val = List.sDel (List.decoding_alg (n + 1) ((n + 1) * 2) x.val) _
          unfold List.decoding_alg
          rw [if_neg hnlen, if_neg hnle]
          exact (List.sDel_sIns_id _ _ _).symm
  have h_IS : z ∈ IS x := mem_IS_of_mem_dS z x h_dS
  rcases (List.Vector.mem_dS z x).mp h_dS with ⟨i, _, hx_eq⟩
  have h_le : moment x ≤ moment z := by
    have h0 := List.Vector.moment_sDel_le (i := i) z
    rw [← hx_eq] at h0
    exact h0
  have h_sub : moment z - moment x ≤ n + 1 := by
    have hs := List.Vector.moment_sub_sDel_le (i := i) z
    rw [← hx_eq] at hs
    exact hs
  have h_mod : moment z % (n + 2) = n := by
    have hm_alg : moment z % (n + 2) = ((n + 1) * 2) % (n + 2) := by
      -- Follow `moment_decoding_alg` via `moment_decoding_alg_zero_le` pattern
      unfold z decoding_alg moment
      change List.moment (List.decoding_alg (n + 1) ((n + 1) * 2) x.val) % (n + 2) =
        ((n + 1) * 2) % (n + 2)
      unfold List.decoding_alg
      cases Decidable.em (List.length x.val = n + 1) with
      | inl hlen => have hl : List.length x.val = n := x.property; omega
      | inr hnlen =>
        rw [if_neg hnlen]
        have h_sub_mod_eq :
            (List.moment x.val + List.sub_mod (n + 2) ((n + 1) * 2) x.val) % (n + 2) =
              ((n + 1) * 2) % (n + 2) := by
          unfold List.sub_mod
          split_ifs with hlt
          · rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          · have hge : (n + 1) * 2 ≤ List.moment x.val := Nat.le_of_not_lt hlt
            have h_eq_x : List.moment x.val = (n + 1) * 2 := by
              have hmx : List.moment x.val ≤ (n + 1) * 2 := hx_hi
              omega
            rw [h_eq_x, Nat.sub_self, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
        cases Decidable.em (List.sub_mod (n + 2) ((n + 1) * 2) x.val ≤ List.num_Is x.val) with
        | inl hle =>
          rw [if_pos hle, List.moment_sIns_zero, List.num_RIs_max_num_RIs x.val _ hle]
          exact h_sub_mod_eq
        | inr hnle =>
          rw [if_neg hnle, List.moment_sIns_one]
          have h_lt_m : List.sub_mod (n + 2) ((n + 1) * 2) x.val < n + 2 := by
            unfold List.sub_mod; split_ifs <;> exact Nat.mod_lt _ (by omega)
          have h_bound : List.sub_mod (n + 2) ((n + 1) * 2) x.val - List.num_Is x.val - 1 ≤
              List.num_Os x.val := by
            have h1 := List.num_Os_add_num_Is x.val
            have h2 := x.property
            omega
          rw [List.num_LOs_min_num_LOs x.val _ h_bound]
          have h_gt : List.num_Is x.val < List.sub_mod (n + 2) ((n + 1) * 2) x.val :=
            Nat.lt_of_not_ge hnle
          have h_sum_eq : List.moment x.val +
              (List.sub_mod (n + 2) ((n + 1) * 2) x.val - List.num_Is x.val - 1) +
              List.num_Is x.val + 1 =
              List.moment x.val + List.sub_mod (n + 2) ((n + 1) * 2) x.val := by omega
          rw [h_sum_eq]
          exact h_sub_mod_eq
    rw [hm_alg]
    exact k2_mod_helper n
  have hd : (n + 2) * (moment z / (n + 2)) + n = moment z := by
    have h0 := Nat.div_add_mod (moment z) (n + 2)
    rw [h_mod] at h0
    exact h0
  have hq_ne0 : moment z / (n + 2) ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero, Nat.zero_add] at hd
    omega
  have hq_lt2 : moment z / (n + 2) < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := n + 2)
    omega
  have hq1 : moment z / (n + 2) = 1 := by
    rcases hq : moment z / (n + 2) with _ | _ | q'
    · exact absurd hq hq_ne0
    · rfl
    · rw [hq] at hq_lt2; omega
  refine ⟨h_IS, ?_⟩
  rw [hq1] at hd
  omega

lemma dropLast_k2_inj_on_moment {n : Nat}
    {z₁ z₂ : List.Vector B (n + 1)}
    (hz₁ : moment z₁ = (n + 1) * 2) (hz₂ : moment z₂ = (n + 1) * 2)
    (heq : dropLastToVT0Prefix1 z₁ = dropLastToVT0Prefix1 z₂) :
    z₁ = z₂ := by
  have hp₁ := push_dropLast_getLast z₁
  have hp₂ := push_dropLast_getLast z₂
  set b₁ := z₁.val.getLast (by intro h; have hl := z₁.property; rw [h] at hl; simp at hl)
  set b₂ := z₂.val.getLast (by intro h; have hl := z₂.property; rw [h] at hl; simp at hl)
  have hb : b₁ = b₂ := by
    cases hb₁ : b₁ <;> cases hb₂ : b₂
    · rfl
    · have hm₁ : moment (List.Vector.push (dropLastToVT0Prefix1 z₁) B.O) = (n + 1) * 2 := by
        rw [← hb₁, hp₁, hz₁]
      have hm₂ : moment (List.Vector.push (dropLastToVT0Prefix1 z₂) B.I) = (n + 1) * 2 := by
        rw [← hb₂, hp₂, hz₂]
      rw [List.Vector.moment_push_O] at hm₁
      rw [List.Vector.moment_push_I, ← heq, hm₁] at hm₂
      omega
    · have hm₁ : moment (List.Vector.push (dropLastToVT0Prefix1 z₁) B.I) = (n + 1) * 2 := by
        rw [← hb₁, hp₁, hz₁]
      have hm₂ : moment (List.Vector.push (dropLastToVT0Prefix1 z₂) B.O) = (n + 1) * 2 := by
        rw [← hb₂, hp₂, hz₂]
      rw [List.Vector.moment_push_O] at hm₂
      rw [List.Vector.moment_push_I, heq, hm₂] at hm₁
      omega
    · rfl
  calc
    z₁ = List.Vector.push (dropLastToVT0Prefix1 z₁) b₁ := hp₁.symm
    _ = List.Vector.push (dropLastToVT0Prefix1 z₂) b₂ := by rw [heq, hb]
    _ = z₂ := hp₂

lemma dropLast_k2_mem_slice1_or_slice2 {n : Nat} (z : List.Vector B (n + 1))
    (hz : moment z = (n + 1) * 2) :
    dropLastToVT0Prefix1 z ∈ vt0SliceWords n 1 ∪ vt0SliceWords n 2 := by
  have hp := push_dropLast_getLast z
  set b := z.val.getLast (by intro h; have hl := z.property; rw [h] at hl; simp at hl)
  rw [Finset.mem_union, mem_vt0SliceWords, mem_vt0SliceWords]
  cases hb : b
  · right
    have hm : moment (List.Vector.push (dropLastToVT0Prefix1 z) B.O) = (n + 1) * 2 := by
      rw [← hb, hp, hz]
    rw [List.Vector.moment_push_O] at hm
    exact hm
  · left
    have hm : moment (List.Vector.push (dropLastToVT0Prefix1 z) B.I) = (n + 1) * 2 := by
      rw [← hb, hp, hz]
    rw [List.Vector.moment_push_I] at hm
    omega

/-- Second-Order Moment-Shell Bound (`0 < n`): for every single-deletion-correcting code `C`,
the number of codewords in `C` with `n + 1 ≤ moment x ≤ (n + 1) * 2` is bounded above by
`(vt0SliceWords n 1).card + (vt0SliceWords n 2).card`. -/
theorem albert_no_second_shell_bound {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => n + 1 ≤ moment x ∧ moment x ≤ (n + 1) * 2)).card ≤
      (vt0SliceWords n 1).card + (vt0SliceWords n 2).card := by
  let C2 := C.filter (fun x => n + 1 ≤ moment x ∧ moment x ≤ (n + 1) * 2)
  let f2 : List.Vector B n → List.Vector B n :=
    fun x => dropLastToVT0Prefix1 (decoding_alg (n + 1) ((n + 1) * 2) x)
  have hf_maps : ∀ x ∈ C2, f2 x ∈ vt0SliceWords n 1 ∪ vt0SliceWords n 2 := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hlo, hhi⟩
    exact dropLast_k2_mem_slice1_or_slice2 _
      (decoding_alg_k2_shell_mem_IS_and_moment_eq hn x hlo hhi).2
  have hf_inj : Set.InjOn f2 (C2 : Set (List.Vector B n)) := by
    intro x hx y hy hfeq
    by_contra hne
    rcases Finset.mem_filter.mp hx with ⟨hxC, hx_lo, hx_hi⟩
    rcases Finset.mem_filter.mp hy with ⟨hyC, hy_lo, hy_hi⟩
    have hzx := decoding_alg_k2_shell_mem_IS_and_moment_eq hn x hx_lo hx_hi
    have hzy := decoding_alg_k2_shell_mem_IS_and_moment_eq hn y hy_lo hy_hi
    have hzeq := dropLast_k2_inj_on_moment hzx.2 hzy.2 hfeq
    have h_empty_IS : IS x ∩ IS y = ∅ :=
      IS_inter_empty_of_dS_inter (Finset.disjoint_iff_inter_eq_empty.mp (hC x hxC y hyC hne))
    have h_mem : decoding_alg (n + 1) ((n + 1) * 2) x ∈ IS x ∩ IS y :=
      Finset.mem_inter.mpr ⟨hzx.1, hzeq ▸ hzy.1⟩
    rw [h_empty_IS] at h_mem
    simp at h_mem
  calc
    C2.card ≤ (vt0SliceWords n 1 ∪ vt0SliceWords n 2).card :=
      Finset.card_le_card_of_injOn f2 hf_maps hf_inj
    _ = (vt0SliceWords n 1).card + (vt0SliceWords n 2).card :=
      Finset.card_union_of_disjoint (vt0SliceWords_disjoint (by decide))

/-- The exact `{u0, u1}` split-node collision locus inside `vt0SliceWords n 1` between
first-shell insertions (`moment x ≤ n + 1`) and strict second-shell insertions
(`n + 1 < moment y ≤ (n + 1) * 2`). -/
def k2SplitCollisionWords {n : Nat} (C : Finset (List.Vector B n)) :
    Finset (List.Vector B n) :=
  ((C.filter (fun x => moment x ≤ (n + 1) * 1)).image
      (fun x => dropLastToVT0Prefix1 (decoding_alg (n + 1) (n + 1) x))) ∩
    ((C.filter (fun x => (n + 1) * 1 < moment x ∧ moment x ≤ (n + 1) * 2)).image
      (fun x => dropLastToVT0Prefix1 (decoding_alg (n + 1) ((n + 1) * 2) x)))

/-- Every `k = 2` split-node collision word lies in the middle `VT_0` slice
`vt0SliceWords n 1` (`moment u = n + 1`). -/
theorem k2SplitCollisionWords_subset_slice1 {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) :
    k2SplitCollisionWords C ⊆ vt0SliceWords n 1 := by
  intro u hu
  rw [k2SplitCollisionWords, Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hu
  rcases hu with ⟨⟨x, hx, rfl⟩, ⟨y, hy, hfy⟩⟩
  have hx_le : moment x ≤ n + 1 := by
    simpa [Nat.mul_one] using (Finset.mem_filter.mp hx).2
  have hu1 : dropLastToVT0Prefix1 (decoding_alg (n + 1) (n + 1) x) ∈ vt0PrefixWords n 1 :=
    dropLastToVT0Prefix1_mem _ (decoding_alg_succ_mem_IS_and_moment_eq x hx_le).2
  rcases (Finset.mem_filter.mp hy).2 with ⟨hy_gt, hy_hi⟩
  have hu2 : dropLastToVT0Prefix1 (decoding_alg (n + 1) ((n + 1) * 2) y) ∈
      vt0SliceWords n 1 ∪ vt0SliceWords n 2 :=
    dropLast_k2_mem_slice1_or_slice2 _
      (decoding_alg_k2_shell_mem_IS_and_moment_eq hn y (by omega) hy_hi).2
  rw [hfy] at hu2
  rw [mem_vt0PrefixWords] at hu1
  rw [Finset.mem_union, mem_vt0SliceWords, mem_vt0SliceWords] at hu2
  rw [mem_vt0SliceWords]
  rcases hu2 with h1 | h2
  · exact h1
  · omega

/-- Albert No `k = 2` Coupled Split-Collision Bound (`0 < n`): for every
single-deletion-correcting code `C`, the `k = 2` moment-prefix size is at most
`(vt0PrefixWords n 2).card + (k2SplitCollisionWords C).card`. -/
theorem albert_no_k2_split_collision_bound {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => moment x ≤ (n + 1) * 2)).card ≤
      (vt0PrefixWords n 2).card + (k2SplitCollisionWords C).card := by
  let C1 := C.filter (fun x => moment x ≤ (n + 1) * 1)
  let C2 := C.filter (fun x => (n + 1) * 1 < moment x ∧ moment x ≤ (n + 1) * 2)
  let f1 : List.Vector B n → List.Vector B n :=
    fun x => dropLastToVT0Prefix1 (decoding_alg (n + 1) (n + 1) x)
  let f2 : List.Vector B n → List.Vector B n :=
    fun x => dropLastToVT0Prefix1 (decoding_alg (n + 1) ((n + 1) * 2) x)
  have hd_C12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2.1
    omega
  have hu_C12 : C1 ∪ C2 = C.filter (fun x => moment x ≤ (n + 1) * 2) := by
    ext x
    simp only [C1, C2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, h1⟩ | ⟨hx, _, h2⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, h2⟩
    · rintro ⟨hx, hle⟩
      by_cases h1 : moment x ≤ (n + 1) * 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega, hle⟩
  have hf1_inj : Set.InjOn f1 (C1 : Set (List.Vector B n)) := by
    intro x hx y hy hfeq
    by_contra hne
    rcases Finset.mem_filter.mp hx with ⟨hxC, hx1⟩
    rcases Finset.mem_filter.mp hy with ⟨hyC, hy1⟩
    have hzx := decoding_alg_succ_mem_IS_and_moment_eq x (by omega)
    have hzy := decoding_alg_succ_mem_IS_and_moment_eq y (by omega)
    have hzeq := dropLastToVT0Prefix1_inj_on_moment hzx.2 hzy.2 hfeq
    have h_empty_IS : IS x ∩ IS y = ∅ :=
      IS_inter_empty_of_dS_inter (Finset.disjoint_iff_inter_eq_empty.mp (hC x hxC y hyC hne))
    have h_mem : decoding_alg (n + 1) (n + 1) x ∈ IS x ∩ IS y :=
      Finset.mem_inter.mpr ⟨hzx.1, hzeq ▸ hzy.1⟩
    rw [h_empty_IS] at h_mem
    simp at h_mem
  have hf2_inj : Set.InjOn f2 (C2 : Set (List.Vector B n)) := by
    intro x hx y hy hfeq
    by_contra hne
    rcases Finset.mem_filter.mp hx with ⟨hxC, hx_gt, hx_hi⟩
    rcases Finset.mem_filter.mp hy with ⟨hyC, hy_gt, hy_hi⟩
    have hzx := decoding_alg_k2_shell_mem_IS_and_moment_eq hn x (by omega) hx_hi
    have hzy := decoding_alg_k2_shell_mem_IS_and_moment_eq hn y (by omega) hy_hi
    have hzeq := dropLast_k2_inj_on_moment hzx.2 hzy.2 hfeq
    have h_empty_IS : IS x ∩ IS y = ∅ :=
      IS_inter_empty_of_dS_inter (Finset.disjoint_iff_inter_eq_empty.mp (hC x hxC y hyC hne))
    have h_mem : decoding_alg (n + 1) ((n + 1) * 2) x ∈ IS x ∩ IS y :=
      Finset.mem_inter.mpr ⟨hzx.1, hzeq ▸ hzy.1⟩
    rw [h_empty_IS] at h_mem
    simp at h_mem
  have h_img_sub : (C1.image f1) ∪ (C2.image f2) ⊆ vt0PrefixWords n 2 := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hu
    rcases hu with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hx_le : moment x ≤ n + 1 := by
        simpa [C1, Nat.mul_one] using (Finset.mem_filter.mp hx).2
      have hu1 := dropLastToVT0Prefix1_mem _ (decoding_alg_succ_mem_IS_and_moment_eq x hx_le).2
      dsimp [f1]
      rw [mem_vt0PrefixWords] at hu1 ⊢
      exact ⟨hu1.1, Nat.le_trans hu1.2 (Nat.mul_le_mul_left (n + 1) (by decide))⟩
    · rcases (Finset.mem_filter.mp hy).2 with ⟨hy_gt, hy_hi⟩
      have hu2 := dropLast_k2_mem_slice1_or_slice2 _
        (decoding_alg_k2_shell_mem_IS_and_moment_eq hn y (by omega) hy_hi).2
      rw [ (vt0PrefixWords_k2_partition n).1 ]
      rw [Finset.mem_union] at hu2 ⊢
      rcases hu2 with h1 | h2
      · exact Or.inl (Finset.mem_union_right _ h1)
      · exact Or.inr h2
  have h_card_u : ((C1.image f1) ∪ (C2.image f2)).card ≤ (vt0PrefixWords n 2).card :=
    Finset.card_le_card h_img_sub
  have h_ie := Finset.card_union_add_card_inter (C1.image f1) (C2.image f2)
  have h_c1 : (C1.image f1).card = C1.card := Finset.card_image_of_injOn hf1_inj
  have h_c2 : (C2.image f2).card = C2.card := Finset.card_image_of_injOn hf2_inj
  have h_split_card : (C.filter (fun x => moment x ≤ (n + 1) * 2)).card = C1.card + C2.card := by
    rw [← hu_C12, Finset.card_union_of_disjoint hd_C12]
  have h_inter_eq : (C1.image f1) ∩ (C2.image f2) = k2SplitCollisionWords C := rfl
  rw [h_inter_eq, h_c1, h_c2] at h_ie
  omega

/-- Immediate `k = 2` Albert No Bound for Split-Collision-Free Codes (`0 < n`). -/
theorem albert_no_k2_of_no_split_collision {n : Nat} (hn : 0 < n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C)
    (h_no_coll : k2SplitCollisionWords C = ∅) :
    (C.filter (fun x => moment x ≤ (n + 1) * 2)).card ≤ (vt0PrefixWords n 2).card := by
  have hb := albert_no_k2_split_collision_bound hn C hC
  rw [h_no_coll, Finset.card_empty, Nat.add_zero] at hb
  exact hb
