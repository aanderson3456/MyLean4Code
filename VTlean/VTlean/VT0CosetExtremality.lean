/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Cuculiere
import VTlean.D2OrbitQuotient
import VTlean.KernelNullspaceBridge

/-!
# VT Syndrome Coset Structure, Partition Averages & Odd-`n` Twin Optimal Cosets

This module formalizes **Round 5 (Pillar 1)** in `0-sorry` Lean 4 for arbitrary block length `n`:

1. **VT Syndrome Coset Partition of `{0, 1}^n`**:
   - `vt_cosets_disjoint`, `vt_cosets_disjoint_of_lt`, `vt_cosets_pairwiseDisjoint`, and
     `biUnion_vt_cosets_eq_univ` prove that `VT_0(n), ..., VT_n(n)` partition `{0, 1}^n` into
     `n + 1` pairwise-disjoint syndrome cosets.
   - `sum_card_vt_cosets_eq_two_pow` establishes `∑_{a = 0}^n |VT_a(n)| = 2^n`.

2. **Coset Partition Average Sandwich (`VT_0` Upper vs `vtMinCosetCard` Lower)**:
   - `two_pow_le_succ_mul_vt0_card` combines `sum_card_vt_cosets_eq_two_pow` with Cuculiere's
     DFT positivity theorem `VTCode_zero_is_max` to prove `2^n ≤ (n + 1) * |VT_0(n)|`.
   - `succ_mul_vt_min_le_two_pow` and `vt_coset_partition_sandwich` prove the complementary
     minimum-coset bound `(n + 1) * vtMinCosetCard n ≤ 2^n ≤ (n + 1) * |VT_0(n)|`.

3. **Kleinian `D_2` (`flip`, `rev`, `flipRev`) Syndrome Laws & Odd-`n` Twin Optimal Cosets**:
   - `moment_flip_add`: `moment (flip x) + moment x = n * (n + 1) / 2` (`max_vt_checksum n`).
   - `moment_revVec_add`: `moment (revVec x) + moment x = (n + 1) * hammingWt x`.
   - `flipCode_vtCode`, `vtCodeFlipEquiv`, `revCode_vtCode`, and `vtCodeRevEquiv` prove that
     `B.Vector.flip` and `revVec` map `VT_a(n)` bijectively onto complementary VT cosets
     `VT_{vtFlipSyndrome n a}(n)` and `VT_{vtRevSyndrome n a}(n)`.
   - For every **odd `n = 2k + 1`**, `max_vt_checksum (2k + 1) ≡ k + 1 (mod 2k + 2)`, so
     `B.Vector.flip` maps `VT_0(2k + 1)` bijectively onto the disjoint coset `VT_{k + 1}(2k + 1)`,
     yielding `vt_odd_twin_coset_card_eq` (`|VT_{k+1}(2k+1)| = |VT_0(2k+1)|`) and
     `twin_optimal_vt_cosets_odd` (a second disjoint perfect exact-cover code attaining
     `|VT_0(2k+1)|` for every odd block length!).
   - For every **even `n = 2k`**, `max_vt_checksum (2k) ≡ 0 (mod 2k + 1)`, so `VT_0(2k)` is
     invariant under the entire Kleinian four-group `D_2` (`vt0_even_d2_invariant`) and every
     coset `VT_a(2k)` is `flip ∘ rev`-invariant (`vtCode_even_flipRev_invariant`).
-/

open B List.Vector Finset BigOperators

section VTCosetPartition

private lemma card_univ_vector_B (n : Nat) :
    (Finset.univ : Finset (List.Vector B n)).card = 2 ^ n := by
  rw [Finset.card_univ]
  calc
    Fintype.card (List.Vector B n) = Fintype.card (Fin n → B) :=
      Fintype.card_congr (Equiv.vectorEquivFin B n)
    _ = Fintype.card B ^ Fintype.card (Fin n) := Fintype.card_fun
    _ = 2 ^ n := by rw [B.card_B, Fintype.card_fin]

/-- `Finset.VTCode n a` depends only on the residue `a % (n + 1)`. -/
theorem vtCode_mod_eq (n a : Nat) :
    Finset.VTCode n (a % (n + 1)) = Finset.VTCode n a := by
  ext x
  simp only [Finset.mem_VTCode, _root_.mem_VTCode, Nat.mod_mod]

/-- Two syndrome indices congruent modulo `n + 1` define the identical VT coset. -/
theorem vtCode_eq_of_mod_eq (n a b : Nat) (h : a % (n + 1) = b % (n + 1)) :
    Finset.VTCode n a = Finset.VTCode n b := by
  rw [← vtCode_mod_eq n a, ← vtCode_mod_eq n b, h]

/-- Every binary vector `x ∈ {0, 1}^n` belongs to its canonical syndrome coset
`VT_{moment x % (n + 1)}(n)`. -/
theorem mem_vtCode_own_syndrome {n : Nat} (x : List.Vector B n) :
    x ∈ Finset.VTCode n (moment x % (n + 1)) := by
  simp only [Finset.mem_VTCode, _root_.mem_VTCode, Nat.mod_mod]

/-- Distinct residues modulo `n + 1` produce pairwise-disjoint VT syndrome cosets. -/
theorem vt_cosets_disjoint {n a b : Nat} (hab : a % (n + 1) ≠ b % (n + 1)) :
    Disjoint (Finset.VTCode n a) (Finset.VTCode n b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [Finset.mem_VTCode, _root_.mem_VTCode] at hxa hxb
  exact hab (hxa.symm.trans hxb)

/-- Distinct syndrome indices `a ≠ b` in `{0, ..., n}` define disjoint VT cosets. -/
theorem vt_cosets_disjoint_of_lt {n a b : Nat}
    (ha : a < n + 1) (hb : b < n + 1) (hab : a ≠ b) :
    Disjoint (Finset.VTCode n a) (Finset.VTCode n b) := by
  apply vt_cosets_disjoint
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The `n + 1` canonical VT cosets `{VT_a(n) : a ∈ range (n + 1)}` are pairwise disjoint. -/
theorem vt_cosets_pairwiseDisjoint (n : Nat) :
    (↑(Finset.range (n + 1)) : Set Nat).PairwiseDisjoint (Finset.VTCode n) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  exact vt_cosets_disjoint_of_lt ha hb hab

/-- The disjoint union of `VT_0(n), ..., VT_n(n)` covers the entire hypercube `{0, 1}^n`. -/
theorem biUnion_vt_cosets_eq_univ (n : Nat) :
    (Finset.range (n + 1)).biUnion (Finset.VTCode n) =
      (Finset.univ : Finset (List.Vector B n)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
  exact ⟨moment x % (n + 1), Nat.mod_lt _ (Nat.succ_pos n), mem_vtCode_own_syndrome x⟩

/-- **Exact VT Coset Partition Identity (`∀ n : Nat`)**:
the cardinalities of the `n + 1` VT syndrome cosets sum to `2^n`. -/
theorem sum_card_vt_cosets_eq_two_pow (n : Nat) :
    (∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card) = 2 ^ n := by
  rw [← Finset.card_biUnion (vt_cosets_pairwiseDisjoint n),
    biUnion_vt_cosets_eq_univ n, card_univ_vector_B n]

end VTCosetPartition

section VTCosetPartitionBounds

/-- **All-`n` `VT_0` Coset Average Lower Bound**:
because `|VT_a(n)| ≤ |VT_0(n)|` for all `a` (`Cuculiere.VTCode_zero_is_max`) and the `n + 1`
cosets partition `{0, 1}^n`, `2^n ≤ (n + 1) * |VT_0(n)|`. -/
theorem two_pow_le_succ_mul_vt0_card (n : Nat) :
    2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card := by
  rw [← sum_card_vt_cosets_eq_two_pow n]
  calc
    (∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card)
      ≤ ∑ _a ∈ Finset.range (n + 1), (Finset.VTCode n 0).card :=
        Finset.sum_le_sum (fun a _ => VTCode_zero_is_max n a)
    _ = (n + 1) * (Finset.VTCode n 0).card := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Minimum cardinality across the `n + 1` Varshamov-Tenengolts syndrome cosets
`VT_0(n), ..., VT_n(n)`. -/
def vtMinCosetCard (n : Nat) : Nat :=
  ((Finset.range (n + 1)).image (fun a => (Finset.VTCode n a).card)).min'
    ⟨(Finset.VTCode n 0).card,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩

/-- Every VT syndrome coset `VT_a(n)` (`∀ a : Nat`) has cardinality at least `vtMinCosetCard n`. -/
theorem vtMinCosetCard_le (n a : Nat) :
    vtMinCosetCard n ≤ (Finset.VTCode n a).card := by
  unfold vtMinCosetCard
  apply Finset.min'_le
  rw [Finset.mem_image]
  refine ⟨a % (n + 1), Finset.mem_range.mpr (Nat.mod_lt a (Nat.succ_pos n)), ?_⟩
  rw [vtCode_mod_eq]

/-- There exists a canonical syndrome `a < n + 1` attaining `vtMinCosetCard n`. -/
theorem exists_vt_coset_eq_vtMinCosetCard (n : Nat) :
    ∃ a < n + 1, (Finset.VTCode n a).card = vtMinCosetCard n := by
  have h_mem := Finset.min'_mem
    ((Finset.range (n + 1)).image (fun a => (Finset.VTCode n a).card))
    ⟨(Finset.VTCode n 0).card,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩
  rw [Finset.mem_image] at h_mem
  rcases h_mem with ⟨a, ha, hcard⟩
  exact ⟨a, Finset.mem_range.mp ha, hcard⟩

/-- **All-`n` Minimum VT Coset Average Upper Bound**:
`(n + 1) * vtMinCosetCard n ≤ 2^n`. -/
theorem succ_mul_vt_min_le_two_pow (n : Nat) :
    (n + 1) * vtMinCosetCard n ≤ 2 ^ n := by
  rw [← sum_card_vt_cosets_eq_two_pow n]
  calc
    (n + 1) * vtMinCosetCard n
      = ∑ _a ∈ Finset.range (n + 1), vtMinCosetCard n := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card :=
          Finset.sum_le_sum (fun a _ => vtMinCosetCard_le n a)

/-- Any uniform lower bound `m ≤ |VT_a(n)|` across `a < n + 1` satisfies `(n + 1) * m ≤ 2^n`. -/
theorem succ_mul_le_two_pow_of_le_all_vt (n m : Nat)
    (hm : ∀ a < n + 1, m ≤ (Finset.VTCode n a).card) :
    (n + 1) * m ≤ 2 ^ n := by
  rcases exists_vt_coset_eq_vtMinCosetCard n with ⟨a, ha, hmin⟩
  have hle : m ≤ vtMinCosetCard n := by
    rw [← hmin]
    exact hm a ha
  exact Nat.le_trans (Nat.mul_le_mul_left (n + 1) hle) (succ_mul_vt_min_le_two_pow n)

/-- There exists a canonical VT coset `a < n + 1` with `(n + 1) * |VT_a(n)| ≤ 2^n`. -/
theorem exists_vt_coset_succ_mul_le_two_pow (n : Nat) :
    ∃ a < n + 1, (n + 1) * (Finset.VTCode n a).card ≤ 2 ^ n := by
  rcases exists_vt_coset_eq_vtMinCosetCard n with ⟨a, ha, hcard⟩
  refine ⟨a, ha, ?_⟩
  rw [hcard]
  exact succ_mul_vt_min_le_two_pow n

/-- **Two-Sided VT Coset Partition Average Sandwich (`∀ n : Nat`)**:
`(n + 1) * vtMinCosetCard n ≤ 2^n ≤ (n + 1) * |VT_0(n)|`. -/
theorem vt_coset_partition_sandwich (n : Nat) :
    (n + 1) * vtMinCosetCard n ≤ 2 ^ n ∧
      2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card :=
  ⟨succ_mul_vt_min_le_two_pow n, two_pow_le_succ_mul_vt0_card n⟩

end VTCosetPartitionBounds

section BitFlipAndReversalSyndromeLaws

private lemma list_num_Is_flip_add (xs : List B) :
    List.num_Is (B.List.flip xs) + List.num_Is xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs' ih =>
    cases b <;> simp only [B.List.flip, B.flip, List.num_Is, List.length_cons] <;> omega

private lemma list_moment_flip_add (xs : List B) :
    List.moment (B.List.flip xs) + List.moment xs = max_vt_checksum xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs' ih =>
    have h_wt := list_num_Is_flip_add xs'
    have h_max := max_vt_checksum_succ xs'.length
    cases b with
    | O =>
      change List.moment (B.I :: B.List.flip xs') + List.moment (B.O :: xs') =
        max_vt_checksum (xs'.length + 1)
      rw [List.moment_cons, List.moment_cons]
      simp only [List.num_Is]
      omega
    | I =>
      change List.moment (B.O :: B.List.flip xs') + List.moment (B.I :: xs') =
        max_vt_checksum (xs'.length + 1)
      rw [List.moment_cons, List.moment_cons]
      simp only [List.num_Is]
      omega

private lemma list_moment_reverse_add (xs : List B) :
    List.moment xs.reverse + List.moment xs = (xs.length + 1) * List.num_Is xs := by
  induction xs with
  | nil => rfl
  | cons b xs' ih =>
    cases b with
    | O =>
      simp only [List.reverse_cons, List.moment_append_O, List.moment_cons,
        List.num_Is, List.length_cons]
      calc
        List.moment xs'.reverse + (List.moment xs' + List.num_Is xs')
          = (List.moment xs'.reverse + List.moment xs') + List.num_Is xs' := by ring
        _ = (xs'.length + 1) * List.num_Is xs' + List.num_Is xs' := by rw [ih]
        _ = (xs'.length + 1 + 1) * List.num_Is xs' := by ring
    | I =>
      simp only [List.reverse_cons, List.moment_append_I, List.length_reverse,
        List.moment_cons, List.num_Is, List.length_cons]
      calc
        List.moment xs'.reverse + xs'.length + 1 +
            (List.moment xs' + (List.num_Is xs' + 1))
          = (List.moment xs'.reverse + List.moment xs') +
              xs'.length + List.num_Is xs' + 2 := by ring
        _ = (xs'.length + 1) * List.num_Is xs' +
              xs'.length + List.num_Is xs' + 2 := by rw [ih]
        _ = (xs'.length + 1 + 1) * (List.num_Is xs' + 1) := by ring

/-- **Bit-Flip Moment Complementation Law (`∀ n : Nat`)**:
`moment (flip x) + moment x = n * (n + 1) / 2` (`max_vt_checksum n`). -/
theorem moment_flip_add {n : Nat} (x : List.Vector B n) :
    moment (B.Vector.flip x) + moment x = max_vt_checksum n := by
  have h := list_moment_flip_add x.val
  rw [x.property] at h
  exact h

/-- **Coordinate-Reversal Moment Complementation Law (`∀ n : Nat`)**:
`moment (revVec x) + moment x = (n + 1) * hammingWt x`. -/
theorem moment_revVec_add {n : Nat} (x : List.Vector B n) :
    moment (revVec x) + moment x = (n + 1) * hammingWt x := by
  have h := list_moment_reverse_add x.val
  rw [x.property] at h
  exact h

private lemma mod_eq_of_lt_two_mul {m x : Nat} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have h_sub : x = x - m + m := by omega
    conv_lhs => rw [h_sub]
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma mod_eq_compMod_iff {m A B c a : Nat}
    (hm : 0 < m) (hsum : (A + B) % m = c % m) :
    A % m = (c % m + m - a % m) % m ↔ B % m = a % m := by
  set u := A % m
  set v := B % m
  set w := c % m
  set z := a % m
  have hu : u < m := Nat.mod_lt A hm
  have hv : v < m := Nat.mod_lt B hm
  have hw : w < m := Nat.mod_lt c hm
  have hz : z < m := Nat.mod_lt a hm
  have hAB_mod : (u + v) % m = w := by
    dsimp only [u, v, w]
    rwa [← Nat.add_mod]
  have h1 : (u + v) % m = if u + v < m then u + v else u + v - m :=
    mod_eq_of_lt_two_mul (by omega)
  have h2 : (w + m - z) % m = if w + m - z < m then w + m - z else w + m - z - m :=
    mod_eq_of_lt_two_mul (by omega)
  rw [h1] at hAB_mod
  rw [h2]
  split_ifs at hAB_mod ⊢ <;> omega

/-- Complementary VT syndrome index under bitwise complementation `B.Vector.flip`:
maps `a` to `(n(n+1)/2 - a) mod (n + 1)` in `{0, ..., n}`. -/
def vtFlipSyndrome (n a : Nat) : Nat :=
  (max_vt_checksum n % (n + 1) + (n + 1) - a % (n + 1)) % (n + 1)

theorem vtFlipSyndrome_lt (n a : Nat) : vtFlipSyndrome n a < n + 1 :=
  Nat.mod_lt _ (Nat.succ_pos n)

theorem vtFlipSyndrome_involutive (n a : Nat) :
    vtFlipSyndrome n (vtFlipSyndrome n a) = a % (n + 1) := by
  unfold vtFlipSyndrome
  set m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  set w := max_vt_checksum n % m
  set z := a % m
  have hw : w < m := Nat.mod_lt _ hm
  have hz : z < m := Nat.mod_lt _ hm
  have hs_lt : (w + m - z) % m < m := Nat.mod_lt _ hm
  rw [Nat.mod_eq_of_lt hs_lt]
  have h1 : (w + m - z) % m = if w + m - z < m then w + m - z else w + m - z - m :=
    mod_eq_of_lt_two_mul (by omega)
  rw [h1]
  split_ifs with hlt
  · have h2 := mod_eq_of_lt_two_mul (m := m) (x := w + m - (w + m - z)) (by omega)
    rw [h2]
    split_ifs <;> omega
  · have h2 := mod_eq_of_lt_two_mul (m := m) (x := w + m - (w + m - z - m)) (by omega)
    rw [h2]
    split_ifs <;> omega

/-- Membership characterization for the bit-flipped VT syndrome coset. -/
theorem mem_vtCode_vtFlipSyndrome_iff (n a : Nat) (x : List.Vector B n) :
    x ∈ Finset.VTCode n (vtFlipSyndrome n a) ↔
      B.Vector.flip x ∈ Finset.VTCode n a := by
  simp only [Finset.mem_VTCode, _root_.mem_VTCode,
    Nat.mod_eq_of_lt (vtFlipSyndrome_lt n a)]
  have hsum : (moment x + moment (B.Vector.flip x)) % (n + 1) =
      max_vt_checksum n % (n + 1) := by
    rw [Nat.add_comm, moment_flip_add]
  exact mod_eq_compMod_iff (Nat.succ_pos n) hsum

theorem flip_mem_vtCode_vtFlipSyndrome_iff (n a : Nat) (x : List.Vector B n) :
    B.Vector.flip x ∈ Finset.VTCode n (vtFlipSyndrome n a) ↔
      x ∈ Finset.VTCode n a := by
  rw [mem_vtCode_vtFlipSyndrome_iff, B.Vector.flip_flip]

/-- **Bit-Flip Coset Equivariance Law (`∀ n a : Nat`)**:
`B.Finset.flipCode` maps `VT_a(n)` onto the complementary coset
`VT_{vtFlipSyndrome n a}(n)`. -/
theorem flipCode_vtCode (n a : Nat) :
    B.Finset.flipCode (Finset.VTCode n a) =
      Finset.VTCode n (vtFlipSyndrome n a) := by
  ext x
  rw [← B.Finset.flipCode_mem, ← mem_vtCode_vtFlipSyndrome_iff]

theorem d2Code_flip_vtCode (n a : Nat) :
    d2Code .flip (Finset.VTCode n a) =
      Finset.VTCode n (vtFlipSyndrome n a) :=
  flipCode_vtCode n a

/-- Explicit involution bijection induced by `B.Vector.flip` between `VT_a(n)` and
`VT_{vtFlipSyndrome n a}(n)`. -/
def vtCodeFlipEquiv (n a : Nat) :
    {x // x ∈ Finset.VTCode n a} ≃
      {x // x ∈ Finset.VTCode n (vtFlipSyndrome n a)} where
  toFun x := ⟨B.Vector.flip x.1, (flip_mem_vtCode_vtFlipSyndrome_iff n a x.1).mpr x.2⟩
  invFun y := ⟨B.Vector.flip y.1, (mem_vtCode_vtFlipSyndrome_iff n a y.1).mp y.2⟩
  left_inv x := Subtype.ext (B.Vector.flip_flip x.1)
  right_inv y := Subtype.ext (B.Vector.flip_flip y.1)

/-- Bitwise complementation preserves cardinality across complementary VT cosets. -/
theorem card_vtCode_vtFlipSyndrome (n a : Nat) :
    (Finset.VTCode n (vtFlipSyndrome n a)).card = (Finset.VTCode n a).card := by
  rw [← flipCode_vtCode, B.Finset.card_flipCode]

/-- Complementary VT syndrome index under coordinate reversal `revVec`:
maps `a` to `(-a) mod (n + 1)` in `{0, ..., n}`. -/
def vtRevSyndrome (n a : Nat) : Nat :=
  (n + 1 - a % (n + 1)) % (n + 1)

theorem vtRevSyndrome_lt (n a : Nat) : vtRevSyndrome n a < n + 1 :=
  Nat.mod_lt _ (Nat.succ_pos n)

theorem vtRevSyndrome_involutive (n a : Nat) :
    vtRevSyndrome n (vtRevSyndrome n a) = a % (n + 1) := by
  unfold vtRevSyndrome
  set m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  set z := a % m
  have hz : z < m := Nat.mod_lt _ hm
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hsub_lt : m - z < m := by omega
    rw [Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt hsub_lt]
    have h_eq : m - (m - z) = z := by omega
    rw [h_eq, Nat.mod_eq_of_lt hz]

/-- Membership characterization for the reversed VT syndrome coset. -/
theorem mem_vtCode_vtRevSyndrome_iff (n a : Nat) (x : List.Vector B n) :
    x ∈ Finset.VTCode n (vtRevSyndrome n a) ↔
      revVec x ∈ Finset.VTCode n a := by
  simp only [Finset.mem_VTCode, _root_.mem_VTCode,
    Nat.mod_eq_of_lt (vtRevSyndrome_lt n a)]
  have hsum : (moment x + moment (revVec x)) % (n + 1) = 0 % (n + 1) := by
    rw [Nat.add_comm, moment_revVec_add, Nat.mul_mod_right, Nat.zero_mod]
  have hiff := mod_eq_compMod_iff (Nat.succ_pos n) (a := a) hsum
  simpa only [Nat.zero_mod, Nat.zero_add] using hiff

theorem revVec_mem_vtCode_vtRevSyndrome_iff (n a : Nat) (x : List.Vector B n) :
    revVec x ∈ Finset.VTCode n (vtRevSyndrome n a) ↔
      x ∈ Finset.VTCode n a := by
  rw [mem_vtCode_vtRevSyndrome_iff, revVec_revVec]

/-- **Reversal Coset Equivariance Law (`∀ n a : Nat`)**:
`revCode` maps `VT_a(n)` onto the negated-syndrome coset `VT_{vtRevSyndrome n a}(n)`. -/
theorem d2Code_rev_vtCode (n a : Nat) :
    d2Code .rev (Finset.VTCode n a) =
      Finset.VTCode n (vtRevSyndrome n a) := by
  ext x
  rw [mem_d2Code, d2Act, ← mem_vtCode_vtRevSyndrome_iff]

theorem revCode_vtCode (n a : Nat) :
    revCode (Finset.VTCode n a) =
      Finset.VTCode n (vtRevSyndrome n a) :=
  d2Code_rev_vtCode n a

/-- `VT_0(n)` is strictly invariant under coordinate reversal for all block lengths `n`. -/
theorem revCode_vtCode_zero (n : Nat) :
    revCode (Finset.VTCode n 0) = Finset.VTCode n 0 := by
  rw [revCode_vtCode]
  have h0 : vtRevSyndrome n 0 = 0 := by
    simp [vtRevSyndrome]
  rw [h0]

/-- Explicit involution bijection induced by `revVec` between `VT_a(n)` and
`VT_{vtRevSyndrome n a}(n)`. -/
def vtCodeRevEquiv (n a : Nat) :
    {x // x ∈ Finset.VTCode n a} ≃
      {x // x ∈ Finset.VTCode n (vtRevSyndrome n a)} where
  toFun x := ⟨revVec x.1, (revVec_mem_vtCode_vtRevSyndrome_iff n a x.1).mpr x.2⟩
  invFun y := ⟨revVec y.1, (mem_vtCode_vtRevSyndrome_iff n a y.1).mp y.2⟩
  left_inv x := Subtype.ext (revVec_revVec x.1)
  right_inv y := Subtype.ext (revVec_revVec y.1)

/-- Coordinate reversal preserves cardinality across negated-syndrome VT cosets. -/
theorem card_vtCode_vtRevSyndrome (n a : Nat) :
    (Finset.VTCode n (vtRevSyndrome n a)).card = (Finset.VTCode n a).card := by
  rw [← revCode_vtCode, revCode_card_eq]

/-- Palindromic symmetry of VT coset cardinalities: `|VT_{n + 1 - a}(n)| = |VT_a(n)|`
for all `a ≤ n + 1`. -/
theorem card_vtCode_sub_symm {n a : Nat} (ha : a ≤ n + 1) :
    (Finset.VTCode n (n + 1 - a)).card = (Finset.VTCode n a).card := by
  rw [← card_vtCode_vtRevSyndrome n a]
  congr 1
  apply vtCode_eq_of_mod_eq
  unfold vtRevSyndrome
  by_cases hlt : a < n + 1
  · rw [Nat.mod_eq_of_lt hlt, Nat.mod_mod]
  · have heq : a = n + 1 := by omega
    subst heq
    simp

end BitFlipAndReversalSyndromeLaws

section OddTwinOptimalAndEvenKleinianCosets

private lemma max_vt_checksum_odd (k : Nat) :
    max_vt_checksum (2 * k + 1) = (2 * k + 1) * (k + 1) := by
  unfold max_vt_checksum
  have h_mul : (2 * k + 1) * (2 * k + 1 + 1) = (2 * k + 1) * (k + 1) * 2 := by ring
  rw [h_mul]
  exact Nat.mul_div_cancel _ (by decide)

private lemma max_vt_checksum_odd_mod (k : Nat) :
    max_vt_checksum (2 * k + 1) % (2 * k + 2) = k + 1 := by
  rw [max_vt_checksum_odd]
  have h_decomp : (2 * k + 1) * (k + 1) = (k + 1) + (2 * k + 2) * k := by ring
  rw [h_decomp, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- At odd block length `n = 2k + 1`, bit-flip shifts syndrome `0` to the antipodal half-period
syndrome `k + 1`. -/
theorem vtFlipSyndrome_odd_zero (k : Nat) :
    vtFlipSyndrome (2 * k + 1) 0 = k + 1 := by
  unfold vtFlipSyndrome
  have h_succ : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  rw [h_succ, max_vt_checksum_odd_mod, Nat.zero_mod, Nat.sub_zero,
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- At odd block length `n = 2k + 1`, bit-flip shifts syndrome `k + 1` back to syndrome `0`. -/
theorem vtFlipSyndrome_odd_half (k : Nat) :
    vtFlipSyndrome (2 * k + 1) (k + 1) = 0 := by
  unfold vtFlipSyndrome
  have h_succ : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  rw [h_succ, max_vt_checksum_odd_mod,
    Nat.mod_eq_of_lt (show k + 1 < 2 * k + 2 by omega)]
  have h_sub : k + 1 + (2 * k + 2) - (k + 1) = 2 * k + 2 := by omega
  rw [h_sub, Nat.mod_self]

/-- For every odd `n = 2k + 1`, bitwise complementation maps `VT_0(2k + 1)` onto
`VT_{k + 1}(2k + 1)`. -/
theorem flipCode_vtCode_odd_zero (k : Nat) :
    B.Finset.flipCode (Finset.VTCode (2 * k + 1) 0) =
      Finset.VTCode (2 * k + 1) (k + 1) := by
  rw [flipCode_vtCode, vtFlipSyndrome_odd_zero]

/-- For every odd `n = 2k + 1`, the twin optimal coset `VT_{k + 1}(2k + 1)` is also
invariant under coordinate reversal. -/
theorem revCode_vtCode_odd_half (k : Nat) :
    revCode (Finset.VTCode (2 * k + 1) (k + 1)) =
      Finset.VTCode (2 * k + 1) (k + 1) := by
  rw [revCode_vtCode]
  have h_half : vtRevSyndrome (2 * k + 1) (k + 1) = k + 1 := by
    unfold vtRevSyndrome
    have h_succ : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [h_succ, Nat.mod_eq_of_lt (show k + 1 < 2 * k + 2 by omega)]
    have h_sub : 2 * k + 2 - (k + 1) = k + 1 := by omega
    rw [h_sub]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h_half]

/-- For every odd `n = 2k + 1`, `VT_0(2k + 1)` and `VT_{k + 1}(2k + 1)` are disjoint subsets
of `{0, 1}^{2k + 1}`. -/
theorem vt_odd_twin_cosets_disjoint (k : Nat) :
    Disjoint (Finset.VTCode (2 * k + 1) 0)
      (Finset.VTCode (2 * k + 1) (k + 1)) := by
  apply vt_cosets_disjoint_of_lt <;> omega

/-- **Odd-`n` Twin Optimal VT Coset Theorem (`∀ k : Nat`)**:
`|VT_{k + 1}(2k + 1)| = |VT_0(2k + 1)|`. -/
theorem vt_odd_twin_coset_card_eq (k : Nat) :
    (Finset.VTCode (2 * k + 1) (k + 1)).card =
      (Finset.VTCode (2 * k + 1) 0).card := by
  rw [← vtFlipSyndrome_odd_zero k, card_vtCode_vtFlipSyndrome]

/-- **Crown Odd-`n` Twin Exact-Cover Theorem (`∀ k : Nat`)**:
at every odd block length `n = 2k + 1`, `VT_{k + 1}(2k + 1) = flipCode (VT_0(2k + 1))` is a
second disjoint perfect single-deletion-correcting exact-cover code attaining the maximum VT
cardinality `|VT_0(2k + 1)|`. -/
theorem twin_optimal_vt_cosets_odd (k : Nat) :
    is_PerfectCodeCandidate (Finset.VTCode (2 * k + 1) 0) ∧
    is_PerfectCodeCandidate (Finset.VTCode (2 * k + 1) (k + 1)) ∧
    Disjoint (Finset.VTCode (2 * k + 1) 0)
      (Finset.VTCode (2 * k + 1) (k + 1)) ∧
    B.Finset.flipCode (Finset.VTCode (2 * k + 1) 0) =
      Finset.VTCode (2 * k + 1) (k + 1) ∧
    (Finset.VTCode (2 * k + 1) (k + 1)).card =
      (Finset.VTCode (2 * k + 1) 0).card ∧
    ∀ a : Nat, (Finset.VTCode (2 * k + 1) a).card ≤
      (Finset.VTCode (2 * k + 1) (k + 1)).card := by
  have hpos : 0 < 2 * k + 1 := by omega
  refine ⟨vtCode_is_PerfectCodeCandidate 0 hpos,
    vtCode_is_PerfectCodeCandidate (k + 1) hpos,
    vt_odd_twin_cosets_disjoint k,
    flipCode_vtCode_odd_zero k,
    vt_odd_twin_coset_card_eq k,
    fun a => ?_⟩
  rw [vt_odd_twin_coset_card_eq k]
  exact VTCode_zero_is_max (2 * k + 1) a

private lemma max_vt_checksum_even (k : Nat) :
    max_vt_checksum (2 * k) = (2 * k + 1) * k := by
  unfold max_vt_checksum
  have h_mul : 2 * k * (2 * k + 1) = (2 * k + 1) * k * 2 := by ring
  rw [h_mul]
  exact Nat.mul_div_cancel _ (by decide)

private lemma max_vt_checksum_even_mod (k : Nat) :
    max_vt_checksum (2 * k) % (2 * k + 1) = 0 := by
  rw [max_vt_checksum_even, Nat.mul_mod_right]

/-- At even block length `n = 2k`, `vtFlipSyndrome` and `vtRevSyndrome` coincide identically. -/
theorem vtFlipSyndrome_even_eq_rev (k a : Nat) :
    vtFlipSyndrome (2 * k) a = vtRevSyndrome (2 * k) a := by
  unfold vtFlipSyndrome vtRevSyndrome
  rw [max_vt_checksum_even_mod, Nat.zero_add]

/-- **Even-`n` Full Kleinian `D_2` Stabilization of `VT_0(2k)` (`∀ k : Nat`)**:
at every even block length `n = 2k`, `VT_0(2k)` is stabilized by all 4 elements of
`D_2 = {id, flip, rev, flipRev}`. -/
theorem vt0_even_d2_invariant (k : Nat) (g : D2Elem) :
    d2Code g (Finset.VTCode (2 * k) 0) = Finset.VTCode (2 * k) 0 := by
  have h_flip : d2Code .flip (Finset.VTCode (2 * k) 0) = Finset.VTCode (2 * k) 0 := by
    rw [d2Code_flip_vtCode, vtFlipSyndrome_even_eq_rev]
    simp only [vtRevSyndrome, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  have h_rev : d2Code .rev (Finset.VTCode (2 * k) 0) = Finset.VTCode (2 * k) 0 :=
    revCode_vtCode_zero (2 * k)
  cases g with
  | id => exact d2Code_id _
  | flip => exact h_flip
  | rev => exact h_rev
  | flipRev =>
    rw [show D2Elem.flipRev = D2Elem.flip.mul D2Elem.rev from rfl,
      d2Code_mul, h_rev, h_flip]

/-- **Even-`n` Universal `flip ∘ rev` Stabilization (`∀ k a : Nat`)**:
at every even block length `n = 2k`, every VT coset `VT_a(2k)` is invariant under
`d2Code .flipRev`. -/
theorem vtCode_even_flipRev_invariant (k a : Nat) :
    d2Code .flipRev (Finset.VTCode (2 * k) a) = Finset.VTCode (2 * k) a := by
  rw [show D2Elem.flipRev = D2Elem.flip.mul D2Elem.rev from rfl,
    d2Code_mul, d2Code_rev_vtCode, d2Code_flip_vtCode,
    vtFlipSyndrome_even_eq_rev, vtRevSyndrome_involutive, vtCode_mod_eq]

end OddTwinOptimalAndEvenKleinianCosets
