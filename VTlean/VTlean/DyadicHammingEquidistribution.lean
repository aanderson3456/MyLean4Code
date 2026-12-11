/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.VT0CosetExtremality

/-!
# Dyadic `2^k - 1` Hamming Equidistribution & Strict Non-Dyadic Syndrome Concentration

This module formalizes **Round 6 (Pillar 1)** in `0-sorry` Lean 4 for all block lengths `n`,
using a purely constructive middle-bit parity bijection (zero complex numbers or Euler totients):

1. **Middle-Bit Dyadic Parity Decomposition (`Z = X ++ [b] ++ Y`)**:
   - `list_moment_middle_bit` & `dyadic_middle_bit_parity_decomposition`: for `X.length = 2^k - 1`
     and `Y.length = 2^k - 1` (total length `2^(k + 1) - 1`),
     `List.moment (X ++ [b] ++ Y) = List.moment X + List.moment Y +`
     `2 ^ k * (List.num_Is [b] + List.num_Is Y)`.

2. **Constructive Length-Doubling Recurrence & Exact Dyadic VT Equidistribution**:
   - `vt_card_length_doubling_recurrence`: for every `m, a : Nat`,
     `|VT_a(2m + 1)| = ∑_{Y ∈ {0, 1}^m} |VT_{(a - moment Y) mod (m + 1)}(m)|`.
   - `dyadic_vt_equidistribution`: for all `k ≥ 1` and all `a : Nat`,
     `(Finset.VTCode (2 ^ k - 1) a).card = 2 ^ (2 ^ k - 1 - k)`
     (every VT syndrome coset at Hamming length `n = 2^k - 1` has identical size `2^n / (n + 1)`).

3. **All-`n` Equidistribution & Strict Syndrome Concentration `iff` Theorems**:
   - `vt0_equidistributed_iff_dyadic`:
     `(n + 1) * (Finset.VTCode n 0).card = 2 ^ n ↔ ∃ k : Nat, n + 1 = 2 ^ k`.
   - `vt0_strict_concentration_iff_not_dyadic`:
     `2 ^ n < (n + 1) * (Finset.VTCode n 0).card ↔ ∀ k : Nat, n + 1 ≠ 2 ^ k`.
   - `all_vt_cosets_equal_iff_dyadic` & `vtMinCosetCard_lt_vt0_iff_not_dyadic`:
     all `n + 1` VT cosets have equal size iff `n + 1` is a power of `2`; whenever `n + 1` is
     not a power of `2`, `VT_0(n)` strictly exceeds the average `2^n / (n + 1)` and strictly
     exceeds `vtMinCosetCard n`.

4. **Dyadic `VT_0` Optimality Dual Threshold (`dyadic_vt0_optimality_iff`)**:
   - For `1 ≤ k` and any `C : Finset (List.Vector B (2 ^ k - 1))`,
     `C.card ≤ (Finset.VTCode (2 ^ k - 1) 0).card ↔ 2 ^ k * C.card < 2 ^ (2 ^ k - 1) + 2 ^ k`.
-/

open B List.Vector Finset BigOperators

section MiddleBitParityDecomposition

private lemma list_moment_sub_one_add (Y : List B) (d : Nat) :
    List.moment_sub Y (1 + d) = List.moment Y + d * List.num_Is Y := by
  induction d with
  | zero =>
    simp [List.moment]
  | succ d' ih =>
    have h_shift : 1 + (d' + 1) = (1 + d') + 1 := by omega
    rw [h_shift, List.moment_sub_succ, ih]
    ring

private lemma list_moment_sub_singleton (b : B) (m : Nat) :
    List.moment_sub [b] m = m * List.num_Is [b] := by
  cases b <;> simp [List.moment_sub, List.num_Is]

/-- **General Middle-Bit Moment Decomposition (`∀ X Y : List B, ∀ b : B`)**:
inserting a pivot bit `b` at 1-based position `X.length + 1` between `X` and `Y` shifts
`Y` by `(X.length + 1) * List.num_Is Y` and contributes `(X.length + 1) * List.num_Is [b]`. -/
theorem list_moment_middle_bit (X Y : List B) (b : B) :
    List.moment (X ++ [b] ++ Y) =
      List.moment X + List.moment Y +
        (X.length + 1) * (List.num_Is [b] + List.num_Is Y) := by
  unfold List.moment
  rw [List.moment_sub_append (X ++ [b]) Y 1,
    List.moment_sub_append X [b] 1,
    List.length_append, List.length_singleton,
    list_moment_sub_singleton b (1 + X.length),
    list_moment_sub_one_add Y (X.length + 1)]
  change List.moment X + (1 + X.length) * List.num_Is [b] +
      (List.moment Y + (X.length + 1) * List.num_Is Y) =
    List.moment X + List.moment Y +
      (X.length + 1) * (List.num_Is [b] + List.num_Is Y)
  ring

/-- **Dyadic Middle-Bit Moment Identity (`X.length = 2^k - 1`)**:
`List.moment (X ++ [b] ++ Y) = List.moment X + List.moment Y +`
`2 ^ k * (List.num_Is [b] + List.num_Is Y)`. -/
theorem dyadic_middle_bit_moment {k : Nat} {X : List B}
    (hX : X.length = 2 ^ k - 1) (Y : List B) (b : B) :
    List.moment (X ++ [b] ++ Y) =
      List.moment X + List.moment Y +
        2 ^ k * (List.num_Is [b] + List.num_Is Y) := by
  rw [list_moment_middle_bit, hX]
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h_succ : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  rw [h_succ]

/-- **Middle-Bit Dyadic Parity Decomposition (`X.length = 2^k - 1`, `Y.length = 2^k - 1`)**:
concatenating `Z = X ++ [b] ++ Y` produces length `2^(k + 1) - 1` and decomposes the raw VT
moment into `moment X + moment Y + 2^k * (num_Is [b] + num_Is Y)`. -/
theorem dyadic_middle_bit_parity_decomposition {k : Nat} {X Y : List B} (b : B)
    (hX : X.length = 2 ^ k - 1) (hY : Y.length = 2 ^ k - 1) :
    (X ++ [b] ++ Y).length = 2 ^ (k + 1) - 1 ∧
      List.moment (X ++ [b] ++ Y) =
        List.moment X + List.moment Y +
          2 ^ k * (List.num_Is [b] + List.num_Is Y) := by
  refine ⟨?_, dyadic_middle_bit_moment hX Y b⟩
  simp only [List.length_append, List.length_singleton, hX, hY]
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

end MiddleBitParityDecomposition

section ConstructiveDoublingBijection

private lemma card_univ_vec (n : Nat) :
    (Finset.univ : Finset (List.Vector B n)).card = 2 ^ n := by
  rw [Finset.card_univ]
  calc
    Fintype.card (List.Vector B n) = Fintype.card (Fin n → B) :=
      Fintype.card_congr (Equiv.vectorEquivFin B n)
    _ = Fintype.card B ^ Fintype.card (Fin n) := Fintype.card_fun
    _ = 2 ^ n := by rw [B.card_B, Fintype.card_fin]

private lemma take_length_append (xs ys : List B) {m : Nat} (hm : xs.length = m) :
    (xs ++ ys).take m = xs := by
  subst hm
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.cons_append, List.length_cons, List.take_succ_cons, ih]

private lemma drop_length_append (xs ys : List B) {m : Nat} (hm : xs.length = m) :
    (xs ++ ys).drop m = ys := by
  subst hm
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.cons_append, List.length_cons, List.drop_succ_cons, ih]

/-- Concatenates `X : Vector B m`, pivot bit `b : B`, and `Y : Vector B m` into a vector of
length `2 * m + 1`. -/
def dyadicJoinMid {m : Nat} (X : List.Vector B m) (b : B) (Y : List.Vector B m) :
    List.Vector B (2 * m + 1) :=
  ⟨X.val ++ [b] ++ Y.val, by
    simp only [List.length_append, List.length_singleton, X.property, Y.property]
    omega⟩

/-- Left `m`-bit half of `Z : Vector B (2 * m + 1)`. -/
def dyadicLeftHalf {m : Nat} (Z : List.Vector B (2 * m + 1)) : List.Vector B m :=
  ⟨Z.val.take m, by
    rw [List.length_take, Z.property]
    omega⟩

/-- Middle pivot bit (at 0-based index `m`) of `Z : Vector B (2 * m + 1)`. -/
def dyadicMidBit {m : Nat} (Z : List.Vector B (2 * m + 1)) : B :=
  (Z.val.drop m).headD B.O

/-- Right `m`-bit half of `Z : Vector B (2 * m + 1)`. -/
def dyadicRightHalf {m : Nat} (Z : List.Vector B (2 * m + 1)) : List.Vector B m :=
  ⟨(Z.val.drop m).tail, by
    rw [List.length_tail, List.length_drop, Z.property]
    omega⟩

@[simp]
lemma dyadicLeftHalf_joinMid {m : Nat}
    (X : List.Vector B m) (b : B) (Y : List.Vector B m) :
    dyadicLeftHalf (dyadicJoinMid X b Y) = X := by
  apply Subtype.ext
  change ((X.val ++ [b]) ++ Y.val).take m = X.val
  rw [List.append_assoc]
  exact take_length_append X.val ([b] ++ Y.val) X.property

@[simp]
lemma dyadicMidBit_joinMid {m : Nat}
    (X : List.Vector B m) (b : B) (Y : List.Vector B m) :
    dyadicMidBit (dyadicJoinMid X b Y) = b := by
  unfold dyadicMidBit dyadicJoinMid
  dsimp only
  rw [List.append_assoc, drop_length_append X.val ([b] ++ Y.val) X.property]
  rfl

@[simp]
lemma dyadicRightHalf_joinMid {m : Nat}
    (X : List.Vector B m) (b : B) (Y : List.Vector B m) :
    dyadicRightHalf (dyadicJoinMid X b Y) = Y := by
  apply Subtype.ext
  change (((X.val ++ [b]) ++ Y.val).drop m).tail = Y.val
  rw [List.append_assoc, drop_length_append X.val ([b] ++ Y.val) X.property]
  rfl

@[simp]
lemma dyadicJoinMid_parts {m : Nat} (Z : List.Vector B (2 * m + 1)) :
    dyadicJoinMid (dyadicLeftHalf Z) (dyadicMidBit Z) (dyadicRightHalf Z) = Z := by
  apply Subtype.ext
  unfold dyadicJoinMid dyadicLeftHalf dyadicMidBit dyadicRightHalf
  dsimp only
  have hlen : (Z.val.drop m).length = m + 1 := by
    rw [List.length_drop, Z.property]
    omega
  cases hr : Z.val.drop m with
  | nil =>
    rw [hr] at hlen
    simp at hlen
  | cons b ys =>
    rw [List.append_assoc]
    change Z.val.take m ++ (b :: ys) = Z.val
    rw [← hr]
    exact List.take_append_drop m Z.val

lemma moment_dyadicJoinMid {m : Nat}
    (X : List.Vector B m) (b : B) (Y : List.Vector B m) :
    moment (dyadicJoinMid X b Y) =
      moment X + moment Y + (m + 1) * (List.num_Is [b] + hammingWt Y) := by
  unfold moment dyadicJoinMid hammingWt
  change List.moment (X.val ++ [b] ++ Y.val) =
    List.moment X.val + List.moment Y.val +
      (m + 1) * (List.num_Is [b] + List.num_Is Y.val)
  rw [list_moment_middle_bit, X.property]

private lemma mod_two_mul_decomp {d : Nat} (hd : 0 < d) (N : Nat) :
    N % (2 * d) = d * ((N / d) % 2) + N % d := by
  have hN : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hQ : 2 * ((N / d) / 2) + (N / d) % 2 = N / d := Nat.div_add_mod (N / d) 2
  have h_eq : N = (d * ((N / d) % 2) + N % d) + (2 * d) * ((N / d) / 2) := by
    calc
      N = d * (N / d) + N % d := hN.symm
      _ = d * (2 * ((N / d) / 2) + (N / d) % 2) + N % d := by nth_rewrite 1 [← hQ]; rfl
      _ = (d * ((N / d) % 2) + N % d) + (2 * d) * ((N / d) / 2) := by ring
  have h_rem : N % d < d := Nat.mod_lt N hd
  have h_par : (N / d) % 2 < 2 := Nat.mod_lt (N / d) (by decide)
  have h_lt : d * ((N / d) % 2) + N % d < 2 * d := by
    have h_cases : (N / d) % 2 = 0 ∨ (N / d) % 2 = 1 := by omega
    rcases h_cases with h0 | h1
    · rw [h0]
      omega
    · rw [h1]
      omega
  conv_lhs => rw [h_eq]
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt h_lt

private lemma mod_two_mul_eq_iff {d : Nat} (hd : 0 < d) (M a : Nat) :
    M % (2 * d) = a % (2 * d) ↔
      M % d = a % d ∧ (M / d) % 2 = (a / d) % 2 := by
  rw [mod_two_mul_decomp hd M, mod_two_mul_decomp hd a]
  have hMr : M % d < d := Nat.mod_lt M hd
  have har : a % d < d := Nat.mod_lt a hd
  have hMp : (M / d) % 2 = 0 ∨ (M / d) % 2 = 1 := by
    have := Nat.mod_lt (M / d) (by decide : 0 < 2)
    omega
  have hap : (a / d) % 2 = 0 ∨ (a / d) % 2 = 1 := by
    have := Nat.mod_lt (a / d) (by decide : 0 < 2)
    omega
  rcases hMp with hp0 | hp1 <;> rcases hap with hq0 | hq1
  · rw [hp0, hq0]
    simp
  · rw [hp0, hq1]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, reduceCtorEq, and_false, iff_false]
    omega
  · rw [hp1, hq0]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, reduceCtorEq, and_false, iff_false]
    omega
  · rw [hp1, hq1]
    simp only [Nat.mul_one, and_true]
    omega

private lemma mod_eq_of_lt_two_mul_local {m x : Nat} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have h_sub : x = x - m + m := by omega
    conv_lhs => rw [h_sub]
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Target residue `(a - moment Y) mod (m + 1)` required for the left half `X ∈ VTCode m _`
so that `moment X + moment Y ≡ a (mod m + 1)`. -/
def dyadicShiftedSyndrome {m : Nat} (a : Nat) (Y : List.Vector B m) : Nat :=
  (a % (m + 1) + (m + 1) - moment Y % (m + 1)) % (m + 1)

private lemma add_moment_mod_eq_iff_mem_shifted {m : Nat}
    (a : Nat) (X Y : List.Vector B m) :
    (moment X + moment Y) % (m + 1) = a % (m + 1) ↔
      X ∈ Finset.VTCode m (dyadicShiftedSyndrome a Y) := by
  simp only [Finset.mem_VTCode, _root_.mem_VTCode]
  unfold dyadicShiftedSyndrome
  have hm : 0 < m + 1 := Nat.succ_pos m
  have hs_lt : (a % (m + 1) + (m + 1) - moment Y % (m + 1)) % (m + 1) < m + 1 :=
    Nat.mod_lt _ hm
  rw [Nat.mod_eq_of_lt hs_lt]
  set u := moment X % (m + 1)
  set v := moment Y % (m + 1)
  set w := a % (m + 1)
  have hu : u < m + 1 := Nat.mod_lt _ hm
  have hv : v < m + 1 := Nat.mod_lt _ hm
  have hw : w < m + 1 := Nat.mod_lt _ hm
  rw [Nat.add_mod]
  change (u + v) % (m + 1) = w ↔ u = (w + (m + 1) - v) % (m + 1)
  have h1 : (u + v) % (m + 1) = if u + v < m + 1 then u + v else u + v - (m + 1) :=
    mod_eq_of_lt_two_mul_local (by omega)
  have h2 : (w + (m + 1) - v) % (m + 1) =
      if w + (m + 1) - v < m + 1 then w + (m + 1) - v else w + (m + 1) - v - (m + 1) :=
    mod_eq_of_lt_two_mul_local (by omega)
  rw [h1, h2]
  split_ifs <;> omega

/-- Unique middle bit `b ∈ {O, I}` adjusting the `(m + 1)`-quotient parity of
`dyadicJoinMid X b Y` to match `(a / (m + 1)) % 2`. -/
def dyadicTargetMidBit {m : Nat} (a : Nat) (X Y : List.Vector B m) : B :=
  if ((moment X + moment Y) / (m + 1) + hammingWt Y) % 2 = (a / (m + 1)) % 2 then
    B.O
  else
    B.I

private lemma parity_eq_iff_eq_dyadicTargetMidBit {m : Nat}
    (a : Nat) (X Y : List.Vector B m) (b : B) :
    ((moment X + moment Y) / (m + 1) + (List.num_Is [b] + hammingWt Y)) % 2 =
        (a / (m + 1)) % 2 ↔
      b = dyadicTargetMidBit a X Y := by
  unfold dyadicTargetMidBit
  set q := (moment X + moment Y) / (m + 1) + hammingWt Y
  set pa := (a / (m + 1)) % 2
  have hpa : pa < 2 := Nat.mod_lt _ (by decide)
  have hq : q % 2 < 2 := Nat.mod_lt _ (by decide)
  cases b with
  | O =>
    have h_lhs : ((moment X + moment Y) / (m + 1) + (List.num_Is [B.O] + hammingWt Y)) = q := by
      simp [q, List.num_Is]
    rw [h_lhs]
    split_ifs with h_eq
    · simp [h_eq]
    · simp [h_eq]
  | I =>
    have h_lhs : ((moment X + moment Y) / (m + 1) + (List.num_Is [B.I] + hammingWt Y)) =
        q + 1 := by
      dsimp only [q, List.num_Is]
      ring
    rw [h_lhs]
    have h_step : (q + 1) % 2 = (q % 2 + 1) % 2 := by
      rw [Nat.add_mod]
    rw [h_step]
    split_ifs with h_eq
    · constructor
      · intro h_abs
        omega
      · intro h_abs
        cases h_abs
    · simp only [iff_true]
      omega

/-- Exact characterization of `dyadicJoinMid X b Y ∈ VTCode (2 * m + 1) a` in terms of
`X ∈ VTCode m (dyadicShiftedSyndrome a Y)` and `b = dyadicTargetMidBit a X Y`. -/
theorem dyadicJoinMid_mem_vtCode_iff {m : Nat}
    (a : Nat) (X Y : List.Vector B m) (b : B) :
    dyadicJoinMid X b Y ∈ Finset.VTCode (2 * m + 1) a ↔
      X ∈ Finset.VTCode m (dyadicShiftedSyndrome a Y) ∧
        b = dyadicTargetMidBit a X Y := by
  rw [Finset.mem_VTCode, _root_.mem_VTCode]
  have h_mod : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [h_mod, moment_dyadicJoinMid]
  have hd : 0 < m + 1 := Nat.succ_pos m
  rw [mod_two_mul_eq_iff hd]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd]
  rw [add_moment_mod_eq_iff_mem_shifted, parity_eq_iff_eq_dyadicTargetMidBit]

/-- **Universal VT Length-Doubling Cardinality Recurrence (`∀ m a : Nat`)**:
`|VT_a(2m + 1)| = ∑_{Y ∈ {0, 1}^m} |VT_{(a - moment Y) mod (m + 1)}(m)|`. -/
theorem vt_card_length_doubling_recurrence (m a : Nat) :
    (Finset.VTCode (2 * m + 1) a).card =
      ∑ Y : List.Vector B m, (Finset.VTCode m (dyadicShiftedSyndrome a Y)).card := by
  let S : Finset (Σ _Y : List.Vector B m, List.Vector B m) :=
    (Finset.univ : Finset (List.Vector B m)).sigma
      (fun Y => Finset.VTCode m (dyadicShiftedSyndrome a Y))
  let f : (Σ _Y : List.Vector B m, List.Vector B m) → List.Vector B (2 * m + 1) :=
    fun p => dyadicJoinMid p.2 (dyadicTargetMidBit a p.2 p.1) p.1
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h_eq
    rcases p₁ with ⟨Y₁, X₁⟩
    rcases p₂ with ⟨Y₂, X₂⟩
    have hY : Y₁ = Y₂ := by
      have := congrArg dyadicRightHalf h_eq
      simpa only [f, dyadicRightHalf_joinMid] using this
    subst hY
    have hX : X₁ = X₂ := by
      have := congrArg dyadicLeftHalf h_eq
      simpa only [f, dyadicLeftHalf_joinMid] using this
    subst hX
    rfl
  have h_img : S.image f = Finset.VTCode (2 * m + 1) a := by
    ext Z
    simp only [S, f, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨Y, X⟩, hX, rfl⟩
      exact (dyadicJoinMid_mem_vtCode_iff a X Y (dyadicTargetMidBit a X Y)).mpr ⟨hX, rfl⟩
    · intro hZ
      have hZ' : dyadicJoinMid (dyadicLeftHalf Z) (dyadicMidBit Z) (dyadicRightHalf Z) ∈
          Finset.VTCode (2 * m + 1) a := by
        rwa [dyadicJoinMid_parts Z]
      rcases (dyadicJoinMid_mem_vtCode_iff a
        (dyadicLeftHalf Z) (dyadicRightHalf Z) (dyadicMidBit Z)).mp hZ' with ⟨hX, hb⟩
      refine ⟨⟨dyadicRightHalf Z, dyadicLeftHalf Z⟩, hX, ?_⟩
      dsimp only
      rw [← hb, dyadicJoinMid_parts Z]
  rw [← h_img, Finset.card_image_of_injective S hf_inj, Finset.card_sigma]

private lemma card_vtCode_zero_len (a : Nat) :
    (Finset.VTCode 0 a).card = 1 := by
  have h_eq : Finset.VTCode 0 a = (Finset.univ : Finset (List.Vector B 0)) := by
    ext x
    simp only [Finset.mem_VTCode, _root_.mem_VTCode, Finset.mem_univ,
      Nat.zero_add, Nat.mod_one]
  rw [h_eq, card_univ_vec 0]
  rfl

private lemma lt_two_pow_of_nat (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k' ih =>
    rw [Nat.pow_succ]
    omega

/-- **Constructive Dyadic VT Equidistribution (`∀ k ≥ 1, ∀ a : Nat`)**:
at every Hamming block length `n = 2^k - 1`, every VT syndrome coset `VT_a(2^k - 1)` has
identical cardinality `2 ^ (2 ^ k - 1 - k) = 2^n / (n + 1)` (proved purely by constructive
middle-bit parity induction, with zero complex numbers or Euler totients). -/
theorem dyadic_vt_equidistribution (k : Nat) (hk : 1 ≤ k) (a : Nat) :
    (Finset.VTCode (2 ^ k - 1) a).card = 2 ^ (2 ^ k - 1 - k) := by
  induction k, hk using Nat.le_induction generalizing a with
  | base =>
    change (Finset.VTCode (2 * 0 + 1) a).card = 1
    rw [vt_card_length_doubling_recurrence 0 a]
    have h_congr : (∑ Y : List.Vector B 0,
        (Finset.VTCode 0 (dyadicShiftedSyndrome a Y)).card) =
        ∑ _Y : List.Vector B 0, 1 :=
      Finset.sum_congr rfl (fun Y _ => card_vtCode_zero_len (dyadicShiftedSyndrome a Y))
    rw [h_congr, Finset.sum_const, card_univ_vec 0]
    rfl
  | succ k' hk' ih =>
    have h2k_pos : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
    have h_len : 2 * (2 ^ k' - 1) + 1 = 2 ^ (k' + 1) - 1 := by
      rw [Nat.pow_succ]
      omega
    have h_card_len :
        (Finset.VTCode (2 ^ (k' + 1) - 1) a).card =
          (Finset.VTCode (2 * (2 ^ k' - 1) + 1) a).card :=
      congrArg (fun n => (Finset.VTCode n a).card) h_len.symm
    rw [h_card_len, vt_card_length_doubling_recurrence (2 ^ k' - 1) a]
    have h_congr : (∑ Y : List.Vector B (2 ^ k' - 1),
        (Finset.VTCode (2 ^ k' - 1) (dyadicShiftedSyndrome a Y)).card) =
        ∑ _Y : List.Vector B (2 ^ k' - 1), 2 ^ (2 ^ k' - 1 - k') :=
      Finset.sum_congr rfl (fun Y _ => ih (dyadicShiftedSyndrome a Y))
    rw [h_congr, Finset.sum_const, card_univ_vec (2 ^ k' - 1), smul_eq_mul, ← Nat.pow_add]
    congr 1
    have hk_lt : k' < 2 ^ k' := lt_two_pow_of_nat k'
    rw [Nat.pow_succ]
    omega

/-- Multiplicative form of dyadic VT equidistribution (`∀ k : Nat`, including `k = 0`):
`2^k * |VT_a(2^k - 1)| = 2^(2^k - 1)`. -/
theorem dyadic_two_pow_mul_vt_card (k a : Nat) :
    2 ^ k * (Finset.VTCode (2 ^ k - 1) a).card = 2 ^ (2 ^ k - 1) := by
  cases k with
  | zero =>
    simp [card_vtCode_zero_len]
  | succ m =>
    have hm : 1 ≤ m + 1 := by omega
    rw [dyadic_vt_equidistribution (m + 1) hm a, ← Nat.pow_add]
    congr 1
    have hlt : m + 1 < 2 ^ (m + 1) := lt_two_pow_of_nat (m + 1)
    omega

end ConstructiveDoublingBijection

section EquidistributionAndStrictConcentrationIff

private lemma dvd_two_pow_imp_exists_pow :
    ∀ {n d : Nat}, d ∣ 2 ^ n → ∃ k : Nat, d = 2 ^ k := by
  intro n
  induction n with
  | zero =>
    intro d hd
    rcases hd with ⟨q, hq⟩
    cases d with
    | zero => simp at hq
    | succ d' =>
      cases d' with
      | zero => exact ⟨0, rfl⟩
      | succ d'' =>
        cases q with
        | zero => simp at hq
        | succ q' =>
          simp only [Nat.succ_mul] at hq
          omega
  | succ n' ih =>
    intro d hd
    rcases hd with ⟨q, hq⟩
    rw [Nat.pow_succ] at hq
    by_cases hd_even : d % 2 = 0
    · have hd_eq : d = 2 * (d / 2) := by omega
      have h_mul : 2 ^ n' * 2 = 2 * ((d / 2) * q) := by
        calc
          2 ^ n' * 2 = d * q := hq
          _ = (2 * (d / 2)) * q := by rw [← hd_eq]
          _ = 2 * ((d / 2) * q) := by ring
      have h_half : 2 ^ n' = (d / 2) * q := by omega
      rcases ih ⟨q, h_half⟩ with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Nat.pow_succ, ← hk]
      omega
    · have hd_odd : d = 2 * (d / 2) + 1 := by omega
      have hq_even : q % 2 = 0 := by
        by_contra hq_odd_ne
        have hq_odd : q = 2 * (q / 2) + 1 := by omega
        have h_prod : 2 ^ n' * 2 =
            2 * (2 * (d / 2) * (q / 2) + d / 2 + q / 2) + 1 := by
          calc
            2 ^ n' * 2 = d * q := hq
            _ = (2 * (d / 2) + 1) * (2 * (q / 2) + 1) := by rw [← hd_odd, ← hq_odd]
            _ = 2 * (2 * (d / 2) * (q / 2) + d / 2 + q / 2) + 1 := by ring
        omega
      have hq_eq : q = 2 * (q / 2) := by omega
      have h_mul : 2 ^ n' * 2 = 2 * (d * (q / 2)) := by
        calc
          2 ^ n' * 2 = d * q := hq
          _ = d * (2 * (q / 2)) := by rw [← hq_eq]
          _ = 2 * (d * (q / 2)) := by ring
      have h_half : 2 ^ n' = d * (q / 2) := by omega
      exact ih ⟨q / 2, h_half⟩

/-- **All-`n` `VT_0` Equidistribution `iff` Theorem**:
`(n + 1) * |VT_0(n)| = 2^n` holds if and only if `n + 1` is a power of `2`
(`n = 2^k - 1`, the dyadic Hamming lengths `n = 0, 1, 3, 7, 15, 31, ...`). -/
theorem vt0_equidistributed_iff_dyadic (n : Nat) :
    (n + 1) * (Finset.VTCode n 0).card = 2 ^ n ↔
      ∃ k : Nat, n + 1 = 2 ^ k := by
  constructor
  · intro h_eq
    exact dvd_two_pow_imp_exists_pow ⟨(Finset.VTCode n 0).card, h_eq.symm⟩
  · rintro ⟨k, hk⟩
    have hn : n = 2 ^ k - 1 := by omega
    rw [hk, hn]
    exact dyadic_two_pow_mul_vt_card k 0

/-- **All-`n` Strict `VT_0` Syndrome Concentration `iff` Theorem**:
`VT_0(n)` strictly exceeds the uniform coset average `2^n / (n + 1)`
(`2^n < (n + 1) * |VT_0(n)|`) if and only if `n + 1` is NOT a power of `2`. -/
theorem vt0_strict_concentration_iff_not_dyadic (n : Nat) :
    2 ^ n < (n + 1) * (Finset.VTCode n 0).card ↔
      ∀ k : Nat, n + 1 ≠ 2 ^ k := by
  have h_le : 2 ^ n ≤ (n + 1) * (Finset.VTCode n 0).card :=
    two_pow_le_succ_mul_vt0_card n
  have h_eq_iff := vt0_equidistributed_iff_dyadic n
  constructor
  · intro h_lt k hk
    have h_eq : (n + 1) * (Finset.VTCode n 0).card = 2 ^ n :=
      h_eq_iff.mpr ⟨k, hk⟩
    omega
  · intro h_not
    have h_ne : (n + 1) * (Finset.VTCode n 0).card ≠ 2 ^ n := by
      intro h_eq
      rcases h_eq_iff.mp h_eq with ⟨k, hk⟩
      exact h_not k hk
    omega

/-- All `n + 1` VT syndrome cosets have identical cardinality if and only if `n + 1 = 2^k`. -/
theorem all_vt_cosets_equal_iff_dyadic (n : Nat) :
    (∀ a : Nat, (Finset.VTCode n a).card = (Finset.VTCode n 0).card) ↔
      ∃ k : Nat, n + 1 = 2 ^ k := by
  rw [← vt0_equidistributed_iff_dyadic n]
  constructor
  · intro h_all
    rw [← sum_card_vt_cosets_eq_two_pow n]
    have h_congr : (∑ a ∈ Finset.range (n + 1), (Finset.VTCode n a).card) =
        ∑ _a ∈ Finset.range (n + 1), (Finset.VTCode n 0).card :=
      Finset.sum_congr rfl (fun a _ => h_all a)
    rw [h_congr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro h_eq a
    by_contra h_ne
    let r := a % (n + 1)
    have hr_mem : r ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.mod_lt a (Nat.succ_pos n))
    have hr_le : (Finset.VTCode n r).card ≤ (Finset.VTCode n 0).card :=
      VTCode_zero_is_max n r
    have hr_ne : (Finset.VTCode n r).card ≠ (Finset.VTCode n 0).card := by
      dsimp only [r]
      rwa [vtCode_mod_eq]
    have hr_lt : (Finset.VTCode n r).card < (Finset.VTCode n 0).card := by omega
    have h_sum_split := Finset.add_sum_erase (Finset.range (n + 1))
      (fun b => (Finset.VTCode n b).card) hr_mem
    have h_const_split := Finset.add_sum_erase (Finset.range (n + 1))
      (fun _ => (Finset.VTCode n 0).card) hr_mem
    dsimp only at h_sum_split h_const_split
    have h_rest_le :
        (∑ b ∈ (Finset.range (n + 1)).erase r, (Finset.VTCode n b).card) ≤
          ∑ _b ∈ (Finset.range (n + 1)).erase r, (Finset.VTCode n 0).card :=
      Finset.sum_le_sum (fun b _ => VTCode_zero_is_max n b)
    rw [sum_card_vt_cosets_eq_two_pow n] at h_sum_split
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h_const_split h_rest_le
    omega

/-- `vtMinCosetCard n < |VT_0(n)|` holds if and only if `n + 1` is NOT a power of `2`. -/
theorem vtMinCosetCard_lt_vt0_iff_not_dyadic (n : Nat) :
    vtMinCosetCard n < (Finset.VTCode n 0).card ↔
      ∀ k : Nat, n + 1 ≠ 2 ^ k := by
  have h_min_le : vtMinCosetCard n ≤ (Finset.VTCode n 0).card :=
    vtMinCosetCard_le n 0
  have h_all_iff := all_vt_cosets_equal_iff_dyadic n
  constructor
  · intro h_lt k hk
    have h_all := h_all_iff.mpr ⟨k, hk⟩
    rcases exists_vt_coset_eq_vtMinCosetCard n with ⟨a, _, ha_min⟩
    have ha_eq := h_all a
    omega
  · intro h_not
    by_contra h_not_lt
    have h_min_eq : vtMinCosetCard n = (Finset.VTCode n 0).card := by omega
    have h_all : ∀ a : Nat, (Finset.VTCode n a).card = (Finset.VTCode n 0).card := by
      intro a
      have h1 := vtMinCosetCard_le n a
      have h2 := VTCode_zero_is_max n a
      omega
    rcases h_all_iff.mp h_all with ⟨k, hk⟩
    exact h_not k hk

end EquidistributionAndStrictConcentrationIff

section DyadicOptimalityThreshold

/-- **Dyadic `VT_0` Optimality Dual Threshold (`∀ k ≥ 1`)**:
at block length `n = 2^k - 1`, `C.card ≤ |VT_0(2^k - 1)|` is equivalent to the scaled
integer inequality `2^k * C.card < 2^(2^k - 1) + 2^k`. -/
theorem dyadic_vt0_optimality_iff {k : Nat} (hk : 1 ≤ k)
    (C : Finset (List.Vector B (2 ^ k - 1))) :
    C.card ≤ (Finset.VTCode (2 ^ k - 1) 0).card ↔
      2 ^ k * C.card < 2 ^ (2 ^ k - 1) + 2 ^ k := by
  have h_prod : 2 ^ k * (Finset.VTCode (2 ^ k - 1) 0).card = 2 ^ (2 ^ k - 1) := by
    rw [dyadic_vt_equidistribution k hk 0, ← Nat.pow_add]
    congr 1
    have hlt : k < 2 ^ k := lt_two_pow_of_nat k
    omega
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h_lt_iff : C.card ≤ (Finset.VTCode (2 ^ k - 1) 0).card ↔
      C.card < (Finset.VTCode (2 ^ k - 1) 0).card + 1 := by omega
  rw [h_lt_iff, ← Nat.mul_lt_mul_left h2k_pos, Nat.mul_add, Nat.mul_one, h_prod]

end DyadicOptimalityThreshold
