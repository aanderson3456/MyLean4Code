/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Progressive

/-!
# Walsh–Ising Spin-Deficit Conservation & Cotangent Telescoping

This module formalizes Pillar 1's Walsh–Ising conservation law on the Sloane deletion hypergraph
and the rational cotangent-telescoping identity connecting nearest-neighbor Boolean Walsh
correlations to `VTlean.Cuculiere.poly_P`:

1. `shadowDeficit`, `wordSpinExcess`, `codeIsingSpin`.
2. `run_sum_add_shadowDeficit_eq`: `∑_{x ∈ C} |dS(x)| + shadowDeficit C = 2^(n - 1)`.
3. `perfect_iff_shadowDeficit_eq_zero`: `is_PerfectCodeCandidate C ↔ shadowDeficit C = 0`.
4. `walsh_ising_deficit_identity`:
   `(n + 1) * |C| + 2 * shadowDeficit C = 2^n + codeIsingSpin C` for `0 < n`.
5. `card_le_vt0_iff_ising_envelope` & `card_le_vt0_iff_ising_strict_slack`:
   exact equivalence between `|C| ≤ |VT_0(n)|` and the Ising-deficit envelope (with `+(n + 1)`
   lattice quantization slack), plus `C_2`-replacement invariance and rational cotangent
   telescoping on odd-order roots of unity.

Note: Imports `VTlean.Progressive` (rather than `VTlean.Dream`) so `VTlean/Dream.lean` can
directly `import VTlean.WalshIsingConservation` without circular imports while sharing
`VTlean.Progressive.is_PerfectCodeCandidate`.
-/

open B List.Vector Finset BigOperators

variable {n : Nat}

/-- Uncovered shadow deficit `2^(n - 1) - |⋃_{x ∈ C} dS(x)|` in `{0, 1}^(n - 1)`. -/
def shadowDeficit (C : Finset (List.Vector B n)) : Nat :=
  2 ^ (n - 1) - (C.biUnion dS).card

/-- Nearest-neighbor Boolean Walsh / Ising spin alignment excess `(n + 1) - 2 * |dS(x)|`. -/
def wordSpinExcess (x : List.Vector B n) : Int :=
  (n + 1 : Int) - 2 * ((dS x).card : Int)

/-- Total adjacent-pair Walsh / ferromagnetic Ising alignment `Φ_adj(C)` of a code `C`. -/
def codeIsingSpin (C : Finset (List.Vector B n)) : Int :=
  ∑ x ∈ C, wordSpinExcess x

private lemma card_vector_B_eq_pow (m : Nat) : Fintype.card (List.Vector B m) = 2 ^ m := by
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin m]

lemma card_univ_vector_sub_one (n : Nat) :
    (Finset.univ : Finset (List.Vector B (n - 1))).card = 2 ^ (n - 1) := by
  rw [Finset.card_univ, card_vector_B_eq_pow (n - 1)]

lemma card_biUnion_dS_le (C : Finset (List.Vector B n)) :
    (C.biUnion dS).card ≤ 2 ^ (n - 1) := by
  have h_sub : C.biUnion dS ⊆ (Finset.univ : Finset (List.Vector B (n - 1))) :=
    Finset.subset_univ _
  have h_le := Finset.card_le_card h_sub
  rw [card_univ_vector_sub_one n] at h_le
  exact h_le

lemma card_biUnion_dS_eq_run_sum (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    (C.biUnion dS).card = ∑ x ∈ C, (dS x).card := by
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS := by
    intro x hx y hy hne
    exact hC x hx y hy hne
  exact Finset.card_biUnion h_disj

/-- Sphere-packing conservation: covered run-sum plus `shadowDeficit C` equals `2^(n - 1)`. -/
theorem run_sum_add_shadowDeficit_eq (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    (∑ x ∈ C, (dS x).card) + shadowDeficit C = 2 ^ (n - 1) := by
  unfold shadowDeficit
  rw [← card_biUnion_dS_eq_run_sum C hC]
  exact Nat.add_sub_of_le (card_biUnion_dS_le C)

/-- An SDECC is perfect if and only if its shadow deficit vanishes. -/
theorem perfect_iff_shadowDeficit_eq_zero (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    is_PerfectCodeCandidate C ↔ shadowDeficit C = 0 := by
  constructor
  · rintro ⟨_, h_univ⟩
    unfold shadowDeficit
    rw [h_univ, card_univ_vector_sub_one n, Nat.sub_self]
  · intro h_def
    refine ⟨hC, ?_⟩
    unfold shadowDeficit at h_def
    have h_le : (C.biUnion dS).card ≤ 2 ^ (n - 1) := card_biUnion_dS_le C
    have h_card_eq : (C.biUnion dS).card = (Finset.univ : Finset (List.Vector B (n - 1))).card := by
      rw [card_univ_vector_sub_one n]
      omega
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)

lemma codeIsingSpin_eq_linear (C : Finset (List.Vector B n)) :
    codeIsingSpin C =
      (n + 1 : Int) * (C.card : Int) - 2 * (∑ x ∈ C, ((dS x).card : Int)) := by
  unfold codeIsingSpin wordSpinExcess
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **Walsh–Ising Deficit Identity**: for `0 < n` and any single-deletion-correcting code `C`,
`(n + 1) * |C| + 2 * shadowDeficit C = 2^n + codeIsingSpin C`. -/
theorem walsh_ising_deficit_identity (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    ((n + 1 : Int) * (C.card : Int)) + 2 * (shadowDeficit C : Int) =
      (2 ^ n : Int) + codeIsingSpin C := by
  have h_run_nat := run_sum_add_shadowDeficit_eq C hC
  have h_run_int :
      (∑ x ∈ C, ((dS x).card : Int)) + (shadowDeficit C : Int) =
        ((2 ^ (n - 1) : Nat) : Int) := by
    exact_mod_cast h_run_nat
  have h_pow_nat : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simp [Nat.pow_succ, Nat.mul_comm]
  have h_pow_int : (2 ^ n : Int) = 2 * ((2 ^ (n - 1) : Nat) : Int) := by
    exact_mod_cast h_pow_nat
  rw [codeIsingSpin_eq_linear C]
  linarith

private lemma mod_add_sub_self_mod {A m : Nat} (_hm : 0 < m) : (A + m - A % m) % m = 0 := by
  have h_div : A = m * (A / m) + A % m := (Nat.div_add_mod A m).symm
  nth_rewrite 1 [h_div]
  have h_rw : m * (A / m) + A % m + m - A % m = m * (A / m) + m := by omega
  have h_mul : m * (A / m) + m = m * (A / m + 1) := by ring
  rw [h_rw, h_mul]
  exact Nat.mul_mod_right m _

private lemma sub_mod_add_moment_aux {A a m : Nat} (hm : 0 < m) :
    (A + (a + (m - A % m) % m)) % m = a % m := by
  have h1 : (a + (m - A % m) % m) % m = (a + (m - A % m)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (A + (a + (m - A % m) % m)) % m = (A + (a + (m - A % m))) % m := by
    rw [Nat.add_mod, h1, ← Nat.add_mod]
  rw [h2]
  have h_lt : A % m < m := Nat.mod_lt A hm
  have h3 : A + (a + (m - A % m)) = a + (A + m - A % m) := by omega
  rw [h3, Nat.add_mod, mod_add_sub_self_mod hm, Nat.add_zero, Nat.mod_mod]

private lemma sub_mod_add_moment_mod (m a : Nat) (hm : 0 < m) (X : List B) :
    (List.moment X + List.sub_mod m a X) % m = a % m := by
  unfold List.sub_mod
  by_cases hlt : List.moment X < a
  · rw [if_pos hlt, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  · rw [if_neg hlt]
    have h_sub : List.moment X = List.moment X - a + a := by omega
    nth_rewrite 1 [h_sub]
    rw [Nat.add_assoc]
    exact sub_mod_add_moment_aux hm

private lemma sub_mod_lt_modulus (m a : Nat) (X : List B) (hm : 0 < m) :
    List.sub_mod m a X < m := by
  unfold List.sub_mod
  split_ifs <;> exact Nat.mod_lt _ hm

private lemma max_num_RIs_le_len (X : List B) (i : Nat) :
    List.max_num_RIs X i ≤ List.length X := by
  induction X generalizing i with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold List.max_num_RIs
    cases x <;> (split <;> (have h := ih i; simp; omega))

private lemma min_num_LOs_le_len (X : List B) (i : Nat) :
    List.min_num_LOs X i ≤ List.length X := by
  induction X generalizing i with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases x <;> cases i with
    | zero => exact Nat.zero_le _
    | succ k =>
      unfold List.min_num_LOs
      first | (have h := ih k; simp; omega) | (have h := ih (k + 1); simp; omega)

private lemma decoding_alg_mem_dS (n a : Nat) (y : List.Vector B (n - 1)) (hn : 0 < n) :
    y ∈ dS (decoding_alg n a y) := by
  unfold decoding_alg
  rw [mem_dS]
  have h_len : List.length y.val = n - 1 := y.property
  have hnlen : ¬ (List.length y.val = n) := by omega
  by_cases hle : List.sub_mod (n + 1) a y.val ≤ List.num_Is y.val
  · refine ⟨List.max_num_RIs y.val (List.sub_mod (n + 1) a y.val), ?_, ?_⟩
    · have h_bound := max_num_RIs_le_len y.val (List.sub_mod (n + 1) a y.val)
      omega
    · apply Subtype.ext
      change y.val = List.sDel (List.decoding_alg n a y.val) _
      unfold List.decoding_alg
      rw [if_neg hnlen, if_pos hle]
      exact (List.sDel_sIns_id _ _ _).symm
  · refine ⟨List.min_num_LOs y.val (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1), ?_, ?_⟩
    · have h_bound :=
        min_num_LOs_le_len y.val (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1)
      omega
    · apply Subtype.ext
      change y.val = List.sDel (List.decoding_alg n a y.val) _
      unfold List.decoding_alg
      rw [if_neg hnlen, if_neg hle]
      exact (List.sDel_sIns_id _ _ _).symm

private lemma moment_decoding_alg_mod (n a : Nat) (y : List.Vector B (n - 1)) (hn : 0 < n) :
    moment (decoding_alg n a y) % (n + 1) = a % (n + 1) := by
  unfold decoding_alg moment
  change List.moment (List.decoding_alg n a y.val) % (n + 1) = a % (n + 1)
  unfold List.decoding_alg
  have h_len : List.length y.val = n - 1 := y.property
  have hnlen : ¬ (List.length y.val = n) := by omega
  rw [if_neg hnlen]
  by_cases hle : List.sub_mod (n + 1) a y.val ≤ List.num_Is y.val
  · rw [if_pos hle, List.moment_sIns_zero, List.num_RIs_max_num_RIs y.val _ hle]
    exact sub_mod_add_moment_mod (n + 1) a (by omega) y.val
  · rw [if_neg hle, List.moment_sIns_one]
    have h_sub_lt := sub_mod_lt_modulus (n + 1) a y.val (by omega)
    have h_os_add := List.num_Os_add_num_Is y.val
    have h_bound :
        List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1 ≤ List.num_Os y.val := by omega
    rw [List.num_LOs_min_num_LOs y.val _ h_bound]
    have h_eq :
        List.moment y.val + (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1) +
          List.num_Is y.val + 1 =
        List.moment y.val + List.sub_mod (n + 1) a y.val := by omega
    rw [h_eq]
    exact sub_mod_add_moment_mod (n + 1) a (by omega) y.val

private lemma vtCode_biUnion_dS_eq_univ (a : Nat) (hn : 0 < n) :
    (Finset.VTCode n a).biUnion dS = (Finset.univ : Finset (List.Vector B (n - 1))) := by
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  intro y _
  rw [Finset.mem_biUnion]
  refine ⟨decoding_alg n a y, ?_, decoding_alg_mem_dS n a y hn⟩
  rw [Finset.mem_VTCode]
  exact moment_decoding_alg_mod n a y hn

private lemma sum_A_mat_col_eq (m : Nat) (y : List.Vector B m) :
    (∑ x : List.Vector B (m + 1), A_mat (m + 1) (m + 1) x y) = m + 2 := by
  induction m with
  | zero =>
    revert y
    decide
  | succ k ih =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    let y' : List.Vector B k := (vectorAppendEquiv.symm y).1
    let by_ : B := (vectorAppendEquiv.symm y).2
    have hy_eq : appendBit_sub_add hk y' by_ = y := by
      have h_app : vectorAppendEquiv (y', by_) = y :=
        vectorAppendEquiv.apply_symm_apply y
      apply Subtype.ext
      exact congrArg Subtype.val h_app
    rw [← hy_eq]
    rw [sum_appendBit]
    have h_step (bx : B) :
        (∑ x' : List.Vector B (k + 1),
          A_mat (k + 2) (k + 2) (appendBit x' bx) (appendBit_sub_add hk y' by_)) =
        if bx = by_ then k + 2 else 1 := by
      have h_rw : ∀ x' : List.Vector B (k + 1),
          A_mat (k + 2) (k + 2) (appendBit x' bx) (appendBit_sub_add hk y' by_) =
            (if bx = by_ then A_mat (k + 1) (k + 1) x' y' else 0) +
            (if x' = appendBit_sub_add hk y' by_ ∧ bx ≠ by_ then 1 else 0) := by
        intro x'
        rw [A_mat_n_plus_1_eq, A_mat_n_appendBit_eq hk x' bx y' by_,
          B_mat_n_plus_1_appendBit_eq hk x' bx y' by_]
      rw [Finset.sum_congr rfl (fun x' _ => h_rw x'), Finset.sum_add_distrib]
      by_cases hbx : bx = by_
      · simp [hbx, ih y']
      · simp [hbx]
    rw [h_step B.O, h_step B.I]
    cases by_ <;> first | rfl | (dsimp; omega)

private lemma card_parents_eq_succ (m : Nat) (y : List.Vector B m) :
    (Finset.univ.filter (fun x : List.Vector B (m + 1) => y ∈ dS x)).card = m + 2 := by
  have h_sum := sum_A_mat_col_eq m y
  have h_eq : (∑ x : List.Vector B (m + 1), A_mat (m + 1) (m + 1) x y) =
      (Finset.univ.filter (fun x : List.Vector B (m + 1) => y ∈ dS x)).card := by
    have h_each : ∀ x : List.Vector B (m + 1),
        A_mat (m + 1) (m + 1) x y = if y ∈ dS x then 1 else 0 := by
      intro x
      rfl
    rw [Finset.sum_congr rfl (fun x _ => h_each x)]
    simp [Finset.sum_boole]
  omega

lemma is_OptimalCodeCandidate_of_is_DelCode (C : Finset (List.Vector B n))
    (hC : is_DelCode C) : is_OptimalCodeCandidate C := by
  intro x hx y hy hne
  rw [Finset.disjoint_iff_inter_eq_empty]
  exact hC x hx y hy hne

lemma is_DelCode_of_is_OptimalCodeCandidate (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) : is_DelCode C := by
  intro x hx y hy hne
  have hd := hC x hx y hy hne
  rwa [← Finset.disjoint_iff_inter_eq_empty]

lemma vtCode_is_OptimalCodeCandidate (n a : Nat) :
    is_OptimalCodeCandidate (Finset.VTCode n a) := by
  cases n with
  | zero =>
    intro x _ y _ hne
    exfalso
    apply hne
    rw [List.Vector.eq_nil x, List.Vector.eq_nil y]
  | succ m =>
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    let F : Nat → Finset (List.Vector B (m + 1)) :=
      fun b => (Finset.VTCode (m + 1) b).filter (fun x => y ∈ dS x)
    have h_part : Finset.univ.filter (fun x : List.Vector B (m + 1) => y ∈ dS x) =
        (Finset.range (m + 2)).biUnion F := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_VTCode, _root_.mem_VTCode]
      constructor
      · intro hyx
        refine ⟨moment x % (m + 2), Nat.mod_lt _ (by omega), ?_, hyx⟩
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
      · rintro ⟨_, _, _, hyx⟩
        exact hyx
    have h_disj_F : (Finset.range (m + 2) : Set Nat).PairwiseDisjoint F := by
      intro b₁ hb₁ b₂ hb₂ hneb
      rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxb₁ hxb₂
      simp only [F, Finset.mem_filter, Finset.mem_VTCode, _root_.mem_VTCode] at hxb₁ hxb₂
      rw [Nat.mod_eq_of_lt hb₁] at hxb₁
      rw [Nat.mod_eq_of_lt hb₂] at hxb₂
      omega
    have h_sum_card : ∑ b ∈ Finset.range (m + 2), (F b).card = m + 2 := by
      rw [← Finset.card_biUnion h_disj_F, ← h_part]
      exact card_parents_eq_succ m y
    have h_pos : ∀ b ∈ Finset.range (m + 2), 1 ≤ (F b).card := by
      intro b _
      have h_univ := vtCode_biUnion_dS_eq_univ (n := m + 1) b (Nat.succ_pos m)
      have hy_mem : y ∈ (Finset.VTCode (m + 1) b).biUnion dS := by
        rw [h_univ]
        exact Finset.mem_univ y
      rcases Finset.mem_biUnion.mp hy_mem with ⟨x, hx_vt, hy_dx⟩
      exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_vt, hy_dx⟩⟩
    let b₀ := a % (m + 2)
    have hb₀ : b₀ ∈ Finset.range (m + 2) :=
      Finset.mem_range.mpr (Nat.mod_lt a (by omega))
    have h_vt_eq : Finset.VTCode (m + 1) a = Finset.VTCode (m + 1) b₀ := by
      ext x
      simp only [b₀, Finset.mem_VTCode, _root_.mem_VTCode, Nat.mod_mod]
    have h_two : 2 ≤ (F b₀).card := by
      have h_lt1 : 1 < (F b₀).card := by
        rw [Finset.one_lt_card_iff]
        refine ⟨x₁, x₂, ?_, ?_, hne⟩
        · exact Finset.mem_filter.mpr ⟨h_vt_eq ▸ hx₁, hy₁⟩
        · exact Finset.mem_filter.mpr ⟨h_vt_eq ▸ hx₂, hy₂⟩
      omega
    have h_lt : (∑ b ∈ Finset.range (m + 2), 1) <
        ∑ b ∈ Finset.range (m + 2), (F b).card := by
      apply Finset.sum_lt_sum h_pos
      exact ⟨b₀, hb₀, h_two⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h_lt
    omega

lemma shadowDeficit_vtCode_eq_zero (a : Nat) (hn : 0 < n) :
    shadowDeficit (Finset.VTCode n a) = 0 := by
  apply (perfect_iff_shadowDeficit_eq_zero (Finset.VTCode n a)
    (vtCode_is_OptimalCodeCandidate n a)).mp
  exact ⟨vtCode_is_OptimalCodeCandidate n a, vtCode_biUnion_dS_eq_univ a hn⟩

lemma walsh_ising_vtCode_identity (a : Nat) (hn : 0 < n) :
    ((n + 1 : Int) * ((Finset.VTCode n a).card : Int)) =
      (2 ^ n : Int) + codeIsingSpin (Finset.VTCode n a) := by
  have h_id := walsh_ising_deficit_identity (Finset.VTCode n a) hn
    (vtCode_is_OptimalCodeCandidate n a)
  rw [shadowDeficit_vtCode_eq_zero a hn] at h_id
  simpa using h_id

/-- Exact equivalence between `|C| ≤ |VT_0(n)|` and the Walsh–Ising deficit envelope. -/
theorem card_le_vt0_iff_ising_envelope (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card ↔
      codeIsingSpin C - 2 * (shadowDeficit C : Int) ≤
        codeIsingSpin (Finset.VTCode n 0) := by
  have h_C := walsh_ising_deficit_identity C hn hC
  have h_vt0 := walsh_ising_vtCode_identity (n := n) 0 hn
  have h_diff :
      ((n + 1 : Int) * (C.card : Int)) - ((n + 1 : Int) * ((Finset.VTCode n 0).card : Int)) =
        (codeIsingSpin C - 2 * (shadowDeficit C : Int)) -
          codeIsingSpin (Finset.VTCode n 0) := by
    linarith
  constructor
  · intro h_le
    have h_int : (C.card : Int) ≤ ((Finset.VTCode n 0).card : Int) := by exact_mod_cast h_le
    have h_mul :
        (n + 1 : Int) * (C.card : Int) ≤ (n + 1 : Int) * ((Finset.VTCode n 0).card : Int) :=
      mul_le_mul_of_nonneg_left h_int (by omega)
    linarith
  · intro h_env
    have h_mul :
        (n + 1 : Int) * (C.card : Int) ≤ (n + 1 : Int) * ((Finset.VTCode n 0).card : Int) := by
      linarith
    have h_pos : (0 : Int) < (n + 1 : Int) := by omega
    have h_int : (C.card : Int) ≤ ((Finset.VTCode n 0).card : Int) :=
      le_of_mul_le_mul_left h_mul h_pos
    exact_mod_cast h_int

/-- Quantized `+(n + 1)` slack version of the Walsh–Ising optimality envelope. -/
theorem card_le_vt0_iff_ising_strict_slack (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card ↔
      codeIsingSpin C - 2 * (shadowDeficit C : Int) <
        codeIsingSpin (Finset.VTCode n 0) + (n + 1 : Int) := by
  have h_C := walsh_ising_deficit_identity C hn hC
  have h_vt0 := walsh_ising_vtCode_identity (n := n) 0 hn
  constructor
  · intro h_le
    have h_env := (card_le_vt0_iff_ising_envelope C hn hC).mp h_le
    linarith
  · intro h_lt
    have h_mul_lt :
        (n + 1 : Int) * (C.card : Int) <
          (n + 1 : Int) * (((Finset.VTCode n 0).card : Int) + 1) := by
      linarith
    have h_pos : (0 : Int) < (n + 1 : Int) := by omega
    have h_card_lt : (C.card : Int) < ((Finset.VTCode n 0).card : Int) + 1 :=
      lt_of_mul_lt_mul_left h_mul_lt (le_of_lt h_pos)
    omega

/-- `VT_0(n)` maximizes total Ising spin alignment among all VT cosets `VT_a(n)`. -/
theorem codeIsingSpin_vtCode_le_zero_coset (a : Nat) (hn : 0 < n) :
    codeIsingSpin (Finset.VTCode n a) ≤ codeIsingSpin (Finset.VTCode n 0) := by
  have h_max : ((Finset.VTCode n a).card : Int) ≤ ((Finset.VTCode n 0).card : Int) := by
    exact_mod_cast VTCode_zero_is_max n a
  have h_va := walsh_ising_vtCode_identity (n := n) a hn
  have h_v0 := walsh_ising_vtCode_identity (n := n) 0 hn
  have h_mul :
      (n + 1 : Int) * ((Finset.VTCode n a).card : Int) ≤
        (n + 1 : Int) * ((Finset.VTCode n 0).card : Int) :=
    mul_le_mul_of_nonneg_left h_max (by omega)
  linarith

/-- Any `C_2` shadow-shrinking replacement `dS x' ⊆ dS x` strictly conserves
`codeIsingSpin C - 2 * shadowDeficit C`. -/
theorem ising_net_charge_replaceCode_eq (C : Finset (List.Vector B n))
    (hn : 0 < n) (hC : is_OptimalCodeCandidate C)
    (x x' : List.Vector B n) (hx : x ∈ C) (hsub : dS x' ⊆ dS x) :
    codeIsingSpin (replaceCode C x x') - 2 * (shadowDeficit (replaceCode C x x') : Int) =
      codeIsingSpin C - 2 * (shadowDeficit C : Int) := by
  have h_del : is_DelCode C := is_DelCode_of_is_OptimalCodeCandidate C hC
  have h_rep_opt : is_OptimalCodeCandidate (replaceCode C x x') :=
    is_OptimalCodeCandidate_of_is_DelCode _ (DelCode_replaceCode C x x' h_del hx hsub)
  have h_card : (replaceCode C x x').card = C.card :=
    card_replaceCode C h_del x hx x' hsub
  have h1 := walsh_ising_deficit_identity (replaceCode C x x') hn h_rep_opt
  have h2 := walsh_ising_deficit_identity C hn hC
  rw [h_card] at h1
  linarith

/-- Algebraic step identity underlying twisted-Cuculiere cotangent telescoping over `ℂ`
(zero trigonometry required). -/
lemma cotangent_telescope_step (y : ℂ) (hy : 1 - y ≠ 0) (k : Nat)
    (hk0 : 1 + y ^ k ≠ 0) (hk1 : 1 + y ^ (k + 1) ≠ 0) :
    ((1 - y ^ k) * (1 - y ^ (k + 1))) / ((1 + y ^ k) * (1 + y ^ (k + 1))) =
      1 + (2 * (1 + y) / (1 - y)) *
        (y ^ (k + 1) / (1 + y ^ (k + 1)) - y ^ k / (1 + y ^ k)) := by
  field_simp [hy, hk0, hk1]
  ring

/-- **Twisted-Cuculiere Rational Cotangent-Telescoping Theorem**: for any non-trivial
`(n + 1)`-th root of unity `y` of odd order (`∀ k, 1 + y^k ≠ 0`), summing the adjacent
twisted-Cuculiere ratios over `k = 0..n` telescopes identically to `n + 1`. -/
theorem cotangent_telescope_sum (n : Nat) (y : ℂ) (hy1 : y ≠ 1)
    (hyn : y ^ (n + 1) = 1) (hodd : ∀ k, 1 + y ^ k ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
      ((1 - y ^ k) * (1 - y ^ (k + 1))) / ((1 + y ^ k) * (1 + y ^ (k + 1)))) =
        (n + 1 : ℂ) := by
  have hy_sub : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have h_congr :
      (∑ k ∈ Finset.range (n + 1),
        ((1 - y ^ k) * (1 - y ^ (k + 1))) / ((1 + y ^ k) * (1 + y ^ (k + 1)))) =
      ∑ k ∈ Finset.range (n + 1),
        (1 + (2 * (1 + y) / (1 - y)) *
          (y ^ (k + 1) / (1 + y ^ (k + 1)) - y ^ k / (1 + y ^ k))) := by
    apply Finset.sum_congr rfl
    intro k _
    exact cotangent_telescope_step y hy_sub k (hodd k) (hodd (k + 1))
  rw [h_congr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum]
  have h_tel := Finset.sum_range_sub (fun k => y ^ k / (1 + y ^ k)) (n + 1)
  rw [h_tel, hyn, pow_zero, sub_self, mul_zero, add_zero]
  push_cast
  rfl
