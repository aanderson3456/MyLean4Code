/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Networkx

open B List.Vector Finset BigOperators

/-!
# Exact Prefix Shadow Closure & Albert No's Prefix Moment Bounds (`Pillar 5`)

For any block length `n` and integer prefix index `k`, define:
- `momentPrefixWords n M`: all length-`n` binary words `x` with `moment x ≤ M`,
- `vt0PrefixWords n k`: all `VT_0(n)` codewords `v` with `moment v ≤ (n + 1) * k`.

We prove with zero `sorry` that for every `0 < n` and every `k : Nat`, the deletion
shadow footprint of `momentPrefixWords n ((n + 1) * k)` is closed under single
deletions and coincides identically with the deletion shadow footprint of
`vt0PrefixWords n k`:
`(vt0PrefixWords n k).biUnion dS = momentPrefixWords (n - 1) ((n + 1) * k)`
and
`(momentPrefixWords n ((n + 1) * k)).biUnion dS = momentPrefixWords (n - 1) ((n + 1) * k)`.

From this closure we deduce `prefix_run_volume_domination`, `albert_no_k0_bound`,
and Albert No's Theorem 1 (`albert_no_k1_bound`, `k = 1` for all `n : Nat`) via
pairwise disjoint single-insertion balls `IS x`.
-/

/-- All binary vectors of length `n` whose VT moment is at most `M`. -/
def momentPrefixWords (n M : Nat) : Finset (List.Vector B n) :=
  (Finset.univ : Finset (List.Vector B n)).filter (fun x => moment x ≤ M)

/-- All `VT_0(n)` codewords of length `n` whose VT moment is at most `(n + 1) * k`. -/
def vt0PrefixWords (n k : Nat) : Finset (List.Vector B n) :=
  (Finset.VTCode n 0).filter (fun x => moment x ≤ (n + 1) * k)

@[simp]
lemma mem_momentPrefixWords {n M : Nat} {x : List.Vector B n} :
    x ∈ momentPrefixWords n M ↔ moment x ≤ M := by
  simp [momentPrefixWords]

@[simp]
lemma mem_vt0PrefixWords {n k : Nat} {x : List.Vector B n} :
    x ∈ vt0PrefixWords n k ↔ x ∈ Finset.VTCode n 0 ∧ moment x ≤ (n + 1) * k := by
  simp [vt0PrefixWords]

/-- Deleting any coordinate cannot increase the 1-indexed VT moment. -/
theorem moment_sDel_le {n : Nat} (x : List.Vector B n) (i : Nat) :
    moment (sDel x i) ≤ moment x :=
  List.Vector.moment_sDel_le (i := i) x

private lemma psc_mod_helper {A m : Nat} (hm : 0 < m) : (A + m - A % m) % m = 0 := by
  have h_div : A = m * (A / m) + A % m := (Nat.div_add_mod A m).symm
  nth_rewrite 1 [h_div]
  have h_rw : m * (A / m) + A % m + m - A % m = m * (A / m) + m := by omega
  rw [h_rw]
  have h_mul : m * (A / m) + m = m * (A / m + 1) := by ring
  rw [h_mul]
  exact Nat.mul_mod_right m _

private lemma psc_sub_mod_add_helper {A a m : Nat} (hm : 0 < m) :
    (A + (a + (m - A % m) % m)) % m = a % m := by
  have h1 : (a + (m - A % m) % m) % m = (a + (m - A % m)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (A + (a + (m - A % m) % m)) % m = (A + (a + (m - A % m))) % m := by
    rw [Nat.add_mod, h1, ← Nat.add_mod]
  rw [h2]
  have h_lt : A % m < m := Nat.mod_lt A hm
  have h3 : A + (a + (m - A % m)) = a + (A + m - A % m) := by omega
  rw [h3, Nat.add_mod, psc_mod_helper hm, Nat.add_zero, Nat.mod_mod]

private lemma psc_sub_mod_add_moment_eq (m a : Nat) (hm : 0 < m) (X : List B) :
    (List.moment X + List.sub_mod m a X) % m = a % m := by
  unfold List.sub_mod
  cases Decidable.em (List.moment X < a) with
  | inl hlt =>
    rw [if_pos hlt, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  | inr hnlt =>
    rw [if_neg hnlt]
    have h_sub : List.moment X = List.moment X - a + a :=
      (Nat.sub_add_cancel (Nat.ge_of_not_lt hnlt)).symm
    nth_rewrite 1 [h_sub]
    rw [Nat.add_assoc]
    exact psc_sub_mod_add_helper hm

private lemma psc_sub_mod_lt (m a : Nat) (X : List B) (hm : 0 < m) :
    List.sub_mod m a X < m := by
  unfold List.sub_mod
  split_ifs <;> exact Nat.mod_lt _ hm

private lemma psc_max_num_RIs_le_len (X : List B) (i : Nat) :
    List.max_num_RIs X i ≤ List.length X := by
  induction X generalizing i with
  | nil => unfold List.max_num_RIs; exact Nat.le_refl _
  | cons x xs ih =>
    unfold List.max_num_RIs
    have h_len : List.length (x :: xs) = List.length xs + 1 := rfl
    cases x <;> split <;> (have h := ih i; omega)

private lemma psc_min_num_LOs_le_len (X : List B) (i : Nat) :
    List.min_num_LOs X i ≤ List.length X := by
  induction X generalizing i with
  | nil => unfold List.min_num_LOs; exact Nat.zero_le _
  | cons x xs ih =>
    have h_len : List.length (x :: xs) = List.length xs + 1 := rfl
    cases x with
    | O =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ m => unfold List.min_num_LOs; have h := ih m; omega
    | I =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ m => unfold List.min_num_LOs; have h := ih (m + 1); omega

private lemma psc_decoding_alg_is_insertion (n a : Nat) (y : List.Vector B (n - 1))
    (hn : 0 < n) : y ∈ dS (decoding_alg n a y) := by
  unfold decoding_alg
  rw [mem_dS]
  cases Decidable.em (List.length y.val = n) with
  | inl hlen => have h_len : List.length y.val = n - 1 := y.property; omega
  | inr hnlen =>
    cases Decidable.em (List.sub_mod (n + 1) a y.val ≤ List.num_Is y.val) with
    | inl hle =>
      refine ⟨List.max_num_RIs y.val (List.sub_mod (n + 1) a y.val), ?_, ?_⟩
      · have hb := psc_max_num_RIs_le_len y.val (List.sub_mod (n + 1) a y.val)
        have h_len : List.length y.val = n - 1 := y.property
        omega
      · apply Subtype.ext
        change y.val = List.sDel (List.decoding_alg n a y.val) _
        unfold List.decoding_alg
        rw [if_neg hnlen, if_pos hle]
        exact (List.sDel_sIns_id _ _ _).symm
    | inr hnle =>
      let idx := List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1
      refine ⟨List.min_num_LOs y.val idx, ?_, ?_⟩
      · have hb := psc_min_num_LOs_le_len y.val idx
        have h_len : List.length y.val = n - 1 := y.property
        omega
      · apply Subtype.ext
        change y.val = List.sDel (List.decoding_alg n a y.val) _
        unfold List.decoding_alg
        rw [if_neg hnlen, if_neg hnle]
        exact (List.sDel_sIns_id _ _ _).symm

private lemma psc_moment_decoding_alg (n a : Nat) (y : List.Vector B (n - 1))
    (hn : 0 < n) : moment (decoding_alg n a y) % (n + 1) = a % (n + 1) := by
  unfold decoding_alg moment
  change List.moment (List.decoding_alg n a y.val) % (n + 1) = a % (n + 1)
  unfold List.decoding_alg
  cases Decidable.em (List.length y.val = n) with
  | inl hlen => have h_len : List.length y.val = n - 1 := y.property; omega
  | inr hnlen =>
    rw [if_neg hnlen]
    cases Decidable.em (List.sub_mod (n + 1) a y.val ≤ List.num_Is y.val) with
    | inl hle =>
      rw [if_pos hle, List.moment_sIns_zero, List.num_RIs_max_num_RIs y.val _ hle]
      exact psc_sub_mod_add_moment_eq (n + 1) a (by omega) y.val
    | inr hnle =>
      rw [if_neg hnle, List.moment_sIns_one]
      have h_bound : List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1 ≤
          List.num_Os y.val := by
        have h_sub_mod := psc_sub_mod_lt (n + 1) a y.val (by omega)
        have h1 := List.num_Os_add_num_Is y.val
        have h2 : List.length y.val = n - 1 := y.property
        omega
      rw [List.num_LOs_min_num_LOs y.val _ h_bound]
      have h_gt : List.num_Is y.val < List.sub_mod (n + 1) a y.val := Nat.lt_of_not_ge hnle
      have h_eq : List.moment y.val +
          (List.sub_mod (n + 1) a y.val - List.num_Is y.val - 1) +
          List.num_Is y.val + 1 =
          List.moment y.val + List.sub_mod (n + 1) a y.val := by omega
      rw [h_eq]
      exact psc_sub_mod_add_moment_eq (n + 1) a (by omega) y.val

/-- Key co-shadow moment-diameter bound: if `y` has `moment y ≤ (n + 1) * k`, then its
`VT_0(n)` Levenshtein parent `decoding_alg n 0 y` also has moment `≤ (n + 1) * k`. -/
theorem moment_decoding_alg_zero_le {n k : Nat} (hn : 0 < n)
    (y : List.Vector B (n - 1)) (hy : moment y ≤ (n + 1) * k) :
    moment (decoding_alg n 0 y) ≤ (n + 1) * k := by
  have h_ins : y ∈ dS (decoding_alg n 0 y) := psc_decoding_alg_is_insertion n 0 y hn
  have h_ins' := (List.Vector.mem_dS (decoding_alg n 0 y) y).mp h_ins
  rcases h_ins' with ⟨i, _, hy_eq⟩
  have h_le : moment y ≤ moment (decoding_alg n 0 y) := by
    have h0 := List.Vector.moment_sDel_le (i := i) (decoding_alg n 0 y)
    rw [← hy_eq] at h0
    exact h0
  have h_sub : moment (decoding_alg n 0 y) - moment (sDel (decoding_alg n 0 y) i) ≤ n :=
    List.Vector.moment_sub_sDel_le (i := i) (decoding_alg n 0 y)
  rw [← hy_eq] at h_sub
  have h_mod : moment (decoding_alg n 0 y) % (n + 1) = 0 % (n + 1) :=
    psc_moment_decoding_alg n 0 y hn
  rw [Nat.zero_mod] at h_mod
  have h_div : (n + 1) * (moment (decoding_alg n 0 y) / (n + 1)) =
      moment (decoding_alg n 0 y) := by
    have hd := Nat.div_add_mod (moment (decoding_alg n 0 y)) (n + 1)
    omega
  have h_lt : moment (decoding_alg n 0 y) < (n + 1) * (k + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [← h_div] at h_lt ⊢
  have hq : moment (decoding_alg n 0 y) / (n + 1) < k + 1 :=
    Nat.lt_of_mul_lt_mul_left h_lt
  exact Nat.mul_le_mul_left (n + 1) (Nat.le_of_lt_succ hq)

private lemma biUnion_mono_left_dS {n : Nat} {S₁ S₂ : Finset (List.Vector B n)}
    (h : S₁ ⊆ S₂) : S₁.biUnion dS ⊆ S₂.biUnion dS := by
  intro y hy
  rw [Finset.mem_biUnion] at hy ⊢
  rcases hy with ⟨x, hx, hyx⟩
  exact ⟨x, h hx, hyx⟩

/-- Every prefix `vt0PrefixWords n k` is a subset of `momentPrefixWords n ((n + 1) * k)`. -/
lemma vt0PrefixWords_subset_momentPrefixWords (n k : Nat) :
    vt0PrefixWords n k ⊆ momentPrefixWords n ((n + 1) * k) := by
  intro x hx
  rw [mem_vt0PrefixWords] at hx
  rw [mem_momentPrefixWords]
  exact hx.2

/-- Single deletions map `momentPrefixWords n M` into `momentPrefixWords (n - 1) M`. -/
lemma momentPrefixWords_biUnion_dS_subset (n M : Nat) :
    (momentPrefixWords n M).biUnion dS ⊆ momentPrefixWords (n - 1) M := by
  intro y hy
  rw [Finset.mem_biUnion] at hy
  rcases hy with ⟨x, hx, hy_dS⟩
  rw [mem_momentPrefixWords] at hx ⊢
  rw [mem_dS] at hy_dS
  rcases hy_dS with ⟨i, _, rfl⟩
  exact Nat.le_trans (moment_sDel_le x i) hx

/-- Exact Prefix Shadow Closure (Part 1): the deletion spheres of `vt0PrefixWords n k`
cover `momentPrefixWords (n - 1) ((n + 1) * k)` identically for all `0 < n` and `k`. -/
theorem vt0PrefixWords_biUnion_dS {n : Nat} (hn : 0 < n) (k : Nat) :
    (vt0PrefixWords n k).biUnion dS = momentPrefixWords (n - 1) ((n + 1) * k) := by
  apply Finset.Subset.antisymm
  · exact Finset.Subset.trans
      (biUnion_mono_left_dS (vt0PrefixWords_subset_momentPrefixWords n k))
      (momentPrefixWords_biUnion_dS_subset n ((n + 1) * k))
  · intro y hy
    rw [mem_momentPrefixWords] at hy
    rw [Finset.mem_biUnion]
    refine ⟨decoding_alg n 0 y, ?_, psc_decoding_alg_is_insertion n 0 y hn⟩
    rw [mem_vt0PrefixWords, Finset.mem_VTCode, _root_.mem_VTCode]
    exact ⟨psc_moment_decoding_alg n 0 y hn, moment_decoding_alg_zero_le hn y hy⟩

/-- Exact Prefix Shadow Closure (Part 2): the deletion spheres of all words with
`moment x ≤ (n + 1) * k` equal `momentPrefixWords (n - 1) ((n + 1) * k)`. -/
theorem momentPrefixWords_biUnion_dS {n : Nat} (hn : 0 < n) (k : Nat) :
    (momentPrefixWords n ((n + 1) * k)).biUnion dS =
      momentPrefixWords (n - 1) ((n + 1) * k) := by
  apply Finset.Subset.antisymm
  · exact momentPrefixWords_biUnion_dS_subset n ((n + 1) * k)
  · rw [← vt0PrefixWords_biUnion_dS hn k]
    exact biUnion_mono_left_dS (vt0PrefixWords_subset_momentPrefixWords n k)

/-- Combined All-`n, k` Exact Prefix Shadow Closure Theorem. -/
theorem exact_prefix_shadow_closure {n : Nat} (hn : 0 < n) (k : Nat) :
    (vt0PrefixWords n k).biUnion dS = momentPrefixWords (n - 1) ((n + 1) * k) ∧
      (momentPrefixWords n ((n + 1) * k)).biUnion dS =
        momentPrefixWords (n - 1) ((n + 1) * k) :=
  ⟨vt0PrefixWords_biUnion_dS hn k, momentPrefixWords_biUnion_dS hn k⟩

/-- Prefix Run-Volume Domination: for any single-deletion-correcting code `C`, the total
shadow volume of codewords in `C` with `moment x ≤ (n + 1) * k` is bounded above by the
shadow volume of `vt0PrefixWords n k`. -/
theorem prefix_run_volume_domination {n : Nat} (hn : 0 < n) (k : Nat)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    ∑ x ∈ C.filter (fun x => moment x ≤ (n + 1) * k), (dS x).card ≤
      ∑ v ∈ vt0PrefixWords n k, (dS v).card := by
  let Ck := C.filter (fun x => moment x ≤ (n + 1) * k)
  have h_disj : (Ck : Set (List.Vector B n)).PairwiseDisjoint dS := by
    intro x hx y hy hne
    exact hC x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) hne
  have h_sub_words : Ck ⊆ momentPrefixWords n ((n + 1) * k) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [mem_momentPrefixWords]
    exact hx.2
  have h_sub_dS : Ck.biUnion dS ⊆ (vt0PrefixWords n k).biUnion dS := by
    calc
      Ck.biUnion dS ⊆ (momentPrefixWords n ((n + 1) * k)).biUnion dS :=
        biUnion_mono_left_dS h_sub_words
      _ = momentPrefixWords (n - 1) ((n + 1) * k) := momentPrefixWords_biUnion_dS hn k
      _ = (vt0PrefixWords n k).biUnion dS := (vt0PrefixWords_biUnion_dS hn k).symm
  calc
    ∑ x ∈ Ck, (dS x).card = (Ck.biUnion dS).card := (Finset.card_biUnion h_disj).symm
    _ ≤ ((vt0PrefixWords n k).biUnion dS).card := Finset.card_le_card h_sub_dS
    _ ≤ ∑ v ∈ vt0PrefixWords n k, (dS v).card := Finset.card_biUnion_le

/-- At `k = 0`, `momentPrefixWords n 0` and `vt0PrefixWords n 0` are identical sets. -/
lemma momentPrefixWords_zero_eq_vt0PrefixWords (n : Nat) :
    momentPrefixWords n ((n + 1) * 0) = vt0PrefixWords n 0 := by
  ext x
  simp only [mem_momentPrefixWords, mem_vt0PrefixWords, Finset.mem_VTCode,
    _root_.mem_VTCode, Nat.mul_zero]
  constructor
  · intro h
    have h0 : moment x = 0 := Nat.eq_zero_of_le_zero h
    refine ⟨?_, h⟩
    rw [h0]
  · intro h
    exact h.2

/-- Albert No's Prefix Bound at `k = 0`: the number of codewords in `C` with
`moment x ≤ (n + 1) * 0` is at most `(vt0PrefixWords n 0).card`. -/
theorem albert_no_k0_bound {n : Nat} (C : Finset (List.Vector B n))
    (_hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => moment x ≤ (n + 1) * 0)).card ≤ (vt0PrefixWords n 0).card := by
  have h_sub : C.filter (fun x => moment x ≤ (n + 1) * 0) ⊆ vt0PrefixWords n 0 := by
    rw [← momentPrefixWords_zero_eq_vt0PrefixWords n]
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [mem_momentPrefixWords]
    exact hx.2
  exact Finset.card_le_card h_sub

/-!
## Bonus Formalization: Albert No's Theorem 1 (`k = 1` Prefix Bound for All `n`)

Every `x : List.Vector B n` with `moment x ≤ n + 1` lifts via Levenshtein's
`decoding_alg (n + 1) (n + 1) x` to an element of its single-insertion sphere `IS x`
having exact VT moment `n + 1`. Because `IS x` and `IS y` are disjoint whenever
`dS x` and `dS y` are disjoint (`IS_inter_empty_of_dS_inter`), and every length-`(n + 1)`
vector of moment `n + 1` splits uniquely by its last bit into a length-`n` vector in
`vt0PrefixWords n 1` (`moment = n + 1` if last bit is `0`, `moment = 0` if last bit is `1`),
we obtain Albert No's `k = 1` prefix theorem for all `n : Nat` with zero `sorry`.
-/

/-- For `moment x ≤ n + 1`, `decoding_alg (n + 1) (n + 1) x` lies in `IS x` and has
exact VT moment `n + 1`. -/
lemma decoding_alg_succ_mem_IS_and_moment_eq {n : Nat} (x : List.Vector B n)
    (hx : moment x ≤ n + 1) :
    decoding_alg (n + 1) (n + 1) x ∈ IS x ∧
      moment (decoding_alg (n + 1) (n + 1) x) = n + 1 := by
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  have h_dS : x ∈ dS (decoding_alg (n + 1) (n + 1) x) :=
    psc_decoding_alg_is_insertion (n + 1) (n + 1) x hn1
  have h_IS : decoding_alg (n + 1) (n + 1) x ∈ IS x :=
    mem_IS_of_mem_dS (decoding_alg (n + 1) (n + 1) x) x h_dS
  set z := decoding_alg (n + 1) (n + 1) x
  have h_dS' := (List.Vector.mem_dS z x).mp h_dS
  rcases h_dS' with ⟨i, _, hx_eq⟩
  have h_sub : moment z - moment x ≤ n + 1 := by
    have hs := List.Vector.moment_sub_sDel_le (i := i) z
    rw [← hx_eq] at hs
    exact hs
  have h_mod : moment z % (n + 2) = n + 1 := by
    have hm := psc_moment_decoding_alg (n + 1) (n + 1) x hn1
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_self (n + 1))] at hm
    exact hm
  have h_upper : moment z ≤ 2 * n + 2 := by omega
  have hd : (n + 2) * (moment z / (n + 2)) + (n + 1) = moment z := by
    have h0 := Nat.div_add_mod (moment z) (n + 2)
    omega
  have hq0 : moment z / (n + 2) = 0 := by
    by_contra hq_ne
    have hq1 : 1 ≤ moment z / (n + 2) := Nat.pos_of_ne_zero hq_ne
    have hmul : n + 2 ≤ (n + 2) * (moment z / (n + 2)) := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left (n + 2) hq1
    omega
  refine ⟨h_IS, ?_⟩
  rw [hq0, Nat.mul_zero, Nat.zero_add] at hd
  exact hd.symm

private lemma vector_val_ne_nil_succ {n : Nat} (z : List.Vector B (n + 1)) : z.val ≠ [] := by
  intro h
  have hlen := z.property
  rw [h] at hlen
  simp at hlen

/-- Dropping the final bit maps `{z : List.Vector B (n + 1) | moment z = n + 1}`
injectively into `vt0PrefixWords n 1`. -/
def dropLastToVT0Prefix1 {n : Nat} (z : List.Vector B (n + 1)) : List.Vector B n :=
  ⟨z.val.take n, by
    rw [List.length_take, z.property]
    exact Nat.min_eq_left (Nat.le_succ n)⟩

lemma push_dropLast_getLast {n : Nat} (z : List.Vector B (n + 1)) :
    List.Vector.push (dropLastToVT0Prefix1 z)
      (z.val.getLast (vector_val_ne_nil_succ z)) = z := by
  rcases z with ⟨z_val, h_len⟩
  apply Subtype.ext
  dsimp [List.Vector.push, dropLastToVT0Prefix1, List.Vector.toList]
  have h_drop : z_val.take n = z_val.dropLast := by
    have h1 : n = z_val.length - 1 := by omega
    rw [h1]
    exact List.dropLast_eq_take.symm
  rw [h_drop]
  exact List.dropLast_append_getLast _

lemma dropLastToVT0Prefix1_inj_on_moment {n : Nat}
    {z₁ z₂ : List.Vector B (n + 1)}
    (hz₁ : moment z₁ = n + 1) (hz₂ : moment z₂ = n + 1)
    (heq : dropLastToVT0Prefix1 z₁ = dropLastToVT0Prefix1 z₂) :
    z₁ = z₂ := by
  have hne₁ : z₁.val ≠ [] := vector_val_ne_nil_succ z₁
  have hne₂ : z₂.val ≠ [] := vector_val_ne_nil_succ z₂
  have hp₁ := push_dropLast_getLast z₁
  have hp₂ := push_dropLast_getLast z₂
  set b₁ := z₁.val.getLast hne₁
  set b₂ := z₂.val.getLast hne₂
  have hb : b₁ = b₂ := by
    cases hb₁ : b₁ <;> cases hb₂ : b₂
    · rfl
    · have hm₁ : moment (List.Vector.push (dropLastToVT0Prefix1 z₁) B.O) = n + 1 := by
        rw [← hb₁, hp₁, hz₁]
      have hm₂ : moment (List.Vector.push (dropLastToVT0Prefix1 z₂) B.I) = n + 1 := by
        rw [← hb₂, hp₂, hz₂]
      rw [List.Vector.moment_push_O] at hm₁
      rw [List.Vector.moment_push_I, ← heq, hm₁] at hm₂
      omega
    · have hm₁ : moment (List.Vector.push (dropLastToVT0Prefix1 z₁) B.I) = n + 1 := by
        rw [← hb₁, hp₁, hz₁]
      have hm₂ : moment (List.Vector.push (dropLastToVT0Prefix1 z₂) B.O) = n + 1 := by
        rw [← hb₂, hp₂, hz₂]
      rw [List.Vector.moment_push_O] at hm₂
      rw [List.Vector.moment_push_I, heq, hm₂] at hm₁
      omega
    · rfl
  calc
    z₁ = List.Vector.push (dropLastToVT0Prefix1 z₁) b₁ := hp₁.symm
    _ = List.Vector.push (dropLastToVT0Prefix1 z₂) b₂ := by rw [heq, hb]
    _ = z₂ := hp₂

lemma dropLastToVT0Prefix1_mem {n : Nat} (z : List.Vector B (n + 1))
    (hz : moment z = n + 1) :
    dropLastToVT0Prefix1 z ∈ vt0PrefixWords n 1 := by
  have hne : z.val ≠ [] := vector_val_ne_nil_succ z
  have hp := push_dropLast_getLast z
  rw [mem_vt0PrefixWords, Finset.mem_VTCode, _root_.mem_VTCode]
  cases hb : z.val.getLast hne
  · have hm : moment (List.Vector.push (dropLastToVT0Prefix1 z) B.O) = n + 1 := by
      rw [← hb, hp, hz]
    rw [List.Vector.moment_push_O] at hm
    rw [hm, Nat.mod_self, Nat.zero_mod]
    exact ⟨rfl, by omega⟩
  · have hm : moment (List.Vector.push (dropLastToVT0Prefix1 z) B.I) = n + 1 := by
      rw [← hb, hp, hz]
    rw [List.Vector.moment_push_I] at hm
    have h0 : moment (dropLastToVT0Prefix1 z) = 0 := by omega
    rw [h0]
    exact ⟨rfl, by omega⟩

/-- Albert No's Theorem 1 (`k = 1` Prefix Bound for all `n : Nat`): for every
single-deletion-correcting code `C`, the number of codewords in `C` with
`moment x ≤ (n + 1) * 1` is at most `(vt0PrefixWords n 1).card`. -/
theorem albert_no_k1_bound {n : Nat} (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    (C.filter (fun x => moment x ≤ (n + 1) * 1)).card ≤ (vt0PrefixWords n 1).card := by
  let C1 := C.filter (fun x => moment x ≤ (n + 1) * 1)
  let f : List.Vector B n → List.Vector B n :=
    fun x => dropLastToVT0Prefix1 (decoding_alg (n + 1) (n + 1) x)
  have hf_maps : ∀ x ∈ C1, f x ∈ vt0PrefixWords n 1 := by
    intro x hx
    have hx_le : moment x ≤ n + 1 := by
      have h' := (Finset.mem_filter.mp hx).2
      omega
    have hz := (decoding_alg_succ_mem_IS_and_moment_eq x hx_le).2
    exact dropLastToVT0Prefix1_mem _ hz
  have hf_inj : Set.InjOn f (C1 : Set (List.Vector B n)) := by
    intro x hx y hy hfeq
    by_contra hne
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
    have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
    have hx_le : moment x ≤ n + 1 := by have h' := (Finset.mem_filter.mp hx).2; omega
    have hy_le : moment y ≤ n + 1 := by have h' := (Finset.mem_filter.mp hy).2; omega
    have hzx := decoding_alg_succ_mem_IS_and_moment_eq x hx_le
    have hzy := decoding_alg_succ_mem_IS_and_moment_eq y hy_le
    have hzeq : decoding_alg (n + 1) (n + 1) x = decoding_alg (n + 1) (n + 1) y :=
      dropLastToVT0Prefix1_inj_on_moment hzx.2 hzy.2 hfeq
    have h_disj_dS : Disjoint (dS x) (dS y) := hC x hxC y hyC hne
    have h_empty_dS : dS x ∩ dS y = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h_disj_dS
    have h_empty_IS : IS x ∩ IS y = ∅ := IS_inter_empty_of_dS_inter h_empty_dS
    have h_mem_inter : decoding_alg (n + 1) (n + 1) x ∈ IS x ∩ IS y := by
      rw [Finset.mem_inter]
      exact ⟨hzx.1, hzeq ▸ hzy.1⟩
    rw [h_empty_IS] at h_mem_inter
    simp at h_mem_inter
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj
