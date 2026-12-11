/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KulkarniKiyavashClosedForm

open B List.Vector Finset BigOperators

/-!
# Second-Order Interior-Singleton Harmonic Potential & Exponential Saving Bounds

Formalizes Pillar 8's Round-6 second-order interior-singleton sharpened shadow potential `u2`
on `{0, 1}^{n - 1}`, proving universal LYM cover feasibility across all `n` and subtracting an
exponentially growing `Ω(2^n / n^2)` term from `(2^n - 2)` that strictly beats
`kulkarni_kiyavash_endpoint_sharpened` (`(2^n - 4) / (n - 1)`) for every `8 ≤ n`
(completely axiom-free):

1. **Interior-Singleton Run Invariants (`intSingletons`, `∀ l : List B`):**
   - `intSingletons_add_two_le_runsList`: `1 ≤ s → s + 2 ≤ r`.
   - `intSingletons_sDel_le_succ`: single deletion increases `intSingletons` by at most `1`.
   - `intSingletons_sDel_add_one_le_of_runs_drop_two`: `-2`-run deletions strictly decrease `s`.
   - `card_dS_runs_drop_two_eq_intSingletons`: `# {y ∈ dS x | |dS y| + 2 = |dS x|} = s(x)`.
2. **All-`n` Feasibility of Second-Order Potential `u2Potential` (`∀ 1 ≤ n`):**
   - `u2Potential_cover_all`: `1 ≤ ∑ y ∈ dS x, u2Potential y` for all `x ∈ {0, 1}^n`.
   - `second_order_harmonic_lp_bound`: `(C.card : Rat) ≤ ∑ y : Vector B (n - 1), u2Potential y`.
3. **Closed-Form Exponential Saving (`∀ 6 ≤ n`), Strict Dominance (`∀ 8 ≤ n`), & `n = 8..12`:**
   - `second_order_harmonic_exponential_saving` & `second_order_harmonic_closed_form_bound`:
     subtracts `2^(n - 3) / ((n - 1) * n * (n + 1))` unconditionally for all `6 ≤ n`.
   - `second_order_beats_endpoint_sharpened` & `second_order_harmonic_bound`:
     `∑ y, u2Potential y < (2^n - 4) / (n - 1)` for every `8 ≤ n`.
   - Exact polynomial-state DP bounds (pure kernel computation):
     `|C(8)| ≤ 35`, `|C(9)| ≤ 62`, `|C(10)| ≤ 110`, `|C(11)| ≤ 198`, `|C(12)| ≤ 360`.
-/

/-- Counts interior runs of length `1` in a binary list (`010` and `101` consecutive triples). -/
def intSingletons : List B → Nat
  | a :: b :: c :: xs =>
    (if a ≠ b ∧ b ≠ c then 1 else 0) + intSingletons (b :: c :: xs)
  | _ => 0

/-- Number of interior singleton runs of a fixed-length binary vector. -/
def intSingletonsVec {n : Nat} (x : List.Vector B n) : Nat :=
  intSingletons x.val

private lemma runsList_pos_cons (x : B) : ∀ (xs : List B), 1 ≤ runsList (x :: xs)
  | [] => by simp [runsList]
  | y :: ys => by
    have ih := runsList_pos_cons y ys
    have h_r : runsList (x :: y :: ys) = (if x = y then 0 else 1) + runsList (y :: ys) := rfl
    rw [h_r]
    split_ifs <;> omega

/-- Every binary list with `1 ≤ intSingletons l` has at least `intSingletons l + 2` runs. -/
theorem intSingletons_add_two_le_runsList :
    ∀ (l : List B), 1 ≤ intSingletons l → intSingletons l + 2 ≤ runsList l
  | [], h => by simp [intSingletons] at h
  | [_], h => by simp [intSingletons] at h
  | [_, _], h => by simp [intSingletons] at h
  | [a, b, c], h => by
    revert h
    cases a <;> cases b <;> cases c <;> decide
  | a :: b :: c :: d :: xs, h => by
    have ih := intSingletons_add_two_le_runsList (b :: c :: d :: xs)
    have h_ins : intSingletons (a :: b :: c :: d :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + intSingletons (b :: c :: d :: xs) := rfl
    have h_run : runsList (a :: b :: c :: d :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: d :: xs) := rfl
    by_cases h_tl : 1 ≤ intSingletons (b :: c :: d :: xs)
    · have ih' := ih h_tl
      have h_step : (if a ≠ b ∧ b ≠ c then 1 else 0) ≤ (if a = b then 0 else 1) := by
        cases a <;> cases b <;> cases c <;> decide
      omega
    · have h_zero : intSingletons (b :: c :: d :: xs) = 0 := by omega
      rw [h_ins, h_zero] at h ⊢
      have h_run2 : runsList (b :: c :: d :: xs) =
          (if b = c then 0 else 1) + runsList (c :: d :: xs) := rfl
      have h_pos : 1 ≤ runsList (c :: d :: xs) := runsList_pos_cons c (d :: xs)
      rw [h_run, h_run2]
      have h_ab : (if a ≠ b ∧ b ≠ c then 1 else 0) = 1 →
          (if a = b then 0 else 1) = 1 ∧ (if b = c then 0 else 1) = 1 := by
        cases a <;> cases b <;> cases c <;> decide
      have h_c1 : (if a ≠ b ∧ b ≠ c then 1 else 0) = 1 := by
        split_ifs at h ⊢ <;> omega
      have ⟨h1, h2⟩ := h_ab h_c1
      rw [h_c1, h1, h2]
      omega

/-- Deleting any single bit increases `intSingletons` by at most `1`. -/
theorem intSingletons_sDel_le_succ :
    ∀ (l : List B) (i : Nat), intSingletons (List.sDel l i) ≤ intSingletons l + 1
  | [], _ => by simp [List.sDel, intSingletons]
  | [_], i => by cases i <;> simp [List.sDel, intSingletons]
  | [a, b], i => by
    cases i with
    | zero => simp [List.sDel, intSingletons]
    | succ j => cases j <;> simp [List.sDel, intSingletons]
  | [a, b, c], i => by
    cases i with
    | zero => simp [List.sDel, intSingletons]
    | succ i1 =>
      cases i1 with
      | zero => simp [List.sDel, intSingletons]
      | succ i2 =>
        cases i2 with
        | zero => simp [List.sDel, intSingletons]
        | succ j =>
          have h_eq : List.sDel [a, b, c] (j + 3) = [a, b] := rfl
          rw [h_eq]
          simp [intSingletons]
  | [a, b, c, d], i => by
    cases i with
    | zero =>
      revert a b c d
      decide
    | succ i1 =>
      cases i1 with
      | zero =>
        revert a b c d
        decide
      | succ i2 =>
        cases i2 with
        | zero =>
          revert a b c d
          decide
        | succ i3 =>
          cases i3 with
          | zero =>
            revert a b c d
            decide
          | succ j =>
            have h_eq : List.sDel [a, b, c, d] (j + 4) = [a, b, c] := rfl
            rw [h_eq]
            clear h_eq
            revert a b c d
            decide
  | a :: b :: c :: d :: e :: xs, 0 => by
    have h_sdel : List.sDel (a :: b :: c :: d :: e :: xs) 0 = b :: c :: d :: e :: xs := rfl
    have h_ins : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + intSingletons (b :: c :: d :: e :: xs) := rfl
    rw [h_sdel, h_ins]
    omega
  | a :: b :: c :: d :: e :: xs, 1 => by
    have h_sdel : List.sDel (a :: b :: c :: d :: e :: xs) 1 = a :: c :: d :: e :: xs := rfl
    have h_lhs : intSingletons (a :: c :: d :: e :: xs) =
        (if a ≠ c ∧ c ≠ d then 1 else 0) + intSingletons (c :: d :: e :: xs) := rfl
    have h_rhs : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) +
          intSingletons (c :: d :: e :: xs) := by
      simp [intSingletons, Nat.add_assoc]
    rw [h_sdel, h_lhs, h_rhs]
    have h_le1 : (if a ≠ c ∧ c ≠ d then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  | a :: b :: c :: d :: e :: xs, 2 => by
    have h_sdel : List.sDel (a :: b :: c :: d :: e :: xs) 2 = a :: b :: d :: e :: xs := rfl
    have h_lhs : intSingletons (a :: b :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ d then 1 else 0) + (if b ≠ d ∧ d ≠ e then 1 else 0) +
          intSingletons (d :: e :: xs) := by
      simp [intSingletons, Nat.add_assoc]
    have h_rhs : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) +
          (if c ≠ d ∧ d ≠ e then 1 else 0) + intSingletons (d :: e :: xs) := by
      simp [intSingletons, Nat.add_assoc]
    have h_loc :
        (if a ≠ b ∧ b ≠ d then 1 else 0) + (if b ≠ d ∧ d ≠ e then 1 else 0) ≤
          (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) +
            (if c ≠ d ∧ d ≠ e then 1 else 0) + 1 := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    rw [h_sdel, h_lhs, h_rhs]
    omega
  | a :: b :: c :: d :: e :: xs, k + 3 => by
    have ih := intSingletons_sDel_le_succ (b :: c :: d :: e :: xs) (k + 2)
    have h_sub : List.sDel (b :: c :: d :: e :: xs) (k + 2) =
        b :: c :: List.sDel (d :: e :: xs) k := rfl
    have h_top : List.sDel (a :: b :: c :: d :: e :: xs) (k + 3) =
        a :: b :: c :: List.sDel (d :: e :: xs) k := rfl
    rw [h_sub] at ih
    rw [h_top]
    have h_lhs : intSingletons (a :: b :: c :: List.sDel (d :: e :: xs) k) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) +
          intSingletons (b :: c :: List.sDel (d :: e :: xs) k) := rfl
    have h_rhs : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + intSingletons (b :: c :: d :: e :: xs) := rfl
    rw [h_lhs, h_rhs]
    omega

/-- Any single deletion that drops `runsList` by `2` strictly decreases `intSingletons`. -/
theorem intSingletons_sDel_add_one_le_of_runs_drop_two :
    ∀ (l : List B) (i : Nat),
      runsList (List.sDel l i) + 2 ≤ runsList l →
        intSingletons (List.sDel l i) + 1 ≤ intSingletons l
  | [], _, h => by simp [List.sDel, runsList] at h
  | [a], i, h => by
    cases i <;> simp [List.sDel, runsList] at h
  | [a, b], i, h => by
    cases i with
    | zero =>
      revert h
      cases a <;> cases b <;> decide
    | succ j =>
      cases j with
      | zero =>
        revert h
        cases a <;> cases b <;> decide
      | succ k =>
        have h_eq : List.sDel [a, b] (k + 2) = [a] := rfl
        rw [h_eq] at h
        exfalso
        revert h
        cases a <;> cases b <;> decide
  | [a, b, c], i, h => by
    cases i with
    | zero =>
      revert h
      cases a <;> cases b <;> cases c <;> decide
    | succ i1 =>
      cases i1 with
      | zero =>
        revert h
        cases a <;> cases b <;> cases c <;> decide
      | succ i2 =>
        cases i2 with
        | zero =>
          revert h
          cases a <;> cases b <;> cases c <;> decide
        | succ k =>
          have h_eq : List.sDel [a, b, c] (k + 3) = [a, b] := rfl
          rw [h_eq] at h
          exfalso
          revert h
          cases a <;> cases b <;> cases c <;> decide
  | [a, b, c, d], i, h => by
    cases i with
    | zero =>
      revert h
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    | succ i1 =>
      cases i1 with
      | zero =>
        revert h
        cases a <;> cases b <;> cases c <;> cases d <;> decide
      | succ i2 =>
        cases i2 with
        | zero =>
          revert h
          cases a <;> cases b <;> cases c <;> cases d <;> decide
        | succ i3 =>
          cases i3 with
          | zero =>
            revert h
            cases a <;> cases b <;> cases c <;> cases d <;> decide
          | succ k =>
            have h_eq : List.sDel [a, b, c, d] (k + 4) = [a, b, c] := rfl
            rw [h_eq] at h
            exfalso
            revert h
            cases a <;> cases b <;> cases c <;> cases d <;> decide
  | a :: b :: c :: d :: e :: xs, 0, h => by
    have h_sdel : List.sDel (a :: b :: c :: d :: e :: xs) 0 = b :: c :: d :: e :: xs := rfl
    have h_run : runsList (a :: b :: c :: d :: e :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: d :: e :: xs) := rfl
    rw [h_sdel, h_run] at h
    split_ifs at h <;> omega
  | a :: b :: c :: d :: e :: xs, 1, h => by
    have h_sdel : List.sDel (a :: b :: c :: d :: e :: xs) 1 = a :: c :: d :: e :: xs := rfl
    have h_rl : runsList (a :: c :: d :: e :: xs) =
        (if a = c then 0 else 1) + runsList (c :: d :: e :: xs) := rfl
    have h_rr : runsList (a :: b :: c :: d :: e :: xs) =
        (if a = b then 0 else 1) + (if b = c then 0 else 1) +
          runsList (c :: d :: e :: xs) := by
      simp [runsList, Nat.add_assoc]
    rw [h_sdel, h_rl, h_rr] at h
    have h_rdrop : (if a = c then 0 else 1) + 2 ≤
        (if a = b then 0 else 1) + (if b = c then 0 else 1) := by omega
    have h_iloc :
        (if a = c then 0 else 1) + 2 ≤
          (if a = b then 0 else 1) + (if b = c then 0 else 1) →
        (if a ≠ c ∧ c ≠ d then 1 else 0) + 1 ≤
          (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) := by
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    have h_i := h_iloc h_rdrop
    have h_il : intSingletons (a :: c :: d :: e :: xs) =
        (if a ≠ c ∧ c ≠ d then 1 else 0) + intSingletons (c :: d :: e :: xs) := rfl
    have h_ir : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) +
          intSingletons (c :: d :: e :: xs) := by
      simp [intSingletons, Nat.add_assoc]
    rw [h_sdel, h_il, h_ir]
    omega
  | a :: b :: c :: d :: e :: xs, 2, h => by
    have h_sdel : List.sDel (a :: b :: c :: d :: e :: xs) 2 = a :: b :: d :: e :: xs := rfl
    have h_rl : runsList (a :: b :: d :: e :: xs) =
        (if a = b then 0 else 1) + (if b = d then 0 else 1) +
          runsList (d :: e :: xs) := by
      simp [runsList, Nat.add_assoc]
    have h_rr : runsList (a :: b :: c :: d :: e :: xs) =
        (if a = b then 0 else 1) + (if b = c then 0 else 1) +
          (if c = d then 0 else 1) + runsList (d :: e :: xs) := by
      simp [runsList, Nat.add_assoc]
    rw [h_sdel, h_rl, h_rr] at h
    have h_rdrop :
        (if a = b then 0 else 1) + (if b = d then 0 else 1) + 2 ≤
          (if a = b then 0 else 1) + (if b = c then 0 else 1) +
            (if c = d then 0 else 1) := by omega
    have h_iloc :
        (if a = b then 0 else 1) + (if b = d then 0 else 1) + 2 ≤
          (if a = b then 0 else 1) + (if b = c then 0 else 1) +
            (if c = d then 0 else 1) →
        (if a ≠ b ∧ b ≠ d then 1 else 0) + (if b ≠ d ∧ d ≠ e then 1 else 0) + 1 ≤
          (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) +
            (if c ≠ d ∧ d ≠ e then 1 else 0) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    have h_i := h_iloc h_rdrop
    have h_il : intSingletons (a :: b :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ d then 1 else 0) + (if b ≠ d ∧ d ≠ e then 1 else 0) +
          intSingletons (d :: e :: xs) := by
      simp [intSingletons, Nat.add_assoc]
    have h_ir : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + (if b ≠ c ∧ c ≠ d then 1 else 0) +
          (if c ≠ d ∧ d ≠ e then 1 else 0) + intSingletons (d :: e :: xs) := by
      simp [intSingletons, Nat.add_assoc]
    rw [h_sdel, h_il, h_ir]
    omega
  | a :: b :: c :: d :: e :: xs, k + 3, h => by
    have h_sub : List.sDel (b :: c :: d :: e :: xs) (k + 2) =
        b :: c :: List.sDel (d :: e :: xs) k := rfl
    have h_top : List.sDel (a :: b :: c :: d :: e :: xs) (k + 3) =
        a :: b :: c :: List.sDel (d :: e :: xs) k := rfl
    have h_rl : runsList (a :: b :: c :: List.sDel (d :: e :: xs) k) =
        (if a = b then 0 else 1) + runsList (b :: c :: List.sDel (d :: e :: xs) k) := rfl
    have h_rr : runsList (a :: b :: c :: d :: e :: xs) =
        (if a = b then 0 else 1) + runsList (b :: c :: d :: e :: xs) := rfl
    rw [h_top, h_rl, h_rr] at h
    have h_sub_drop :
        runsList (List.sDel (b :: c :: d :: e :: xs) (k + 2)) + 2 ≤
          runsList (b :: c :: d :: e :: xs) := by
      rw [h_sub]
      omega
    have ih := intSingletons_sDel_add_one_le_of_runs_drop_two
      (b :: c :: d :: e :: xs) (k + 2) h_sub_drop
    rw [h_sub] at ih
    rw [h_top]
    have h_il : intSingletons (a :: b :: c :: List.sDel (d :: e :: xs) k) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) +
          intSingletons (b :: c :: List.sDel (d :: e :: xs) k) := rfl
    have h_ir : intSingletons (a :: b :: c :: d :: e :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + intSingletons (b :: c :: d :: e :: xs) := rfl
    rw [h_il, h_ir]
    omega

private lemma card_listDels_drop_two :
    ∀ (l : List B),
      ((listDels l).filter (fun ys => runsList ys + 2 = runsList l)).card =
        intSingletons l
  | [] => rfl
  | [_] => rfl
  | [a, b] => by
    cases a <;> cases b <;> decide
  | a :: b :: c :: xs => by
    have ih := card_listDels_drop_two (b :: c :: xs)
    let P_top : List B → Prop := fun ys =>
      runsList (a :: ys) + 2 = runsList (a :: b :: c :: xs)
    let P_sub : List B → Prop := fun ys =>
      runsList ys + 2 = runsList (b :: c :: xs)
    have h_head_not : ¬ (runsList (b :: c :: xs) + 2 = runsList (a :: b :: c :: xs)) := by
      have hr : runsList (a :: b :: c :: xs) =
          (if a = b then 0 else 1) + runsList (b :: c :: xs) := rfl
      rw [hr]
      split_ifs <;> omega
    have h_outer :
        (listDels (a :: b :: c :: xs)).filter
            (fun ys => runsList ys + 2 = runsList (a :: b :: c :: xs)) =
          ((listDels (b :: c :: xs)).filter P_top).image (fun ys => a :: ys) := by
      ext ws
      simp only [listDels, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, P_top]
      constructor
      · rintro ⟨rfl | ⟨ys, hys, rfl⟩, h_eq⟩
        · exact absurd h_eq h_head_not
        · exact ⟨ys, ⟨hys, h_eq⟩, rfl⟩
      · rintro ⟨ys, ⟨hys, h_eq⟩, rfl⟩
        exact ⟨Or.inr ⟨ys, hys, rfl⟩, h_eq⟩
    rw [h_outer, Finset.card_image_of_injective _ (cons_inj_B a)]
    let S_rest := (listDels (c :: xs)).image (fun zs => b :: zs)
    have h_ld_sub : listDels (b :: c :: xs) = insert (c :: xs) S_rest := rfl
    have h_on_rest : S_rest.filter P_top = S_rest.filter P_sub := by
      ext ys
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hys
      rw [Finset.mem_image] at hys
      rcases hys with ⟨zs, _, rfl⟩
      dsimp [P_top, P_sub]
      have h1 : runsList (a :: b :: zs) = (if a = b then 0 else 1) + runsList (b :: zs) := rfl
      have h2 : runsList (a :: b :: c :: xs) =
          (if a = b then 0 else 1) + runsList (b :: c :: xs) := rfl
      rw [h1, h2]
      omega
    have h_c_not_sub : ¬ P_sub (c :: xs) := by
      dsimp [P_sub]
      have hr : runsList (b :: c :: xs) = (if b = c then 0 else 1) + runsList (c :: xs) := rfl
      rw [hr]
      split_ifs <;> omega
    have h_sub_eq : (listDels (b :: c :: xs)).filter P_sub = S_rest.filter P_sub := by
      ext ys
      simp only [h_ld_sub, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h_in, h_p⟩
        · exact absurd h_p h_c_not_sub
        · exact ⟨h_in, h_p⟩
      · rintro ⟨h_in, h_p⟩
        exact ⟨Or.inr h_in, h_p⟩
    have h_c_top_iff : P_top (c :: xs) ↔ (a ≠ b ∧ b ≠ c) := by
      dsimp [P_top]
      have h1 : runsList (a :: c :: xs) = (if a = c then 0 else 1) + runsList (c :: xs) := rfl
      have h2 : runsList (a :: b :: c :: xs) =
          (if a = b then 0 else 1) + (if b = c then 0 else 1) + runsList (c :: xs) := by
        simp [runsList, Nat.add_assoc]
      rw [h1, h2]
      have h_bool :
          ((if a = c then 0 else 1) + 2 =
            (if a = b then 0 else 1) + (if b = c then 0 else 1)) ↔
          (a ≠ b ∧ b ≠ c) := by
        cases a <;> cases b <;> cases c <;> decide
      rw [← h_bool]
      omega
    have ih' : ((listDels (b :: c :: xs)).filter P_sub).card =
        intSingletons (b :: c :: xs) := ih
    rw [h_ld_sub, Finset.filter_insert, h_on_rest, ← h_sub_eq]
    have h_ins_def : intSingletons (a :: b :: c :: xs) =
        (if a ≠ b ∧ b ≠ c then 1 else 0) + intSingletons (b :: c :: xs) := rfl
    rw [h_ins_def]
    split_ifs with h_pt h_abc h_abc'
    · have h_not_mem : (c :: xs) ∉ (listDels (b :: c :: xs)).filter P_sub := by
        simp [Finset.mem_filter, h_c_not_sub]
      rw [Finset.card_insert_of_notMem h_not_mem, ih']
      omega
    · exfalso
      exact h_abc (h_c_top_iff.mp h_pt)
    · exfalso
      exact h_pt (h_c_top_iff.mpr h_abc')
    · rw [ih']
      omega

/-- **Exact `-2`-Run Deletion Count Theorem (`∀ m : Nat`):**
For every `x ∈ {0, 1}^{m + 2}`, the number of distinct shadows `y ∈ dS x` with
`|dS y| + 2 = |dS x|` equals `intSingletonsVec x`. -/
theorem card_dS_runs_drop_two_eq_intSingletons {m : Nat} (x : List.Vector B (m + 2)) :
    ((dS x).filter (fun y : List.Vector B (m + 1) => (dS y).card + 2 = (dS x).card)).card =
      intSingletonsVec x := by
  unfold intSingletonsVec
  rw [← card_listDels_drop_two x.val]
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨hmem, hdrop⟩
    have hmem' : (y : List.Vector B ((m + 2) - 1)) ∈ dS x := hmem
    rcases (List.Vector.mem_dS x y).mp hmem' with ⟨i, hi, h_sdel⟩
    refine ⟨?_, ?_⟩
    · rw [mem_listDels_iff x.val]
      exact ⟨i, by rw [x.2]; omega, congrArg Subtype.val h_sdel⟩
    · rw [← dS_card_eq_runsList y, ← dS_card_eq_runsList x]
      exact hdrop
  · intro y₁ _ y₂ _ h_eq
    exact Subtype.ext h_eq
  · intro ys hys
    simp only [Finset.mem_filter] at hys
    rcases hys with ⟨hmem, hdrop⟩
    rw [mem_listDels_iff x.val] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    let y : List.Vector B (m + 1) := sDel x i
    refine ⟨y, ?_, rfl⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · change sDel x i ∈ dS x
      rw [List.Vector.mem_dS]
      exact ⟨i, by rw [x.2] at hi; omega, rfl⟩
    · rw [dS_card_eq_runsList y, dS_card_eq_runsList x]
      exact hdrop

/-! ### Second-Order Potential `u2Potential` & Universal All-`n` Cover Proof -/

/-- Second-order interior-singleton rational shadow weight at run count `r` and
interior-singleton count `s`. -/
def u2Formula (r s : Nat) : Rat :=
  (1 : Rat) / (r : Rat) -
    if 2 ≤ s then
      (2 * ((s - 1 : Nat) : Rat)) /
        ((r : Rat) * ((r : Rat) + 1) * ((r : Rat) + 2))
    else 0

/-- Second-order interior-singleton sharpened shadow potential on `{0, 1}^m`. -/
def u2Potential {m : Nat} (y : List.Vector B m) : Rat :=
  u2Formula (dS y).card (intSingletonsVec y)

/-- `u2Potential` is non-negative on every shadow `y ∈ {0, 1}^m`. -/
theorem u2Potential_nonneg {m : Nat} (y : List.Vector B m) :
    0 ≤ u2Potential y := by
  unfold u2Potential u2Formula
  have hr_pos : (0 : Rat) < ((dS y).card : Rat) := by exact_mod_cast dS_card_pos y
  split_ifs with hs
  · cases m with
    | zero =>
      rcases y with ⟨_ | _, hlen⟩
      · simp [intSingletonsVec, intSingletons] at hs
      · simp at hlen
    | succ k =>
      have hs1 : 1 ≤ intSingletons y.val := by
        change 1 ≤ intSingletonsVec y
        omega
      have h_sr : intSingletonsVec y + 2 ≤ (dS y).card := by
        rw [dS_card_eq_runsList y]
        exact intSingletons_add_two_le_runsList y.val hs1
      have h_pen_le :
          (2 * ((intSingletonsVec y - 1 : Nat) : Rat)) /
            (((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
              (((dS y).card : Rat) + 2)) ≤
          (1 : Rat) / ((dS y).card : Rat) := by
        have h_den : (0 : Rat) <
            ((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
              (((dS y).card : Rat) + 2) := by positivity
        rw [div_le_div_iff₀ h_den hr_pos]
        have h_quad : 2 * (intSingletonsVec y - 1) ≤
            ((dS y).card + 1) * ((dS y).card + 2) := by
          have : intSingletonsVec y - 1 ≤ (dS y).card := by omega
          nlinarith
        have h_cub : 2 * (intSingletonsVec y - 1) * (dS y).card ≤
            1 * ((dS y).card * ((dS y).card + 1) * ((dS y).card + 2)) := by
          have := Nat.mul_le_mul_right (dS y).card h_quad
          linarith
        have h_rat :
            ((2 * (intSingletonsVec y - 1) * (dS y).card : Nat) : Rat) ≤
              ((1 * ((dS y).card * ((dS y).card + 1) * ((dS y).card + 2)) : Nat) : Rat) := by
          exact_mod_cast h_cub
        push_cast at h_rat
        linarith
      exact sub_nonneg.mpr h_pen_le
  · rw [sub_zero]
    positivity

private lemma vec_intSingletons_le_succ {n : Nat} (x : List.Vector B n)
    {y : List.Vector B (n - 1)} (hy : y ∈ dS x) :
    intSingletonsVec y ≤ intSingletonsVec x + 1 := by
  rcases (List.Vector.mem_dS x y).mp hy with ⟨i, _, h_sdel⟩
  unfold intSingletonsVec
  rw [congrArg Subtype.val h_sdel]
  exact intSingletons_sDel_le_succ x.val i

private lemma vec_intSingletons_drop_of_runs_drop_two {m : Nat}
    (x : List.Vector B (m + 2)) {y : List.Vector B (m + 1)}
    (hy : (y : List.Vector B ((m + 2) - 1)) ∈ dS x)
    (hdrop : (dS y).card + 2 ≤ (dS x).card) :
    intSingletonsVec y + 1 ≤ intSingletonsVec x := by
  rcases (List.Vector.mem_dS x y).mp hy with ⟨i, _, h_sdel⟩
  have h_val : y.val = List.sDel x.val i := congrArg Subtype.val h_sdel
  have h_r : runsList (List.sDel x.val i) + 2 ≤ runsList x.val := by
    rw [← h_val, ← dS_card_eq_runsList y, ← dS_card_eq_runsList x]
    exact hdrop
  unfold intSingletonsVec
  rw [h_val]
  exact intSingletons_sDel_add_one_le_of_runs_drop_two x.val i h_r

private lemma u2_cover_alg_s1 (k : Nat) :
    (1 : Rat) ≤
      (1 : Rat) / ((k + 1 : Nat) : Rat) +
        ((k + 2 : Nat) : Rat) *
          ((1 : Rat) / ((k + 3 : Nat) : Rat) -
            (2 : Rat) /
              (((k + 2 : Nat) : Rat) * ((k + 3 : Nat) : Rat) * ((k + 4 : Nat) : Rat))) := by
  have h1 : ((k + 1 : Nat) : Rat) ≠ 0 := by positivity
  have h2 : ((k + 2 : Nat) : Rat) ≠ 0 := by positivity
  have h3 : ((k + 3 : Nat) : Rat) ≠ 0 := by positivity
  have h4 : ((k + 4 : Nat) : Rat) ≠ 0 := by positivity
  have h_id :
      (1 : Rat) / ((k + 1 : Nat) : Rat) +
        ((k + 2 : Nat) : Rat) *
          ((1 : Rat) / ((k + 3 : Nat) : Rat) -
            (2 : Rat) /
              (((k + 2 : Nat) : Rat) * ((k + 3 : Nat) : Rat) * ((k + 4 : Nat) : Rat))) - 1 =
      (6 : Rat) /
        (((k + 1 : Nat) : Rat) * ((k + 3 : Nat) : Rat) * ((k + 4 : Nat) : Rat)) := by
    field_simp [h1, h2, h3, h4]
    push_cast
    ring
  have h_nn : (0 : Rat) ≤
      (6 : Rat) /
        (((k + 1 : Nat) : Rat) * ((k + 3 : Nat) : Rat) * ((k + 4 : Nat) : Rat)) := by
    positivity
  linarith

private lemma u2_cover_alg_s2 (d e : Nat) :
    (1 : Rat) ≤
      ((d + 2 : Nat) : Rat) *
        ((1 : Rat) / ((d + e + 2 : Nat) : Rat) -
          (2 * (d : Rat)) /
            (((d + e + 2 : Nat) : Rat) * ((d + e + 3 : Nat) : Rat) *
              ((d + e + 4 : Nat) : Rat))) +
      ((e + 2 : Nat) : Rat) *
        ((1 : Rat) / ((d + e + 4 : Nat) : Rat) -
          (2 * ((d + 2 : Nat) : Rat)) /
            (((d + e + 3 : Nat) : Rat) * ((d + e + 4 : Nat) : Rat) *
              ((d + e + 5 : Nat) : Rat))) := by
  have h1 : ((d + e + 2 : Nat) : Rat) ≠ 0 := by positivity
  have h2 : ((d + e + 3 : Nat) : Rat) ≠ 0 := by positivity
  have h3 : ((d + e + 4 : Nat) : Rat) ≠ 0 := by positivity
  have h4 : ((d + e + 5 : Nat) : Rat) ≠ 0 := by positivity
  have h_id :
      ((d + 2 : Nat) : Rat) *
        ((1 : Rat) / ((d + e + 2 : Nat) : Rat) -
          (2 * (d : Rat)) /
            (((d + e + 2 : Nat) : Rat) * ((d + e + 3 : Nat) : Rat) *
              ((d + e + 4 : Nat) : Rat))) +
      ((e + 2 : Nat) : Rat) *
        ((1 : Rat) / ((d + e + 4 : Nat) : Rat) -
          (2 * ((d + 2 : Nat) : Rat)) /
            (((d + e + 3 : Nat) : Rat) * ((d + e + 4 : Nat) : Rat) *
              ((d + e + 5 : Nat) : Rat))) - 1 =
      (2 * ((d + 2 : Nat) : Rat) * ((d + 4 * e + 11 : Nat) : Rat)) /
        (((d + e + 2 : Nat) : Rat) * ((d + e + 3 : Nat) : Rat) *
          ((d + e + 4 : Nat) : Rat) * ((d + e + 5 : Nat) : Rat)) := by
    field_simp [h1, h2, h3, h4]
    push_cast
    ring
  have h_nn : (0 : Rat) ≤
      (2 * ((d + 2 : Nat) : Rat) * ((d + 4 * e + 11 : Nat) : Rat)) /
        (((d + e + 2 : Nat) : Rat) * ((d + e + 3 : Nat) : Rat) *
          ((d + e + 4 : Nat) : Rat) * ((d + e + 5 : Nat) : Rat)) := by
    positivity
  linarith

/-- **Universal All-`n` Fractional Cover Feasibility of `u2Potential` (`∀ 1 ≤ n`):**
For every `1 ≤ n` and every `x ∈ {0, 1}^n`, `1 ≤ ∑ y ∈ dS x, u2Potential y`. -/
theorem u2Potential_cover_all {n : Nat} (hn : 1 ≤ n) (x : List.Vector B n) :
    (1 : Rat) ≤ ∑ y ∈ dS x, u2Potential y := by
  cases n with
  | zero => omega
  | succ m0 =>
    cases m0 with
    | zero =>
      have h_each : ∀ y ∈ dS x, (1 : Rat) ≤ u2Potential y := by
        intro y _
        have hs0 : intSingletonsVec y = 0 := by
          rcases y with ⟨_ | _, hlen⟩
          · rfl
          · simp at hlen
        have hr1 : (dS y).card = 1 := dS_card_zero y
        unfold u2Potential u2Formula
        rw [hs0, hr1]
        split_ifs with h_bad
        · omega
        · norm_num
      have hx_pos : 1 ≤ (dS x).card := dS_card_pos x
      calc
        (1 : Rat) ≤ ((dS x).card : Rat) * 1 := by
          have : (1 : Rat) ≤ ((dS x).card : Rat) := by exact_mod_cast hx_pos
          linarith
        _ = ∑ _y ∈ dS x, (1 : Rat) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ dS x, u2Potential y := Finset.sum_le_sum h_each
    | succ m =>
      let r := (dS x).card
      let s := intSingletonsVec x
      by_cases hs0 : s = 0
      · have hr_pos : (0 : Rat) < (r : Rat) := by exact_mod_cast dS_card_pos x
        have hr_ne : (r : Rat) ≠ 0 := ne_of_gt hr_pos
        have h_each : ∀ y ∈ dS x, (1 : Rat) / (r : Rat) ≤ u2Potential y := by
          intro y hy
          have hs_y : intSingletonsVec y ≤ 1 := by
            have h1 := vec_intSingletons_le_succ x hy
            omega
          unfold u2Potential u2Formula
          split_ifs with h_bad
          · omega
          · rw [sub_zero]
            have hy_pos : (0 : Rat) < ((dS y).card : Rat) := by
              exact_mod_cast dS_card_pos y
            have h_le : ((dS y).card : Rat) ≤ (r : Rat) := by
              exact_mod_cast dS_card_le_of_mem_dS x hy
            exact one_div_le_one_div_of_le hy_pos h_le
        calc
          (1 : Rat) = (r : Rat) * ((1 : Rat) / (r : Rat)) := by field_simp [hr_ne]
          _ = ∑ _y ∈ dS x, (1 : Rat) / (r : Rat) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ dS x, u2Potential y := Finset.sum_le_sum h_each
      · have hs1 : 1 ≤ s := by omega
        have h_sr : s + 2 ≤ r := by
          change intSingletons x.val + 2 ≤ (dS x).card
          rw [dS_card_eq_runsList x]
          exact intSingletons_add_two_le_runsList x.val hs1
        let D : Finset (List.Vector B (m + 1)) := dS x
        let D₂ := D.filter (fun y : List.Vector B (m + 1) => (dS y).card + 2 = r)
        let Dr := D.filter (fun y : List.Vector B (m + 1) => ¬ ((dS y).card + 2 = r))
        have h_sum_split :
            (∑ y ∈ dS x, u2Potential y) =
              (∑ y ∈ D₂, u2Potential y) + (∑ y ∈ Dr, u2Potential y) := by
          change (∑ y ∈ D, u2Potential y) = _
          exact (Finset.sum_filter_add_sum_filter_not D
            (fun y : List.Vector B (m + 1) => (dS y).card + 2 = r) _).symm
        have hD₂_card : D₂.card = s := card_dS_runs_drop_two_eq_intSingletons x
        have hDr_card : Dr.card = r - s := by
          have h_tot : D₂.card + Dr.card = r :=
            Finset.card_filter_add_card_filter_not _
          omega
        rw [h_sum_split]
        by_cases hs_eq1 : s = 1
        · have hD₂_each : ∀ y ∈ D₂,
              (1 : Rat) / (((r - 2 : Nat) : Rat)) ≤ u2Potential y := by
            intro y hy
            simp only [D₂, Finset.mem_filter] at hy
            have hy_mem : (y : List.Vector B ((m + 2) - 1)) ∈ dS x := hy.1
            have hs_y : intSingletonsVec y + 1 ≤ s :=
              vec_intSingletons_drop_of_runs_drop_two x hy_mem (by omega)
            have hr_y : (dS y).card = r - 2 := by omega
            unfold u2Potential u2Formula
            rw [hr_y]
            split_ifs with h_bad
            · omega
            · linarith
          have hDr_each : ∀ y ∈ Dr,
              (1 : Rat) / (r : Rat) -
                (2 : Rat) / (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat)) ≤
              u2Potential y := by
            intro y hy
            simp only [Dr, Finset.mem_filter] at hy
            have hy_mem : (y : List.Vector B ((m + 2) - 1)) ∈ dS x := hy.1
            have h_low : r ≤ (dS y).card + 2 := dS_card_le_add_two_of_mem_dS x hy_mem
            have h_up : (dS y).card ≤ r := dS_card_le_of_mem_dS x hy_mem
            have hr_ge : r - 1 ≤ (dS y).card := by omega
            have hs_y : intSingletonsVec y ≤ 2 := by
              have h1 : intSingletonsVec y ≤ s + 1 := vec_intSingletons_le_succ x hy_mem
              omega
            have h_inv : (1 : Rat) / (r : Rat) ≤ (1 : Rat) / ((dS y).card : Rat) := by
              have hy_pos : (0 : Rat) < ((dS y).card : Rat) := by
                exact_mod_cast dS_card_pos y
              exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast h_up)
            have hd1 : (0 : Rat) <
                ((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat) := by
              have p1 : (0 : Rat) < ((r - 1 : Nat) : Rat) := by
                exact_mod_cast (show 0 < r - 1 by omega)
              have p2 : (0 : Rat) < (r : Rat) := by
                exact_mod_cast (show 0 < r by omega)
              positivity
            unfold u2Potential u2Formula
            split_ifs with hs2
            · have hs_eq2 : intSingletonsVec y = 2 := by omega
              rw [hs_eq2]
              have h_pen :
                  (2 * ((2 - 1 : Nat) : Rat)) /
                    (((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
                      (((dS y).card : Rat) + 2)) ≤
                  (2 : Rat) /
                    (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat)) := by
                have hd2 : (0 : Rat) <
                    ((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
                      (((dS y).card : Rat) + 2) := by
                  have : (0 : Rat) < ((dS y).card : Rat) := by
                    exact_mod_cast dS_card_pos y
                  positivity
                rw [div_le_div_iff₀ hd2 hd1]
                have h_r1 : ((r - 1 : Nat) : Rat) ≤ ((dS y).card : Rat) := by
                  exact_mod_cast hr_ge
                have h_r2 : (r : Rat) ≤ ((dS y).card : Rat) + 1 := by
                  have : r ≤ (dS y).card + 1 := by omega
                  exact_mod_cast this
                have h_r3 : ((r + 1 : Nat) : Rat) ≤ ((dS y).card : Rat) + 2 := by
                  have : r + 1 ≤ (dS y).card + 2 := by omega
                  exact_mod_cast this
                have hp1 : ((r - 1 : Nat) : Rat) * (r : Rat) ≤
                    ((dS y).card : Rat) * (((dS y).card : Rat) + 1) :=
                  mul_le_mul h_r1 h_r2 (by positivity) (by positivity)
                have hp2 :
                    ((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat) ≤
                      ((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
                        (((dS y).card : Rat) + 2) :=
                  mul_le_mul hp1 h_r3 (by positivity) (by positivity)
                push_cast at hp2 ⊢
                linarith
              linarith
            · have h_nonneg : (0 : Rat) ≤
                  (2 : Rat) /
                    (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat)) :=
                div_nonneg (by positivity) (le_of_lt hd1)
              linarith
          have h_s1 : (∑ y ∈ D₂, u2Potential y) ≥
              (1 : Rat) / ((r - 2 : Nat) : Rat) := by
            calc
              (∑ y ∈ D₂, u2Potential y)
                ≥ ∑ _y ∈ D₂, (1 : Rat) / ((r - 2 : Nat) : Rat) :=
                  Finset.sum_le_sum hD₂_each
              _ = (D₂.card : Rat) * ((1 : Rat) / ((r - 2 : Nat) : Rat)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (1 : Rat) / ((r - 2 : Nat) : Rat) := by
                  rw [hD₂_card, hs_eq1]
                  ring
          have h_s2 : (∑ y ∈ Dr, u2Potential y) ≥
              ((r - 1 : Nat) : Rat) *
                ((1 : Rat) / (r : Rat) -
                  (2 : Rat) /
                    (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat))) := by
            calc
              (∑ y ∈ Dr, u2Potential y)
                ≥ ∑ _y ∈ Dr,
                    ((1 : Rat) / (r : Rat) -
                      (2 : Rat) /
                        (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat))) :=
                  Finset.sum_le_sum hDr_each
              _ = (Dr.card : Rat) *
                    ((1 : Rat) / (r : Rat) -
                      (2 : Rat) /
                        (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((r - 1 : Nat) : Rat) *
                    ((1 : Rat) / (r : Rat) -
                      (2 : Rat) /
                        (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat))) := by
                  rw [hDr_card, hs_eq1]
          obtain ⟨k, hk⟩ : ∃ k : Nat, r = k + 3 := ⟨r - 3, by omega⟩
          have h_alg :
              (1 : Rat) ≤
                (1 : Rat) / ((r - 2 : Nat) : Rat) +
                  ((r - 1 : Nat) : Rat) *
                    ((1 : Rat) / (r : Rat) -
                      (2 : Rat) /
                        (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat))) := by
            rw [hk]
            simp only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
            rw [show (k + 3 + 1 : Nat) = k + 4 by omega]
            exact u2_cover_alg_s1 k
          linarith
        · have hs2 : 2 ≤ s := by omega
          let bD₂ : Rat :=
            (1 : Rat) / ((r - 2 : Nat) : Rat) -
              (2 * ((s - 2 : Nat) : Rat)) /
                (((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat))
          let bDr : Rat :=
            (1 : Rat) / (r : Rat) -
              (2 * (s : Rat)) /
                (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat))
          have hD₂_each : ∀ y ∈ D₂, bD₂ ≤ u2Potential y := by
            intro y hy
            simp only [D₂, Finset.mem_filter] at hy
            have hy_mem : (y : List.Vector B ((m + 2) - 1)) ∈ dS x := hy.1
            have hs_y : intSingletonsVec y + 1 ≤ s :=
              vec_intSingletons_drop_of_runs_drop_two x hy_mem (by omega)
            have hr_y : (dS y).card = r - 2 := by omega
            unfold u2Potential
            rw [hr_y]
            change (1 : Rat) / ((r - 2 : Nat) : Rat) -
              (2 * ((s - 2 : Nat) : Rat)) /
                (((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat)) ≤
              u2Formula (r - 2) (intSingletonsVec y)
            unfold u2Formula
            have hr1_eq : r - 2 + 1 = r - 1 := by omega
            have hr2_eq : r - 2 + 2 = r := by omega
            have hd_pos : (0 : Rat) <
                ((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat) := by
              have p1 : (0 : Rat) < ((r - 2 : Nat) : Rat) := by
                exact_mod_cast (show 0 < r - 2 by omega)
              have p2 : (0 : Rat) < ((r - 1 : Nat) : Rat) := by
                exact_mod_cast (show 0 < r - 1 by omega)
              have p3 : (0 : Rat) < (r : Rat) := by
                exact_mod_cast (show 0 < r by omega)
              positivity
            split_ifs with hsy2
            · have h_num : ((intSingletonsVec y - 1 : Nat) : Rat) ≤ ((s - 2 : Nat) : Rat) := by
                have : intSingletonsVec y - 1 ≤ s - 2 := by omega
                exact_mod_cast this
              have h_den_eq :
                  (((r - 2 : Nat) : Rat) * (((r - 2 : Nat) : Rat) + 1) *
                    (((r - 2 : Nat) : Rat) + 2)) =
                  ((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat) := by
                have e1 : (((r - 2 : Nat) : Rat) + 1) = ((r - 1 : Nat) : Rat) := by
                  rw [← hr1_eq]
                  push_cast
                  ring
                have e2 : (((r - 2 : Nat) : Rat) + 2) = (r : Rat) := by
                  rw [← hr2_eq]
                  push_cast
                  ring
                rw [e1, e2]
              rw [h_den_eq]
              have h_div :
                  (2 * ((intSingletonsVec y - 1 : Nat) : Rat)) /
                    (((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat)) ≤
                  (2 * ((s - 2 : Nat) : Rat)) /
                    (((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat)) :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
              linarith
            · have h_nn : (0 : Rat) ≤
                  (2 * ((s - 2 : Nat) : Rat)) /
                    (((r - 2 : Nat) : Rat) * ((r - 1 : Nat) : Rat) * (r : Rat)) :=
                div_nonneg (by positivity) (le_of_lt hd_pos)
              linarith
          have hDr_each : ∀ y ∈ Dr, bDr ≤ u2Potential y := by
            intro y hy
            simp only [Dr, Finset.mem_filter] at hy
            have hy_mem : (y : List.Vector B ((m + 2) - 1)) ∈ dS x := hy.1
            have h_low : r ≤ (dS y).card + 2 := dS_card_le_add_two_of_mem_dS x hy_mem
            have h_up : (dS y).card ≤ r := dS_card_le_of_mem_dS x hy_mem
            have hr_ge : r - 1 ≤ (dS y).card := by omega
            have hs_y : intSingletonsVec y ≤ s + 1 := vec_intSingletons_le_succ x hy_mem
            have h_inv : (1 : Rat) / (r : Rat) ≤ (1 : Rat) / ((dS y).card : Rat) := by
              have hy_pos : (0 : Rat) < ((dS y).card : Rat) := by
                exact_mod_cast dS_card_pos y
              exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast h_up)
            have hd1 : (0 : Rat) <
                ((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat) := by
              have p1 : (0 : Rat) < ((r - 1 : Nat) : Rat) := by
                exact_mod_cast (show 0 < r - 1 by omega)
              have p2 : (0 : Rat) < (r : Rat) := by
                exact_mod_cast (show 0 < r by omega)
              positivity
            change (1 : Rat) / (r : Rat) -
              (2 * (s : Rat)) /
                (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat)) ≤
              u2Formula (dS y).card (intSingletonsVec y)
            unfold u2Formula
            split_ifs with hsy2
            · have hd2 : (0 : Rat) <
                  ((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
                    (((dS y).card : Rat) + 2) := by
                have : (0 : Rat) < ((dS y).card : Rat) := by
                  exact_mod_cast dS_card_pos y
                positivity
              have h_pen :
                  (2 * ((intSingletonsVec y - 1 : Nat) : Rat)) /
                    (((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
                      (((dS y).card : Rat) + 2)) ≤
                  (2 * (s : Rat)) /
                    (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat)) := by
                rw [div_le_div_iff₀ hd2 hd1]
                have h_num : ((intSingletonsVec y - 1 : Nat) : Rat) ≤ (s : Rat) := by
                  have : intSingletonsVec y - 1 ≤ s := by omega
                  exact_mod_cast this
                have h_r1 : ((r - 1 : Nat) : Rat) ≤ ((dS y).card : Rat) := by
                  exact_mod_cast hr_ge
                have h_r2 : (r : Rat) ≤ ((dS y).card : Rat) + 1 := by
                  have : r ≤ (dS y).card + 1 := by omega
                  exact_mod_cast this
                have h_r3 : ((r + 1 : Nat) : Rat) ≤ ((dS y).card : Rat) + 2 := by
                  have : r + 1 ≤ (dS y).card + 2 := by omega
                  exact_mod_cast this
                have hp1 : ((r - 1 : Nat) : Rat) * (r : Rat) ≤
                    ((dS y).card : Rat) * (((dS y).card : Rat) + 1) :=
                  mul_le_mul h_r1 h_r2 (by positivity) (by positivity)
                have hp2 :
                    ((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat) ≤
                      ((dS y).card : Rat) * (((dS y).card : Rat) + 1) *
                        (((dS y).card : Rat) + 2) :=
                  mul_le_mul hp1 h_r3 (by positivity) (by positivity)
                have h_2num : (2 : Rat) * ((intSingletonsVec y - 1 : Nat) : Rat) ≤
                    (2 : Rat) * (s : Rat) := by linarith
                exact mul_le_mul h_2num hp2 (le_of_lt hd1) (by positivity)
              linarith
            · have h_nn : (0 : Rat) ≤
                  (2 * (s : Rat)) /
                    (((r - 1 : Nat) : Rat) * (r : Rat) * ((r + 1 : Nat) : Rat)) :=
                div_nonneg (by positivity) (le_of_lt hd1)
              linarith
          have h_s1 : (s : Rat) * bD₂ ≤ ∑ y ∈ D₂, u2Potential y := by
            calc
              (s : Rat) * bD₂ = (D₂.card : Rat) * bD₂ := by rw [hD₂_card]
              _ = ∑ _y ∈ D₂, bD₂ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ y ∈ D₂, u2Potential y := Finset.sum_le_sum hD₂_each
          have h_s2 : ((r - s : Nat) : Rat) * bDr ≤ ∑ y ∈ Dr, u2Potential y := by
            calc
              ((r - s : Nat) : Rat) * bDr = (Dr.card : Rat) * bDr := by rw [hDr_card]
              _ = ∑ _y ∈ Dr, bDr := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ y ∈ Dr, u2Potential y := Finset.sum_le_sum hDr_each
          obtain ⟨d, hd⟩ : ∃ d : Nat, s = d + 2 := ⟨s - 2, by omega⟩
          obtain ⟨e, he⟩ : ∃ e : Nat, r = d + e + 4 := ⟨r - s - 2, by omega⟩
          have h_alg : (1 : Rat) ≤ (s : Rat) * bD₂ + ((r - s : Nat) : Rat) * bDr := by
            dsimp [bD₂, bDr]
            rw [hd, he]
            simp only [show d + e + 4 - 2 = d + e + 2 by omega,
              show d + e + 4 - 1 = d + e + 3 by omega,
              show d + 2 - 2 = d by omega,
              show d + e + 4 - (d + 2) = e + 2 by omega]
            rw [show (d + e + 4 + 1 : Nat) = d + e + 5 by omega]
            exact u2_cover_alg_s2 d e
          linarith

/-- **All-`n` Second-Order Interior-Singleton Harmonic LYM Upper Bound (`∀ 1 ≤ n`):**
Every single-deletion-correcting code `C ⊆ {0, 1}^n` satisfies
`(C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u2Potential y`. -/
theorem second_order_harmonic_lp_bound {n : Nat} (hn : 1 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u2Potential y :=
  lp_fractional_cover_bound C hC u2Potential
    (fun y => u2Potential_nonneg y) (u2Potential_cover_all hn)

/-! ### Closed-Form Exponential Saving (`6 ≤ n`) via Alternating 5-Prefix Embedding -/

private def flipB : B → B
  | B.O => B.I
  | B.I => B.O

private def alt5Embed (k : Nat) (p : B × List.Vector B k) : List.Vector B (k + 5) :=
  p.1 ::ᵥ flipB p.1 ::ᵥ p.1 ::ᵥ flipB p.1 ::ᵥ p.1 ::ᵥ p.2

private lemma alt5Embed_inj (k : Nat) : Function.Injective (alt5Embed k) := by
  rintro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ h
  have hb : b₁ = b₂ := by
    have h0 := congrArg List.Vector.head h
    simpa [alt5Embed] using h0
  subst hb
  have hw : w₁ = w₂ := by
    have h1 := congrArg List.Vector.tail h
    have h2 := congrArg List.Vector.tail h1
    have h3 := congrArg List.Vector.tail h2
    have h4 := congrArg List.Vector.tail h3
    have h5 := congrArg List.Vector.tail h4
    simpa [alt5Embed] using h5
  subst hw
  rfl

private lemma card_univ_prod_vec (k : Nat) :
    (Finset.univ : Finset (B × List.Vector B k)).card = 2 ^ (k + 1) := by
  rw [Finset.card_univ, Fintype.card_prod, B.card_B]
  have hv : Fintype.card (List.Vector B k) = 2 ^ k := by
    rw [Fintype.card_congr (Equiv.vectorEquivFin B k), Fintype.card_fun,
      B.card_B, Fintype.card_fin]
  rw [hv, Nat.pow_succ]
  ring

private lemma intSingletons_alt5Embed (k : Nat) (p : B × List.Vector B k) :
    3 ≤ intSingletonsVec (alt5Embed k p) := by
  rcases p with ⟨b, w⟩
  unfold intSingletonsVec alt5Embed
  cases b <;>
  · change 3 ≤ intSingletons (_ :: _ :: _ :: _ :: _ :: w.val)
    dsimp [flipB, intSingletons]
    omega

private lemma u2_penalty_nonneg {m : Nat} (y : List.Vector B (m + 1)) :
    (0 : Rat) ≤ (1 : Rat) / ((dS y).card : Rat) - u2Potential y := by
  unfold u2Potential u2Formula
  split_ifs with hs
  · rw [sub_sub_cancel]
    positivity
  · simp

private lemma u2_penalty_ge_on_alt5 (k : Nat) (p : B × List.Vector B k) :
    (4 : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) ≤
      (1 : Rat) / ((dS (alt5Embed k p)).card : Rat) - u2Potential (alt5Embed k p) := by
  let y := alt5Embed k p
  have hs3 : 3 ≤ intSingletonsVec y := intSingletons_alt5Embed k p
  have hr_le : (dS y).card ≤ k + 5 := dS_card_le_vec_length y
  have hr_pos : 0 < (dS y).card := dS_card_pos y
  change (4 : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) ≤
    (1 : Rat) / ((dS y).card : Rat) - u2Formula (dS y).card (intSingletonsVec y)
  unfold u2Formula
  split_ifs with hs2
  · rw [sub_sub_cancel]
    have hd1 : (0 : Rat) < (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) := by positivity
    have hd2 : (0 : Rat) <
        ((dS y).card : Rat) * (((dS y).card : Rat) + 1) * (((dS y).card : Rat) + 2) := by
      have : (0 : Rat) < ((dS y).card : Rat) := by exact_mod_cast hr_pos
      positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have h_num : (4 : Rat) ≤ 2 * ((intSingletonsVec y - 1 : Nat) : Rat) := by
      have : 2 ≤ intSingletonsVec y - 1 := by omega
      have h_c : (2 : Rat) ≤ ((intSingletonsVec y - 1 : Nat) : Rat) := by exact_mod_cast this
      linarith
    have hr1 : ((dS y).card : Rat) ≤ ((k + 5 : Nat) : Rat) := by exact_mod_cast hr_le
    have hr2 : ((dS y).card : Rat) + 1 ≤ ((k + 6 : Nat) : Rat) := by
      have : (dS y).card + 1 ≤ k + 6 := by omega
      exact_mod_cast this
    have hr3 : ((dS y).card : Rat) + 2 ≤ ((k + 7 : Nat) : Rat) := by
      have : (dS y).card + 2 ≤ k + 7 := by omega
      exact_mod_cast this
    have hp1 : ((dS y).card : Rat) * (((dS y).card : Rat) + 1) ≤
        ((k + 5 : Nat) : Rat) * ((k + 6 : Nat) : Rat) :=
      mul_le_mul hr1 hr2 (by positivity) (by positivity)
    have hp2 :
        ((dS y).card : Rat) * (((dS y).card : Rat) + 1) * (((dS y).card : Rat) + 2) ≤
          ((k + 5 : Nat) : Rat) * ((k + 6 : Nat) : Rat) * ((k + 7 : Nat) : Rat) :=
      mul_le_mul hp1 hr3 (by positivity) (by positivity)
    have hp2' :
        ((dS y).card : Rat) * (((dS y).card : Rat) + 1) * (((dS y).card : Rat) + 2) ≤
          (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) := by
      push_cast at hp2 ⊢
      exact hp2
    exact mul_le_mul h_num hp2' (le_of_lt hd2) (by positivity)
  · omega

/-- **Closed-Form Exponential Saving over Kulkarni–Kiyavash (`∀ 6 ≤ n`):**
Summing `u2Potential` over `{0, 1}^{n - 1}` subtracts at least
`2^(n - 3) / ((n - 1) * n * (n + 1))` from `(2^n - 2) / (n - 1)`. -/
theorem second_order_harmonic_exponential_saving {n : Nat} (hn : 6 ≤ n) :
    (∑ y : List.Vector B (n - 1), u2Potential y) ≤
      ((2 ^ n - 2 : Nat) : Rat) / ((n - 1 : Nat) : Rat) -
        ((2 ^ (n - 3) : Nat) : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 6 := ⟨n - 6, by omega⟩
  change (∑ y : List.Vector B (k + 5), u2Potential y) ≤
    ((2 ^ (k + 6) - 2 : Nat) : Rat) / ((k + 5 : Nat) : Rat) -
      ((2 ^ (k + 3) : Nat) : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat)
  let S_alt := (Finset.univ : Finset (B × List.Vector B k)).image (alt5Embed k)
  have h_card : S_alt.card = 2 ^ (k + 1) := by
    rw [Finset.card_image_of_injective _ (alt5Embed_inj k), card_univ_prod_vec k]
  have h_pen_sum :
      ((2 ^ (k + 3) : Nat) : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) ≤
        ∑ y : List.Vector B (k + 5),
          ((1 : Rat) / ((dS y).card : Rat) - u2Potential y) := by
    have h_on_alt : ∀ y ∈ S_alt,
        (4 : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) ≤
          (1 : Rat) / ((dS y).card : Rat) - u2Potential y := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨p, _, rfl⟩
      exact u2_penalty_ge_on_alt5 k p
    calc
      ((2 ^ (k + 3) : Nat) : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat)
        = ((2 ^ (k + 1) : Nat) : Rat) *
            ((4 : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat)) := by
          have h_pow : 2 ^ (k + 3) = 2 ^ (k + 1) * 4 := by
            rw [show k + 3 = (k + 1) + 2 by omega, Nat.pow_add]
          rw [h_pow]
          push_cast
          ring
      _ = (S_alt.card : Rat) *
            ((4 : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat)) := by
          rw [h_card]
      _ = ∑ _y ∈ S_alt,
            (4 : Rat) / (((k + 5) * (k + 6) * (k + 7) : Nat) : Rat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S_alt, ((1 : Rat) / ((dS y).card : Rat) - u2Potential y) :=
          Finset.sum_le_sum h_on_alt
      _ ≤ ∑ y : List.Vector B (k + 5),
            ((1 : Rat) / ((dS y).card : Rat) - u2Potential y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => u2_penalty_nonneg y)
  rw [Finset.sum_sub_distrib] at h_pen_sum
  have h_kk := harmonic_run_sum_closed_form (k + 4)
  change (∑ y : List.Vector B (k + 5), (1 : Rat) / ((dS y).card : Rat)) =
    ((2 ^ (k + 6) - 2 : Nat) : Rat) / ((k + 5 : Nat) : Rat) at h_kk
  linarith

/-- **Closed-Form Second-Order Exponential Saving Bound on `|C|` (`∀ 6 ≤ n`):** -/
theorem second_order_harmonic_closed_form_bound {n : Nat} (hn : 6 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤
      ((2 ^ n - 2 : Nat) : Rat) / ((n - 1 : Nat) : Rat) -
        ((2 ^ (n - 3) : Nat) : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat) :=
  le_trans (second_order_harmonic_lp_bound (by omega) C hC)
    (second_order_harmonic_exponential_saving hn)

/-- **`(n - 1)`-Scaled Second-Order Bound (`Ω(2^n / n^2)` Saving, `∀ 6 ≤ n`):** -/
theorem second_order_harmonic_scaled_bound {n : Nat} (hn : 6 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    ((n - 1 : Nat) : Rat) * (C.card : Rat) ≤
      ((2 ^ n - 2 : Nat) : Rat) -
        ((2 ^ (n - 3) : Nat) : Rat) / ((n * (n + 1) : Nat) : Rat) := by
  have h := second_order_harmonic_closed_form_bound hn C hC
  have hn1_pos : (0 : Rat) < ((n - 1 : Nat) : Rat) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have hn1_ne : ((n - 1 : Nat) : Rat) ≠ 0 := ne_of_gt hn1_pos
  have hn_ne : ((n : Nat) : Rat) ≠ 0 := by positivity
  have hn_succ_ne : ((n + 1 : Nat) : Rat) ≠ 0 := by positivity
  have h_mul := mul_le_mul_of_nonneg_left h (le_of_lt hn1_pos)
  have h_rhs :
      ((n - 1 : Nat) : Rat) *
        (((2 ^ n - 2 : Nat) : Rat) / ((n - 1 : Nat) : Rat) -
          ((2 ^ (n - 3) : Nat) : Rat) / (((n - 1) * n * (n + 1) : Nat) : Rat)) =
      ((2 ^ n - 2 : Nat) : Rat) -
        ((2 ^ (n - 3) : Nat) : Rat) / ((n * (n + 1) : Nat) : Rat) := by
    push_cast
    field_simp [hn1_ne, hn_ne, hn_succ_ne]
  linarith

/-! ### Pure-Kernel `O(n^3)` DP Evaluator & Strict `8 ≤ n` Dominance -/

private abbrev StateKey := B × B × Nat × Nat

private def bEq : B → B → Bool
  | B.O, B.O => true
  | B.I, B.I => true
  | _, _ => false

private lemma bEq_iff (a b : B) : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private def keyEq : StateKey → StateKey → Bool
  | (a1, b1, r1, s1), (a2, b2, r2, s2) =>
    bEq a1 a2 && bEq b1 b2 && Nat.beq r1 r2 && Nat.beq s1 s2

private lemma keyEq_iff (k1 k2 : StateKey) : keyEq k1 k2 = true ↔ k1 = k2 := by
  rcases k1 with ⟨a1, b1, r1, s1⟩
  rcases k2 with ⟨a2, b2, r2, s2⟩
  simp [keyEq, bEq_iff, Nat.beq_eq, and_assoc]

private def insertState (k : StateKey) (c : Nat) :
    List (StateKey × Nat) → List (StateKey × Nat)
  | [] => [(k, c)]
  | (k', c') :: rest =>
    cond (keyEq k k') ((k', c' + c) :: rest) ((k', c') :: insertState k c rest)

private def stepKey (a : B) : StateKey → StateKey
  | (b1, b2, r, s) =>
    (a, b1,
     (cond (bEq a b1) 0 1) + r,
     (cond ((!(bEq a b1)) && (!(bEq b1 b2))) 1 0) + s)

private def stepStates : List (StateKey × Nat) → List (StateKey × Nat)
  | [] => []
  | (k, c) :: rest =>
    insertState (stepKey B.O k) c (insertState (stepKey B.I k) c (stepStates rest))

private def dpStates : Nat → List (StateKey × Nat)
  | 0 => [((B.O, B.O, 1, 0), 1), ((B.O, B.I, 2, 0), 1),
          ((B.I, B.O, 2, 0), 1), ((B.I, B.I, 1, 0), 1)]
  | k + 1 => stepStates (dpStates k)

private def evalStates (F : StateKey → Rat) : List (StateKey × Nat) → Rat
  | [] => 0
  | (k, c) :: rest => (c : Rat) * F k + evalStates F rest

private lemma evalStates_insertState (F : StateKey → Rat) (k : StateKey) (c : Nat) :
    ∀ (L : List (StateKey × Nat)),
      evalStates F (insertState k c L) = (c : Rat) * F k + evalStates F L
  | [] => by simp [insertState, evalStates]
  | (k', c') :: rest => by
    dsimp [insertState]
    cases h_eq : keyEq k k'
    · dsimp [evalStates]
      rw [evalStates_insertState F k c rest]
      ring
    · have hk : k = k' := (keyEq_iff k k').mp h_eq
      subst hk
      dsimp [evalStates]
      push_cast
      ring

private lemma evalStates_stepStates (F : StateKey → Rat) :
    ∀ (L : List (StateKey × Nat)),
      evalStates F (stepStates L) =
        evalStates (fun k => F (stepKey B.O k) + F (stepKey B.I k)) L
  | [] => rfl
  | (k, c) :: rest => by
    dsimp [stepStates, evalStates]
    rw [evalStates_insertState, evalStates_insertState, evalStates_stepStates F rest]
    ring

private def firstBit {m : Nat} : List.Vector B (m + 1) → B
  | ⟨a :: _, _⟩ => a

private def secondBit {k : Nat} : List.Vector B (k + 2) → B
  | ⟨_ :: b :: _, _⟩ => b

private def vecKey {k : Nat} (y : List.Vector B (k + 2)) : StateKey :=
  (firstBit y, secondBit y, (dS y).card, intSingletonsVec y)

private lemma vecKey_cons {k : Nat} (a : B) (y : List.Vector B (k + 2)) :
    vecKey (a ::ᵥ y) = stepKey a (vecKey y) := by
  rcases y with ⟨_ | ⟨b, _ | ⟨c, xs⟩⟩, hlen⟩
  · simp at hlen
  · simp at hlen
  · unfold vecKey stepKey
    have hr1 : (dS (a ::ᵥ (⟨b :: c :: xs, hlen⟩ : List.Vector B (k + 2)))).card =
        runsList (a :: b :: c :: xs) := dS_card_eq_runsList _
    have hr2 : (dS (⟨b :: c :: xs, hlen⟩ : List.Vector B (k + 2))).card =
        runsList (b :: c :: xs) := dS_card_eq_runsList _
    rw [hr1, hr2]
    cases a <;> cases b <;> cases c <;> rfl

private lemma cons_vec_inj {m : Nat} (b : B) :
    Function.Injective (fun z : List.Vector B m => b ::ᵥ z) := by
  intro z₁ z₂ h
  have h_tl := congrArg List.Vector.tail h
  simpa using h_tl

private lemma sum_vec_cons_split {m : Nat} (g : List.Vector B (m + 1) → Rat) :
    (∑ y : List.Vector B (m + 1), g y) =
      (∑ z : List.Vector B m, g (B.O ::ᵥ z)) + (∑ z : List.Vector B m, g (B.I ::ᵥ z)) := by
  let S₀ := (Finset.univ : Finset (List.Vector B m)).image (fun z => B.O ::ᵥ z)
  let S₁ := (Finset.univ : Finset (List.Vector B m)).image (fun z => B.I ::ᵥ z)
  have h_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro y hy₀ hy₁
    rw [Finset.mem_image] at hy₀ hy₁
    rcases hy₀ with ⟨z₀, _, rfl⟩
    rcases hy₁ with ⟨z₁, _, h_eq⟩
    have h_hd : B.I = B.O := congrArg firstBit h_eq
    cases h_hd
  have h_univ : S₀ ∪ S₁ = Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S₀, S₁, Finset.mem_image]
    rcases y with ⟨_ | ⟨a, xs⟩, hlen⟩
    · simp at hlen
    · have hxs : xs.length = m := by
        simp only [List.length_cons] at hlen
        omega
      cases a
      · left
        exact ⟨⟨xs, hxs⟩, trivial, rfl⟩
      · right
        exact ⟨⟨xs, hxs⟩, trivial, rfl⟩
  rw [← h_univ, Finset.sum_union h_disj,
    Finset.sum_image (fun _ _ _ _ h => cons_vec_inj B.O h),
    Finset.sum_image (fun _ _ _ _ h => cons_vec_inj B.I h)]

private lemma sum_vec_zero (g : List.Vector B 0 → Rat) :
    (∑ z : List.Vector B 0, g z) = g List.Vector.nil := by
  have h_univ : (Finset.univ : Finset (List.Vector B 0)) = {List.Vector.nil} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases z with ⟨_ | _, hlen⟩
    · rfl
    · simp at hlen
  rw [h_univ, Finset.sum_singleton]

private lemma sum_vecKey_eq_evalStates :
    ∀ (k : Nat) (F : StateKey → Rat),
      (∑ y : List.Vector B (k + 2), F (vecKey y)) = evalStates F (dpStates k)
  | 0, F => by
    simp_rw [sum_vec_cons_split, sum_vec_zero]
    have hkOO : vecKey (B.O ::ᵥ B.O ::ᵥ List.Vector.nil) = (B.O, B.O, 1, 0) := by decide
    have hkOI : vecKey (B.O ::ᵥ B.I ::ᵥ List.Vector.nil) = (B.O, B.I, 2, 0) := by decide
    have hkIO : vecKey (B.I ::ᵥ B.O ::ᵥ List.Vector.nil) = (B.I, B.O, 2, 0) := by decide
    have hkII : vecKey (B.I ::ᵥ B.I ::ᵥ List.Vector.nil) = (B.I, B.I, 1, 0) := by decide
    rw [hkOO, hkOI, hkIO, hkII]
    dsimp [dpStates, evalStates]
    ring
  | k + 1, F => by
    rw [sum_vec_cons_split (fun y : List.Vector B (k + 3) => F (vecKey y))]
    simp_rw [vecKey_cons]
    rw [← Finset.sum_add_distrib,
      sum_vecKey_eq_evalStates k (fun key => F (stepKey B.O key) + F (stepKey B.I key)),
      ← evalStates_stepStates F (dpStates k)]
    rfl

private def u2StateVal : StateKey → Rat
  | (_, _, r, s) => u2Formula r s

private def scaledU2Key : StateKey → Nat
  | (_, _, r, s) =>
    (720720 / r) -
      cond (Nat.ble 2 s) ((720720 / (r * (r + 1) * (r + 2))) * 2 * (s - 1)) 0

private def validScaledKey : StateKey → Bool
  | (_, _, r, s) =>
    Nat.ble 1 r &&
    Nat.beq (r * (720720 / r)) 720720 &&
    Nat.beq ((r * (r + 1) * (r + 2)) * (720720 / (r * (r + 1) * (r + 2)))) 720720 &&
    Nat.ble
      (cond (Nat.ble 2 s) ((720720 / (r * (r + 1) * (r + 2))) * 2 * (s - 1)) 0)
      (720720 / r)

private def evalStatesNat : List (StateKey × Nat) → Nat
  | [] => 0
  | (k, c) :: rest => c * scaledU2Key k + evalStatesNat rest

private lemma scaledU2Key_spec (k : StateKey) (hv : validScaledKey k = true) :
    ((scaledU2Key k : Nat) : Rat) = (720720 : Rat) * u2StateVal k := by
  rcases k with ⟨b1, b2, r, s⟩
  simp only [validScaledKey, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hv
  rcases hv with ⟨⟨⟨hr1, hdiv_r⟩, hdiv_p⟩, h_le_pen⟩
  dsimp only [scaledU2Key, u2StateVal, u2Formula]
  have hr_ne : (r : Rat) ≠ 0 := by
    have : 0 < r := hr1
    positivity
  have hp_ne : ((r : Rat) * ((r : Rat) + 1) * ((r : Rat) + 2)) ≠ 0 := by
    have : (0 : Rat) < (r : Rat) := by exact_mod_cast hr1
    positivity
  have hdiv_r_rat : (r : Rat) * ((720720 / r : Nat) : Rat) = (720720 : Rat) := by
    exact_mod_cast hdiv_r
  have hdiv_p_rat :
      ((r : Rat) * ((r : Rat) + 1) * ((r : Rat) + 2)) *
        ((720720 / (r * (r + 1) * (r + 2)) : Nat) : Rat) = (720720 : Rat) := by
    have h_c : (((r * (r + 1) * (r + 2)) *
        (720720 / (r * (r + 1) * (r + 2))) : Nat) : Rat) = (720720 : Rat) := by
      exact_mod_cast hdiv_p
    push_cast at h_c
    exact h_c
  have h_base : ((720720 / r : Nat) : Rat) = (720720 : Rat) / (r : Rat) := by
    rw [eq_div_iff hr_ne]
    linarith
  cases h_ble : Nat.ble 2 s
  · have hs_not : ¬ (2 ≤ s) := by
      intro h2
      have h_t : Nat.ble 2 s = true := Nat.ble_eq.mpr h2
      rw [h_t] at h_ble
      cases h_ble
    dsimp [cond]
    split_ifs
    rw [h_base]
    ring
  · have hs2 : 2 ≤ s := Nat.ble_eq.mp h_ble
    rw [h_ble] at h_le_pen
    dsimp [cond] at h_le_pen ⊢
    split_ifs
    rw [Nat.cast_sub h_le_pen, h_base]
    have h_q :
        ((720720 / (r * (r + 1) * (r + 2)) : Nat) : Rat) =
          (720720 : Rat) /
            ((r : Rat) * ((r : Rat) + 1) * ((r : Rat) + 2)) := by
      rw [eq_div_iff hp_ne]
      linarith
    push_cast
    rw [h_q]
    ring

private lemma evalStatesNat_spec :
    ∀ (L : List (StateKey × Nat)),
      L.all (fun p => validScaledKey p.1) = true →
        ((evalStatesNat L : Nat) : Rat) = (720720 : Rat) * evalStates u2StateVal L
  | [], _ => by simp [evalStatesNat, evalStates]
  | (k, c) :: rest, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    dsimp [evalStatesNat, evalStates]
    push_cast
    rw [scaledU2Key_spec k hv.1, evalStatesNat_spec rest hv.2]
    ring

private lemma scaled_sum_u2Potential_eq (k : Nat)
    (hv : (dpStates k).all (fun p => validScaledKey p.1) = true) :
    (720720 : Rat) * (∑ y : List.Vector B (k + 2), u2Potential y) =
      ((evalStatesNat (dpStates k) : Nat) : Rat) := by
  have h_sum : (∑ y : List.Vector B (k + 2), u2Potential y) =
      evalStates u2StateVal (dpStates k) :=
    sum_vecKey_eq_evalStates k u2StateVal
  rw [h_sum, evalStatesNat_spec (dpStates k) hv]

private lemma card_le_of_dp_lt (k bnd : Nat)
    (hv : (dpStates k).all (fun p => validScaledKey p.1) = true)
    (hlt : evalStatesNat (dpStates k) < (bnd + 1) * 720720)
    (C : Finset (List.Vector B (k + 3))) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ bnd := by
  have h_lp := second_order_harmonic_lp_bound (by omega : 1 ≤ k + 3) C hC
  change (C.card : Rat) ≤ ∑ y : List.Vector B (k + 2), u2Potential y at h_lp
  have h_mul := mul_le_mul_of_nonneg_left h_lp (by norm_num : (0 : Rat) ≤ 720720)
  rw [scaled_sum_u2Potential_eq k hv] at h_mul
  have h_lt_rat :
      ((evalStatesNat (dpStates k) : Nat) : Rat) < (((bnd + 1) * 720720 : Nat) : Rat) := by
    exact_mod_cast hlt
  have h_card_lt : (720720 : Rat) * (C.card : Rat) < (720720 : Rat) * ((bnd + 1 : Nat) : Rat) := by
    push_cast at h_lt_rat ⊢
    linarith
  have h_rat_lt : (C.card : Rat) < ((bnd + 1 : Nat) : Rat) := by linarith
  have h_nat_lt : C.card < bnd + 1 := by exact_mod_cast h_rat_lt
  omega

/-- **Unconditional Second-Order Harmonic Bound at `n = 8` (`|C| ≤ 35`, vs KK `36`):** -/
theorem second_order_harmonic_bound_n8
    (C : Finset (List.Vector B 8)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 35 :=
  card_le_of_dp_lt 5 35 (by decide) (by decide) C hC

/-- **Unconditional Second-Order Harmonic Bound at `n = 9` (`|C| ≤ 62`, vs KK `63`):** -/
theorem second_order_harmonic_bound_n9
    (C : Finset (List.Vector B 9)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 62 :=
  card_le_of_dp_lt 6 62 (by decide) (by decide) C hC

/-- **Unconditional Second-Order Harmonic Bound at `n = 10` (`|C| ≤ 110`, vs KK `113`):** -/
theorem second_order_harmonic_bound_n10
    (C : Finset (List.Vector B 10)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 110 :=
  card_le_of_dp_lt 7 110 (by decide) (by decide) C hC

/-- **Unconditional Second-Order Harmonic Bound at `n = 11` (`|C| ≤ 198`, vs KK `204`):** -/
theorem second_order_harmonic_bound_n11
    (C : Finset (List.Vector B 11)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 198 :=
  card_le_of_dp_lt 8 198 (by decide) (by decide) C hC

/-- **Unconditional Second-Order Harmonic Bound at `n = 12` (`|C| ≤ 360`, vs KK `372`):** -/
theorem second_order_harmonic_bound_n12
    (C : Finset (List.Vector B 12)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ 360 :=
  card_le_of_dp_lt 9 360 (by decide) (by decide) C hC

private lemma dp_beats_sharp (k : Nat)
    (hv : (dpStates k).all (fun p => validScaledKey p.1) = true)
    (hlt : (k + 2) * evalStatesNat (dpStates k) < (2 ^ (k + 3) - 4) * 720720) :
    (∑ y : List.Vector B (k + 2), u2Potential y) <
      ((2 ^ (k + 3) - 4 : Nat) : Rat) / ((k + 2 : Nat) : Rat) := by
  have hk_pos : (0 : Rat) < ((k + 2 : Nat) : Rat) := by positivity
  rw [lt_div_iff₀ hk_pos]
  have h_lt_rat :
      (((k + 2) * evalStatesNat (dpStates k) : Nat) : Rat) <
        (((2 ^ (k + 3) - 4) * 720720 : Nat) : Rat) := by
    exact_mod_cast hlt
  push_cast at h_lt_rat ⊢
  have h_sc := scaled_sum_u2Potential_eq k hv
  nlinarith

private lemma two_mul_quad_lt_pow (m : Nat) :
    2 * (m + 12) * (m + 13) < 2 ^ (m + 9) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h_idx : k + 1 + 9 = (k + 9) + 1 := Nat.succ_add k 9
    rw [h_idx, Nat.pow_succ]
    have h_step : k + 1 + 13 < 2 * (k + 12) := by omega
    have h1 : (2 * (k + 1 + 12)) * (k + 1 + 13) <
        (2 * (k + 1 + 12)) * (2 * (k + 12)) :=
      Nat.mul_lt_mul_of_pos_left h_step (by omega)
    have h2 : (2 * (k + 1 + 12)) * (2 * (k + 12)) =
        (2 * (k + 12) * (k + 13)) * 2 := by
      have e1 : k + 1 + 12 = k + 13 := Nat.succ_add k 12
      rw [e1]
      ac_rfl
    rw [h2] at h1
    exact Nat.lt_trans h1 (Nat.mul_lt_mul_of_pos_right ih (by decide))

private lemma four_le_two_pow_ge8 {n : Nat} (hn : 8 ≤ n) : 4 ≤ 2 ^ n := by
  have h_split : 2 ^ n = 2 ^ (n - 8) * 256 := by
    rw [show n = (n - 8) + 8 by omega, Nat.pow_add]
    norm_num
  have h_pos : 0 < 2 ^ (n - 8) := Nat.two_pow_pos (n - 8)
  omega

/-- **Universal Strict Dominance over `kulkarni_kiyavash_endpoint_sharpened` (`∀ 8 ≤ n`):**
For every `8 ≤ n`, `∑ y ∈ {0, 1}^{n - 1}, u2Potential y < (2^n - 4) / (n - 1)`. -/
theorem second_order_beats_endpoint_sharpened {n : Nat} (hn : 8 ≤ n) :
    (∑ y : List.Vector B (n - 1), u2Potential y) <
      ((2 ^ n - 4 : Nat) : Rat) / ((n - 1 : Nat) : Rat) := by
  by_cases h12 : 12 ≤ n
  · have h_exp := second_order_harmonic_exponential_saving (by omega : 6 ≤ n)
    obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 12 := ⟨n - 12, by omega⟩
    have h_grow_nat : 2 * (m + 12) * (m + 13) < 2 ^ (m + 9) := two_mul_quad_lt_pow m
    have h_mul_nat :
        2 * ((m + 11) * (m + 12) * (m + 13)) < 2 ^ (m + 9) * (m + 11) := by
      have h_eq : 2 * ((m + 11) * (m + 12) * (m + 13)) =
          (2 * (m + 12) * (m + 13)) * (m + 11) := by ring
      rw [h_eq]
      exact Nat.mul_lt_mul_of_pos_right h_grow_nat (by omega)
    have hd1 : (0 : Rat) < ((m + 11 : Nat) : Rat) := by positivity
    have hd3 : (0 : Rat) < (((m + 11) * (m + 12) * (m + 13) : Nat) : Rat) := by positivity
    have h_pen_gt :
        (2 : Rat) / ((m + 11 : Nat) : Rat) <
          ((2 ^ (m + 9) : Nat) : Rat) /
            (((m + 11) * (m + 12) * (m + 13) : Nat) : Rat) := by
      rw [div_lt_div_iff₀ hd1 hd3]
      exact_mod_cast h_mul_nat
    have h4 : 4 ≤ 2 ^ (m + 12) := four_le_two_pow_ge8 (by omega)
    have h2 : 2 ≤ 2 ^ (m + 12) := by omega
    have h_diff_num :
        ((2 ^ (m + 12) - 2 : Nat) : Rat) - 2 = ((2 ^ (m + 12) - 4 : Nat) : Rat) := by
      rw [Nat.cast_sub h2, Nat.cast_sub h4]
      push_cast
      ring
    have h_sharp_eq :
        ((2 ^ (m + 12) - 2 : Nat) : Rat) / ((m + 11 : Nat) : Rat) -
          (2 : Rat) / ((m + 11 : Nat) : Rat) =
        ((2 ^ (m + 12) - 4 : Nat) : Rat) / ((m + 11 : Nat) : Rat) := by
      rw [← sub_div, h_diff_num]
    simp only [show m + 12 - 1 = m + 11 by omega, show m + 12 - 3 = m + 9 by omega] at h_exp ⊢
    linarith
  · have h_cases : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases h_cases with rfl | rfl | rfl | rfl
    · exact dp_beats_sharp 5 (by decide) (by decide)
    · exact dp_beats_sharp 6 (by decide) (by decide)
    · exact dp_beats_sharp 7 (by decide) (by decide)
    · exact dp_beats_sharp 8 (by decide) (by decide)

/-- **Crown Second-Order Harmonic Bound (`∀ 8 ≤ n`):**
Combines `second_order_harmonic_lp_bound` with strict dominance over the endpoint-sharpened
Kulkarni–Kiyavash bound `(2^n - 4) / (n - 1)` across all `8 ≤ n`. -/
theorem second_order_harmonic_bound {n : Nat} (hn : 8 ≤ n)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    (C.card : Rat) ≤ ∑ y : List.Vector B (n - 1), u2Potential y ∧
      (∑ y : List.Vector B (n - 1), u2Potential y) <
        ((2 ^ n - 4 : Nat) : Rat) / ((n - 1 : Nat) : Rat) :=
  ⟨second_order_harmonic_lp_bound (by omega) C hC, second_order_beats_endpoint_sharpened hn⟩
