/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KulkarniKiyavash
import VTlean.WalshIsingConservation
import VTlean.D2OrbitQuotient

/-!
# Exact Adjacent-Transition Bijection, Binomial Run-Stratum Counts & Alternating Run Duality

This module formalizes **Round 5 (Pillar 4)** in `0-sorry` Lean 4 for all block lengths:

1. **Adjacent-Transition Equivalence (`transitionEquiv`)**:
   Explicit bijection `List.Vector B (m + 1) ≃ B × List.Vector B m` mapping `x ↦ (head, diffVec x)`
   via bitwise XOR of adjacent coordinates, with exact sphere-size identity
   `(dS x).card = 1 + hammingWt (diffVec x)`.
2. **Exact Binomial Run-Stratum Formula (`card_words_with_runs_eq_two_mul_choose`)**:
   For all `0 < n` and `1 ≤ r`,
   `|(univ.filter (fun x : List.Vector B n => (dS x).card = r))| = 2 * (n - 1).choose (r - 1)`.
3. **Exact Global Quadratic Central Run Moment (`sum_centered_run_sq_eq`)**:
   `∑ x : List.Vector B (m + 1), ((2 * (dS x).card : Int) - (m + 2 : Int)) ^ 2 = m * 2^(m + 1)`.
4. **Alternating Mask Run-Complement Duality (`altFlip`, `dS_card_altFlip_eq_sub`)**:
   Bitwise XOR with `010101...` is a self-inverse bijection on `List.Vector B (m + 1)` satisfying
   `(dS (altFlip x)).card = (m + 2) - (dS x).card`, mapping `r`-run words bijectively onto
   `(n + 1 - r)`-run words.
-/

open B List.Vector Finset BigOperators

section TransitionEquivalence

/-- Bitwise XOR on `B`: `B.O` when equal, `B.I` when distinct. -/
def bXor (a b : B) : B :=
  if a = b then B.O else B.I

@[simp]
lemma bXor_self (a : B) : bXor a a = B.O := by
  simp [bXor]

@[simp]
lemma bXor_cancel_left (a b : B) : bXor a (bXor a b) = b := by
  cases a <;> cases b <;> rfl

@[simp]
lemma bXor_cancel_right (a b : B) : bXor (bXor a b) b = a := by
  cases a <;> cases b <;> rfl

private def diffFromHead : B → List B → List B
  | _, [] => []
  | a, b :: xs => bXor a b :: diffFromHead b xs

private def reconTail : B → List B → List B
  | _, [] => []
  | a, d :: ds =>
    let b := bXor a d
    b :: reconTail b ds

private lemma length_diffFromHead (a : B) (xs : List B) :
    (diffFromHead a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs' ih =>
    simp [diffFromHead, ih b]

private lemma length_reconTail (a : B) (ds : List B) :
    (reconTail a ds).length = ds.length := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds' ih =>
    simp [reconTail, ih (bXor a d)]

private lemma reconTail_diffFromHead (a : B) (xs : List B) :
    reconTail a (diffFromHead a xs) = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs' ih =>
    simp [diffFromHead, reconTail, ih b]

private lemma diffFromHead_reconTail (a : B) (ds : List B) :
    diffFromHead a (reconTail a ds) = ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds' ih =>
    simp [reconTail, diffFromHead, ih (bXor a d)]

private lemma runsList_eq_one_add_num_Is_diff (a : B) (xs : List B) :
    runsList (a :: xs) = 1 + List.num_Is (diffFromHead a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs' ih =>
    change (if a = b then 0 else 1) + runsList (b :: xs') =
      1 + List.num_Is (bXor a b :: diffFromHead b xs')
    rw [ih b]
    cases a <;> cases b
    · simp only [bXor, ↓reduceIte, List.num_Is]
      omega
    · simp only [bXor, reduceCtorEq, ↓reduceIte, List.num_Is]
      omega
    · simp only [bXor, reduceCtorEq, ↓reduceIte, List.num_Is]
      omega
    · simp only [bXor, ↓reduceIte, List.num_Is]
      omega

/-- Leading bit of a non-empty binary vector `List.Vector B (m + 1)`. -/
def headBit {m : Nat} (x : List.Vector B (m + 1)) : B :=
  match x.val, x.property with
  | a :: _, _ => a

/-- Adjacent-transition XOR vector `diffVec x : List.Vector B m` of `x : List.Vector B (m + 1)`. -/
def diffVec {m : Nat} (x : List.Vector B (m + 1)) : List.Vector B m :=
  match x.val, x.property with
  | a :: xs, h =>
    ⟨diffFromHead a xs, by
      rw [length_diffFromHead]
      exact Nat.succ.inj h⟩

/-- Reconstruct `x : List.Vector B (m + 1)` from `(headBit, diffVec)`. -/
def reconFromTransition {m : Nat} (p : B × List.Vector B m) : List.Vector B (m + 1) :=
  ⟨p.1 :: reconTail p.1 p.2.val, by
    simp [length_reconTail, p.2.property]⟩

/-- **Adjacent-Transition Equivalence (`transitionEquiv`)**:
Bijection `List.Vector B (m + 1) ≃ B × List.Vector B m` sending `x ↦ (headBit x, diffVec x)`. -/
def transitionEquiv (m : Nat) : List.Vector B (m + 1) ≃ B × List.Vector B m where
  toFun := fun x => (headBit x, diffVec x)
  invFun := reconFromTransition
  left_inv := by
    rintro ⟨val, hlen⟩
    cases val with
    | nil => cases hlen
    | cons a xs =>
      apply Subtype.ext
      dsimp [headBit, diffVec, reconFromTransition]
      rw [reconTail_diffFromHead]
  right_inv := by
    rintro ⟨a, ⟨ds, hlen⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp [headBit, diffVec, reconFromTransition]
      exact diffFromHead_reconTail a ds

/-- Exact run-count / deletion-sphere identity: `(dS x).card = 1 + hammingWt (diffVec x)`. -/
theorem dS_card_eq_one_add_hammingWt_diffVec {m : Nat} (x : List.Vector B (m + 1)) :
    (dS x).card = 1 + hammingWt (diffVec x) := by
  rw [dS_card_eq_runsList x]
  rcases x with ⟨val, hlen⟩
  cases val with
  | nil => cases hlen
  | cons a xs =>
    dsimp [diffVec, hammingWt]
    exact runsList_eq_one_add_num_Is_diff a xs

@[simp]
lemma dS_card_reconFromTransition {m : Nat} (b : B) (w : List.Vector B m) :
    (dS (reconFromTransition (b, w))).card = 1 + hammingWt w := by
  have h := dS_card_eq_one_add_hammingWt_diffVec (reconFromTransition (b, w))
  have h_inv : diffVec (reconFromTransition (b, w)) = w :=
    congrArg Prod.snd ((transitionEquiv m).right_inv (b, w))
  rwa [h_inv] at h

end TransitionEquivalence

section BinomialRunStrata

/-- Head-tail decomposition equivalence `B × List.Vector B m ≃ List.Vector B (m + 1)`. -/
def consEquiv (m : Nat) : B × List.Vector B m ≃ List.Vector B (m + 1) where
  toFun := fun p => ⟨p.1 :: p.2.val, by simp [p.2.property]⟩
  invFun := fun x =>
    match x.val, x.property with
    | a :: xs, h => (a, ⟨xs, Nat.succ.inj h⟩)
  left_inv := by
    rintro ⟨a, ⟨xs, hlen⟩⟩
    rfl
  right_inv := by
    rintro ⟨val, hlen⟩
    cases val with
    | nil => cases hlen
    | cons a xs => rfl

@[simp]
lemma hammingWt_consEquiv {m : Nat} (b : B) (w : List.Vector B m) :
    hammingWt (consEquiv m (b, w)) = (if b = B.I then 1 else 0) + hammingWt w := by
  cases b
  · simp [consEquiv, hammingWt, List.num_Is]
  · simp only [consEquiv, hammingWt, List.num_Is, ↓reduceIte]
    omega

private lemma card_univ_vector_B (m : Nat) :
    (Finset.univ : Finset (List.Vector B m)).card = 2 ^ m := by
  rw [Finset.card_univ]
  have h1 : Fintype.card (List.Vector B m) = Fintype.card (Fin m → B) :=
    Fintype.card_congr (Equiv.vectorEquivFin B m)
  rw [h1, Fintype.card_fun, B.card_B, Fintype.card_fin m]

private lemma num_Is_eq_zero_iff_replicate :
    ∀ (xs : List B), List.num_Is xs = 0 ↔ xs = List.replicate xs.length B.O
  | [] => by simp [List.num_Is]
  | B.O :: xs => by
    simp only [List.num_Is, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact num_Is_eq_zero_iff_replicate xs
  | B.I :: xs => by
    simp [List.num_Is, List.replicate_succ]

/-- Exact binomial Hamming-weight shell count:
`|(Finset.univ.filter (fun w : List.Vector B m => hammingWt w = k))| = m.choose k`. -/
theorem card_vectors_with_hammingWt (m : Nat) :
    ∀ k : Nat,
      (Finset.univ.filter (fun w : List.Vector B m => hammingWt w = k)).card =
        Nat.choose m k := by
  induction m with
  | zero =>
    intro k
    cases k with
    | zero =>
      have h_all : (Finset.univ.filter (fun w : List.Vector B 0 => hammingWt w = 0)) =
          Finset.univ := by
        ext w
        rcases w with ⟨val, hlen⟩
        cases val with
        | nil => simp [hammingWt, List.num_Is]
        | cons _ _ => cases hlen
      rw [h_all, card_univ_vector_B 0]
      rfl
    | succ k' =>
      have h_emp : (Finset.univ.filter (fun w : List.Vector B 0 => hammingWt w = k' + 1)) =
          ∅ := by
        ext w
        rcases w with ⟨val, hlen⟩
        cases val with
        | nil => simp [hammingWt, List.num_Is]
        | cons _ _ => cases hlen
      rw [h_emp, Finset.card_empty, Nat.choose_zero_succ]
  | succ m' ih =>
    intro k
    cases k with
    | zero =>
      have h_sing :
          (Finset.univ.filter (fun w : List.Vector B (m' + 1) => hammingWt w = 0)) =
            {List.Vector.replicate (m' + 1) B.O} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hammingWt]
        rw [num_Is_eq_zero_iff_replicate w.val, w.property]
        constructor
        · intro h
          apply Subtype.ext
          exact h
        · intro h
          exact congrArg Subtype.val h
      rw [h_sing, Finset.card_singleton, Nat.choose_zero_right]
    | succ k' =>
      let S₀ : Finset (List.Vector B m') :=
        Finset.univ.filter (fun u => hammingWt u = k' + 1)
      let S₁ : Finset (List.Vector B m') :=
        Finset.univ.filter (fun u => hammingWt u = k')
      let T₀ : Finset (List.Vector B (m' + 1)) :=
        S₀.map ⟨fun u => consEquiv m' (B.O, u),
          fun u₁ u₂ h => Prod.mk.inj ((consEquiv m').injective h) |>.2⟩
      let T₁ : Finset (List.Vector B (m' + 1)) :=
        S₁.map ⟨fun u => consEquiv m' (B.I, u),
          fun u₁ u₂ h => Prod.mk.inj ((consEquiv m').injective h) |>.2⟩
      have h_disj : Disjoint T₀ T₁ := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        simp only [T₀, T₁, Finset.mem_map] at hx0 hx1
        rcases hx0 with ⟨u0, _, h0⟩
        rcases hx1 with ⟨u1, _, h1⟩
        have h_eq := (consEquiv m').injective (h0.trans h1.symm)
        injection h_eq with hb _
        cases hb
      have h_union :
          (Finset.univ.filter
            (fun w : List.Vector B (m' + 1) => hammingWt w = k' + 1)) = T₀ ∪ T₁ := by
        ext w
        obtain ⟨⟨b, u⟩, rfl⟩ := (consEquiv m').surjective w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          T₀, T₁, S₀, S₁, Finset.mem_map, Function.Embedding.coeFn_mk]
        cases b
        · constructor
          · intro hw
            left
            refine ⟨u, ?_, rfl⟩
            simpa [hammingWt_consEquiv] using hw
          · rintro (⟨u', hu', h_eq⟩ | ⟨u', _, h_eq⟩)
            · have hu_eq : u' = u := Prod.mk.inj ((consEquiv m').injective h_eq) |>.2
              subst hu_eq
              simpa [hammingWt_consEquiv] using hu'
            · have h_bad := (consEquiv m').injective h_eq
              injection h_bad with hb _
              cases hb
        · constructor
          · intro hw
            right
            refine ⟨u, ?_, rfl⟩
            simp only [hammingWt_consEquiv, ↓reduceIte] at hw
            omega
          · rintro (⟨u', _, h_eq⟩ | ⟨u', hu', h_eq⟩)
            · have h_bad := (consEquiv m').injective h_eq
              injection h_bad with hb _
              cases hb
            · have hu_eq : u' = u := Prod.mk.inj ((consEquiv m').injective h_eq) |>.2
              subst hu_eq
              simp only [hammingWt_consEquiv, ↓reduceIte]
              omega
      rw [h_union, Finset.card_union_of_disjoint h_disj]
      simp only [T₀, T₁, Finset.card_map, S₀, S₁]
      rw [ih (k' + 1), ih k', Nat.choose_succ_succ, Nat.add_comm]

/-- **Exact Binomial Run-Stratum Formula**:
For all `0 < n` and `1 ≤ r`, the number of binary strings in `List.Vector B n` with exactly
`r` runs (`(dS x).card = r`) is `2 * Nat.choose (n - 1) (r - 1)`. -/
theorem card_words_with_runs_eq_two_mul_choose {n r : Nat} (hn : 0 < n) (hr : 1 ≤ r) :
    (Finset.univ.filter (fun x : List.Vector B n => (dS x).card = r)).card =
      2 * Nat.choose (n - 1) (r - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    let W : Finset (List.Vector B m) :=
      Finset.univ.filter (fun w => hammingWt w = r - 1)
    let P : Finset (B × List.Vector B m) := (Finset.univ : Finset B) ×ˢ W
    have h_map :
        (Finset.univ.filter (fun x : List.Vector B (m + 1) => (dS x).card = r)) =
          P.map (transitionEquiv m).symm.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, P, W,
        Finset.mem_product]
      constructor
      · intro hx
        refine ⟨transitionEquiv m x, ?_, (transitionEquiv m).symm_apply_apply x⟩
        have h_ds := dS_card_eq_one_add_hammingWt_diffVec x
        change hammingWt (diffVec x) = r - 1
        omega
      · rintro ⟨⟨b, w⟩, hw, rfl⟩
        have hw' : hammingWt w = r - 1 := hw
        change (dS (reconFromTransition (b, w))).card = r
        rw [dS_card_reconFromTransition]
        omega
    have h_card_B : (Finset.univ : Finset B).card = 2 := by
      rw [Finset.card_univ, B.card_B]
    rw [h_map, Finset.card_map, Finset.card_product, h_card_B]
    simp only [W, card_vectors_with_hammingWt m (r - 1), Nat.add_sub_cancel]

end BinomialRunStrata

section SecondCentralMomentAndAltFlip

private lemma sum_univ_consEquiv {m : Nat} {M : Type*} [AddCommMonoid M]
    (f : List.Vector B (m + 1) → M) :
    (∑ x : List.Vector B (m + 1), f x) =
      (∑ u : List.Vector B m, f (consEquiv m (B.O, u))) +
        (∑ u : List.Vector B m, f (consEquiv m (B.I, u))) := by
  have h_eq : (∑ x : List.Vector B (m + 1), f x) =
      ∑ p : B × List.Vector B m, f (consEquiv m p) :=
    (Fintype.sum_equiv (consEquiv m) (fun p => f (consEquiv m p)) f (fun _ => rfl)).symm
  rw [h_eq, Fintype.sum_prod_type]
  have h_univ_B : (Finset.univ : Finset B) = insert B.O {B.I} := by decide
  rw [h_univ_B, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_centered_hammingWt_sq (m : Nat) :
    (∑ w : List.Vector B m, ((2 * (hammingWt w : Int)) - (m : Int)) ^ 2) =
      (m : Int) * (2 ^ m : Int) := by
  induction m with
  | zero =>
    have h_all : ∀ w : List.Vector B 0, hammingWt w = 0 := by
      rintro ⟨val, hlen⟩
      cases val with
      | nil => rfl
      | cons _ _ => cases hlen
    simp [h_all]
  | succ m' ih =>
    rw [sum_univ_consEquiv]
    rw [← Finset.sum_add_distrib]
    have h_pair : ∀ u : List.Vector B m',
        ((2 * (hammingWt (consEquiv m' (B.O, u)) : Int)) - ((m' + 1 : Nat) : Int)) ^ 2 +
          ((2 * (hammingWt (consEquiv m' (B.I, u)) : Int)) - ((m' + 1 : Nat) : Int)) ^ 2 =
        2 * ((2 * (hammingWt u : Int)) - (m' : Int)) ^ 2 + 2 := by
      intro u
      simp only [hammingWt_consEquiv, reduceCtorEq, ↓reduceIte, Nat.zero_add]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun u _ => h_pair u)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      card_univ_vector_B m', nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    ring

/-- **Exact Global Quadratic Central Run Moment**:
Across all `2^(m + 1)` strings `x : List.Vector B (m + 1)`,
`∑ x, (2 * |dS(x)| - (m + 2))^2 = m * 2^(m + 1)`. -/
theorem sum_centered_run_sq_eq (m : Nat) :
    (∑ x : List.Vector B (m + 1),
        ((2 * ((dS x).card : Int)) - ((m + 2 : Nat) : Int)) ^ 2) =
      (m : Int) * (2 ^ (m + 1) : Int) := by
  have h_bij :
      (∑ x : List.Vector B (m + 1),
        ((2 * ((dS x).card : Int)) - ((m + 2 : Nat) : Int)) ^ 2) =
      ∑ p : B × List.Vector B m,
        ((2 * ((dS (reconFromTransition p)).card : Int)) - ((m + 2 : Nat) : Int)) ^ 2 :=
    Fintype.sum_equiv (transitionEquiv m)
      (fun x => ((2 * ((dS x).card : Int)) - ((m + 2 : Nat) : Int)) ^ 2)
      (fun p => ((2 * ((dS (reconFromTransition p)).card : Int)) - ((m + 2 : Nat) : Int)) ^ 2)
      (fun x => by
        dsimp only
        have h_inv : reconFromTransition (transitionEquiv m x) = x :=
          (transitionEquiv m).left_inv x
        rw [h_inv])
  rw [h_bij, Fintype.sum_prod_type]
  have h_univ_B : (Finset.univ : Finset B) = insert B.O {B.I} := by decide
  rw [h_univ_B, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h_term : ∀ b : B,
      (∑ w : List.Vector B m,
        ((2 * ((dS (reconFromTransition (b, w))).card : Int)) -
          ((m + 2 : Nat) : Int)) ^ 2) =
      (m : Int) * (2 ^ m : Int) := by
    intro b
    have h_rw : ∀ w : List.Vector B m,
        ((2 * ((dS (reconFromTransition (b, w))).card : Int)) -
          ((m + 2 : Nat) : Int)) ^ 2 =
        ((2 * (hammingWt w : Int)) - (m : Int)) ^ 2 := by
      intro w
      rw [dS_card_reconFromTransition]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun w _ => h_rw w), sum_centered_hammingWt_sq m]
  rw [h_term B.O, h_term B.I, pow_succ]
  ring

private def altFlipList : B → List B → List B
  | _, [] => []
  | phase, a :: xs => bXor phase a :: altFlipList (B.flip phase) xs

private lemma length_altFlipList (phase : B) (xs : List B) :
    (altFlipList phase xs).length = xs.length := by
  induction xs generalizing phase with
  | nil => rfl
  | cons a xs' ih =>
    simp [altFlipList, ih (B.flip phase)]

private lemma altFlipList_involutive (phase : B) (xs : List B) :
    altFlipList phase (altFlipList phase xs) = xs := by
  induction xs generalizing phase with
  | nil => rfl
  | cons a xs' ih =>
    simp [altFlipList, ih (B.flip phase)]

private lemma runsList_altFlipList_add (phase a : B) (xs : List B) :
    runsList (altFlipList phase (a :: xs)) + runsList (a :: xs) = xs.length + 2 := by
  induction xs generalizing phase a with
  | nil => rfl
  | cons b xs' ih =>
    change ((if bXor phase a = bXor (B.flip phase) b then 0 else 1) +
        runsList (altFlipList (B.flip phase) (b :: xs'))) +
      ((if a = b then 0 else 1) + runsList (b :: xs')) =
      (b :: xs').length + 2
    have h_step :
        (if bXor phase a = bXor (B.flip phase) b then 0 else 1) +
          (if a = b then 0 else 1) = 1 := by
      cases phase <;> cases a <;> cases b <;> decide
    have h_ih := ih (B.flip phase) b
    simp only [List.length_cons]
    omega

/-- Alternating mask `x ⊕ 010101...` on `List.Vector B n`, flipping odd-indexed coordinates. -/
def altFlip {n : Nat} (x : List.Vector B n) : List.Vector B n :=
  ⟨altFlipList B.O x.val, by rw [length_altFlipList, x.property]⟩

@[simp]
theorem altFlip_involutive {n : Nat} (x : List.Vector B n) :
    altFlip (altFlip x) = x := by
  apply Subtype.ext
  exact altFlipList_involutive B.O x.val

lemma altFlip_injective {n : Nat} : Function.Injective (@altFlip n) := by
  intro x y h
  have h2 := congrArg altFlip h
  rwa [altFlip_involutive, altFlip_involutive] at h2

/-- Self-inverse equivalence induced by `altFlip`. -/
def altFlipEquiv (n : Nat) : List.Vector B n ≃ List.Vector B n where
  toFun := altFlip
  invFun := altFlip
  left_inv := altFlip_involutive
  right_inv := altFlip_involutive

/-- Exact additive run-complement conservation: `|dS(altFlip x)| + |dS(x)| = m + 2`. -/
theorem dS_card_altFlip_add {m : Nat} (x : List.Vector B (m + 1)) :
    (dS (altFlip x)).card + (dS x).card = m + 2 := by
  rw [dS_card_eq_runsList (altFlip x), dS_card_eq_runsList x]
  rcases x with ⟨val, hlen⟩
  cases val with
  | nil => cases hlen
  | cons a xs =>
    have h_xs : xs.length = m := Nat.succ.inj hlen
    simpa [altFlip, h_xs] using runsList_altFlipList_add B.O a xs

/-- **Symmetric High/Low Run-Complement Duality**:
`(dS (altFlip x)).card = (m + 2) - (dS x).card` for every `x : List.Vector B (m + 1)`. -/
theorem dS_card_altFlip_eq_sub {m : Nat} (x : List.Vector B (m + 1)) :
    (dS (altFlip x)).card = (m + 2) - (dS x).card := by
  have h := dS_card_altFlip_add x
  omega

/-- Bijective high/low run-stratum symmetry (`0 < n`, `1 ≤ r ≤ n`):
`altFlip` maps `{x | (dS x).card = r}` bijectively onto `{x | (dS x).card = (n + 1) - r}`. -/
theorem card_words_with_runs_symm {n r : Nat} (hn : 0 < n) (_hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (Finset.univ.filter (fun x : List.Vector B n => (dS x).card = r)).card =
      (Finset.univ.filter (fun x : List.Vector B n => (dS x).card = (n + 1) - r)).card := by
  cases n with
  | zero => omega
  | succ m =>
    have h_img :
        (Finset.univ.filter (fun x : List.Vector B (m + 1) => (dS x).card = r)).image
          altFlip =
        Finset.univ.filter
          (fun x : List.Vector B (m + 1) => (dS x).card = (m + 2) - r) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [dS_card_altFlip_eq_sub, hx]
      · intro hy
        refine ⟨altFlip y, ?_, altFlip_involutive y⟩
        have h_add := dS_card_altFlip_add y
        omega
    rw [← h_img, Finset.card_image_of_injective _ altFlip_injective]

end SecondCentralMomentAndAltFlip
