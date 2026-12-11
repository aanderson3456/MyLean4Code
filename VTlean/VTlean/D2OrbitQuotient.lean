/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KleinianD2Theta
import VTlean.RootDualCertificates

/-!
# Kleinian `D_2` Orbit-Averaging, Stabilizer Classes & `flip ∘ rev` Fractional Slack

This module formalizes **Round 4 (Pillar 4)** in `0-sorry` Lean 4 for arbitrary block length `n`:

1. **Explicit Kleinian Four-Group `D2Elem = {id, flip, rev, flipRev}`**:
   Commutative involution group acting on `List.Vector B n`, single-deletion spheres `dS`,
   single-deletion codes (`is_OptimalCodeCandidate`), and conflict cliques (`IsConflictClique`).
2. **Pointwise Stabilizer Trichotomy & Orbit-Size `{2, 4}` Dichotomy (`0 < n`)**:
   Since `B.Vector.flip` is fixed-point-free for `0 < n`, no codeword is `flip`-fixed and no
   codeword is simultaneously palindromic (`rev`) and antipalindromic (`flipRev`), forcing
   `|O(x)| * |Stab(x)| = 4` with `|O(x)| ∈ {2, 4}`.
3. **`D_2`-Reynolds Orbit-Averaging Connected to `@pillar-2` (`RootDualCertificates`)**:
   Symmetrizing any scaled-`Nat` LP + non-Helly clique certificate `(S, u, cliques)` over `D_2`
   produces a strictly `D_2`-invariant `(4 * S)` certificate with zero integer bound loss.
4. **Set-Stabilizer Sign Cones & Why `flip ∘ rev`-Stabilized Orbits Carry Maximal Slack**:
   Formalizes the weight-balance functional `v4WeightBalance` (`C_4`) and reversal-rank functional
   `v5RevBalance` (`C_5`). Proves the exact Kleinian sign table:
   `id ↦ (+,+), rev ↦ (+,-), flip ↦ (-,-), flipRev ↦ (-,+)`.
   Consequently, full-`D_2` seeds (`o00`) gate **both** `v4 ≥ 0` and `v5 ≥ 0`, whereas
   `flipRev`-stabilized seeds (`o12`, `o04` at even `n = 12`) leave `v5RevBalance` **strictly
   invariant** (`v5(flipRev C) = +v5(C)` — blocking `C_5` gating!) while `v4WeightBalance` assigns
   zero weight to the entire `C(n, n/2)` middle Hamming shell (`2 * wt x = n`), leaving maximal
   ungated fractional slack in the densest layer of `{0, 1}^n`.
-/

open B List.Vector Finset BigOperators

section KleinianGroupAction

/-- The four elements of the Kleinian dihedral group `D_2 = ⟨flip, rev⟩ ≅ ℤ_2 × ℤ_2`. -/
inductive D2Elem : Type
  | id : D2Elem
  | flip : D2Elem
  | rev : D2Elem
  | flipRev : D2Elem
  deriving DecidableEq, Repr

namespace D2Elem

/-- Group multiplication in `D_2 ≅ ℤ_2 × ℤ_2`. -/
def mul : D2Elem → D2Elem → D2Elem
  | .id, g => g
  | g, .id => g
  | .flip, .flip => .id
  | .rev, .rev => .id
  | .flipRev, .flipRev => .id
  | .flip, .rev => .flipRev
  | .rev, .flip => .flipRev
  | .flip, .flipRev => .rev
  | .flipRev, .flip => .rev
  | .rev, .flipRev => .flip
  | .flipRev, .rev => .flip

@[simp]
lemma id_mul (g : D2Elem) : mul .id g = g := by
  cases g <;> rfl

@[simp]
lemma mul_id (g : D2Elem) : mul g .id = g := by
  cases g <;> rfl

@[simp]
lemma mul_self (g : D2Elem) : mul g g = .id := by
  cases g <;> rfl

lemma mul_comm (g h : D2Elem) : mul g h = mul h g := by
  cases g <;> cases h <;> rfl

lemma mul_assoc (a b c : D2Elem) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma mul_left_cancel (g a b : D2Elem) (h : mul g a = mul g b) : a = b := by
  have h2 := congrArg (mul g) h
  rw [← mul_assoc, ← mul_assoc, mul_self, id_mul, id_mul] at h2
  exact h2

end D2Elem

/-- Explicit 4-element `Finset` universe of `D2Elem`. -/
def d2Elems : Finset D2Elem :=
  {.id, .flip, .rev, .flipRev}

@[simp]
lemma mem_d2Elems (g : D2Elem) : g ∈ d2Elems := by
  cases g <;> decide

@[simp]
lemma card_d2Elems : d2Elems.card = 4 := by
  decide

lemma sum_d2Elems_mul_left {M : Type*} [AddCommMonoid M]
    (h : D2Elem) (f : D2Elem → M) :
    (∑ g ∈ d2Elems, f (h.mul g)) = ∑ g ∈ d2Elems, f g := by
  have h_img : d2Elems.image (D2Elem.mul h) = d2Elems := by
    ext x
    simp only [Finset.mem_image, mem_d2Elems, true_and, iff_true]
    exact ⟨h.mul x, by rw [← D2Elem.mul_assoc, D2Elem.mul_self, D2Elem.id_mul]⟩
  conv_rhs => rw [← h_img]
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact D2Elem.mul_left_cancel h a b hab

variable {n : Nat}

/-- Action of `D2Elem` on `List.Vector B n`. -/
def d2Act : D2Elem → List.Vector B n → List.Vector B n
  | .id, x => x
  | .flip, x => B.Vector.flip x
  | .rev, x => revVec x
  | .flipRev, x => B.Vector.flip (revVec x)

@[simp]
lemma d2Act_id (x : List.Vector B n) : d2Act .id x = x := rfl

lemma d2Act_mul (g h : D2Elem) (x : List.Vector B n) :
    d2Act (g.mul h) x = d2Act g (d2Act h x) := by
  cases g <;> cases h <;>
    simp [D2Elem.mul, d2Act, B.Vector.flip_flip, revVec_revVec, flip_revVec_comm]

@[simp]
lemma d2Act_involutive (g : D2Elem) (x : List.Vector B n) :
    d2Act g (d2Act g x) = x := by
  rw [← d2Act_mul, D2Elem.mul_self, d2Act_id]

lemma d2Act_injective (g : D2Elem) : Function.Injective (@d2Act n g) := by
  intro x y h
  have h2 := congrArg (d2Act g) h
  rwa [d2Act_involutive, d2Act_involutive] at h2

/-- Action of `D2Elem` on finite subsets (codes or cliques) of `List.Vector B n`. -/
def d2Code (g : D2Elem) (C : Finset (List.Vector B n)) : Finset (List.Vector B n) :=
  C.image (d2Act g)

@[simp]
lemma mem_d2Code (g : D2Elem) (C : Finset (List.Vector B n)) (x : List.Vector B n) :
    x ∈ d2Code g C ↔ d2Act g x ∈ C := by
  simp only [d2Code, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [d2Act_involutive]
  · intro hx
    exact ⟨d2Act g x, hx, d2Act_involutive g x⟩

@[simp]
lemma d2Code_id (C : Finset (List.Vector B n)) : d2Code .id C = C := by
  ext x
  simp

lemma d2Code_mul (g h : D2Elem) (C : Finset (List.Vector B n)) :
    d2Code (g.mul h) C = d2Code g (d2Code h C) := by
  ext x
  simp only [mem_d2Code, d2Act_mul]
  rw [← d2Act_mul, D2Elem.mul_comm, d2Act_mul]

@[simp]
lemma d2Code_involutive (g : D2Elem) (C : Finset (List.Vector B n)) :
    d2Code g (d2Code g C) = C := by
  rw [← d2Code_mul, D2Elem.mul_self, d2Code_id]

lemma d2Code_inter (g : D2Elem) (C₁ C₂ : Finset (List.Vector B n)) :
    d2Code g (C₁ ∩ C₂) = d2Code g C₁ ∩ d2Code g C₂ :=
  Finset.image_inter C₁ C₂ (d2Act_injective g)

theorem d2Code_card_eq (g : D2Elem) (C : Finset (List.Vector B n)) :
    (d2Code g C).card = C.card :=
  Finset.card_image_of_injective C (d2Act_injective g)

/-- Single-deletion sphere equivariance under the full Kleinian `D_2` group. -/
theorem dS_d2Act (g : D2Elem) (x : List.Vector B n) :
    dS (d2Act g x) = d2Code g (dS x) := by
  cases g with
  | id =>
    simp [d2Act]
  | flip =>
    change dS (B.Vector.flip x) = (dS x).image B.Vector.flip
    exact List.Vector.dS_flip x
  | rev =>
    change dS (revVec x) = revCode (dS x)
    exact dS_revVec x
  | flipRev =>
    change dS (B.Vector.flip (revVec x)) = (dS x).image (fun y => B.Vector.flip (revVec y))
    rw [List.Vector.dS_flip, dS_revVec]
    unfold B.Finset.flipCode revCode
    rw [Finset.image_image]
    rfl

/-- Every `g ∈ D_2` preserves `is_OptimalCodeCandidate` (single-deletion code validity). -/
theorem d2Code_preserves_optimalCandidate (g : D2Elem)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    is_OptimalCodeCandidate (d2Code g C) := by
  cases g with
  | id => simpa using hC
  | flip => exact flipCode_preserves_optimalCandidate C hC
  | rev => exact revCode_preserves_optimalCandidate C hC
  | flipRev =>
    have h1 := revCode_preserves_optimalCandidate C hC
    have h2 := flipCode_preserves_optimalCandidate (revCode C) h1
    have h_eq : B.Finset.flipCode (revCode C) = d2Code .flipRev C := by
      unfold B.Finset.flipCode revCode d2Code
      rw [Finset.image_image]
      rfl
    rwa [← h_eq]

/-- Every `g ∈ D_2` maps conflict cliques (`RootDualCertificates.IsConflictClique`) to
conflict cliques, connecting Pillar 4's `D_2` action directly to Pillar 2's clique covers. -/
theorem d2Code_preserves_conflictClique (g : D2Elem)
    (K : Finset (List.Vector B n)) (hK : IsConflictClique K) :
    IsConflictClique (d2Code g K) := by
  intro x hx y hy hne h_disj
  rw [mem_d2Code] at hx hy
  have hne' : d2Act g x ≠ d2Act g y := by
    intro h_eq
    exact hne (d2Act_injective g h_eq)
  apply hK (d2Act g x) hx (d2Act g y) hy hne'
  rw [dS_d2Act, dS_d2Act]
  rw [Finset.disjoint_iff_inter_eq_empty] at h_disj ⊢
  rw [← d2Code_inter, h_disj]
  simp [d2Code]

end KleinianGroupAction

section OrbitStabilizerClassification

variable {n : Nat}

/-- For `0 < n`, `B.Vector.flip` has zero fixed points on `List.Vector B n`. -/
theorem flip_no_fixed_point (hn : 0 < n) (x : List.Vector B n) :
    B.Vector.flip x ≠ x := by
  intro h_eq
  have h_val : B.List.flip x.val = x.val := congrArg Subtype.val h_eq
  cases hx : x.val with
  | nil =>
    have hlen := x.property
    rw [hx] at hlen
    simp at hlen
    omega
  | cons a xs =>
    rw [hx] at h_val
    injection h_val with ha _
    exact B.flip_ne_self a ha.symm

/-- For `0 < n`, no vector can be simultaneously a palindrome (`revVec x = x`) and an
anti-palindrome (`d2Act .flipRev x = x`). -/
theorem not_rev_and_flipRev_fixed (hn : 0 < n) (x : List.Vector B n) :
    ¬ (revVec x = x ∧ d2Act .flipRev x = x) := by
  rintro ⟨h_rev, h_frev⟩
  change B.Vector.flip (revVec x) = x at h_frev
  rw [h_rev] at h_frev
  exact flip_no_fixed_point hn x h_frev

/-- The `D_2`-orbit of a codeword `x`. -/
def d2Orbit (x : List.Vector B n) : Finset (List.Vector B n) :=
  d2Elems.image (fun g => d2Act g x)

/-- The pointwise `D_2`-stabilizer of a codeword `x`. -/
def d2PointStab (x : List.Vector B n) : Finset D2Elem :=
  d2Elems.filter (fun g => d2Act g x = x)

/-- Exact 3-way classification of pointwise `D_2`-stabilizers for `0 < n`:
palindromes have `{id, rev}`, anti-palindromes have `{id, flipRev}`, and generic words have `{id}`
(never `flip` or full `D_2`). -/
theorem d2PointStab_classification (hn : 0 < n) (x : List.Vector B n) :
    (revVec x = x ∧ d2PointStab x = {.id, .rev}) ∨
      (d2Act .flipRev x = x ∧ d2PointStab x = {.id, .flipRev}) ∨
      (revVec x ≠ x ∧ d2Act .flipRev x ≠ x ∧ d2PointStab x = {.id}) := by
  have h_nf : B.Vector.flip x ≠ x := flip_no_fixed_point hn x
  by_cases h_rev : revVec x = x
  · left
    refine ⟨h_rev, ?_⟩
    ext g
    cases g <;> simp [d2PointStab, d2Elems, d2Act, h_nf, h_rev]
  · by_cases h_frev : d2Act .flipRev x = x
    · right
      left
      refine ⟨h_frev, ?_⟩
      have h_frev' : B.Vector.flip (revVec x) = x := h_frev
      ext g
      cases g <;> simp [d2PointStab, d2Elems, d2Act, h_nf, h_rev, h_frev']
    · right
      right
      refine ⟨h_rev, h_frev, ?_⟩
      have h_frev' : B.Vector.flip (revVec x) ≠ x := h_frev
      ext g
      cases g <;> simp [d2PointStab, d2Elems, d2Act, h_nf, h_rev, h_frev']

/-- Exact Orbit-Stabilizer Law on `List.Vector B n` (`0 < n`):
`|d2Orbit x| * |d2PointStab x| = 4` and `|d2Orbit x| ∈ {2, 4}`. -/
theorem d2Orbit_stabilizer_product_and_dichotomy (hn : 0 < n) (x : List.Vector B n) :
    (d2Orbit x).card * (d2PointStab x).card = 4 ∧
      ((d2Orbit x).card = 2 ∨ (d2Orbit x).card = 4) := by
  have h_nf : B.Vector.flip x ≠ x := flip_no_fixed_point hn x
  rcases d2PointStab_classification hn x with
    ⟨h_rev, h_stab⟩ | ⟨h_frev, h_stab⟩ | ⟨h_nrev, h_nfrev, h_stab⟩
  · have h_orb : d2Orbit x = {x, B.Vector.flip x} := by
      ext y
      simp only [d2Orbit, d2Elems, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨g, _, rfl⟩
        cases g <;> simp [d2Act, h_rev]
      · rintro (rfl | rfl)
        · exact ⟨.id, by simp, rfl⟩
        · exact ⟨.flip, by simp, rfl⟩
    have h_oc : (d2Orbit x).card = 2 := by
      rw [h_orb, Finset.card_pair h_nf.symm]
    have h_sc : (d2PointStab x).card = 2 := by
      rw [h_stab]
      decide
    refine ⟨?_, Or.inl h_oc⟩
    rw [h_oc, h_sc]
  · have h_orb : d2Orbit x = {x, B.Vector.flip x} := by
      have h_rev_eq : revVec x = B.Vector.flip x := by
        change B.Vector.flip (revVec x) = x at h_frev
        have h2 := congrArg B.Vector.flip h_frev
        rwa [B.Vector.flip_flip] at h2
      ext y
      simp only [d2Orbit, d2Elems, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨g, _, rfl⟩
        cases g <;> simp [d2Act, h_rev_eq, B.Vector.flip_flip]
      · rintro (rfl | rfl)
        · exact ⟨.id, by simp, rfl⟩
        · exact ⟨.flip, by simp, rfl⟩
    have h_oc : (d2Orbit x).card = 2 := by
      rw [h_orb, Finset.card_pair h_nf.symm]
    have h_sc : (d2PointStab x).card = 2 := by
      rw [h_stab]
      decide
    refine ⟨?_, Or.inl h_oc⟩
    rw [h_oc, h_sc]
  · have h_oc : (d2Orbit x).card = 4 := by
      have h_inj : Set.InjOn (fun g => d2Act g x) (d2Elems : Set D2Elem) := by
        intro g₁ _ g₂ _ h_eq
        dsimp at h_eq
        by_contra h_ne
        have h_fix : d2Act (g₁.mul g₂) x = x := by
          rw [d2Act_mul, ← h_eq, d2Act_involutive]
        cases g₁ <;> cases g₂ <;> dsimp only [D2Elem.mul, d2Act] at h_fix
        all_goals
          first
          | exact h_ne rfl
          | exact h_nf h_fix
          | exact h_nf h_fix.symm
          | exact h_nrev h_fix
          | exact h_nrev h_fix.symm
          | exact h_nfrev h_fix
      unfold d2Orbit
      rw [Finset.card_image_of_injOn h_inj, card_d2Elems]
    have h_sc : (d2PointStab x).card = 1 := by
      rw [h_stab]
      decide
    refine ⟨?_, Or.inr h_oc⟩
    rw [h_oc, h_sc]

/-- Orbit-packing cardinality bound: if a code `C` is covered by a list of `(orbitSet, cap)` pairs
where `|(C ∩ O)| ≤ cap` on each orbit/stabilizer stratum, then `C.card` is bounded by `∑ cap`. -/
theorem orbit_strata_cardinality_bound
    (C : Finset (List.Vector B n))
    (strata : List (Finset (List.Vector B n) × Nat))
    (h_cov : C ⊆ strata.foldr (fun oc acc => oc.1 ∪ acc) ∅)
    (h_cap : ∀ oc ∈ strata, (C ∩ oc.1).card ≤ oc.2) :
    C.card ≤ (strata.map Prod.snd).sum := by
  induction strata generalizing C with
  | nil =>
    simp only [List.foldr_nil, subset_empty, List.map_nil, List.sum_nil,
      nonpos_iff_eq_zero, card_eq_zero] at h_cov ⊢
    exact h_cov
  | cons hd tl ih =>
    rcases hd with ⟨O, cap⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons] at h_cov ⊢
    have h_split : C = (C ∩ O) ∪ (C \ O) := by
      ext x
      by_cases hx : x ∈ O <;> simp [hx]
    have h_card_le : C.card ≤ (C ∩ O).card + (C \ O).card := by
      conv_lhs => rw [h_split]
      exact Finset.card_union_le (C ∩ O) (C \ O)
    have h_sub_tl : C \ O ⊆ tl.foldr (fun oc acc => oc.1 ∪ acc) ∅ := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hx_u := h_cov hx.1
      rw [Finset.mem_union] at hx_u
      rcases hx_u with hxO | hxtl
      · exact False.elim (hx.2 hxO)
      · exact hxtl
    have h_cap_tl : ∀ oc ∈ tl, ((C \ O) ∩ oc.1).card ≤ oc.2 := by
      intro oc hoc
      have h_sub : (C \ O) ∩ oc.1 ⊆ C ∩ oc.1 :=
        Finset.inter_subset_inter_right Finset.sdiff_subset
      exact le_trans (Finset.card_le_card h_sub) (h_cap oc (List.mem_cons_of_mem _ hoc))
    have h_hd : (C ∩ O).card ≤ cap := h_cap (O, cap) List.mem_cons_self
    have h_tl : (C \ O).card ≤ (tl.map Prod.snd).sum := ih (C \ O) h_sub_tl h_cap_tl
    omega

end OrbitStabilizerClassification

section D2ReynoldsDualAveraging

variable {n : Nat}

/-- Four-fold `D_2`-orbit sum of a `Nat`-valued shadow dual weight `u`. -/
def d2OrbitSumWeights (u : List.Vector B (n - 1) → Nat)
    (y : List.Vector B (n - 1)) : Nat :=
  ∑ g ∈ d2Elems, u (d2Act g y)

/-- `d2OrbitSumWeights u` is strictly invariant under the entire Kleinian `D_2` group. -/
theorem d2OrbitSumWeights_invariant (u : List.Vector B (n - 1) → Nat)
    (h : D2Elem) (y : List.Vector B (n - 1)) :
    d2OrbitSumWeights u (d2Act h y) = d2OrbitSumWeights u y := by
  unfold d2OrbitSumWeights
  have h_rw : (∑ g ∈ d2Elems, u (d2Act g (d2Act h y))) =
      ∑ g ∈ d2Elems, u (d2Act (h.mul g) y) := by
    apply Finset.sum_congr rfl
    intro g _
    rw [← d2Act_mul, D2Elem.mul_comm]
  rw [h_rw]
  exact sum_d2Elems_mul_left h (fun g => u (d2Act g y))

lemma sum_univ_d2OrbitSumWeights (u : List.Vector B (n - 1) → Nat) :
    (∑ y : List.Vector B (n - 1), d2OrbitSumWeights u y) =
      4 * ∑ y : List.Vector B (n - 1), u y := by
  unfold d2OrbitSumWeights
  rw [Finset.sum_comm]
  have h_each : ∀ g ∈ d2Elems,
      (∑ y : List.Vector B (n - 1), u (d2Act g y)) =
        ∑ y : List.Vector B (n - 1), u y := by
    intro g _
    have h_bij : (Finset.univ.image (d2Act g) : Finset (List.Vector B (n - 1))) =
        Finset.univ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨d2Act g z, d2Act_involutive g z⟩
    conv_rhs => rw [← h_bij, Finset.sum_image (fun a _ b _ h => d2Act_injective g h)]
  rw [Finset.sum_congr rfl h_each, Finset.sum_const, card_d2Elems, smul_eq_mul]

/-- Four-fold `D_2`-orbit expansion of a weighted conflict-clique list. -/
def d2SymmetrizeCliques (cliques : List (Finset (List.Vector B n) × Nat)) :
    List (Finset (List.Vector B n) × Nat) :=
  cliques.map (fun kw => (d2Code .id kw.1, kw.2)) ++
    cliques.map (fun kw => (d2Code .flip kw.1, kw.2)) ++
    cliques.map (fun kw => (d2Code .rev kw.1, kw.2)) ++
    cliques.map (fun kw => (d2Code .flipRev kw.1, kw.2))

lemma d2SymmetrizeCliques_valid
    (cliques : List (Finset (List.Vector B n) × Nat))
    (hCliques : ∀ kw ∈ cliques, IsConflictClique kw.1) :
    ∀ kw ∈ d2SymmetrizeCliques cliques, IsConflictClique kw.1 := by
  intro kw hkw
  simp only [d2SymmetrizeCliques, List.mem_append, List.mem_map] at hkw
  rcases hkw with (((⟨ kw0, h0, rfl ⟩ | ⟨ kw0, h0, rfl ⟩) | ⟨ kw0, h0, rfl ⟩) |
    ⟨ kw0, h0, rfl ⟩)
  · exact d2Code_preserves_conflictClique .id kw0.1 (hCliques kw0 h0)
  · exact d2Code_preserves_conflictClique .flip kw0.1 (hCliques kw0 h0)
  · exact d2Code_preserves_conflictClique .rev kw0.1 (hCliques kw0 h0)
  · exact d2Code_preserves_conflictClique .flipRev kw0.1 (hCliques kw0 h0)

lemma d2SymmetrizeCliques_weight_sum
    (cliques : List (Finset (List.Vector B n) × Nat)) :
    ((d2SymmetrizeCliques cliques).map Prod.snd).sum =
      4 * (cliques.map Prod.snd).sum := by
  have h_map : ∀ g : D2Elem,
      ((cliques.map (fun kw => (d2Code g kw.1, kw.2))).map Prod.snd) =
        cliques.map Prod.snd := by
    intro g
    rw [List.map_map]
    rfl
  simp only [d2SymmetrizeCliques, List.map_append, List.sum_append, h_map]
  omega

private lemma filter_map_d2Code_sum (g : D2Elem)
    (cliques : List (Finset (List.Vector B n) × Nat))
    (x : List.Vector B n) :
    (((cliques.map (fun kw => (d2Code g kw.1, kw.2))).filter
        (fun kw => x ∈ kw.1)).map Prod.snd).sum =
      ((cliques.filter (fun kw => d2Act g x ∈ kw.1)).map Prod.snd).sum := by
  induction cliques with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨K, w⟩
    by_cases hx : d2Act g x ∈ K <;>
      simp [List.filter, mem_d2Code, hx, ih]

/-- **`D_2`-Reynolds Orbit-Averaged Pure-`Nat` Cover Theorem (Bridge to `@pillar-2`)**:
Any scaled-`Nat` LP + non-Helly clique certificate `(S, u, cliques)` automatically lifts to a
`D_2`-invariant shadow certificate `d2OrbitSumWeights u` and `D_2`-closed clique family
`d2SymmetrizeCliques cliques` at scale `4 * S` with **exact `4×` total weight** (zero integer
bound loss in `scaled_nat_augmented_cover_bound`). -/
theorem d2_orbit_averaged_nat_cover_bound
    (S : Nat) (hS : 0 < S)
    (u : List.Vector B (n - 1) → Nat)
    (cliques : List (Finset (List.Vector B n) × Nat))
    (hCliques : ∀ kw ∈ cliques, IsConflictClique kw.1)
    (hCover : ∀ x : List.Vector B n,
      S ≤ (∑ y ∈ dS x, u y) +
        ((cliques.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum) :
    (∀ h : D2Elem, ∀ y : List.Vector B (n - 1),
      d2OrbitSumWeights u (d2Act h y) = d2OrbitSumWeights u y) ∧
    ((∑ y : List.Vector B (n - 1), d2OrbitSumWeights u y) +
        ((d2SymmetrizeCliques cliques).map Prod.snd).sum =
      4 * ((∑ y : List.Vector B (n - 1), u y) + (cliques.map Prod.snd).sum)) ∧
    (∀ C : Finset (List.Vector B n), is_OptimalCodeCandidate C →
      (4 * S) * C.card ≤
        (∑ y : List.Vector B (n - 1), d2OrbitSumWeights u y) +
          ((d2SymmetrizeCliques cliques).map Prod.snd).sum) := by
  refine ⟨d2OrbitSumWeights_invariant u, ?_, ?_⟩
  · rw [sum_univ_d2OrbitSumWeights, d2SymmetrizeCliques_weight_sum]
    omega
  · intro C hC
    apply scaled_nat_augmented_cover_bound (4 * S) (by omega)
      (d2OrbitSumWeights u) (d2SymmetrizeCliques cliques)
      (d2SymmetrizeCliques_valid cliques hCliques) _ C hC
    intro x
    have h_sh_g : ∀ g : D2Elem,
        (∑ y ∈ dS x, u (d2Act g y)) = ∑ z ∈ dS (d2Act g x), u z := by
      intro g
      rw [dS_d2Act g x]
      unfold d2Code
      rw [Finset.sum_image (fun a _ b _ h => d2Act_injective g h)]
    have h_sh : (∑ y ∈ dS x, d2OrbitSumWeights u y) =
        (∑ z ∈ dS (d2Act .id x), u z) +
          (∑ z ∈ dS (d2Act .flip x), u z) +
          (∑ z ∈ dS (d2Act .rev x), u z) +
          (∑ z ∈ dS (d2Act .flipRev x), u z) := by
      unfold d2OrbitSumWeights
      rw [Finset.sum_comm]
      have h_elems : (∑ g ∈ d2Elems, ∑ y ∈ dS x, u (d2Act g y)) =
          (∑ y ∈ dS x, u (d2Act .id y)) +
            (∑ y ∈ dS x, u (d2Act .flip y)) +
            (∑ y ∈ dS x, u (d2Act .rev y)) +
            (∑ y ∈ dS x, u (d2Act .flipRev y)) := by
        have h1 : d2Elems = insert .id {.flip, .rev, .flipRev} := rfl
        have h2 : ({.flip, .rev, .flipRev} : Finset D2Elem) =
            insert .flip {.rev, .flipRev} := rfl
        have h3 : ({.rev, .flipRev} : Finset D2Elem) =
            insert .rev {.flipRev} := rfl
        rw [h1, Finset.sum_insert (by decide),
          h2, Finset.sum_insert (by decide),
          h3, Finset.sum_insert (by decide), Finset.sum_singleton]
        omega
      rw [h_elems, h_sh_g .id, h_sh_g .flip, h_sh_g .rev, h_sh_g .flipRev]
    have h_cl : (((d2SymmetrizeCliques cliques).filter
        (fun kw => x ∈ kw.1)).map Prod.snd).sum =
        ((cliques.filter (fun kw => d2Act .id x ∈ kw.1)).map Prod.snd).sum +
          ((cliques.filter (fun kw => d2Act .flip x ∈ kw.1)).map Prod.snd).sum +
          ((cliques.filter (fun kw => d2Act .rev x ∈ kw.1)).map Prod.snd).sum +
          ((cliques.filter (fun kw => d2Act .flipRev x ∈ kw.1)).map Prod.snd).sum := by
      simp only [d2SymmetrizeCliques, List.filter_append, List.map_append,
        List.sum_append, filter_map_d2Code_sum]
    rw [h_sh, h_cl]
    have hc1 := hCover (d2Act .id x)
    have hc2 := hCover (d2Act .flip x)
    have hc3 := hCover (d2Act .rev x)
    have hc4 := hCover (d2Act .flipRev x)
    omega

end D2ReynoldsDualAveraging

section StabilizerGatingAndFlipRevSlack

variable {n : Nat}

/-- Canonical Hamming weight `List.num_Is x.val` on `List.Vector B n`. -/
abbrev hammingWt (x : List.Vector B n) : Nat :=
  List.num_Is x.val

private lemma num_Is_append_all (xs ys : List B) :
    List.num_Is (xs ++ ys) = List.num_Is xs + List.num_Is ys := by
  induction xs with
  | nil => simp [List.num_Is]
  | cons a xs' ih =>
    cases a
    · simp only [List.cons_append, List.num_Is, ih]
    · simp only [List.cons_append, List.num_Is, ih]
      omega

private lemma num_Is_reverse_eq (xs : List B) :
    List.num_Is xs.reverse = List.num_Is xs := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.reverse_cons, num_Is_append_all, ih]
    cases a <;> simp [List.num_Is]

private lemma num_Is_flip_add_eq (xs : List B) :
    List.num_Is (B.List.flip xs) + List.num_Is xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    cases a
    · simp only [B.List.flip, B.flip, List.num_Is, List.length_cons]
      omega
    · simp only [B.List.flip, B.flip, List.num_Is, List.length_cons]
      omega

lemma hammingWt_revVec (x : List.Vector B n) :
    hammingWt (revVec x) = hammingWt x :=
  num_Is_reverse_eq x.val

lemma hammingWt_flip_add (x : List.Vector B n) :
    hammingWt (B.Vector.flip x) + hammingWt x = n := by
  simpa [hammingWt, B.Vector.flip, x.property] using num_Is_flip_add_eq x.val

/-- LSB-first integer rank of a binary vector (`0 .. 2^n - 1`). -/
def vecRank (x : List.Vector B n) : Nat :=
  RootDualCertificates.lsbToNat x.val

private lemma lsbToNat_lt_two_pow (xs : List B) :
    RootDualCertificates.lsbToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [RootDualCertificates.lsbToNat]
  | cons a xs' ih =>
    cases a
    · simp only [RootDualCertificates.lsbToNat, List.length_cons, Nat.pow_succ]
      omega
    · simp only [RootDualCertificates.lsbToNat, List.length_cons, Nat.pow_succ]
      omega

private lemma lsbToNat_flip_add (xs : List B) :
    RootDualCertificates.lsbToNat (B.List.flip xs) +
      RootDualCertificates.lsbToNat xs = 2 ^ xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    have hpos : 0 < 2 ^ xs'.length := Nat.two_pow_pos xs'.length
    cases a
    · simp only [B.List.flip, B.flip, RootDualCertificates.lsbToNat,
        List.length_cons, Nat.pow_succ]
      omega
    · simp only [B.List.flip, B.flip, RootDualCertificates.lsbToNat,
        List.length_cons, Nat.pow_succ]
      omega

lemma vecRank_flip_add (x : List.Vector B n) :
    vecRank (B.Vector.flip x) + vecRank x = 2 ^ n - 1 := by
  simpa [vecRank, B.Vector.flip, x.property] using lsbToNat_flip_add x.val

lemma vecRank_flip_lt_iff (x y : List.Vector B n) :
    vecRank (B.Vector.flip x) < vecRank (B.Vector.flip y) ↔ vecRank y < vecRank x := by
  have hx := vecRank_flip_add x
  have hy := vecRank_flip_add y
  omega

/-- **`C_4` Bit-Flip Weight-Balance Functional (`v_4`)**:
counts low-weight codewords (`2 * wt < n`) minus high-weight codewords (`n < 2 * wt`). -/
def v4WeightBalance (C : Finset (List.Vector B n)) : Int :=
  ((C.filter (fun x => 2 * hammingWt x < n)).card : Int) -
    ((C.filter (fun x => n < 2 * hammingWt x)).card : Int)

/-- **`C_5` Reversal Binary-Order Functional (`v_5`)**:
counts codewords strictly smaller than their reversal minus those strictly larger. -/
def v5RevBalance (C : Finset (List.Vector B n)) : Int :=
  ((C.filter (fun x => vecRank x < vecRank (revVec x))).card : Int) -
    ((C.filter (fun x => vecRank (revVec x) < vecRank x)).card : Int)

private lemma card_filter_d2Code_eq (g : D2Elem)
    (C : Finset (List.Vector B n)) (p q : List.Vector B n → Prop)
    [DecidablePred p] [DecidablePred q]
    (h_iff : ∀ x : List.Vector B n, p (d2Act g x) ↔ q x) :
    ((d2Code g C).filter p).card = (C.filter q).card := by
  have h_img : (C.filter q).image (d2Act g) = (d2Code g C).filter p := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, mem_d2Code]
    constructor
    · rintro ⟨x, ⟨hxC, hqx⟩, rfl⟩
      exact ⟨by rwa [d2Act_involutive], (h_iff x).mpr hqx⟩
    · rintro ⟨hyC, hpy⟩
      refine ⟨d2Act g y, ⟨hyC, ?_⟩, d2Act_involutive g y⟩
      have hpy' : p (d2Act g (d2Act g y)) := by rwa [d2Act_involutive]
      exact (h_iff (d2Act g y)).mp hpy'
  rw [← h_img, Finset.card_image_of_injective _ (d2Act_injective g)]

/-- `rev` preserves Hamming weight, so `v4WeightBalance (rev C) = + v4WeightBalance C`. -/
theorem v4WeightBalance_d2Code_rev (C : Finset (List.Vector B n)) :
    v4WeightBalance (d2Code .rev C) = v4WeightBalance C := by
  unfold v4WeightBalance
  have h1 := card_filter_d2Code_eq .rev C
    (fun x => 2 * hammingWt x < n) (fun x => 2 * hammingWt x < n)
    (fun x => by simp [d2Act, hammingWt_revVec])
  have h2 := card_filter_d2Code_eq .rev C
    (fun x => n < 2 * hammingWt x) (fun x => n < 2 * hammingWt x)
    (fun x => by simp [d2Act, hammingWt_revVec])
  rw [h1, h2]

/-- `flip` complements Hamming weight (`wt ↦ n - wt`), negating `v4WeightBalance`. -/
theorem v4WeightBalance_d2Code_flip (C : Finset (List.Vector B n)) :
    v4WeightBalance (d2Code .flip C) = -v4WeightBalance C := by
  unfold v4WeightBalance
  have h1 := card_filter_d2Code_eq .flip C
    (fun x => 2 * hammingWt x < n) (fun x => n < 2 * hammingWt x)
    (fun x => by have hw := hammingWt_flip_add x; simp [d2Act]; omega)
  have h2 := card_filter_d2Code_eq .flip C
    (fun x => n < 2 * hammingWt x) (fun x => 2 * hammingWt x < n)
    (fun x => by have hw := hammingWt_flip_add x; simp [d2Act]; omega)
  rw [h1, h2]
  ring

/-- `flipRev` also complements Hamming weight, negating `v4WeightBalance`. -/
theorem v4WeightBalance_d2Code_flipRev (C : Finset (List.Vector B n)) :
    v4WeightBalance (d2Code .flipRev C) = -v4WeightBalance C := by
  have h_eq : d2Code .flipRev C = d2Code .flip (d2Code .rev C) :=
    d2Code_mul .flip .rev C
  rw [h_eq, v4WeightBalance_d2Code_flip, v4WeightBalance_d2Code_rev]

/-- `rev` swaps `x` with `revVec x`, negating `v5RevBalance`. -/
theorem v5RevBalance_d2Code_rev (C : Finset (List.Vector B n)) :
    v5RevBalance (d2Code .rev C) = -v5RevBalance C := by
  unfold v5RevBalance
  have h1 := card_filter_d2Code_eq .rev C
    (fun x => vecRank x < vecRank (revVec x))
    (fun x => vecRank (revVec x) < vecRank x)
    (fun x => by simp [d2Act, revVec_revVec])
  have h2 := card_filter_d2Code_eq .rev C
    (fun x => vecRank (revVec x) < vecRank x)
    (fun x => vecRank x < vecRank (revVec x))
    (fun x => by simp [d2Act, revVec_revVec])
  rw [h1, h2]
  ring

/-- `flip` reverses binary rank order (`flip x < flip y ↔ y < x`) and commutes with `revVec`,
so `flip` ALSO negates `v5RevBalance` (`ε_4(flip) = -1, ε_5(flip) = -1`). -/
theorem v5RevBalance_d2Code_flip (C : Finset (List.Vector B n)) :
    v5RevBalance (d2Code .flip C) = -v5RevBalance C := by
  unfold v5RevBalance
  have h1 := card_filter_d2Code_eq .flip C
    (fun x => vecRank x < vecRank (revVec x))
    (fun x => vecRank (revVec x) < vecRank x)
    (fun x => by
      simp only [d2Act]
      rw [← flip_revVec_comm x, vecRank_flip_lt_iff])
  have h2 := card_filter_d2Code_eq .flip C
    (fun x => vecRank (revVec x) < vecRank x)
    (fun x => vecRank x < vecRank (revVec x))
    (fun x => by
      simp only [d2Act]
      rw [← flip_revVec_comm x, vecRank_flip_lt_iff])
  rw [h1, h2]
  ring

/-- **Key `flip ∘ rev` Sign-Cancellation Invariance (`ε_5(flipRev) = (-1) * (-1) = +1`)**:
`d2Code .flipRev` leaves `v5RevBalance` **strictly invariant** for every code `C`!
This is the exact algebraic reason `flip ∘ rev`-stabilized orbits (`o12`, `o04` at `n = 12`)
cannot enforce the `C_5` reversal symmetry-breaking cut (`use_c5 = false`). -/
theorem v5RevBalance_d2Code_flipRev (C : Finset (List.Vector B n)) :
    v5RevBalance (d2Code .flipRev C) = v5RevBalance C := by
  have h_eq : d2Code .flipRev C = d2Code .flip (d2Code .rev C) :=
    d2Code_mul .flip .rev C
  rw [h_eq, v5RevBalance_d2Code_flip, v5RevBalance_d2Code_rev, neg_neg]

/-- **Full-`D_2` Stabilizer Joint Gating Theorem (`Stab(P) = D_2`, e.g., `o00`)**:
On any `D_2`-invariant boundary shell `T` and full-`D_2`-stabilized seed `P ⊆ T`, every valid code
`C` with `C ∩ T = P` maps to an equicardinal valid code `C' = d2Code g C` preserving `C' ∩ T = P`
that simultaneously satisfies **both** `0 ≤ v4WeightBalance C'` AND `0 ≤ v5RevBalance C'`. -/
theorem full_d2_stabilizer_joint_gating
    (T P C : Finset (List.Vector B n))
    (hT_flip : d2Code .flip T = T) (hT_rev : d2Code .rev T = T)
    (hP_flip : d2Code .flip P = P) (hP_rev : d2Code .rev P = P)
    (hC : is_OptimalCodeCandidate C) (h_seed : C ∩ T = P) :
    ∃ g : D2Elem,
      is_OptimalCodeCandidate (d2Code g C) ∧
      (d2Code g C).card = C.card ∧
      d2Code g C ∩ T = P ∧
      0 ≤ v4WeightBalance (d2Code g C) ∧
      0 ≤ v5RevBalance (d2Code g C) := by
  have hT_frev : d2Code .flipRev T = T := by
    rw [show D2Elem.flipRev = D2Elem.flip.mul D2Elem.rev from rfl,
      d2Code_mul, hT_rev, hT_flip]
  have hP_frev : d2Code .flipRev P = P := by
    rw [show D2Elem.flipRev = D2Elem.flip.mul D2Elem.rev from rfl,
      d2Code_mul, hP_rev, hP_flip]
  have h_pres : ∀ g : D2Elem, d2Code g C ∩ T = P := by
    intro g
    have hTg : d2Code g T = T := by
      cases g
      · exact d2Code_id T
      · exact hT_flip
      · exact hT_rev
      · exact hT_frev
    have hPg : d2Code g P = P := by
      cases g
      · exact d2Code_id P
      · exact hP_flip
      · exact hP_rev
      · exact hP_frev
    calc
      d2Code g C ∩ T = d2Code g C ∩ d2Code g T := by rw [hTg]
      _ = d2Code g (C ∩ T) := (d2Code_inter g C T).symm
      _ = d2Code g P := by rw [h_seed]
      _ = P := hPg
  let g₁ : D2Elem := if 0 ≤ v4WeightBalance C then .id else .flipRev
  have hv4_1 : 0 ≤ v4WeightBalance (d2Code g₁ C) := by
    by_cases h4 : 0 ≤ v4WeightBalance C
    · simp [g₁, h4]
    · simp [g₁, h4, v4WeightBalance_d2Code_flipRev]
      omega
  let g₂ : D2Elem := if 0 ≤ v5RevBalance (d2Code g₁ C) then g₁ else D2Elem.rev.mul g₁
  refine ⟨g₂, d2Code_preserves_optimalCandidate g₂ C hC,
    d2Code_card_eq g₂ C, h_pres g₂, ?_, ?_⟩
  · by_cases h5 : 0 ≤ v5RevBalance (d2Code g₁ C)
    · simp [g₂, h5, hv4_1]
    · simp only [g₂, if_neg h5]
      rw [d2Code_mul, v4WeightBalance_d2Code_rev]
      exact hv4_1
  · by_cases h5 : 0 ≤ v5RevBalance (d2Code g₁ C)
    · simp [g₂, h5]
    · simp only [g₂, if_neg h5]
      rw [d2Code_mul, v5RevBalance_d2Code_rev]
      omega

/-- **Why `flip ∘ rev`-Stabilized Orbits Carry Maximal Fractional Slack
(`Stab(P) = {id, flipRev}`)**:
1. Within `{id, flipRev}`, one can gate `0 ≤ v4WeightBalance (d2Code g C)`, **but `v5RevBalance`
   is strictly conserved (`v5(d2Code g C) = v5(C)`)**, making `C_5` reversal gating impossible
   whenever `v5RevBalance C < 0`.
2. Simultaneously, `v4WeightBalance` is **100% blind to the central Hamming shell
   `{x | 2 * hammingWt x = n}`** (`C(n, n/2)` strings at even `n`, e.g. `924` strings at `n = 12`
   vs only `64` palindromes in the kernel of `v5RevBalance`), leaving the densest middle-weight
   reversal-asymmetric subspace completely ungated! -/
theorem flipRev_stabilizer_gating_and_middle_shell_slack
    (T P C M : Finset (List.Vector B n))
    (hT_frev : d2Code .flipRev T = T) (hP_frev : d2Code .flipRev P = P)
    (hC : is_OptimalCodeCandidate C) (h_seed : C ∩ T = P)
    (hM_mid : ∀ x ∈ M, 2 * hammingWt x = n) :
    (∃ g ∈ ({.id, .flipRev} : Finset D2Elem),
      is_OptimalCodeCandidate (d2Code g C) ∧
      (d2Code g C).card = C.card ∧
      d2Code g C ∩ T = P ∧
      0 ≤ v4WeightBalance (d2Code g C)) ∧
    (∀ g ∈ ({.id, .flipRev} : Finset D2Elem),
      v5RevBalance (d2Code g C) = v5RevBalance C) ∧
    (v4WeightBalance (C ∪ M) = v4WeightBalance C) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h4 : 0 ≤ v4WeightBalance C
    · refine ⟨.id, by simp, by simpa using hC, d2Code_card_eq .id C,
        by simpa using h_seed, by simpa using h4⟩
    · have h_seed_frev : d2Code .flipRev C ∩ T = P := by
        calc
          d2Code .flipRev C ∩ T = d2Code .flipRev C ∩ d2Code .flipRev T := by
            rw [hT_frev]
          _ = d2Code .flipRev (C ∩ T) := (d2Code_inter .flipRev C T).symm
          _ = d2Code .flipRev P := by rw [h_seed]
          _ = P := hP_frev
      refine ⟨.flipRev, by simp,
        d2Code_preserves_optimalCandidate .flipRev C hC,
        d2Code_card_eq .flipRev C, h_seed_frev, ?_⟩
      rw [v4WeightBalance_d2Code_flipRev]
      omega
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simp
    · exact v5RevBalance_d2Code_flipRev C
  · unfold v4WeightBalance
    have h_low : (C ∪ M).filter (fun x => 2 * hammingWt x < n) =
        C.filter (fun x => 2 * hammingWt x < n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hxC | hxM, hlt⟩
        · exact ⟨hxC, hlt⟩
        · have hmid := hM_mid x hxM
          omega
      · rintro ⟨hxC, hlt⟩
        exact ⟨Or.inl hxC, hlt⟩
    have h_high : (C ∪ M).filter (fun x => n < 2 * hammingWt x) =
        C.filter (fun x => n < 2 * hammingWt x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hxC | hxM, hgt⟩
        · exact ⟨hxC, hgt⟩
        · have hmid := hM_mid x hxM
          omega
      · rintro ⟨hxC, hgt⟩
        exact ⟨Or.inl hxC, hgt⟩
    rw [h_low, h_high]

end StabilizerGatingAndFlipRevSlack
