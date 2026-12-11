/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.KernelNullspaceBridge
import VTlean.RootDualCertificates

/-!
# DegreeOneNoGoAndCliqueDual: Formal Falsification of Degree-1 Row Potentials & Clique Repair

This module establishes two milestone results for Open Gate #2 (`PerfectUpperBridge n`):

1. **Formal No-Go Theorem for Pure Degree-1 Shadow Potentials (`not_subVT0RowPotential_seven`
   & `not_forall_subVT0RowPotential`):**
   Even when shadow weights `u : {0, 1}^{n-1} → ℚ` are allowed unrestricted signs on the
   exact-cover hyperplane `A_nᵀ c = 1`, the dual LP optimum at `n = 7` (`|VT_0(7)| = 16`) is
   `428 / 25 = 17.12 ≥ 17 = |VT_0(7)| + 1`. By constructing an explicit `D_2`-symmetric
   rational fractional exact cover `c7 : List.Vector B 7 → ℚ` (`c7 ≥ 0`, `A_7ᵀ c7 = 1`,
   `∑ c7 = 428 / 25 ≥ 17`), weak LP duality proves `¬ SubVT0RowPotential 7` (and hence
   `¬ (∀ n ≥ 7, SubVT0RowPotential n)` and `¬ ConstantPotentialInRowSpan 7`).

2. **Repaired Clique-Augmented Exact-Cover Potential (`CliqueAugmentedRowPotential n`):**
   Augmenting unrestricted-sign shadow potentials `ψ : {0, 1}^{n-1} → ℚ` with non-negative
   weights on conflict cliques `(K, μ_K)` (`IsConflictClique K`, `0 ≤ μ_K`) yields a sound,
   non-vacuous sufficient condition `CliqueAugmentedRowPotential_imp_PerfectUpperBridge`
   that strictly shatters the `n = 7` glass ceiling (`cliqueAugmentedRowPotential_seven`,
   achieving `662 / 39 < 17`).
-/

open B List.Vector Finset BigOperators

/-! ### Part 1: General All-`n` Fractional Exact-Cover Obstruction to `SubVT0RowPotential` -/

/-- **Fractional Exact-Cover Weak-Duality Obstruction**: if there exists a non-negative
rational fractional exact cover `c : {0, 1}^n → ℚ` (`c ≥ 0`, `A_nᵀ c = 1`) whose total weight
is at least `|VT_0(n)| + 1`, then no degree-1 free-sign shadow potential can satisfy
`SubVT0RowPotential n`. -/
theorem not_subVT0RowPotential_of_fractional_cover {n : Nat}
    (c : List.Vector B n → Rat)
    (hc_nonneg : ∀ x : List.Vector B n, (0 : Rat) ≤ c x)
    (hc_eq : ∀ y : List.Vector B (n - 1),
      (∑ x : List.Vector B n, (A_mat n n x y : Rat) * c x) = 1)
    (hc_large : ((Finset.VTCode n 0).card : Rat) + 1 ≤ ∑ x : List.Vector B n, c x) :
    ¬ SubVT0RowPotential n := by
  rintro ⟨u, hu_ge, hu_lt⟩
  have h_pt : ∀ x : List.Vector B n,
      c x ≤ c x * ∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y := by
    intro x
    have hm := mul_le_mul_of_nonneg_left (hu_ge x) (hc_nonneg x)
    simpa using hm
  have h_sum_le :
      (∑ x : List.Vector B n, c x) ≤
        ∑ x : List.Vector B n,
          c x * ∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y :=
    Finset.sum_le_sum (fun x _ => h_pt x)
  have h_swap :
      (∑ x : List.Vector B n,
        c x * ∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) =
      ∑ y : List.Vector B (n - 1),
        u y * ∑ x : List.Vector B n, (A_mat n n x y : Rat) * c x := by
    have h1 :
        (∑ x : List.Vector B n,
          c x * ∑ y : List.Vector B (n - 1), (A_mat n n x y : Rat) * u y) =
        ∑ x : List.Vector B n,
          ∑ y : List.Vector B (n - 1), u y * ((A_mat n n x y : Rat) * c x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum]
  rw [h_swap] at h_sum_le
  have h_rhs :
      (∑ y : List.Vector B (n - 1),
        u y * ∑ x : List.Vector B n, (A_mat n n x y : Rat) * c x) =
      ∑ y : List.Vector B (n - 1), u y := by
    apply Finset.sum_congr rfl
    intro y _
    rw [hc_eq y, mul_one]
  rw [h_rhs] at h_sum_le
  linarith

/-! ### Part 2: Explicit `D_2`-Symmetric `428 / 25` Witness & `¬ SubVT0RowPotential 7` -/

/-- Exact integer numerators (`D = 150`, total `2568`, `2568 / 150 = 428 / 25 = 17.12`)
of a `D_2`-symmetric fractional exact cover of `{0, 1}^6` by deletion spheres of `{0, 1}^7`,
indexed by `RootDualCertificates.vecIdx` (`16`-wide `WeightGrid`). -/
def w7ExactCoverGrid : RootDualCertificates.WeightGrid := Array.mk [
  Array.mk [101, 0, 0, 55, 19, 0, 0, 75, 11, 0, 78, 0, 0, 0, 0, 75],
  Array.mk [19, 42, 0, 13, 0, 34, 28, 0, 0, 21, 0, 13, 108, 7, 0, 55],
  Array.mk [0, 53, 0, 7, 0, 31, 44, 0, 78, 10, 0, 34, 0, 31, 7, 0],
  Array.mk [0, 0, 44, 21, 28, 10, 30, 0, 0, 0, 7, 42, 0, 53, 0, 0],
  Array.mk [0, 0, 53, 0, 42, 7, 0, 0, 0, 30, 10, 28, 21, 44, 0, 0],
  Array.mk [0, 7, 31, 0, 34, 0, 10, 78, 0, 44, 31, 0, 7, 0, 53, 0],
  Array.mk [55, 0, 7, 108, 13, 0, 21, 0, 0, 28, 34, 0, 13, 0, 42, 19],
  Array.mk [75, 0, 0, 0, 0, 78, 0, 11, 75, 0, 0, 19, 55, 0, 0, 101]
]

/-- Explicit rational fractional exact-cover witness `c7 : {0, 1}^7 → ℚ` achieving total
weight `2568 / 150 = 428 / 25 = 17.12 ≥ 17 = |VT_0(7)| + 1`. -/
def c7 (x : List.Vector B 7) : Rat :=
  (RootDualCertificates.arrWeight w7ExactCoverGrid x : Rat) / (150 : Rat)

/-- `c7` is point-wise non-negative on `{0, 1}^7`. -/
theorem c7_nonneg (x : List.Vector B 7) : (0 : Rat) ≤ c7 x := by
  unfold c7
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

lemma mem_dS_iff_natMemBool_shadowIdxs {m : Nat} (x : List.Vector B (m + 1))
    (y : List.Vector B (m + 1 - 1)) :
    y ∈ dS x ↔
      RootDualCertificates.natMemBool
        (RootDualCertificates.vecIdx y)
        (RootDualCertificates.shadowIdxs x) = true := by
  rw [RootDualCertificates.natMemBool_eq_true_iff]
  unfold RootDualCertificates.shadowIdxs
  rw [RootDualCertificates.mem_dedupNat]
  have h_map : (dS_list x).map RootDualCertificates.vecIdx =
      RootDualCertificates.dSValLe x.val (m + 1 - 1) :=
    RootDualCertificates.map_vecIdx_dS_le x (m + 1 - 1)
  rw [← h_map, List.mem_map]
  unfold dS
  rw [List.mem_toFinset]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, h_eq⟩
    rwa [RootDualCertificates.vecIdx_inj h_eq] at hz

/-- Depth-`m` (`≤ 7`) balanced binary tree of precomputed `(shadowIdxs x, w x)` leaves:
avoids `128`-deep linear list recursion while evaluating `shadowIdxs x` only `128` times total. -/
inductive PairTree where
  | leaf : List Nat → Nat → PairTree
  | node : PairTree → PairTree → PairTree

def buildPairTree : (m : Nat) → (List.Vector B m → List Nat × Nat) → PairTree
  | 0, f =>
    let p := f List.Vector.nil
    PairTree.leaf p.1 p.2
  | m + 1, f =>
    PairTree.node
      (buildPairTree m (fun v => f (B.O ::ᵥ v)))
      (buildPairTree m (fun v => f (B.I ::ᵥ v)))

def sumPairTree (iy : Nat) : PairTree → Nat
  | PairTree.leaf sxs w => if RootDualCertificates.natMemBool iy sxs then w else 0
  | PairTree.node l r => sumPairTree iy l + sumPairTree iy r

lemma sumPairTree_buildPairTree (iy : Nat) :
    ∀ (m : Nat) (sFn : List.Vector B m → List Nat) (wFn : List.Vector B m → Nat),
      sumPairTree iy (buildPairTree m (fun x => (sFn x, wFn x))) =
        RootDualCertificates.allVecsSum m (fun x =>
          if RootDualCertificates.natMemBool iy (sFn x) then wFn x else 0)
  | 0, _, _ => rfl
  | m + 1, sFn, wFn => by
    simp only [buildPairTree, sumPairTree, RootDualCertificates.allVecsSum,
      sumPairTree_buildPairTree iy m]

def checkTreeCover6 (tree : PairTree) : Bool :=
  RootDualCertificates.allVecsAll 6 (fun y =>
    Nat.beq (sumPairTree (RootDualCertificates.vecIdx y) tree) 150)

/-- Shared depth-`7` `PairTree` check verifying `(A_7ᵀ w7)_y = 150` across all `64`
shadows `y ∈ {0, 1}^6`. -/
def checkExactCover7Bool : Bool :=
  checkTreeCover6
    (buildPairTree 7 (fun x =>
      (RootDualCertificates.shadowIdxs x,
        RootDualCertificates.arrWeight w7ExactCoverGrid x)))

lemma cert_w7_exact_cover : checkExactCover7Bool = true := by decide

lemma cert_w7_total_sum :
    RootDualCertificates.allVecsSum 7
      (RootDualCertificates.arrWeight w7ExactCoverGrid) = 2568 := by
  decide

lemma cert_vt0_card_seven_raw :
    RootDualCertificates.allVecsCount 7
      (fun x => Nat.beq (List.Vector.moment x % 8) 0) = 16 := by
  decide

/-- Exact cardinality `|VT_0(7)| = 16`. -/
theorem vt0_card_seven : (Finset.VTCode 7 0).card = 16 := by
  rw [RootDualCertificates.vt0_card_eq_filter_length 7,
    RootDualCertificates.allVecs_filter_length_eq_allVecsCount]
  exact cert_vt0_card_seven_raw

lemma w7_exact_cover_nat (y : List.Vector B 6) :
    (∑ x : List.Vector B 7,
      A_mat 7 7 x y * RootDualCertificates.arrWeight w7ExactCoverGrid x) = 150 := by
  have hy_bool := RootDualCertificates.allVecsAll_eq_true cert_w7_exact_cover y
  rw [Nat.beq_eq] at hy_bool
  have h_congr :
      (∑ x : List.Vector B 7,
        A_mat 7 7 x y * RootDualCertificates.arrWeight w7ExactCoverGrid x) =
      ∑ x : List.Vector B 7,
        (if RootDualCertificates.natMemBool (RootDualCertificates.vecIdx y)
            (RootDualCertificates.shadowIdxs x) then
          RootDualCertificates.arrWeight w7ExactCoverGrid x
        else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    dsimp [A_mat]
    have h_ds : cumulativeDels x 7 = dS x := rfl
    rw [h_ds]
    by_cases hmem : y ∈ dS x
    · have hb := (mem_dS_iff_natMemBool_shadowIdxs x y).mp hmem
      rw [if_pos hmem, hb]
      simp
    · have hb : RootDualCertificates.natMemBool (RootDualCertificates.vecIdx y)
          (RootDualCertificates.shadowIdxs x) = false := by
        cases hnb : RootDualCertificates.natMemBool (RootDualCertificates.vecIdx y)
            (RootDualCertificates.shadowIdxs x) with
        | false => rfl
        | true =>
          exact False.elim (hmem ((mem_dS_iff_natMemBool_shadowIdxs x y).mpr hnb))
      rw [if_neg hmem, hb]
      simp
  rw [h_congr, RootDualCertificates.univ_sum_eq_allVecs_sum,
    RootDualCertificates.allVecs_map_sum_eq_allVecsSum, ← sumPairTree_buildPairTree]
  exact hy_bool

/-- `c7` satisfies the exact-cover equation `(A_7ᵀ c7)_y = 1` at every shadow `y ∈ {0, 1}^6`. -/
theorem c7_exact_cover (y : List.Vector B 6) :
    (∑ x : List.Vector B 7, (A_mat 7 7 x y : Rat) * c7 x) = 1 := by
  have h_nat := w7_exact_cover_nat y
  have h_rat :
      (∑ x : List.Vector B 7,
        ((A_mat 7 7 x y : Rat) *
          (RootDualCertificates.arrWeight w7ExactCoverGrid x : Rat))) = (150 : Rat) := by
    exact_mod_cast h_nat
  have h_div :
      (∑ x : List.Vector B 7, (A_mat 7 7 x y : Rat) * c7 x) =
        (∑ x : List.Vector B 7,
          ((A_mat 7 7 x y : Rat) *
            (RootDualCertificates.arrWeight w7ExactCoverGrid x : Rat))) / (150 : Rat) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    unfold c7
    ring
  rw [h_div, h_rat]
  norm_num

/-- `c7` has exact total fractional weight `428 / 25` (`= 17.12`). -/
theorem c7_total_weight_eq :
    (∑ x : List.Vector B 7, c7 x) = (428 : Rat) / 25 := by
  have h_nat :
      (∑ x : List.Vector B 7, RootDualCertificates.arrWeight w7ExactCoverGrid x) = 2568 := by
    rw [RootDualCertificates.univ_sum_eq_allVecs_sum,
      RootDualCertificates.allVecs_map_sum_eq_allVecsSum]
    exact cert_w7_total_sum
  have h_rat :
      (∑ x : List.Vector B 7,
        (RootDualCertificates.arrWeight w7ExactCoverGrid x : Rat)) = (2568 : Rat) := by
    exact_mod_cast h_nat
  unfold c7
  rw [← Finset.sum_div, h_rat]
  norm_num

/-- `c7` achieves total fractional weight at least `17 = |VT_0(7)| + 1`. -/
theorem c7_total_weight_ge_seventeen :
    (17 : Rat) ≤ ∑ x : List.Vector B 7, c7 x := by
  rw [c7_total_weight_eq]
  norm_num

/-- **Degree-1 Shadow Potential No-Go Theorem at `n = 7`**: no unrestricted-sign shadow
potential `u : {0, 1}^6 → ℚ` can satisfy `A_7 u ≥ 1` and `∑ u < |VT_0(7)| + 1 = 17`. -/
theorem not_subVT0RowPotential_seven : ¬ SubVT0RowPotential 7 := by
  apply not_subVT0RowPotential_of_fractional_cover c7 c7_nonneg c7_exact_cover
  rw [vt0_card_seven, c7_total_weight_eq]
  norm_num

/-- Corollary: `ConstantPotentialInRowSpan 7` (`1_{128} ∈ im_ℚ(A_7)`) is false, even though
all eight `VT_a(7)` cosets have identical equipartition cardinality `16`. -/
theorem not_constantPotentialInRowSpan_seven : ¬ ConstantPotentialInRowSpan 7 := by
  intro hRow
  exact not_subVT0RowPotential_seven
    (ConstantPotentialInRowSpan_imp_SubVT0RowPotential (by omega) hRow)

/-- Universal falsification of asymptotic degree-1 row potentials: `SubVT0RowPotential n`
does not hold for all `n ≥ 7`. -/
theorem not_forall_subVT0RowPotential :
    ¬ (∀ n : Nat, 7 ≤ n → SubVT0RowPotential n) := by
  intro hAll
  exact not_subVT0RowPotential_seven (hAll 7 (le_refl 7))

/-! ### Part 3: Repaired Clique-Augmented Exact-Cover Potential (`CliqueAugmentedRowPotential`) -/

/-- **Repaired Open Gate #2 (`CliqueAugmentedRowPotential n`)**: there exist an
unrestricted-sign shadow potential `ψ : {0, 1}^{n-1} → ℚ` and non-negative rational
conflict-clique weights `(K, μ_K)` (`IsConflictClique K`, `0 ≤ μ_K`) dominating `1` at every
word `x ∈ {0, 1}^n` with combined dual weight strictly below `|VT_0(n)| + 1`. -/
def CliqueAugmentedRowPotential (n : Nat) : Prop :=
  ∃ (ψ : List.Vector B (n - 1) → Rat)
    (cliques : List (Finset (List.Vector B n) × Rat)),
    (∀ p ∈ cliques, IsConflictClique p.1 ∧ (0 : Rat) ≤ p.2) ∧
    (∀ x : List.Vector B n,
      (1 : Rat) ≤ (∑ y ∈ dS x, ψ y) +
        ((cliques.filter (fun p => x ∈ p.1)).map Prod.snd).sum) ∧
    (∑ y : List.Vector B (n - 1), ψ y) + (cliques.map Prod.snd).sum <
      ((Finset.VTCode n 0).card : Rat) + 1

/-- Rational conflict-clique double-counting bound: any single-deletion-correcting code `C`
picks up at most `(cliques.map Prod.snd).sum` total weight from non-negative clique cuts. -/
lemma rat_clique_list_double_count {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    ∀ (cliques : List (Finset (List.Vector B n) × Rat)),
      (∀ p ∈ cliques, IsConflictClique p.1 ∧ (0 : Rat) ≤ p.2) →
      (∑ x ∈ C, ((cliques.filter (fun p => x ∈ p.1)).map Prod.snd).sum) ≤
        (cliques.map Prod.snd).sum
  | [], _ => by simp
  | (K, w) :: rest, hCl => by
    rcases hCl (K, w) List.mem_cons_self with ⟨hK, hw⟩
    have hRest : ∀ p ∈ rest, IsConflictClique p.1 ∧ (0 : Rat) ≤ p.2 :=
      fun p hp => hCl p (List.mem_cons_of_mem _ hp)
    have h_step : ∀ x : List.Vector B n,
        ((((K, w) :: rest).filter (fun p => x ∈ p.1)).map Prod.snd).sum =
          (if x ∈ K then w else 0) +
            ((rest.filter (fun p => x ∈ p.1)).map Prod.snd).sum := by
      intro x
      by_cases hx : x ∈ K <;> simp [List.filter, hx]
    calc
      (∑ x ∈ C, ((((K, w) :: rest).filter (fun p => x ∈ p.1)).map Prod.snd).sum)
        = (∑ x ∈ C, if x ∈ K then w else 0) +
            (∑ x ∈ C, ((rest.filter (fun p => x ∈ p.1)).map Prod.snd).sum) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => h_step x)
      _ ≤ w + (rest.map Prod.snd).sum := by
          apply add_le_add
          · have h_ite : (∑ x ∈ C, if x ∈ K then w else 0) =
                ((C.filter (· ∈ K)).card : Rat) * w := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [h_ite]
            have h_card : (C.filter (· ∈ K)).card ≤ 1 :=
              conflict_clique_card_filter_le_one C K hC hK
            have h_card_rat : ((C.filter (· ∈ K)).card : Rat) ≤ 1 := by
              exact_mod_cast h_card
            have hm := mul_le_mul_of_nonneg_right h_card_rat hw
            simpa using hm
          · exact rat_clique_list_double_count C hC rest hRest
      _ = (((K, w) :: rest).map Prod.snd).sum := by simp

/-- **Clique-Augmented Exact-Cover Sufficiency**
(`CliqueAugmentedRowPotential n → PerfectUpperBridge n`): because `C.biUnion dS = Finset.univ`
holds with equality on any perfect code `C`, `ψ` requires no sign restriction while
non-negative conflict-clique multipliers cut away fractional exact-cover overhangs. -/
theorem CliqueAugmentedRowPotential_imp_PerfectUpperBridge {n : Nat}
    (hAug : CliqueAugmentedRowPotential n) : PerfectUpperBridge n := by
  rw [PerfectUpperBridge_iff_perfectCode]
  intro C hC
  rcases hAug with ⟨ψ, cliques, hCliques, hCover, hBound⟩
  have h1 : (C.card : Rat) ≤
      ∑ x ∈ C, ((∑ y ∈ dS x, ψ y) +
        ((cliques.filter (fun p => x ∈ p.1)).map Prod.snd).sum) := by
    have hs : (∑ _x ∈ C, (1 : Rat)) ≤
        ∑ x ∈ C, ((∑ y ∈ dS x, ψ y) +
          ((cliques.filter (fun p => x ∈ p.1)).map Prod.snd).sum) :=
      Finset.sum_le_sum (fun x _ => hCover x)
    simpa using hs
  rw [Finset.sum_add_distrib] at h1
  have h_part : (∑ x ∈ C, ∑ y ∈ dS x, ψ y) = ∑ y : List.Vector B (n - 1), ψ y := by
    rw [← Finset.sum_biUnion hC.1, hC.2]
  have h_clq := rat_clique_list_double_count C hC.1 cliques hCliques
  have h_lt : (C.card : Rat) < ((Finset.VTCode n 0).card : Rat) + 1 := by
    linarith
  have h_int : (C.card : Int) < ((Finset.VTCode n 0).card : Int) + 1 := by
    exact_mod_cast h_lt
  omega

/-- `SubVT0RowPotential n` (`0 < n`) embeds into `CliqueAugmentedRowPotential n` via
the empty clique list `cliques = []`. -/
theorem SubVT0RowPotential_imp_CliqueAugmentedRowPotential {n : Nat} (hn : 0 < n)
    (hSub : SubVT0RowPotential n) : CliqueAugmentedRowPotential n := by
  cases n with
  | zero => omega
  | succ m =>
    rcases hSub with ⟨u, hu_ge, hu_lt⟩
    refine ⟨u, [], ?_, ?_, ?_⟩
    · intro p hp
      simp at hp
    · intro x
      simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
      rw [← sum_A_mat_mul_rat_eq_sum_dS x u]
      exact hu_ge x
    · simpa using hu_lt

/-! ### Part 4: Constructive Verification of `CliqueAugmentedRowPotential 7` (`662 / 39 < 17`) -/

private lemma map_div_sum_eq {α : Type*} (S : Rat) :
    ∀ (l : List (α × Nat)),
      ((l.map (fun kw => (kw.1, (kw.2 : Rat) / S))).map Prod.snd).sum =
        ((l.map Prod.snd).sum : Rat) / S
  | [] => by simp
  | (_, w) :: rest => by
    simp only [List.map_cons, List.sum_cons, map_div_sum_eq S rest]
    push_cast
    ring

private lemma filter_map_div_sum_eq {n : Nat} (x : List.Vector B n) (S : Rat) :
    ∀ (l : List (Finset (List.Vector B n) × Nat)),
      (((l.map (fun kw => (kw.1, (kw.2 : Rat) / S))).filter
          (fun p => x ∈ p.1)).map Prod.snd).sum =
        (((l.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum : Rat) / S
  | [] => by simp
  | (K, w) :: rest => by
    by_cases hx : x ∈ K
    · simp only [List.map_cons, List.filter_cons, decide_eq_true hx, ↓reduceIte,
        List.sum_cons, filter_map_div_sum_eq x S rest]
      push_cast
      ring
    · have hdec : decide (x ∈ K) = false := decide_eq_false hx
      simp only [List.map_cons, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte,
        filter_map_div_sum_eq x S rest]

/-- Any pure-`Nat` dual certificate passing `RootDualCertificates.checkCliquesOnlyBool` and
`checkCoverAndBoundBool` witnesses `CliqueAugmentedRowPotential n`. -/
theorem cliqueAugmentedRowPotential_of_nat_dual_cert {n S : Nat}
    (uGrid : RootDualCertificates.WeightGrid) (raw : List (List Nat × Nat))
    (hClq : RootDualCertificates.checkCliquesOnlyBool n raw = true)
    (hCov : RootDualCertificates.checkCoverAndBoundBool n S uGrid raw = true) :
    CliqueAugmentedRowPotential n := by
  unfold RootDualCertificates.checkCliquesOnlyBool at hClq
  rw [List.all_eq_true] at hClq
  unfold RootDualCertificates.checkCoverAndBoundBool at hCov
  simp only [Bool.and_eq_true, Nat.ble_eq] at hCov
  rcases hCov with ⟨⟨hS, hCoverOk⟩, hBoundLe⟩
  have hS_rat : (0 : Rat) < (S : Rat) := by exact_mod_cast hS
  let natClq := RootDualCertificates.toFinsetCliques n raw
  let ψ : List.Vector B (n - 1) → Rat :=
    fun y => (RootDualCertificates.arrWeight uGrid y : Rat) / (S : Rat)
  let ratClq : List (Finset (List.Vector B n) × Rat) :=
    natClq.map (fun kw => (kw.1, (kw.2 : Rat) / (S : Rat)))
  refine ⟨ψ, ratClq, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [ratClq] at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨kw, hkw, rfl⟩
    dsimp only [natClq, RootDualCertificates.toFinsetCliques] at hkw
    rw [List.mem_map] at hkw
    rcases hkw with ⟨rw_item, hrw, rfl⟩
    exact ⟨RootDualCertificates.isConflictClique_of_checkCliquePairs _ (hClq rw_item hrw),
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_rat)⟩
  · intro x
    have hx := RootDualCertificates.allVecsAll_eq_true hCoverOk x
    rw [Nat.ble_eq] at hx
    have h_nat : S ≤ (∑ y ∈ dS x, RootDualCertificates.arrWeight uGrid y) +
        ((natClq.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum := by
      rw [RootDualCertificates.sum_dS_arrWeight_eq x uGrid]
      exact le_trans hx (Nat.add_le_add_left
        (RootDualCertificates.raw_filter_sum_le x raw) _)
    have h_rat : (S : Rat) ≤
        ((∑ y ∈ dS x, RootDualCertificates.arrWeight uGrid y : Nat) : Rat) +
          (((natClq.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum : Rat) := by
      exact_mod_cast h_nat
    have h_sh : (∑ y ∈ dS x, ψ y) =
        ((∑ y ∈ dS x, RootDualCertificates.arrWeight uGrid y : Nat) : Rat) / (S : Rat) := by
      dsimp [ψ]
      rw [← Finset.sum_div]
      push_cast
      rfl
    rw [h_sh, filter_map_div_sum_eq x (S : Rat) natClq, ← add_div]
    exact (le_div_iff₀ hS_rat).mpr (by linarith)
  · have h_sh_tot :
        (∑ y : List.Vector B (n - 1), ψ y) =
          ((RootDualCertificates.allVecsSum (n - 1)
            (RootDualCertificates.arrWeight uGrid) : Nat) : Rat) / (S : Rat) := by
      dsimp [ψ]
      rw [← Finset.sum_div]
      have hn_eq :
          (∑ y : List.Vector B (n - 1), RootDualCertificates.arrWeight uGrid y) =
            RootDualCertificates.allVecsSum (n - 1)
              (RootDualCertificates.arrWeight uGrid) := by
        rw [RootDualCertificates.univ_sum_eq_allVecs_sum,
          RootDualCertificates.allVecs_map_sum_eq_allVecsSum]
      have hr_eq :
          (∑ y : List.Vector B (n - 1), (RootDualCertificates.arrWeight uGrid y : Rat)) =
            ((RootDualCertificates.allVecsSum (n - 1)
              (RootDualCertificates.arrWeight uGrid) : Nat) : Rat) := by
        exact_mod_cast hn_eq
      rw [hr_eq]
    have h_cl_tot :
        (ratClq.map Prod.snd).sum = ((raw.map Prod.snd).sum : Rat) / (S : Rat) := by
      rw [map_div_sum_eq (S : Rat) natClq,
        RootDualCertificates.map_snd_toFinsetCliques n raw]
    have h_vt_eq :
        (Finset.VTCode n 0).card =
          RootDualCertificates.allVecsCount n
            (fun x => Nat.beq (List.Vector.moment x % (n + 1)) 0) := by
      rw [RootDualCertificates.vt0_card_eq_filter_length n,
        RootDualCertificates.allVecs_filter_length_eq_allVecsCount]
    rw [← h_vt_eq] at hBoundLe
    have h_lt_nat :
        RootDualCertificates.allVecsSum (n - 1) (RootDualCertificates.arrWeight uGrid) +
          (raw.map Prod.snd).sum < S * ((Finset.VTCode n 0).card + 1) := hBoundLe
    have h_lt_rat :
        ((RootDualCertificates.allVecsSum (n - 1)
            (RootDualCertificates.arrWeight uGrid) : Nat) : Rat) +
          ((raw.map Prod.snd).sum : Rat) <
        (S : Rat) * (((Finset.VTCode n 0).card : Rat) + 1) := by
      exact_mod_cast h_lt_nat
    rw [h_sh_tot, h_cl_tot, ← add_div]
    exact (div_lt_iff₀ hS_rat).mpr (by linarith)

/-- `CliqueAugmentedRowPotential 7` holds unconditionally (`662 / 39 < 17`), strictly
overcoming the `428 / 25 ≥ 17` degree-1 glass ceiling at `n = 7`. -/
theorem cliqueAugmentedRowPotential_seven : CliqueAugmentedRowPotential 7 :=
  cliqueAugmentedRowPotential_of_nat_dual_cert
    RootDualCertificates.uArr7 RootDualCertificates.cliques7
    RootDualCertificates.cert_n7_clq RootDualCertificates.cert_n7_cov

/-- Sharp separation at dyadic `n = 7`: pure degree-1 shadow potentials fail while
non-Helly clique-augmented potentials succeed. -/
theorem degree_one_vs_clique_separation_seven :
    ¬ SubVT0RowPotential 7 ∧ CliqueAugmentedRowPotential 7 :=
  ⟨not_subVT0RowPotential_seven, cliqueAugmentedRowPotential_seven⟩
