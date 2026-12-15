/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B04 — Facet F8 (Apex Crown): `OnlyEvenFrom` 7-Fold Collapse & Unconditional `[C2]` Crown.
-/
import Crystals.B04.F6
import Crystals.B04.F7

open R05Sub05 Finset

/-- **7-Fold Structural Collapse Predicate** under `OnlyEvenFrom g A` at zero `z_0`: (1) locked
parity, bounded zero-parity subtrack (`≤ B`), `0 < B`, (2) `O(N)` sum, (3) `Z = O(√N)` & `Z/N → 0`,
(4) `#distinct = O(√N)` & `→ 0`, (5) arbitrarily long zero-free runs, (6) `≥ 75%` `≤ 4 * (B + 1)`,
(7) positive even `0 < v ≤ 4 * (B + 1)` with density, `[C2]`, and `Z + #distinct` dominance. -/
def b04_f8_SevenfoldCollapse (g : ℕ → ℕ) (A z_0 : ℕ) : Prop :=
  ((∀ z ≥ z_0, g z = 0 → z % 2 = z_0 % 2) ∧
    (∀ m, m % 2 = z_0 % 2 → g m ≤ prefixMaxFn g z_0) ∧ 0 < prefixMaxFn g z_0) ∧
  (∀ N, ∑ n ∈ range (N + 1), g n ≤
    (∑ n ∈ range (z_0 + 1), g n) + (2 * prefixMaxFn g z_0 + 1) * N) ∧
  ((∃ C_0 C_1, ∀ N, ((range (N + 1)).filter (fun n => g n = 0)).card ^ 2 ≤ C_0 + C_1 * N) ∧
    (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).filter (fun n => g n = 0)).card ≤ N)) ∧
  ((∃ C_0 C_1, ∀ N, ((range (N + 1)).image g).card ^ 2 ≤ C_0 + C_1 * N) ∧
    (∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).image g).card ≤ N)) ∧
  (∀ L, ∃ a ≥ A, ∀ m ∈ Ico a (a + L), g m ≠ 0) ∧
  (∀ N, 3 * N ≤ 4 * ((Ico (z_0 + 1) (N + 1)).filter
    (fun n => g n ≤ 4 * (prefixMaxFn g z_0 + 1))).card + 4 * z_0) ∧
  (∃ v, 0 < v ∧ v % 2 = 0 ∧ v ≤ 4 * (prefixMaxFn g z_0 + 1) ∧
    (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
      ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
    (∀ N_0, ∃ m > N_0, g m = v) ∧
    (∀ M N_0, ∃ N > N_0, M * (((range (N + 1)).filter (fun n => g n = 0)).card +
      ((range (N + 1)).image g).card) < ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card))

/-- **Linear Density Dominates Vanishing Sums**: cofinal `3 * N / 4 - z_0 ≤ C * f N` outgrows any
multiple `M * (h_1 N + h_2 N)` of two vanishing-density sequences `h_1, h_2`. -/
lemma b04_f8_linear_density_outgrows_vanishing_sum (f h_1 h_2 : ℕ → ℕ) (z_0 C : ℕ)
    (h_lb : ∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ C * f N)
    (h_v1 : ∀ K, ∃ N_K, ∀ N ≥ N_K, K * h_1 N ≤ N)
    (h_v2 : ∀ K, ∃ N_K, ∀ N ≥ N_K, K * h_2 N ≤ N) :
    ∀ M N_0, ∃ N > N_0, M * (h_1 N + h_2 N) < f N := by {
  intro M N_0
  by_contra hno
  refine b04_f7_linear_density_contradicts_vanishing f z_0 C h_lb (fun K => ?_)
  rcases h_v1 (2 * K * M) with ⟨N_1, hN1⟩
  rcases h_v2 (2 * K * M) with ⟨N_2, hN2⟩
  refine ⟨N_1 + N_2 + (N_0 + 1), fun N hN => Nat.le_of_mul_le_mul_left (calc
    2 * (K * f N) ≤ 2 * (K * (M * (h_1 N + h_2 N))) := Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left K (le_of_not_gt (fun hlt => hno ⟨N, lt_of_lt_of_le
          (Nat.lt_succ_self N_0) (le_trans (Nat.le_add_left _ _) hN), hlt⟩)))
    _ = 2 * K * M * h_1 N + 2 * K * M * h_2 N := by { ring }
    _ ≤ N + N := Nat.add_le_add
        (hN1 N (le_trans (Nat.le_add_right N_1 N_2) (le_trans (Nat.le_add_right _ _) hN)))
        (hN2 N (le_trans (Nat.le_add_left N_2 N_1) (le_trans (Nat.le_add_right _ _) hN)))
    _ = 2 * N := by { ring }) Nat.two_pos⟩ }

/-- **Positive Even Density Overwhelms Zeros and Distinct Values**: fuses `F6` (vanishing zero and
distinct densities) with `F7` (positive even density) so `v` outgrows `M * (Z + #distinct)`. -/
theorem b04_f8_pos_even_outgrows_zeros_and_distinct (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    ∃ v, 0 < v ∧ v % 2 = 0 ∧ v ≤ 4 * (prefixMaxFn g z_0 + 1) ∧
      (∀ N_0, ∃ N > N_0, 3 * N / 4 - z_0 ≤ (4 * (prefixMaxFn g z_0 + 1) + 1) *
        ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) ∧
      (∀ N_0, ∃ m > N_0, g m = v) ∧
      (∀ M N_0, ∃ N > N_0, M * (((range (N + 1)).filter (fun n => g n = 0)).card +
        ((range (N + 1)).image g).card) <
        ((Ico (z_0 + 1) (N + 1)).filter (fun n => g n = v)).card) := by {
  rcases b04_f7_onlyEvenFrom_forces_pos_even_pos_density g M_0 A z_0 h_rec h_ev hMA hAz hz0 with
    ⟨v, hv_pos, hv_ev, hv_le, hv_dens, hv_inf⟩
  have h6 := b04_f6_onlyEvenFrom_sixfold_collapse g M_0 A z_0 h_rec h_ev hMA hAz hz0
  have hD := (b04_f6_onlyEvenFrom_distinct_sqrt_and_density_zero g M_0 A h_rec h_ev hMA).2
  exact ⟨v, hv_pos, hv_ev, hv_le, hv_dens, hv_inf,
    b04_f8_linear_density_outgrows_vanishing_sum _ _ _ z_0 (4 * (prefixMaxFn g z_0 + 1) + 1)
      hv_dens h6.2.2.1.2 hD⟩ }

/-- **7-Fold Structural Collapse Under `OnlyEvenFrom`**: fuses `F6`'s 6-fold structural collapse
with `F7`'s strictly positive even density breakthrough and dominance over `Z(N) + #distinct(N)`. -/
theorem b04_f8_onlyEvenFrom_sevenfold_collapse (g : ℕ → ℕ) (M_0 A z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (hAz : A ≤ z_0) (hz0 : g z_0 = 0) :
    b04_f8_SevenfoldCollapse g A z_0 := by {
  have h6 := b04_f6_onlyEvenFrom_sixfold_collapse g M_0 A z_0 h_rec h_ev hMA hAz hz0
  exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1,
    b04_f8_pos_even_outgrows_zeros_and_distinct g M_0 A z_0 h_rec h_ev hMA hAz hz0⟩ }

/-- **Unbounded `OnlyEvenFrom` 7-Fold Crown**: drops `z_0`, proving every unbounded `IsVanEckFrom`
with `OnlyEvenFrom g A` (`M_0 ≤ A`) attains a locking zero `z_0 ≥ A` with full 7-fold collapse. -/
theorem b04_f8_unbounded_onlyEvenFrom_sevenfold_crown (g : ℕ → ℕ) (M_0 A : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_ev : OnlyEvenFrom g A)
    (hMA : M_0 ≤ A) (h_unb : ∀ B, ∃ j, B < g j) :
    ∃ z_0 ≥ A, g z_0 = 0 ∧ b04_f8_SevenfoldCollapse g A z_0 := by {
  rcases b04_f6_unbounded_onlyEvenFrom_sixfold_collapse g M_0 A h_rec h_ev hMA h_unb with
    ⟨z_0, hAz, hz0, _⟩
  exact ⟨z_0, hAz, hz0, b04_f8_onlyEvenFrom_sevenfold_collapse g M_0 A z_0 h_rec h_ev hMA hAz hz0⟩ }

/-- **Contrapositive Parity Escape Trigger**: for unbounded `IsVanEckFrom g M_0`, failure of even
`[C2]`, non-vanishing `Z/N` or `#distinct/N`, or bounded zero-free runs forces infinite odds. -/
theorem b04_f8_escape_triggers_infinite_odds (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_unb : ∀ B, ∃ j, B < g j) :
    ((¬ ∃ v, 0 < v ∧ v % 2 = 0 ∧ ∀ N_0, ∃ m > N_0, g m = v) ∨
      (¬ ∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).filter (fun n => g n = 0)).card ≤ N) ∨
      (¬ ∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).image g).card ≤ N) ∨
      (¬ ∀ L, ∃ a ≥ M_0, ∀ m ∈ Ico a (a + L), g m ≠ 0)) →
      ∀ N, ∃ m ≥ N, g m % 2 = 1 := by {
  intro h_esc N
  by_contra hno
  have h_ev : OnlyEvenFrom g (M_0 + N) := fun m hm => by {
    rcases Nat.mod_two_eq_zero_or_one (g m) with h0 | h1
    · exact h0
    · exact False.elim (hno ⟨m, le_trans (Nat.le_add_left N M_0) hm, h1⟩) }
  rcases b04_f8_unbounded_onlyEvenFrom_sevenfold_crown g M_0 (M_0 + N) h_rec h_ev
    (Nat.le_add_right M_0 N) h_unb with ⟨z_0, _, _, h7⟩
  rcases h7 with ⟨_, _, ⟨_, hZ⟩, ⟨_, hD⟩, hRuns, _, ⟨v, hv_pos, hv_ev, _, _, hv_inf, _⟩⟩
  rcases h_esc with h_nc2 | h_nZ | h_nD | h_nR
  · exact h_nc2 ⟨v, hv_pos, hv_ev, hv_inf⟩
  · exact h_nZ hZ
  · exact h_nD hD
  · exact h_nR (fun L => (hRuns L).imp (fun _ ⟨ha, hnz⟩ =>
      ⟨le_trans (Nat.le_add_right M_0 N) ha, hnz⟩)) }

/-- **Apex Crown — `vanEckNthTerm` `OnlyEvenFrom` 7-Fold Collapse, `[C2]` & Parity Escape**:
refutes `A = 0, 1`, proves `OnlyEvenFrom → 2 ≤ A ∧` 7-fold collapse + `[C2]`, parity dichotomy,
and contrapositive escape triggers forcing infinitely many odd terms in `vanEckNthTerm`. -/
theorem b04_f8_crown_vanEck_onlyEven_collapse_and_dichotomy :
    ¬ OnlyEvenFrom vanEckNthTerm 0 ∧ ¬ OnlyEvenFrom vanEckNthTerm 1 ∧
    (∀ A, OnlyEvenFrom vanEckNthTerm A →
      2 ≤ A ∧ (∃ z_0 ≥ A, vanEckNthTerm z_0 = 0 ∧ b04_f8_SevenfoldCollapse vanEckNthTerm A z_0) ∧
      (∃ v, 0 < v ∧ v % 2 = 0 ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v)) ∧
    ((∀ N, ∃ m ≥ N, vanEckNthTerm m % 2 = 1) ∨ ∃ A ≥ 2, OnlyEvenFrom vanEckNthTerm A) ∧
    (((¬ ∃ v, 0 < v ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v) ∨
      (¬ ∀ K, ∃ N_K, ∀ N ≥ N_K,
        K * ((range (N + 1)).filter (fun n => vanEckNthTerm n = 0)).card ≤ N) ∨
      (¬ ∀ K, ∃ N_K, ∀ N ≥ N_K, K * ((range (N + 1)).image vanEckNthTerm).card ≤ N) ∨
      (¬ ∀ L, ∃ a, ∀ m ∈ Ico a (a + L), vanEckNthTerm m ≠ 0)) →
      ∀ N, ∃ m ≥ N, vanEckNthTerm m % 2 = 1) := by {
  have href := b04_f7_vanEck_small_onlyEven_refutations
  refine ⟨href.1, href.2.1, fun A hA => ?_, b04_f7_vanEck_onlyEvenFrom_dichotomy.2, fun h => ?_⟩
  · rcases b04_f8_unbounded_onlyEvenFrom_sevenfold_crown vanEckNthTerm 0 A
      (vanEckNthTerm_isVanEckFrom 0) hA (Nat.zero_le A) b04_f7_vanEck_unbounded with
      ⟨z_0, hAz, hz0, h7⟩
    have ⟨_, _, _, _, _, _, v, hv_pos, hv_ev, _, _, hv_inf, _⟩ := h7
    exact ⟨href.2.2 A hA, ⟨z_0, hAz, hz0, h7⟩, ⟨v, hv_pos, hv_ev, hv_inf⟩⟩
  · refine b04_f8_escape_triggers_infinite_odds vanEckNthTerm 0
      (vanEckNthTerm_isVanEckFrom 0) b04_f7_vanEck_unbounded ?_
    rcases h with h_nc2 | h_nZ | h_nD | h_nR
    · exact Or.inl (fun ⟨v, hv_pos, _, hv_inf⟩ => h_nc2 ⟨v, hv_pos, hv_inf⟩)
    · exact Or.inr (Or.inl h_nZ)
    · exact Or.inr (Or.inr (Or.inl h_nD))
    · exact Or.inr (Or.inr (Or.inr (fun hR => h_nR (fun L => (hR L).imp (fun _ h1 => h1.2))))) }
