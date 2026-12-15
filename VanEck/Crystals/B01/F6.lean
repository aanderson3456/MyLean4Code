/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT
-/
import Crystals.B01.F3
import Crystals.B01.F4
import Crystals.B01.F5

/-! # Crystal B01 / Facet F6: Escalating Tail-Multiplicity & Zero-Density Dichotomy -/

/-- Every tail `(N_0, ∞)` hits some positive value `> r` times in `(N_0, N]` with an explicit
witness finset of size `≥ r + 1`. -/
theorem b01_f6_peak_tail_mult_unbounded (g : ℕ → ℕ) (M_0 N_0 r : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∃ N > N_0, ∃ v > 0, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ∧
      ∃ S : Finset ℕ, r + 1 ≤ S.card ∧ S ⊆ (Finset.Ioc N_0 N).filter (fun m => g m = v) := by {
  rcases b01_f3_exists_tail_occ_finset g M_0 h_rec (r + 1) N_0 with ⟨v, hv, S, hS_card, hS_mem⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card.symm ▸ Nat.succ_pos r)
  let N := S.max' hS_ne
  have hS_sub : S ⊆ (Finset.Ioc N_0 N).filter (fun m => g m = v) := fun m hm =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(hS_mem m hm).1, Finset.le_max' S m hm⟩, (hS_mem m hm).2⟩
  exact ⟨N, (hS_mem N (Finset.max'_mem S hS_ne)).1, v, hv,
    lt_of_lt_of_le (hS_card ▸ Nat.lt_succ_self r) (Finset.card_le_card hS_sub),
    S, le_of_eq hS_card.symm, hS_sub⟩
}

/-- Combining `F3` and `F4`, produce strictly increasing pairwise disjoint intervals `(a k, b k]`
with `N_0 ≤ a 0`, `k < b k - a k`, and witnesses `v k > 0` of multiplicity `≥ k + 1`. -/
theorem b01_f6_disjoint_escalating_blocks (g : ℕ → ℕ) (M_0 N_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∃ (a b v : ℕ → ℕ), N_0 ≤ a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, k < b k - a k) ∧
      (∀ k, v k > 0 ∧
        k + 1 ≤ ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v k)).card) := by {
  let step (n k : ℕ) := Classical.choose (b01_f6_peak_tail_mult_unbounded g M_0 n k h_rec)
  have h_spec (n k : ℕ) := Classical.choose_spec (b01_f6_peak_tail_mult_unbounded g M_0 n k h_rec)
  let blk : ℕ → ℕ × ℕ := Nat.rec (N_0, step N_0 0)
    (fun k prev => (prev.2 + 1, step (prev.2 + 1) (k + 1)))
  let a : ℕ → ℕ := fun k => (blk k).1
  let b : ℕ → ℕ := fun k => (blk k).2
  have hb : ∀ k, b k = step (a k) k := fun k => Nat.casesOn k rfl (fun _ => rfl)
  have h_chain : ∀ k, a k < b k ∧ b k < a (k + 1) :=
    fun k => ⟨hb k ▸ (h_spec (a k) k).1, Nat.lt_succ_self (b k)⟩
  let v : ℕ → ℕ := fun k => Classical.choose (h_spec (a k) k).2
  have hv : ∀ k, v k > 0 ∧
      k + 1 ≤ ((Finset.Ioc (a k) (b k)).filter (fun m => g m = v k)).card := fun k => by {
    rcases Classical.choose_spec (h_spec (a k) k).2 with ⟨hpos, hlt, _⟩
    exact ⟨hpos, hb k ▸ Nat.succ_le_of_lt hlt⟩
  }
  refine ⟨a, b, v, le_rfl, h_chain, b01_f4_chain_disjoint_Ioc a b h_chain, fun k => ?_, hv⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self k)
    ((hv k).2.trans ((Finset.card_filter_le _ _).trans_eq (Nat.card_Ioc (a k) (b k))))
}

/-- Under vanishing zero density (`(r + 2) * Z(N) ≤ N` past `N_K`), `F4` pigeonhole forces
peak positive tail multiplicity `> r` on `(N_0, N]` for every `N` past an explicit threshold. -/
theorem b01_f6_vanishing_zero_density_mult_threshold (g : ℕ → ℕ) (M_0 N_0 N_K r : ℕ)
    (h_rec : IsVanEckFrom g M_0)
    (h_van : ∀ N ≥ N_K, (r + 2) * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) :
    ∀ N > max N_K ((r + 2) * ((r + 1) * (M_0 + 1) + N_0)),
      ∃ v > 0, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card := by {
  intro N hN
  by_contra h_none
  have h_mult : ∀ v > 0, ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card ≤ r :=
    fun v hv => Nat.le_of_not_lt (fun hgt => h_none ⟨v, hv, hgt⟩)
  let Z := ((Finset.Icc 0 N).filter (fun m => g m = 0)).card
  have h_lo := (b01_f4_zero_density_lower_of_bounded_mult g M_0 N_0 N r h_rec h_mult).2
  have h_hi : (r + 2) * Z ≤ N := h_van N (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hN))
  have h_le : (r + 1) * N + N ≤ (r + 1) * N + (r + 2) * ((r + 1) * (M_0 + 1) + N_0) :=
    calc (r + 1) * N + N
      _ = (r + 2) * N := by { ring }
      _ ≤ (r + 2) * ((r + 1) * Z + (r + 1) * (M_0 + 1) + N_0) := Nat.mul_le_mul_left (r + 2) h_lo
      _ = (r + 1) * ((r + 2) * Z) + (r + 2) * ((r + 1) * (M_0 + 1) + N_0) := by { ring }
      _ ≤ (r + 1) * N + (r + 2) * ((r + 1) * (M_0 + 1) + N_0) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) h_hi) _
  exact Nat.not_lt_of_ge (Nat.le_of_add_le_add_left h_le) (lt_of_le_of_lt (le_max_right _ _) hN)
}

/-- If `f N / N` does not vanish, then `N ≤ c * f N` holds infinitely often for some `c ≥ 1`. -/
lemma b01_f6_not_vanishing_density_imp_limsup (f : ℕ → ℕ)
    (h_not : ¬ ∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * f N ≤ N) :
    ∃ c ≥ 1, ∀ N_0, ∃ N > N_0, N ≤ c * f N := by {
  rcases Classical.not_forall.mp h_not with ⟨c, hc⟩
  rcases Classical.not_imp.mp hc with ⟨hc1, hc_not⟩
  refine ⟨c, hc1, fun N_0 => ?_⟩
  rcases Classical.not_forall.mp (not_exists.mp hc_not (N_0 + 1)) with ⟨N, hN⟩
  rcases Classical.not_imp.mp hN with ⟨hN_ge, hN_gt⟩
  exact ⟨N, Nat.lt_of_succ_le hN_ge, Nat.le_of_lt (lt_of_not_ge hN_gt)⟩
}

/-- Quantitative zero-density dichotomy: either zero density vanishes (forcing explicit `F4`
high-multiplicity thresholds on every tail `(N_0, N]`) or `limsup Z(N)/N ≥ 1/c` forces `[C2]`
with an explicit witness `1 ≤ v ≤ c`. -/
theorem b01_f6_zero_density_quantitative_dichotomy (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ((∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∧
      ∀ N_0 r, ∃ M, ∀ N > M, ∃ v > 0, r < ((Finset.Ioc N_0 N).filter (fun m => g m = v)).card) ∨
    (∃ c ≥ 1, (∀ N_0, ∃ N > N_0, N ≤ c * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) ∧
      ∃ v, 1 ≤ v ∧ v ≤ c ∧ ∀ N_0, ∃ m > N_0, g m = v) := by {
  by_cases h_van : ∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
      K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N
  · refine Or.inl ⟨h_van, fun N_0 r => ?_⟩
    rcases h_van (r + 2) (Nat.succ_le_succ (Nat.zero_le (r + 1))) with ⟨N_K, hNK⟩
    exact ⟨max N_K ((r + 2) * ((r + 1) * (M_0 + 1) + N_0)),
      b01_f6_vanishing_zero_density_mult_threshold g M_0 N_0 N_K r h_rec hNK⟩
  · rcases b01_f6_not_vanishing_density_imp_limsup
        (fun N => ((Finset.Icc 0 N).filter (fun m => g m = 0)).card) h_van with
      ⟨c, hc1, h_dens⟩
    exact Or.inr ⟨c, hc1, h_dens,
      b01_f5_pos_zero_density_implies_inf_small_val g M_0 c h_rec h_dens⟩
}

/-- Zero-density vs `[C2]` dichotomy: for every `IsVanEckFrom g M_0`, either zero density
vanishes (`∀ K ≥ 1, eventually K * Z(N) ≤ N`) or some positive value occurs infinitely often. -/
theorem b01_f6_zero_density_dichotomy (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    (∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K, K * ((Finset.Icc 0 N).filter (fun m => g m = 0)).card ≤ N) ∨
    (∃ v > 0, ∀ N_0, ∃ m > N_0, g m = v) := by {
  rcases b01_f6_zero_density_quantitative_dichotomy g M_0 h_rec with
    ⟨h_van, _⟩ | ⟨_, _, _, v, hv1, _, hinf⟩
  · exact Or.inl h_van
  · exact Or.inr ⟨v, lt_of_lt_of_le Nat.zero_lt_one hv1, hinf⟩
}

/-- Specialization to `vanEckNthTerm`: zero-density vs `[C2]` dichotomy, explicit `v ≤ c`
upper bound under `limsup Z(N)/N ≥ 1/c`, and disjoint escalating positive-multiplicity blocks. -/
theorem b01_f6_vanEck_zero_density_dichotomy :
    ((∀ K ≥ 1, ∃ N_K, ∀ N ≥ N_K,
        K * ((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card ≤ N) ∨
      (∃ v > 0, ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v)) ∧
    (∀ c, (∀ N_0, ∃ N > N_0,
        N ≤ c * ((Finset.Icc 0 N).filter (fun m => vanEckNthTerm m = 0)).card) →
      ∃ v, 1 ≤ v ∧ v ≤ c ∧ ∀ N_0, ∃ m > N_0, vanEckNthTerm m = v) ∧
    (∀ N_0, ∃ (a b v : ℕ → ℕ), N_0 ≤ a 0 ∧ (∀ k, a k < b k ∧ b k < a (k + 1)) ∧
      (∀ j k, j ≠ k → Disjoint (Finset.Ioc (a j) (b j)) (Finset.Ioc (a k) (b k))) ∧
      (∀ k, k < b k - a k) ∧ (∀ k, v k > 0 ∧
        k + 1 ≤ ((Finset.Ioc (a k) (b k)).filter (fun m => vanEckNthTerm m = v k)).card)) := by {
  exact ⟨b01_f6_zero_density_dichotomy vanEckNthTerm 0 (vanEckNthTerm_isVanEckFrom 0),
    fun c h_dens => b01_f5_pos_zero_density_implies_inf_small_val vanEckNthTerm 0 c
      (vanEckNthTerm_isVanEckFrom 0) h_dens,
    fun N_0 => b01_f6_disjoint_escalating_blocks vanEckNthTerm 0 N_0
      (vanEckNthTerm_isVanEckFrom 0)⟩
}
