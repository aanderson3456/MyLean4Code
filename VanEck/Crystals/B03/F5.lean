/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Crystal B03 / Facet F5: `O(log X)` Lucas Cover & Unconditional `ModOneTwoSet M` (`M ≥ 5`) Hulls. -/
import Crystals.B03.F1
import Crystals.B03.F2

/-- Finite logarithmic cover of `{0, 1, 2}` and generalized Lucas terms `U_n(a, b) ≤ 2 ^ K`. -/
def b03_f5_lucasFinset (a b K : ℕ) : Finset ℕ :=
  (Finset.range (2 * K + 4)).image (b03_f2_lucasU a b) ∪ {0, 1, 2}

/-- Strict exponential escape: for `1 ≤ a`, `1 ≤ b`, `2 * K + 4 ≤ n`, `2 ^ K < U_n(a, b)`. -/
theorem b03_f5_lucasU_gt_pow_two (a b K n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 2 * K + 4 ≤ n) :
    2 ^ K < b03_f2_lucasU a b n := lt_of_lt_of_le (Nat.pow_lt_pow_right (by { decide })
  (Nat.lt_succ_self K)) (le_trans ((Nat.mul_div_right (K + 1) Nat.zero_lt_two ▸ (by { ring } :
    2 * (K + 1) + 2 = 2 * K + 4) ▸ (b03_f2_lucasU_exp_lower a b (2 * (K + 1)) ha hb).2) :
    2 ^ (K + 1) ≤ _) (b03_f2_lucasU_mono a b ha hn))

/-- `O(log X)` Lucas cover: `U_n(a, b) ≤ 2^K` and `x ≤ 2` lie in `b03_f5_lucasFinset` (`≤ 2K+7`). -/
theorem b03_f5_lucasFinset_card_le (a b K : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ n, b03_f2_lucasU a b n ≤ 2 ^ K → b03_f2_lucasU a b n ∈ b03_f5_lucasFinset a b K) ∧
      (∀ x, x ≤ 2 → x ∈ b03_f5_lucasFinset a b K) ∧ (b03_f5_lucasFinset a b K).card ≤ 2 * K + 7 :=
  ⟨fun n h => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr
    (Nat.lt_of_not_ge (fun g => Nat.not_lt_of_ge h (b03_f5_lucasU_gt_pow_two a b K n ha hb g))),
    rfl⟩), fun x hx => Finset.mem_union_right _ ((by { decide } : Finset.range 3 = {0, 1, 2}) ▸
    Finset.mem_range.mpr (Nat.lt_succ_of_le hx)), le_trans (Finset.card_union_le _ _) (Nat.add_assoc
    (2 * K) 4 3 ▸ add_le_add (Finset.card_image_le.trans (Finset.card_range _).le) (by { decide }))⟩

/-- Tower-exit cardinality bound for large-predecessor `2`-occurrences under bounded `2`-gaps. -/
lemma b03_f5_two_large_exit_bound (D m_0 N : ℕ) (S : Finset ℕ) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hm0 : vanEckNthTerm m_0 = 2) (hb : ∀ p q, m_0 ≤ p → IsConsecValOcc 2 p q → q - p + 1 ≤ D)
    (hS : ∀ m ∈ S, m_0 < m ∧ m ≤ N ∧ vanEckNthTerm m = 2 ∧
      ¬ vanEckNthTerm (m - 1) ≤ zeroGapTower D D) : 2 * D * S.card ≤ N + zeroGapTower D D := by {
  let f := vanEckNthTerm
  let T := zeroGapTower D
  have hcr (p r : ℕ) (hp : f p = 2) : T (1 + r) < f (p + r) →
      ∃ j < r, f (p + j) ≤ T (1 + j) ∧ T (1 + j + 1) < f (p + j + 1) := by {
    induction r with
    | zero => exact fun h => absurd (Eq.mp (congrArg (T 1 < ·) hp) h) (Nat.not_lt_of_ge
        (Nat.mul_le_mul_right 1 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD) hD)))
    | succ r' ih => exact fun h => if hc : f (p + r') ≤ T (1 + r') then ⟨r', Nat.lt_succ_self _,
        hc, h⟩ else (ih (Nat.lt_of_not_ge hc)).imp (fun _ t => ⟨Nat.lt_succ_of_lt t.1, t.2⟩)
  }
  have hex : ∀ m ∈ S, ∃ g ∈ (Finset.range D).biUnion (fun i => (Finset.Icc 1 N).filter (fun g =>
      f (g - 1) ≤ T i ∧ T (i + 1) < f g)), g ≤ m - 1 ∧ ∃ p, IsConsecValOcc 2 p m ∧ p < g :=
    fun m hm => let ⟨p, hg, hc⟩ := prev_consecValOcc_of_gt (hS m hm).1 hm0 (hS m hm).2.2.1
      have hpr := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hc.1)
      have hr : 1 + (m - 1 - p) ≤ D := Nat.add_comm 1 _ ▸ le_trans (Nat.add_le_add_right
        (Nat.sub_le_sub_right (Nat.sub_le m 1) p) 1) (hb p m hg hc)
      let ⟨j, hj, h1, h2⟩ := hcr p (m - 1 - p) hc.2.1 (lt_of_le_of_lt (zeroGapTower_mono D hD hr)
        (hpr.symm ▸ Nat.lt_of_not_ge (hS m hm).2.2.2))
      have hm' : p + j + 1 ≤ m - 1 := hpr ▸ Nat.add_le_add_left (Nat.succ_le_of_lt hj) p
      ⟨p + j + 1, Finset.mem_biUnion.mpr ⟨1 + j, Finset.mem_range.mpr (lt_of_lt_of_le
        (Nat.add_lt_add_left hj 1) hr), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
        le_trans hm' (le_trans (Nat.sub_le m 1) (hS m hm).2.1)⟩, Nat.add_sub_cancel _ 1 ▸ h1,
        h2⟩⟩, hm', p, hc, Nat.lt_add_of_pos_right (Nat.succ_pos j)⟩
  have hsm : StrictMono (fun x : {m // m ∈ S} => (hex x.1 x.2).choose) := fun a b hab =>
    let ⟨_, _, p, hc, hpg⟩ := (hex b.1 b.2).choose_spec
    lt_of_le_of_lt (hex a.1 a.2).choose_spec.2.1 (lt_trans (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le
      m_0) (hS a.1 a.2).1) Nat.zero_lt_one) (lt_of_le_of_lt (Nat.le_of_not_gt (fun hpa =>
      hc.2.2.2 a.1 hpa hab (hS a.1 a.2).2.2.1)) hpg))
  exact le_trans (Nat.mul_le_mul_left (2 * D) (Finset.card_attach ▸ Finset.card_le_card_of_injOn _
    (fun x _ => (hex x.1 x.2).choose_spec.1) hsm.injective.injOn))
    (tower_exit_union_card_bound D N hD hN)
}

/-- Unconditional unbounded consecutive `2`-gaps from `NoTwoValSteps · · · 2` (no cover needed). -/
theorem b03_f5_two_unbounded_gaps_of_noTwoSteps (M_1 B : ℕ)
    (h_inf : ∀ H, ∃ m > H, vanEckNthTerm m = 2) (h_no2 : ∀ v a b, M_1 < a → a ≤ b →
      vanEckNthTerm a = v → vanEckNthTerm b = v → NoTwoValSteps v a b 2) :
    ∃ m₁ m₂, M_1 + 4 < m₁ ∧ IsConsecValOcc 2 m₁ m₂ ∧ B < m₂ - m₁ := by {
  by_contra hnot
  rcases h_inf (M_1 + 4) with ⟨m_0, h0g, h02⟩
  have hb : ∀ p q, m_0 ≤ p → IsConsecValOcc 2 p q → q - p ≤ B := fun p q hp hc =>
    Nat.le_of_not_gt (fun g => hnot ⟨p, q, lt_of_lt_of_le h0g hp, hc, g⟩)
  let D := B + 1
  let H := zeroGapTower D D
  let q := 2 * D * (H + 1) + m_0 + H + 1
  let N := m_0 + q * D
  let S := ((Finset.Icc m_0 N).filter (fun m => vanEckNthTerm m = 2)).erase m_0
  let P : ℕ → Prop := fun m => vanEckNthTerm (m - 1) ≤ H
  have hmem (m : ℕ) (hm : m ∈ S) := let h := Finset.mem_erase.mp hm
    let i := Finset.mem_Icc.mp (Finset.mem_filter.mp h.2).1
    And.intro (lt_of_le_of_ne i.1 (Ne.symm h.1)) (And.intro i.2 (Finset.mem_filter.mp h.2).2)
  have hsm : (S.filter P).card ≤ H + 1 := Finset.card_range (H + 1) ▸ Finset.card_le_card_of_injOn
    (fun m => vanEckNthTerm (m - 1)) (fun _ hm => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_filter.mp hm).2)) (fun a ha b hb' e =>
      let hf := fun x hx => hmem x (Finset.mem_filter.mp hx).1
      (lt_trichotomy a b).elim (fun h => absurd e (no_two_steps_pred_inj_lt Nat.zero_lt_two h_no2
        (Nat.le_of_lt (lt_trans h0g (hf a ha).1)) h (hf a ha).2.2 (hf b hb').2.2))
        (fun h => h.elim id (fun h => absurd e.symm (no_two_steps_pred_inj_lt Nat.zero_lt_two h_no2
          (Nat.le_of_lt (lt_trans h0g (hf b hb').1)) h (hf b hb').2.2 (hf a ha).2.2))))
  have h1 := le_trans (Nat.mul_le_mul_left (2 * D) ((Finset.card_filter_add_card_filter_not (s := S)
    P).symm ▸ Nat.le_of_add_le_add_right ((Finset.card_erase_add_one (s := (Finset.Icc m_0 N).filter
      (fun m => vanEckNthTerm m = 2)) (Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr
      (Nat.le_add_right _ _), h02⟩)).symm ▸ occ_card_ge_of_bounded_consec 2 m_0 B q h02 h_inf hb)))
    ((Nat.mul_add _ _ _).trans_le (add_le_add (Nat.mul_le_mul_left (2 * D) hsm)
      (b03_f5_two_large_exit_bound D m_0 N (S.filter (¬ P ·)) B.succ_pos (le_trans (Nat.mul_pos
        (Nat.succ_pos _) B.succ_pos) (Nat.le_add_left _ m_0)) h02 (fun p r hp hc =>
        Nat.add_le_add_right (hb p r hp hc) 1) (fun m hm => let h := Finset.mem_filter.mp hm
          ⟨(hmem m h.1).1, (hmem m h.1).2.1, (hmem m h.1).2.2, h.2⟩))))
  rw [← (by { ring } : q * D + q * D = 2 * D * q),
    (by { ring } : 2 * D * (H + 1) + (N + H) = q * D + (2 * D * (H + 1) + m_0 + H))] at h1
  exact Nat.not_succ_le_self _ (le_trans (Nat.le_mul_of_pos_right q B.succ_pos)
    (Nat.le_of_add_le_add_left h1))
}

/-- **Full `ModOneTwoSet M` (`M ≥ 5`) Refutation**: no tail stays in `{x | x ≤ 2 ∨ x % M = 0}`. -/
theorem b03_f5_modOneTwoSet_impossible (M : ℕ) (hM : 5 ≤ M) :
    ¬ (∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ ModOneTwoSet M) := by {
  rintro ⟨N_0, hp⟩
  have hM4 : 4 ≤ M := le_trans (by { decide }) hM
  rcases modM_one_locked M N_0 hM4 hp with ⟨T_0, hT0, r_0, h0, hr0⟩
  rcases modM_two_locked M N_0 T_0 r_0 hM4 hp hT0 h0 hr0 with ⟨T_1, hT1, r_1, h1, hr1⟩
  rcases modM_zero_locked M N_0 T_1 r_0 r_1 hM4 hp (le_trans hT0 hT1) h0 h1
    (fun m hm => hr0 m (lt_of_le_of_lt hT1 hm)) hr1 with ⟨M_1, hM1, zs, _, hz⟩
  have hN := le_trans (le_trans hT0 hT1) hM1
  have g0 (m : ℕ) (hm : m > M_1) := hr0 m (lt_of_le_of_lt (le_trans hT1 hM1) hm)
  have g1 (m : ℕ) (hm : m > M_1) := hr1 m (lt_of_le_of_lt hM1 hm)
  have hst (H : ℕ) := modM_step_two_forced_at M N_0 M_1 r_0 r_1 zs H hM4 hp hN h0 h1 g0 g1 hz
  have hdec (v : ℕ) := modM_span_decomp M N_0 M_1 r_0 r_1 v hM4 hp hN h0 h1 g0 g1
  rcases b03_f5_two_unbounded_gaps_of_noTwoSteps M_1 (max (vanEckPrefixMax (M_1 + 2))
    (vanEckPrefixMax 0)) (fun H => (hst H).2) (fun v a b ha hab hva hvb => (hdec v _ a b rfl ha hab
      hva hvb).2.1) with ⟨m₁, m₂, hm₁, hcm, hgap⟩
  rcases mod_large_val_birth_span M M_1 zs 0 (m₂ + 1) hz ((consecValOcc_next_eq hcm).symm ▸ hgap)
    with ⟨a, ha_M1, _, ha_le, ha_eq, ha_mod⟩
  have hsp := (hdec (vanEckNthTerm (m₂ + 1)) _ a (m₂ + 1) rfl ha_M1 ha_le ha_eq rfl).2.2
  have h4 : (m₂ + 1 - a) % M = 4 := mod_cancel_left (c := zs) (Nat.mod_lt _ (Nat.zero_lt_of_lt hM))
    hM (by { conv_lhs => rw [← ha_mod, ← Nat.add_mod, Nat.add_right_comm, Nat.add_sub_of_le ha_le,
      Nat.add_assoc, add_mod_of_left_mod ((g1 m₂ (lt_trans (lt_of_le_of_lt (Nat.le_add_right M_1 4)
        hm₁) hcm.1) hcm.2.2.1).trans (hst 0).1), Nat.mod_add_mod, Nat.add_assoc] })
  have hb3 := Nat.add_le_add (stepBit_spec (HasValStep (vanEckNthTerm (m₂ + 1)) a (m₂ + 1) 1)).1
    (Nat.mul_le_mul_left 2 (stepBit_spec (HasValStep (vanEckNthTerm (m₂ + 1)) a (m₂ + 1) 2)).1)
  rw [h4, Nat.mod_eq_of_lt (lt_of_le_of_lt hb3 (lt_trans (by { decide }) hM))] at hsp
  exact Nat.not_succ_le_self 3 (hsp.symm ▸ hb3 : 4 ≤ 3)
}

/-- **Extended Divisibility-Hull Refutation**: refutes all `T ⊆ {x | x ≤ 2 ∨ U_d(a, b) ∣ x}`. -/
theorem b03_f5_extended_div_hull_refuted (a b d : ℕ) (hd : 5 ≤ b03_f2_lucasU a b d) :
    (∀ T, T ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU a b d ∣ x} → ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ T) ∧
    ({x | x ≤ 2 ∨ ∃ k, x = b03_f2_lucasU a b (d * k)} ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU a b d ∣ x}) ∧
    (1 ≤ a → 1 ≤ b → ∀ K, (∀ k, b03_f2_lucasU a b (d * k) ≤ 2 ^ K → b03_f2_lucasU a b (d * k) ∈
      b03_f5_lucasFinset a b K) ∧ (b03_f5_lucasFinset a b K).card ≤ 2 * K + 7) ∧
    (5 ≤ d → b03_f1_fibStrideSet d ⊆ {x | x ≤ 2 ∨ b03_f2_lucasU 1 1 d ∣ x} ∧
      ¬ ∃ N_0, ∀ m > N_0, vanEckNthTerm m ∈ b03_f1_fibStrideSet d) :=
  ⟨fun _ hT ⟨N, h⟩ => b03_f5_modOneTwoSet_impossible _ hd ⟨N, fun m hm => (hT (h m hm)).imp_right
    Nat.mod_eq_zero_of_dvd⟩, fun _ hx => hx.imp_right (fun ⟨k, hk⟩ => hk ▸ b03_f2_lucasU_mul_dvd a b
    d k), fun ha hb K => let c := b03_f5_lucasFinset_card_le a b K ha hb
    ⟨fun k => c.1 (d * k), c.2.2⟩, fun hd5 => let h := b03_f1_fibStrideSet_sublinear_hull d hd5
    ⟨fun _ hx => (h.2.1 hx).imp_right (fun hm => (b03_f2_lucasU_one_one_eq_fib d).symm ▸
      Nat.dvd_of_mod_eq_zero hm), fun ⟨N_0, hN⟩ => b03_f5_modOneTwoSet_impossible _ h.1
      ⟨N_0, fun m hm => h.2.1 (hN m hm)⟩⟩⟩
