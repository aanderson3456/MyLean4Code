import Crystals.B06.F1
import Crystals.B06.F2

/-!
# Crystal Branch 06, Facet F5 — Kernel-Certified `k = 27` Strict Ratio Record (`m = 24,363`)

Pushes the `[D5]` strict ratio-record frontier from `k = 24` (`m = 18,130`) to **`k = 27`**
(`a(24363) = 23470 > (26 / 27) * 24363`) in pure kernel-verified `decide +kernel`:
1. `b06_f5_fastRecLit` & `b06_f5_fastRecLit_eq`: `Nat.add m 1`-forced zero-thunk twin of
   `R08Sub08.fastRecChunk` avoiding unary `Nat.succ` towers (`~32s` for `24,363` steps).
2. `b06_f5_box24363_cert` & `b06_f5_validRecBox_24363`: single-pass kernel certification of
   `a(24362) = 641` and `R08Sub08.ValidRecBox 8 (.mk 24363 23470 22525 18130 17384 t)`.
3. `b06_f5_ratio_record_24363`, `b06_f5_round2_D5_up_to_27`, & hub: strict record, `a(24364) = 0`,
   full `1 ≤ k' ≤ 27` cascade, `k = 25..27` optimality, sharp `k = 28` cap, & generator `641`.
-/

/-- Height-1 `Nat.add m 1`-forced zero-thunk twin of `R08Sub08.fastRecChunk` at depth `2 * q`. -/
def b06_f5_fastRecLit (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → VanEckTrie → R08Sub08.RecBox
  | .zero, m, cur, pm, bm, bv, t => .mk m cur pm bm bv t
  | .succ s, m, cur, pm, bm, bv, t =>
    R08Sub08.quadVanEckSwapK q t cur m (fun old t' =>
      let nxt0 := match old with | none => .zero | some p => Nat.sub m p
      R08Sub08.forceNatPrim nxt0 (fun nxt =>
        R08Sub08.forceNatPrim (Nat.add m 1) (fun m' =>
          match Nat.ble cur pm with
          | true => b06_f5_fastRecLit q s m' nxt pm bm bv t'
          | false =>
            match Nat.ble (Nat.mul bm cur) (Nat.mul m bv) with
            | true => b06_f5_fastRecLit q s m' nxt cur bm bv t'
            | false => b06_f5_fastRecLit q s m' nxt cur m cur t')))

/-- Exact extensional identity `b06_f5_fastRecLit = R08Sub08.fastRecChunk`. -/
lemma b06_f5_fastRecLit_eq (q s : ℕ) :
    ∀ (m cur pm bm bv : ℕ) (t : VanEckTrie),
      b06_f5_fastRecLit q s m cur pm bm bv t = R08Sub08.fastRecChunk q s m cur pm bm bv t := by {
  have hfn : ∀ (n : ℕ) (k : ℕ → R08Sub08.RecBox), R08Sub08.forceNatPrim n k = k n :=
    fun n _ => match n with | .zero => rfl | .succ _ => rfl
  induction s with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ s ih =>
    intro m cur pm bm bv t
    unfold b06_f5_fastRecLit R08Sub08.fastRecChunk
    rw [R08Sub08.quadVanEckSwapK_eq, R08Sub08.quadVanEckSwapK_eq]
    dsimp only
    rw [hfn, hfn, hfn]
    cases Nat.ble cur pm with
    | true => exact ih _ _ _ _ _ _
    | false =>
      cases Nat.ble (Nat.mul bm cur) (Nat.mul m bv) with
      | true => exact ih _ _ _ _ _ _
      | false => exact ih _ _ _ _ _ _
}

/-- Single-pass `decide +kernel` check for `a(24362) = 641` and the `m = 24,363` `RecBox`. -/
lemma b06_f5_box24363_cert :
    (match b06_f5_fastRecLit 8 24362 0 0 0 1 0 .empty with
      | .nil => false
      | .mk m cur pm bm bv t =>
        Nat.beq cur 641 &&
          match b06_f5_fastRecLit 8 1 m cur pm bm bv t with
          | .nil => false
          | .mk _ c' pm' bm' bv' _ =>
            Nat.beq c' 23470 && Nat.beq pm' 22525 &&
              Nat.beq bm' 18130 && Nat.beq bv' 17384) = true := by {
  decide +kernel
}

/-- Certified `R08Sub08.ValidRecBox 8` state at `m = 24,363` alongside `vanEckNthTerm 24362 = 641`,
seeded via `b06_f1_validGapState_init` and `b06_f1_validGapState_accessors`. -/
theorem b06_f5_validRecBox_24363 :
    vanEckNthTerm 24362 = 641 ∧
      ∃ t : VanEckTrie, R08Sub08.ValidRecBox 8 (.mk 24363 23470 22525 18130 17384 t) := by {
  have hacc := b06_f1_validGapState_accessors 16 0 0 0 0 initGapState
    (b06_f1_validGapState_init 16) rfl rfl
  have hv0 : R08Sub08.ValidRecBox 8 R08Sub08.initRecBox :=
    ⟨Nat.zero_le _, hacc.2.1.symm, rfl, Nat.le_refl 1,
      fun _ hi => False.elim (Nat.not_lt_zero _ hi), hacc.2.2.1⟩
  have hv1 := R08Sub08.fastRecChunk_valid 8 24362 0 0 0 1 0 .empty (by { decide }) hv0
  rw [← b06_f5_fastRecLit_eq] at hv1
  have hc := b06_f5_box24363_cert
  cases h1 : b06_f5_fastRecLit 8 24362 0 0 0 1 0 .empty with
  | nil => exact False.elim (h1 ▸ hv1).2
  | mk m cur pm bm bv t =>
    rw [h1] at hv1 hc
    dsimp only [R08Sub08.boxM] at hv1
    rcases (hv1.1 : m = 24362) with rfl
    rcases Bool.and_eq_true _ _ |>.mp hc with ⟨h641, hc2⟩
    rcases Nat.beq_eq.mp h641 with rfl
    have hv2 := R08Sub08.fastRecChunk_valid 8 1 24362 641 pm bm bv t (by { decide }) hv1.2
    rw [← b06_f5_fastRecLit_eq] at hv2
    cases h2 : b06_f5_fastRecLit 8 1 24362 641 pm bm bv t with
    | nil => exact False.elim (h2 ▸ hv2).2
    | mk m' cur' pm' bm' bv' t' =>
      rw [h2] at hv2 hc2
      dsimp only [R08Sub08.boxM] at hv2
      rcases (hv2.1 : m' = 24363) with rfl
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc2
      rcases hc2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hv1.2.2.1.symm, t', hv2.2⟩
}

/-- Kernel-certified `m = 24,363` strict ratio & value record (`a(24363) = 23470`,
`vanEckPrefixMax 24362 = 22525`, forced zero `a(24364) = 0`) via `F2` ratio bridge. -/
theorem b06_f5_ratio_record_24363 :
    vanEckNthTerm 24363 = 23470 ∧ vanEckPrefixMax 24362 = 22525 ∧
      R08Sub08.IsStrictRatioRecordAt vanEckNthTerm 24363 ∧
      IsStrictRecordAt vanEckNthTerm 24363 ∧ vanEckNthTerm 24364 = 0 := by {
  rcases b06_f5_validRecBox_24363.2 with ⟨t, hv⟩
  have hb := b06_f2_recBox_surj_and_ratio_bridge 8 24363 23470 22525 18130 17384 27 0 t
    hv (Nat.zero_le _) rfl (by { decide })
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩
}

/-- Frontier `[D5]` breakthrough to `k = 27` (`a(24363) / 24363 > 26 / 27`): monotone `1 ≤ k' ≤ 27`
cascade, simultaneous exact first-crossing optimality (`k = 27, 26, 25`), & sharp `k = 28` cap. -/
theorem b06_f5_round2_D5_up_to_27 :
    (∀ k', 1 ≤ k' → k' ≤ 27 → (k' - 1) * 24363 < k' * vanEckNthTerm 24363) ∧
      (∀ i < 24363, 27 * vanEckNthTerm i ≤ 26 * i) ∧
      (∀ i < 24363, 26 * vanEckNthTerm i ≤ 25 * i) ∧
      (∀ i < 24363, 25 * vanEckNthTerm i ≤ 24 * i) ∧
      28 * vanEckNthTerm 24363 < 27 * 24363 := by {
  rcases b06_f5_validRecBox_24363.2 with ⟨t, hv⟩
  have hb27 := b06_f2_recBox_surj_and_ratio_bridge 8 24363 23470 22525 18130 17384 27 0 t
    hv (Nat.zero_le _) rfl (by { decide })
  have hb26 := b06_f2_recBox_surj_and_ratio_bridge 8 24363 23470 22525 18130 17384 26 0 t
    hv (Nat.zero_le _) rfl (by { decide })
  have hb25 := b06_f2_recBox_surj_and_ratio_bridge 8 24363 23470 22525 18130 17384 25 0 t
    hv (Nat.zero_le _) rfl (by { decide })
  exact ⟨hb27.2.2.2.2.2.1, hb27.2.2.2.2.2.2.1, hb26.2.2.2.2.2.2.1, hb25.2.2.2.2.2.2.1,
    hb27.1.symm ▸ (by { decide } : 28 * 23470 < 27 * 24363)⟩
}

/-- Layer-3 hub for `m = 24,363`: unites dormant generator `a(892) = a(24362) = 641`, sharp
ratio envelope `18130 * a(i) ≤ i * 17384`, existential `[D5]` (`k ≤ 27`), & record anatomy. -/
theorem b06_f5_dormant_generator_and_hub_24363 :
    vanEckNthTerm 24362 = 641 ∧ vanEckNthTerm 892 = 641 ∧
      (∀ k, 892 < k → k < 24362 → vanEckNthTerm k ≠ 641) ∧
      (∀ i < 24363, 18130 * vanEckNthTerm i ≤ i * 17384) ∧
      (∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m, (k' - 1) * m < k' * vanEckNthTerm m) ∧
      vanEckNthTerm 24363 = 23470 ∧ vanEckNthTerm 24364 = 0 := by {
  have hrec := b06_f5_ratio_record_24363
  have hd5 := b06_f5_round2_D5_up_to_27
  rcases b06_f5_validRecBox_24363 with ⟨h24362, _, hv⟩
  have hanat := R08Sub08.isVanEckFrom_strictRatioRecord_anatomy vanEckNthTerm 0 24363
    rfl (vanEckNthTerm_isVanEckFrom 0) (by { decide }) hrec.2.2.1
  rw [hrec.1] at hanat
  exact ⟨h24362, hanat.2.2.2.1.trans h24362, fun k hk1 hk2 => h24362 ▸ hanat.2.2.2.2 k hk1 hk2,
    hv.2.2.2.2.1, fun k' hk1 hk27 => ⟨24363, hd5.1 k' hk1 hk27⟩, hrec.1, hrec.2.2.2.2⟩
}
