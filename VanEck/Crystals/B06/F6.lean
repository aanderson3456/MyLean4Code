import Crystals.B06.F3
import Crystals.B06.F4
import Crystals.B06.F5

/-! # Crystal B06 / Facet F6 — Depth-`16` `N = 40,960` Frontier & `[0, 40960)` Supremacy -/

/-- Strict fused 2-tier state box `(m, c, a, r, x, p, b, v, t0, t1)` preventing `Prod` eta. -/
inductive b06_f6_TierBox | nil | mk (m c a r x p b v : ℕ) (t0 t1 : VanEckTrie)

/-- Zero-thunk 2-tier (`q = 3, 8`) fused depth-`16` gap + ratio runner (`Nat.add`-forced). -/
def b06_f6_runTier16 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → VanEckTrie → VanEckTrie → b06_f6_TierBox
  | .zero, m, c, a, r, x, p, b, v, t0, t1 => .mk m c a r x p b v t0 t1
  | .succ s, m, c, a, r, x, p, b, v, t0, t1 =>
    let step (o : Option ℕ) (u0 u1 : VanEckTrie) :=
      R08Sub08.forceNatPrim (match o with | none => .zero | some q => Nat.sub m q) fun n =>
      R08Sub08.forceNatPrim (Nat.add m 1) fun m' =>
      let go (p' b' v' : ℕ) := match Nat.beq c 2 with
        | true => R08Sub08.forceNatPrim (Nat.add a 1) fun a' =>
            b06_f6_runTier16 s m' n a' .zero x p' b' v' u0 u1
        | false => R08Sub08.forceNatPrim (Nat.add r 1) fun r' => match Nat.ble r' x with
          | true => b06_f6_runTier16 s m' n a r' x p' b' v' u0 u1
          | false => b06_f6_runTier16 s m' n a r' r' p' b' v' u0 u1
      match Nat.ble c p with
      | true => go p b v | false => match Nat.ble (Nat.mul b c) (Nat.mul m v) with
        | true => go c b v | false => go c m c
    match Nat.ble c 63 with | true => R08Sub08.quadVanEckSwapK 3 t0 c m fun o u0 => step o u0 t1
                            | false => R08Sub08.quadVanEckSwapK 8 t1 c m fun o u1 => step o t0 u1

/-- Single-step 2-tier `VanEckTrie` dispatch matching `trieGet 16` / `trieSet 16`. -/
lemma b06_f6_tier_update (m c : ℕ) (t t0 t1 : VanEckTrie)
    (f : Option ℕ → VanEckTrie → VanEckTrie → b06_f6_TierBox) (hc : c < 65536)
    (h0 : ∀ v < 64, trieGet 6 t0 v = trieGet 16 t v)
    (h1 : ∀ v, 64 ≤ v → v < 65536 → trieGet 16 t1 v = trieGet 16 t v) : ∃ u0 u1, (match Nat.ble c 63
      with | true => R08Sub08.quadVanEckSwapK 3 t0 c m fun o u => f o u t1
           | false => R08Sub08.quadVanEckSwapK 8 t1 c m fun o u => f o t0 u) =
      f (trieGet 16 t c) u0 u1 ∧ (∀ v < 64, trieGet 6 u0 v = trieGet 16 (trieSet 16 t c m) v) ∧
      ∀ v, 64 ≤ v → v < 65536 → trieGet 16 u1 v = trieGet 16 (trieSet 16 t c m) v := by {
  have h64 : ∀ v < 64, v < 65536 := fun _ hv => Nat.lt_trans hv (by { decide })
  cases h63 : Nat.ble c 63 with
  | true =>
    have hl := Nat.lt_succ_of_le (Nat.ble_eq.mp h63)
    rw [R08Sub08.quadVanEckSwapK_eq 3, h0 c hl]
    exact ⟨_, t1, rfl, fun v hv => by { rw [trieGet_trieSet 6 _ _ _ _ hl hv, trieGet_trieSet 16 _
        _ _ _ hc (h64 v hv), h0 v hv] }, fun v a b => by { rw [trieGet_trieSet 16 _ _ _ _ hc b,
        if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le hl a)), h1 v a b] }⟩
  | false =>
    have hg := Nat.not_le.mp fun h => Bool.noConfusion (h63.symm.trans (Nat.ble_eq.mpr h))
    rw [R08Sub08.quadVanEckSwapK_eq 8, h1 c hg hc]
    exact ⟨t0, _, rfl, fun v hv => by { rw [trieGet_trieSet 16 _ _ _ _ hc (h64 v hv),
        if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hg)), h0 v hv] }, fun v a b => by {
      rw [trieGet_trieSet 16 _ _ _ _ hc b, trieGet_trieSet 16 _ _ _ _ hc b, h1 v a b] }⟩ }

/-- Exact equivalence linking `b06_f6_runTier16` to `fastGapRun 16` & `R08Sub08.fastRecChunk 8`. -/
lemma b06_f6_runTier16_eq (s : ℕ) : ∀ m c a r x p b v t t0 t1, m + s ≤ 65536 →
    ValidGapState 16 (m, c, t, a, r, x) → (∀ k < 64, trieGet 6 t0 k = trieGet 16 t k) →
    (∀ k, 64 ≤ k → k < 65536 → trieGet 16 t1 k = trieGet 16 t k) →
    ∃ u0 u1, b06_f6_runTier16 s m c a r x p b v t0 t1 =
      match fastGapRun 16 s (m, c, t, a, r, x), R08Sub08.fastRecChunk 8 s m c p b v t with
      | (m', c', _, a', r', x'), .mk _ _ p' b' v' _ => .mk m' c' a' r' x' p' b' v' u0 u1
      | _, .nil => .nil := by {
  have hfn {α} : ∀ n (f : ℕ → α), R08Sub08.forceNatPrim n f = f n | 0, _ => rfl | _ + 1, _ => rfl
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ t0 t1 _ _ _ _ => ⟨t0, t1, rfl⟩
  | succ s ih =>
    intro m c a r x p b v t t0 t1 hle hvg h0 h1
    have hm := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos s)) hle
    have hv1 := (fastGapStep_valid 16 (m, c, t, a, r, x) hm hvg).2
    have hle1 : m + 1 + s ≤ 65536 := Nat.add_right_comm m s 1 ▸ (Nat.add_assoc m s 1).symm ▸ hle
    unfold b06_f6_runTier16 fastGapRun R08Sub08.fastRecChunk
    extract_lets step
    rcases b06_f6_tier_update m c t t0 t1 step (Nat.lt_of_le_of_lt
      ((Nat.le_of_eq hvg.1.1).trans (vanEckNthTerm_le_n m)) hm) h0 h1 with ⟨u0, u1, hst, hu0, hu1⟩
    rw [hst, R08Sub08.quadVanEckSwapK_eq 8]
    dsimp -zeta only [step, fastGapStep]
    rw [hfn, hfn, hfn]
    extract_lets go
    have hgo (p0 b0 v0 : ℕ) : go p0 b0 v0 = b06_f6_runTier16 s (m + 1)
        (match trieGet 16 t c with | none => 0 | some q => m - q)
        (if Nat.beq c 2 = true then a + 1 else a) (if Nat.beq c 2 = true then 0 else r + 1)
        (max x (if Nat.beq c 2 = true then 0 else r + 1)) p0 b0 v0 u0 u1 := by {
      dsimp only [go]
      cases Nat.beq c 2 with
      | true => exact (hfn _ _).trans (congrArg (b06_f6_runTier16 s _ _ _ 0 · p0 b0 v0 u0 u1)
          (max_eq_left (Nat.zero_le x)).symm)
      | false => exact (hfn _ _).trans (by { cases hl : Nat.ble (Nat.add r 1) x with
          | true => exact congrArg (b06_f6_runTier16 s _ _ _ _ · p0 b0 v0 u0 u1)
                      (max_eq_left (Nat.ble_eq.mp hl)).symm
          | false => exact congrArg (b06_f6_runTier16 s _ _ _ _ · p0 b0 v0 u0 u1)
                       (max_eq_right (Nat.le_of_lt (Nat.not_le.mp fun h =>
                         Bool.noConfusion (hl.symm.trans (Nat.ble_eq.mpr h))))).symm }) }
    cases Nat.ble c p with
    | true => exact (hgo p b v).symm ▸ ih _ _ _ _ _ p b v _ u0 u1 hle1 hv1 hu0 hu1
    | false => cases Nat.ble (Nat.mul b c) (Nat.mul m v) with
      | true => exact (hgo c b v).symm ▸ ih _ _ _ _ _ c b v _ u0 u1 hle1 hv1 hu0 hu1
      | false => exact (hgo c m c).symm ▸ ih _ _ _ _ _ c m c _ u0 u1 hle1 hv1 hu0 hu1 }

/-- Single-pass `decide +kernel` check for `N = 40,960` (`13840`, `385`, `137`, `666`, `37322`). -/
lemma b06_f6_state40960_cert : (match b06_f6_runTier16 40960 0 0 0 0 0 0 1 0 .empty .empty with
  | .mk _ c a r x p b v _ _ => (c == 13840) && (a == 385) && (r == 137) && (x == 666) &&
      (p == 37322) && (b == 24363) && (v == 23470) | _ => false) = true := by { decide +kernel }

/-- Layer-3 depth-`16` `N = 40,960` frontier & `[0, 40960)` ratio supremacy hub (`F3 × F4 × F5`). -/
theorem b06_f6_frontier_40960_diamond_hub : R08Sub08.IsStrictRatioRecordAt vanEckNthTerm 24363 ∧
    (∀ i < 40960, 24363 * vanEckNthTerm i ≤ i * 23470 ∧ 28 * vanEckNthTerm i ≤ 27 * i) ∧
    vanEckNthTerm 40960 = 13840 ∧ (∀ i < 32768, 24363 * vanEckNthTerm i ≤ i * 23470) ∧
    vanEckNthTerm 40822 = 2 ∧ (∀ N_0, (∀ m > N_0, vanEckNthTerm m ≠ 2) → 40822 ≤ N_0) ∧
    vanEckPrefixMax 40959 = 37322 ∧ (∀ N ≥ 40960, ∀ v < 726, ∃ m < N, vanEckNthTerm m = v) ∧
    ((Finset.range 40960).filter (fun n => vanEckNthTerm n = 2)).card = 385 ∧
    ((Finset.Ico 32768 40960).filter (fun n => vanEckNthTerm n = 2)).card = 76 ∧
    (∀ a, a + 667 ≤ 40960 → ∃ k, a ≤ k ∧ k < a + 667 ∧ vanEckNthTerm k = 2) ∧
    ((Finset.range 16384).filter (fun n => vanEckNthTerm n = 2)).card <
      ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card ∧
    ((Finset.range 32768).filter (fun n => vanEckNthTerm n = 2)).card <
      ((Finset.range 40960).filter (fun n => vanEckNthTerm n = 2)).card ∧
    (∀ N ≥ 40960, 385 ≤ ((Finset.range N).filter (fun n => vanEckNthTerm n = 2)).card) ∧
    ∀ k', 1 ≤ k' → k' ≤ 27 → ∃ m < 40960, (k' - 1) * m < k' * vanEckNthTerm m := by {
  have hv0 := b06_f1_validGapState_init 16
  have hvg := fastGapRun_valid 16 40960 (0, 0, .empty, 0, 0, 0) (by { decide }) hv0
  have hvr := R08Sub08.fastRecChunk_valid 8 40960 0 0 0 1 0 .empty (by { decide })
    ⟨Nat.zero_le _, hv0.1.1, rfl, Nat.le_refl 1, fun _ h => absurd h (Nat.not_lt_zero _), hv0.1.2.1⟩
  rcases b06_f6_runTier16_eq 40960 0 0 0 0 0 0 1 0 .empty .empty .empty (by { decide }) hv0
    (fun _ _ => rfl) (fun _ _ _ => rfl) with ⟨_, _, heq⟩
  have hc := heq ▸ b06_f6_state40960_cert
  rcases hg : fastGapRun 16 40960 (0, 0, .empty, 0, 0, 0) with ⟨mG, cG, tG, aG, rG, xG⟩
  cases hr : R08Sub08.fastRecChunk 8 40960 0 0 0 1 0 .empty with
  | nil => exact False.elim (hr ▸ hvr).2
  | mk mR cR pmR bmR bvR tR =>
    rw [hg] at hvg hc
    rw [hr] at hvr hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases And.intro (hvg.1 : mG = 40960) (hvr.1 : mR = 40960) with ⟨rfl, rfl⟩
    have hbr := b06_f2_gapState_surj_and_twos_bridge 16 40960 13840 tG 385 137 666 0 hvg.2
      (by { decide }) (Nat.zero_le _) rfl
    rcases And.intro b06_f4_depth15_milestone_32768.2.1 hvr.2.2.2.2.2.1 with ⟨h32, hrm⟩
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (s := Finset.range 32768) (t := Finset.Ico 32768 40960) (p := fun n => vanEckNthTerm n = 2)
      (q := fun n => vanEckNthTerm n = 2) (Finset.disjoint_left.mpr fun _ hx hy =>
        Nat.not_lt_of_ge (Finset.mem_Ico.mp hy).1 (Finset.mem_range.mp hx)))
    rw [← Finset.filter_union, ← Nat.Ico_zero_eq_range, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (by { decide }), Nat.Ico_zero_eq_range, h32, hbr.2.1] at h1
    exact ⟨b06_f5_ratio_record_24363.2.2.1, fun i h => ⟨hrm i h, by { linarith [hrm i h] }⟩,
      hbr.1, fun i h => hrm i (Nat.lt_trans h (by { decide })), hbr.2.2.1, hbr.2.2.2.1,
      (prefixMaxFn_vanEckNthTerm_eq 40959).symm.trans hvr.2.2.2.1.symm,
      fun N h => b06_f4_frontier_32768_hub.2.2.2.2.1 N (Nat.le_trans (by { decide }) h),
      hbr.2.1, Nat.add_left_cancel (h1.symm.trans (by { decide } : 385 = 309 + 76)), hbr.2.2.2.2.1,
      b06_f3_vanEck_milestone_16384.2.1.trans_lt (h32.symm ▸ (by { decide } : 164 < 309)),
      h32.trans_lt (hbr.2.1.symm ▸ (by { decide } : 309 < 385)),
      fun _ h => hbr.2.1 ▸ Finset.card_mono (Finset.filter_subset_filter _ (Finset.range_mono h)),
      fun k a b => ⟨24363, by { decide }, b06_f5_round2_D5_up_to_27.1 k a b⟩⟩ }
