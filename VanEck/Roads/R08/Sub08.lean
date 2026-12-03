import Roads.Road08_DormancyAndGrowthJump

/-!
# Sub-Road 08.08 — Kernel-Verified Prefix Record & High-Ratio Milestones (`a(m) / m > 19 / 20`)

1. **Strict Ratio Records & Dormant-Generator Anatomy (`IsStrictRatioRecordAt`)**:
   every strict ratio record (`g 0 = 0`) is a strict value record (`IsStrictRecordAt`), forces
   `g (m + 1) = 0`, and satisfies `m - g m = (m - 1 - g m) + 1`.
2. **Zero-Thunk 2-Bit-Unrolled `VanEckTrie` Engine (`checkSchedule_sound`)**:
   proves `quadVanEckSwapK` agrees with `trieGet`/`trieSet` and certifies `vanEckNthTerm`,
   `prefixMaxFn vanEckNthTerm`, and running ratio suprema across checkpoint schedules.
3. **Kernel-Certified Prefix Maxima (`N = 10,000`) & Exact `19 / 20` First-Crossing (`m = 18130`)**:
   certifies all strict ratio records through `m = 18130` (`> 1/2, 3/4, 5/6, 8/9, 9/10, 14/15,
   19/20, 23/24`), `vanEckPrefixMax 10000 = 9344`, and exact first-time optimality of `m = 18130`.
-/

namespace R08Sub08

/-- `IsStrictRatioRecordAt g m` holds when `1 ≤ m`, `0 < g m`, and `m * g i < i * g m`
(`g i / i < g m / m`) for every earlier positive index `1 ≤ i < m`. -/
def IsStrictRatioRecordAt (g : ℕ → ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ 0 < g m ∧ ∀ i, 1 ≤ i → i < m → m * g i < i * g m

/-- Every strict ratio record (`g 0 = 0`) is unconditionally a strict global value record. -/
theorem isStrictRatioRecord_implies_strictRecord (g : ℕ → ℕ) (m : ℕ)
    (hg0 : g 0 = 0) (hrat : IsStrictRatioRecordAt g m) :
    IsStrictRecordAt g m := by {
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [hg0]
    exact hrat.2.1
  · have hlt := hrat.2.2 i hipos hi
    have hmul : i * g m ≤ m * g m := Nat.mul_le_mul_right (g m) (Nat.le_of_lt hi)
    nlinarith
}

/-- In any `IsVanEckFrom g M_0` sequence (`g 0 = 0`), every strict ratio record at `m ≥ M_0 + 1`
is a strict value record, forces `g (m + 1) = 0`, satisfies `m - g m = (m - 1 - g m) + 1`, and
decomposes `g m` as the dormancy gap of `g (m - 1)` from `m - 1 - g m`. -/
theorem isVanEckFrom_strictRatioRecord_anatomy (g : ℕ → ℕ) (M_0 m : ℕ)
    (hg0 : g 0 = 0) (h_rec : IsVanEckFrom g M_0) (hm : M_0 + 1 ≤ m)
    (hrat : IsStrictRatioRecordAt g m) :
    IsStrictRecordAt g m ∧ g (m + 1) = 0 ∧ m - g m = (m - 1 - g m) + 1 ∧
      g (m - 1 - g m) = g (m - 1) ∧
      ∀ k, m - 1 - g m < k → k < m - 1 → g k ≠ g (m - 1) := by {
  have hstrict := isStrictRatioRecord_implies_strictRecord g m hg0 hrat
  have hdec := isVanEckFrom_strictRecord_generator_decomp g M_0 m h_rec hm hstrict
  have hle : g m ≤ m - 1 := by {
    have hs := isVanEckFrom_succ_le g M_0 (m - 1) h_rec (by { omega })
    have h1 : m - 1 + 1 = m := by { omega }
    rw [h1] at hs
    exact hs
  }
  exact ⟨hstrict, hdec.2.1, by { omega }, hdec.2.2.2.1, hdec.2.2.2.2⟩
}

/-- Zero-dictionary `Nat` constructor continuation avoiding `HAdd` thunks in kernel WHNF. -/
def forceNatPrim {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | .zero => k .zero
  | .succ p => k (.succ p)

/-- Strict `VanEckTrie` child-pair continuation avoiding `Prod` and `trieLeft` thunks. -/
def withChildren {α : Type} (t : VanEckTrie) (k : VanEckTrie → VanEckTrie → α) : α :=
  match t with
  | .branch l r => k l r
  | _ => k .empty .empty

/-- Single-pass 2-bit-unrolled `VanEckTrie` lookup-and-update at bit depth `2 * q`. -/
def quadVanEckSwapK {α : Type} :
    ℕ → VanEckTrie → ℕ → ℕ → (Option ℕ → VanEckTrie → α) → α
  | .zero, .leaf old, _, val, cont => cont old (.leaf (some val))
  | .zero, _, _, val, cont => cont none (.leaf (some val))
  | .succ q, t, k, val, cont =>
    let k1 := Nat.div k 2
    let k2 := Nat.div k1 2
    withChildren t (fun l r =>
      match Nat.beq (Nat.mod k 2) 0 with
      | true =>
        withChildren l (fun c0 c1 =>
          match Nat.beq (Nat.mod k1 2) 0 with
          | true =>
            quadVanEckSwapK q c0 k2 val (fun old c0' => cont old (.branch (.branch c0' c1) r))
          | false =>
            quadVanEckSwapK q c1 k2 val (fun old c1' => cont old (.branch (.branch c0 c1') r)))
      | false =>
        withChildren r (fun c2 c3 =>
          match Nat.beq (Nat.mod k1 2) 0 with
          | true =>
            quadVanEckSwapK q c2 k2 val (fun old c2' => cont old (.branch l (.branch c2' c3)))
          | false =>
            quadVanEckSwapK q c3 k2 val (fun old c3' => cont old (.branch l (.branch c2 c3')))))

/-- Two-constructor state box `(m, cur, prevMax, bestM, bestVal, trie)` preventing `Prod` eta. -/
inductive RecBox where
  | nil : RecBox
  | mk : ℕ → ℕ → ℕ → ℕ → ℕ → VanEckTrie → RecBox

/-- Extract current index `m` from a `RecBox`. -/
def boxM : RecBox → ℕ
  | .nil => 0
  | .mk m _ _ _ _ _ => m

/-- Zero-thunk Van Eck + prefix-max + ratio-supremum chunk loop at depth `2 * q`. -/
def fastRecChunk (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → VanEckTrie → RecBox
  | .zero, m, cur, pm, bm, bv, t => .mk m cur pm bm bv t
  | .succ s, m, cur, pm, bm, bv, t =>
    quadVanEckSwapK q t cur m (fun old t' =>
      let nxt0 := match old with
        | none => .zero
        | some p => Nat.sub m p
      forceNatPrim nxt0 (fun nxt =>
        match Nat.ble cur pm with
        | true => fastRecChunk q s (.succ m) nxt pm bm bv t'
        | false =>
          match Nat.ble (Nat.mul bm cur) (Nat.mul m bv) with
          | true => fastRecChunk q s (.succ m) nxt cur bm bv t'
          | false => fastRecChunk q s (.succ m) nxt cur m cur t'))

/-- Fuel-bounded `200`-step chunked schedule verifier `(tm, cur, prevMax, bestM, bestVal)`. -/
def checkSchedule (q : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → RecBox → Bool
  | _, _, [], _ => true
  | .zero, _, _ :: _, _ => false
  | .succ _, _, _ :: _, .nil => false
  | .succ fuel, m0, (tm, ec, epm, ebm, ebv) :: rest, .mk m cur pm bm bv t =>
    Nat.ble m0 tm && Nat.ble tm (2 ^ (2 * q)) &&
    match Nat.ble (Nat.sub tm m0) 200 with
    | false =>
      match fastRecChunk q 200 m cur pm bm bv t with
      | .nil => false
      | st' => checkSchedule q fuel (Nat.add m0 200) ((tm, ec, epm, ebm, ebv) :: rest) st'
    | true =>
      match fastRecChunk q (Nat.sub tm m0) m cur pm bm bv t with
      | .nil => false
      | .mk m' cur' pm' bm' bv' t' =>
        Nat.beq cur' ec && Nat.beq pm' epm && Nat.beq bm' ebm && Nat.beq bv' ebv &&
        checkSchedule q fuel tm rest (.mk m' cur' pm' bm' bv' t')

/-- Initial `RecBox` at `m = 0` (`cur = 0, prevMax = 0, bestM = 1, bestVal = 0`). -/
def initRecBox : RecBox := .mk 0 0 0 1 0 .empty

/-- Soundness invariant linking `RecBox` to `vanEckNthTerm`, `prefixMaxFn`, and `lastOccBefore`. -/
def ValidRecBox (q : ℕ) : RecBox → Prop
  | .nil => False
  | .mk m cur pm bm bv t =>
    m ≤ 2 ^ (2 * q) ∧ cur = vanEckNthTerm m ∧
      pm = prefixMaxFn vanEckNthTerm (m - 1) ∧ 1 ≤ bm ∧
      (∀ i < m, bm * vanEckNthTerm i ≤ i * bv) ∧
      (∀ v < 2 ^ (2 * q), trieGet (2 * q) t v = lastOccBefore m v)

/-- Semantic proposition certified by `checkSchedule` across target indices `tm`. -/
def ScheduleHolds : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (tm, ec, epm, ebm, ebv) :: rest =>
    vanEckNthTerm tm = ec ∧ prefixMaxFn vanEckNthTerm (tm - 1) = epm ∧
      1 ≤ ebm ∧ (∀ i < tm, ebm * vanEckNthTerm i ≤ i * ebv) ∧ ScheduleHolds rest

/-- Single-bit `VanEckTrie` branch folding identity for `quadVanEckSwapK_eq`. -/
lemma branch_bit_eq {α : Type} (d : ℕ) (t : VanEckTrie) (k val : ℕ)
    (cont : Option ℕ → VanEckTrie → α) :
    (match Nat.beq (Nat.mod k 2) 0 with
      | true => cont (trieGet d (trieLeft t) (Nat.div k 2))
          (.branch (trieSet d (trieLeft t) (Nat.div k 2) val) (trieRight t))
      | false => cont (trieGet d (trieRight t) (Nat.div k 2))
          (.branch (trieLeft t) (trieSet d (trieRight t) (Nat.div k 2) val))) =
      cont (trieGet (d + 1) t k) (trieSet (d + 1) t k val) := by {
  rw [trieGet_succ, trieSet]
  cases hb : Nat.beq (Nat.mod k 2) 0 with
  | true =>
    have hm : k % 2 = 0 := Nat.beq_eq.mp hb
    rw [if_pos hm, if_pos hm]
    rfl
  | false =>
    have hm : k % 2 ≠ 0 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
    rw [if_neg hm, if_neg hm]
    rfl
}

/-- Exact soundness of `quadVanEckSwapK` against `CollisionLemma`'s `trieGet` and `trieSet`. -/
lemma quadVanEckSwapK_eq {α : Type} (q : ℕ) :
    ∀ (t : VanEckTrie) (k val : ℕ) (cont : Option ℕ → VanEckTrie → α),
      quadVanEckSwapK q t k val cont =
        cont (trieGet (2 * q) t k) (trieSet (2 * q) t k val) := by {
  induction q with
  | zero =>
    intro t _ _ _
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | branch _ _ => rfl
  | succ q ih =>
    intro t k val cont
    have hw : ∀ x (fn : VanEckTrie → VanEckTrie → α),
        withChildren x fn = fn (trieLeft x) (trieRight x) := fun x _ => by {
      cases x with
      | empty => rfl
      | leaf _ => rfl
      | branch _ _ => rfl
    }
    have hd : 2 * (q + 1) = (2 * q + 1) + 1 := by { omega }
    unfold quadVanEckSwapK
    dsimp only
    rw [hw t, hw (trieLeft t), hw (trieRight t), hd, ih, ih, ih, ih]
    rw [branch_bit_eq (2 * q) (trieLeft t) (Nat.div k 2) val
      (fun old l' => cont old (.branch l' (trieRight t)))]
    rw [branch_bit_eq (2 * q) (trieRight t) (Nat.div k 2) val
      (fun old r' => cont old (.branch (trieLeft t) r'))]
    exact branch_bit_eq (2 * q + 1) t k val cont
}

/-- Helper preserving the prefix-max and running-ratio invariants across one step `m → m + 1`. -/
lemma ratio_and_pmax_step (m cur pm bm bv : ℕ)
    (hcur : cur = vanEckNthTerm m) (hpm : pm = prefixMaxFn vanEckNthTerm (m - 1))
    (hbm : 1 ≤ bm) (hrat : ∀ i < m, bm * vanEckNthTerm i ≤ i * bv) :
    prefixMaxFn vanEckNthTerm m = max pm cur ∧
      (cur ≤ pm → bm * vanEckNthTerm m ≤ m * bv) ∧
      (m * bv < bm * cur → 1 ≤ m ∧ ∀ i < m + 1, m * vanEckNthTerm i ≤ i * cur) := by {
  refine ⟨?_, ?_, ?_⟩
  · rw [hpm, hcur]
    cases m with
    | zero => exact (max_self _).symm
    | succ _ => rfl
  · intro hcp
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · change bm * 0 ≤ 0 * bv
      omega
    · rcases exists_mem_eq_prefixMaxFn vanEckNthTerm (m - 1) with ⟨j, hj, hjeq⟩
      have hjm : j < m := by { omega }
      have hjb := hrat j hjm
      nlinarith
  · intro hlt_r
    have hm1 : 1 ≤ m := by {
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · have hc0 : cur = 0 := hcur.trans rfl
        rw [hc0, mul_zero] at hlt_r
        omega
      · exact hpos
    }
    refine ⟨hm1, fun i hi => ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · rw [hcur, Nat.mul_comm]
    · have hib := hrat i hlt
      nlinarith
}

/-- Single-step unfolding & `ValidRecBox` preservation for `fastRecChunk`. -/
lemma fastRecChunk_succ_step (q s m cur pm bm bv : ℕ) (t : VanEckTrie)
    (hle : m + (s + 1) ≤ 2 ^ (2 * q)) (hv : ValidRecBox q (.mk m cur pm bm bv t)) :
    ∃ cur' pm' bm' bv' t',
      fastRecChunk q (.succ s) m cur pm bm bv t =
        fastRecChunk q s (m + 1) cur' pm' bm' bv' t' ∧
        ValidRecBox q (.mk (m + 1) cur' pm' bm' bv' t') := by {
  rcases hv with ⟨_, hcur, hpm, hbm, hrat, ht⟩
  have hcur_lt : cur < 2 ^ (2 * q) := lt_of_le_of_lt (hcur ▸ vanEckNthTerm_le_n m) (by { omega })
  have hstep := ratio_and_pmax_step m cur pm bm bv hcur hpm hbm hrat
  have htr' : ∀ v < 2 ^ (2 * q), trieGet (2 * q) (trieSet (2 * q) t cur m) v =
      lastOccBefore (m + 1) v := fun v hv_lt => by {
    rw [trieGet_trieSet (2 * q) t cur m v hcur_lt hv_lt, ht v hv_lt, hcur]
    simp only [lastOccBefore]
    by_cases hmv : vanEckNthTerm m = v
    · rw [if_pos hmv.symm, if_pos hmv]
    · rw [if_neg (Ne.symm hmv), if_neg hmv]
  }
  have hnxt : (match trieGet (2 * q) t cur with | none => 0 | some p => m - p) =
      vanEckNthTerm (m + 1) := ht cur hcur_lt ▸ hcur ▸ (vanEck_next_eq_of_lastOccBefore m).symm
  have hfn : ∀ n (fn : ℕ → RecBox), forceNatPrim n fn = fn n := fun n _ => by {
    cases n with
    | zero => rfl
    | succ _ => rfl
  }
  have hm_succ : Nat.succ m = m + 1 := rfl
  rw [fastRecChunk, quadVanEckSwapK_eq, hfn, hm_succ]
  cases hble : Nat.ble cur pm with
  | true =>
    have hcp := Nat.ble_eq.mp hble
    refine ⟨_, pm, bm, bv, _, rfl, by { omega }, hnxt,
      (max_eq_left hcp).symm.trans hstep.1.symm, hbm, fun i hi => ?_, htr'⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact hstep.2.1 hcp
    · exact hrat i hlt
  | false =>
    have hpc := Nat.not_le.mp (fun h => Bool.noConfusion (hble.symm.trans (Nat.ble_eq.mpr h)))
    have hpm' := (max_eq_right (Nat.le_of_lt hpc)).symm.trans hstep.1.symm
    cases hbr : Nat.ble (bm * cur) (m * bv) with
    | true =>
      refine ⟨_, cur, bm, bv, _, rfl, by { omega }, hnxt, hpm', hbm, fun i hi => ?_, htr'⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact hcur ▸ Nat.ble_eq.mp hbr
      · exact hrat i hlt
    | false =>
      have hlt_r := Nat.not_le.mp (fun h => Bool.noConfusion (hbr.symm.trans (Nat.ble_eq.mpr h)))
      exact ⟨_, cur, m, cur, _, rfl, by { omega }, hnxt, hpm',
        (hstep.2.2 hlt_r).1, (hstep.2.2 hlt_r).2, htr'⟩
}

/-- Multi-step soundness of `fastRecChunk` preserving `ValidRecBox` and advancing `boxM`. -/
lemma fastRecChunk_valid (q s : ℕ) :
    ∀ (m cur pm bm bv : ℕ) (t : VanEckTrie),
      m + s ≤ 2 ^ (2 * q) → ValidRecBox q (.mk m cur pm bm bv t) →
      boxM (fastRecChunk q s m cur pm bm bv t) = m + s ∧
        ValidRecBox q (fastRecChunk q s m cur pm bm bv t) := by {
  induction s with
  | zero =>
    intro m cur pm bm bv t _ hv
    rw [Nat.add_zero]
    exact ⟨rfl, hv⟩
  | succ s ih =>
    intro m cur pm bm bv t hle hv
    rcases fastRecChunk_succ_step q s m cur pm bm bv t hle hv with
      ⟨cur', pm', bm', bv', t', heq, hv'⟩
    rw [heq]
    have hres := ih (m + 1) cur' pm' bm' bv' t' (by { omega }) hv'
    exact ⟨hres.1.trans (by { omega }), hres.2⟩
}

/-- Schedule verifier soundness: `checkSchedule` returning `true` certifies `ScheduleHolds`. -/
theorem checkSchedule_sound (q fuel : ℕ) :
    ∀ (m0 : ℕ) (sched : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (st : RecBox),
      boxM st = m0 → ValidRecBox q st →
      checkSchedule q fuel m0 sched st = true → ScheduleHolds sched := by {
  induction fuel with
  | zero =>
    intro _ sched _ _ _ hchk
    cases sched with
    | nil => exact trivial
    | cons _ _ => exact Bool.noConfusion hchk
  | succ fuel ih =>
    intro m0 sched st hm0 hv hchk
    rcases sched with _ | ⟨⟨tm, ec, epm, ebm, ebv⟩, rest⟩
    · exact trivial
    · rcases st with _ | ⟨m, cur, pm, bm, bv, t⟩
      · exact False.elim hv
      · subst hm0
        dsimp only [checkSchedule, boxM] at hchk ⊢
        rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hbnd, hbody⟩
        have hle_m := Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp hbnd).1
        have hle_q := Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp hbnd).2
        have hsub_eq : Nat.sub tm m = tm - m := rfl
        rw [hsub_eq] at hbody
        cases hc2 : Nat.ble (tm - m) 200 with
        | false =>
          rw [hc2] at hbody
          have hgt := Nat.not_le.mp (fun h => Bool.noConfusion (hc2.symm.trans (Nat.ble_eq.mpr h)))
          have hc := fastRecChunk_valid q 200 m cur pm bm bv t (by { omega }) hv
          rcases hr : fastRecChunk q 200 m cur pm bm bv t with _ | ⟨m', c', pm', bm', bv', t'⟩
          · rw [hr] at hc
            exact False.elim hc.2
          · rw [hr] at hc hbody
            exact ih (Nat.add m 200) _ _ hc.1 hc.2 hbody
        | true =>
          rw [hc2] at hbody
          have hc := fastRecChunk_valid q (tm - m) m cur pm bm bv t (by { omega }) hv
          rcases hr : fastRecChunk q (tm - m) m cur pm bm bv t with
            _ | ⟨m', c', pm', bm', bv', t'⟩
          · rw [hr] at hc
            exact False.elim hc.2
          · rw [hr] at hc hbody
            dsimp only [boxM] at hc
            rcases (hc.1.trans (by { omega }) : m' = tm) with rfl
            simp only [Bool.and_eq_true, Nat.beq_eq] at hbody
            rcases hbody with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hrest⟩
            exact ⟨hc.2.2.1.symm, hc.2.2.2.1.symm, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
              ih m' rest _ rfl hc.2 hrest⟩
}

/-- Bridge converting a certified ratio-record checkpoint into `IsStrictRatioRecordAt`,
`IsStrictRecordAt`, `vanEckNthTerm (m + 1) = 0`, and exact first-time milestone optimality. -/
lemma ratio_checkpoint_bridge (m cur bm bv p d : ℕ)
    (hcur : vanEckNthTerm m = cur) (hrat : ∀ i < m, bm * vanEckNthTerm i ≤ i * bv)
    (ha : 1 ≤ m ∧ 0 < cur ∧ 1 ≤ bm ∧ m * bv < bm * cur ∧ d * bv ≤ p * bm ∧ p * m < d * cur) :
    IsStrictRatioRecordAt vanEckNthTerm m ∧ IsStrictRecordAt vanEckNthTerm m ∧
      vanEckNthTerm (m + 1) = 0 ∧ p * m < d * vanEckNthTerm m ∧
      ∀ i < m, d * vanEckNthTerm i ≤ p * i := by {
  have hsrr : IsStrictRatioRecordAt vanEckNthTerm m := by {
    refine ⟨ha.1, hcur ▸ ha.2.1, fun i hi1 him => ?_⟩
    have hib := hrat i him
    rw [hcur]
    nlinarith
  }
  have hanat := isVanEckFrom_strictRatioRecord_anatomy vanEckNthTerm 0 m
    rfl (vanEckNthTerm_isVanEckFrom 0) ha.1 hsrr
  refine ⟨hsrr, hanat.1, hanat.2.1, hcur.symm ▸ ha.2.2.2.2.2, fun i him => ?_⟩
  have hib := hrat i him
  nlinarith
}

/-- Target-indexed checkpoint schedule for strict ratio records and horizons through `18130`. -/
def milestoneSched18130 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (2, 1, 0, 1, 0)
  , (9, 6, 2, 2, 1)
  , (51, 42, 17, 9, 6)
  , (363, 307, 223, 51, 42)
  , (725, 650, 508, 363, 307)
  , (1394, 1302, 1086, 725, 650)
  , (9976, 9344, 8226, 1394, 1302)
  , (10001, 54, 9344, 9976, 9344)
  , (15683, 14795, 13598, 9976, 9344)
  , (18129, 189, 15896, 15683, 14795)
  , (18130, 17384, 15896, 15683, 14795) ]

/-- Kernel-checked (`decide +kernel`) evaluation of the `18,130`-step milestone schedule. -/
lemma milestoneSched_18130_cert :
    checkSchedule 8 110 0 milestoneSched18130 initRecBox = true := by {
  decide +kernel
}

/-- Unconditional `ScheduleHolds milestoneSched18130` derived from `milestoneSched_18130_cert`. -/
lemma milestoneSched_18130_holds : ScheduleHolds milestoneSched18130 := by {
  have hv0 : ValidRecBox 8 initRecBox :=
    ⟨by { omega }, rfl, rfl, le_rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun v _ => trieGet_empty 16 v⟩
  exact checkSchedule_sound 8 110 0 milestoneSched18130 initRecBox rfl hv0
    milestoneSched_18130_cert
}

/-- Kernel-Certified `N = 10,000` Prefix-Max & Strict Ratio-Record Cascade (`m = 2..9976`):
certifies exact values, `IsStrictRatioRecordAt`, forced next zero, and exact first-time crossings
of `1/2`, `3/4`, `5/6`, `8/9`, `9/10`, and `14/15`, plus `vanEckPrefixMax 10000 = 9344` and
`∀ i ≤ 10000, 9976 * vanEckNthTerm i ≤ 9344 * i`. -/
theorem vanEck_prefix_and_ratio_records_le_10000 :
    vanEckNthTerm 2 = 1 ∧ vanEckNthTerm 9 = 6 ∧ vanEckNthTerm 51 = 42 ∧
      vanEckNthTerm 363 = 307 ∧ vanEckNthTerm 725 = 650 ∧
      vanEckNthTerm 1394 = 1302 ∧ vanEckNthTerm 9976 = 9344 ∧
      (1 * 9 < 2 * vanEckNthTerm 9 ∧ ∀ i < 9, 2 * vanEckNthTerm i ≤ 1 * i) ∧
      (3 * 51 < 4 * vanEckNthTerm 51 ∧ ∀ i < 51, 4 * vanEckNthTerm i ≤ 3 * i) ∧
      (5 * 363 < 6 * vanEckNthTerm 363 ∧ ∀ i < 363, 6 * vanEckNthTerm i ≤ 5 * i) ∧
      (8 * 725 < 9 * vanEckNthTerm 725 ∧ ∀ i < 725, 9 * vanEckNthTerm i ≤ 8 * i) ∧
      (9 * 1394 < 10 * vanEckNthTerm 1394 ∧ ∀ i < 1394, 10 * vanEckNthTerm i ≤ 9 * i) ∧
      (14 * 1394 < 15 * vanEckNthTerm 1394 ∧ ∀ i < 1394, 15 * vanEckNthTerm i ≤ 14 * i) ∧
      IsStrictRatioRecordAt vanEckNthTerm 9976 ∧ vanEckNthTerm 9977 = 0 ∧
      vanEckPrefixMax 10000 = 9344 ∧
      ∀ i ≤ 10000, 9976 * vanEckNthTerm i ≤ 9344 * i := by {
  have hs := milestoneSched_18130_holds
  dsimp only [ScheduleHolds, milestoneSched18130] at hs
  rcases hs with ⟨h2v, _, _, _, h9v, _, _, h9r, h51v, _, _, h51r,
    h363v, _, _, h363r, h725v, _, _, h725r, h1394v, _, _, h1394r,
    h9976v, _, _, h9976r, _, h10000pm, _, h10001r, _⟩
  have b9 := ratio_checkpoint_bridge 9 6 2 1 1 2 h9v h9r (by { omega })
  have b51 := ratio_checkpoint_bridge 51 42 9 6 3 4 h51v h51r (by { omega })
  have b363 := ratio_checkpoint_bridge 363 307 51 42 5 6 h363v h363r (by { omega })
  have b725 := ratio_checkpoint_bridge 725 650 363 307 8 9 h725v h725r (by { omega })
  have b1394a := ratio_checkpoint_bridge 1394 1302 725 650 9 10 h1394v h1394r (by { omega })
  have b1394b := ratio_checkpoint_bridge 1394 1302 725 650 14 15 h1394v h1394r (by { omega })
  have b9976 := ratio_checkpoint_bridge 9976 9344 1394 1302 29 31 h9976v h9976r (by { omega })
  have hsub : 10001 - 1 = 10000 := by { omega }
  rw [hsub] at h10000pm
  have hpm_eq : vanEckPrefixMax 10000 = 9344 :=
    (prefixMaxFn_vanEckNthTerm_eq 10000).symm.trans h10000pm
  exact ⟨h2v, h9v, h51v, h363v, h725v, h1394v, h9976v,
    ⟨b9.2.2.2.1, b9.2.2.2.2⟩, ⟨b51.2.2.2.1, b51.2.2.2.2⟩,
    ⟨b363.2.2.2.1, b363.2.2.2.2⟩, ⟨b725.2.2.2.1, b725.2.2.2.2⟩,
    ⟨b1394a.2.2.2.1, b1394a.2.2.2.2⟩, ⟨b1394b.2.2.2.1, b1394b.2.2.2.2⟩,
    b9976.1, b9976.2.2.1, hpm_eq,
    fun i hi => (h10001r i (by { omega })).trans_eq (Nat.mul_comm _ _)⟩
}

/-- Kernel-Certified `19 / 20` (and `23 / 24`) High-Ratio Milestone & Optimality at `m = 18130`:
certifies `vanEckNthTerm 18130 = 17384`, `vanEckPrefixMax 18129 = 15896`,
`19 * 18130 < 20 * a(18130)`, `23 * 18130 < 24 * a(18130)`, exact optimality
`∀ i < 18130, 20 * a(i) ≤ 19 * i`, and dormant generator `a(745) = a(18129) = 189`. -/
theorem vanEck_nineteen_twentieths_milestone_18130 :
    vanEckNthTerm 15683 = 14795 ∧ vanEckNthTerm 18130 = 17384 ∧
      vanEckPrefixMax 18129 = 15896 ∧
      IsStrictRatioRecordAt vanEckNthTerm 18130 ∧
      IsStrictRecordAt vanEckNthTerm 18130 ∧
      vanEckNthTerm 18131 = 0 ∧
      19 * 18130 < 20 * vanEckNthTerm 18130 ∧
      23 * 18130 < 24 * vanEckNthTerm 18130 ∧
      (∀ i < 18130, 20 * vanEckNthTerm i ≤ 19 * i) ∧
      vanEckNthTerm 18129 = 189 ∧ vanEckNthTerm 745 = 189 ∧
      ∀ k, 745 < k → k < 18129 → vanEckNthTerm k ≠ 189 := by {
  have hs := milestoneSched_18130_holds
  dsimp only [ScheduleHolds, milestoneSched18130] at hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _,
    h15683v, _, _, _, h18129v, _, _, _, h18130v, h18129pm, _, h18130r, _⟩
  have b20 := ratio_checkpoint_bridge 18130 17384 15683 14795 19 20 h18130v h18130r (by { omega })
  have b24 := ratio_checkpoint_bridge 18130 17384 15683 14795 23 24 h18130v h18130r (by { omega })
  have hanat := isVanEckFrom_strictRatioRecord_anatomy vanEckNthTerm 0 18130
    rfl (vanEckNthTerm_isVanEckFrom 0) (by { omega }) b20.1
  have hsub : 18130 - 1 = 18129 := by { omega }
  rw [hsub] at h18129pm
  have hpm_eq : vanEckPrefixMax 18129 = 15896 :=
    (prefixMaxFn_vanEckNthTerm_eq 18129).symm.trans h18129pm
  have hanc : 18130 - 1 - vanEckNthTerm 18130 = 745 := by {
    rw [h18130v]
  }
  have hg745 : vanEckNthTerm 745 = 189 := by {
    have h1 := hanat.2.2.2.1
    rw [hanc] at h1
    exact h1.trans h18129v
  }
  exact ⟨h15683v, h18130v, hpm_eq, b20.1, b20.2.1, b20.2.2.1,
    b20.2.2.2.1, b24.2.2.2.1, b20.2.2.2.2, h18129v, hg745,
    fun k hk1 hk2 => h18129v ▸ hanat.2.2.2.2 k (by { omega }) hk2⟩
}

end R08Sub08
