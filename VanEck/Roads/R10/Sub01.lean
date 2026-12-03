import Roads.Road10_RecurrenceToTwosBridge

/-!
# Sub-Road 10.01 — Pruned Backtracking Cyclic CSP & `[D3]` Rigidity Through `P ≤ 12`

Extends Road 10's certified `[D3]` periodic-tail rigidity from `P ≤ 7` to `P ≤ 12`:
1. **Sharp Half-Period Minimum Bound (`2 * min' ≤ P`)**: every non-constant `P`-periodic tail of
   `IsVanEckFrom` satisfies `2 * S.min' ≤ P` (`S.min' ≤ P / 2`), halving root rotation candidates.
2. **Zero-Thunk Cyclic CSP Engine (`cspCycleSearch`, `checkCycleCSP`)**: propagates backward-link
   target equalities, suffix intermediate-value bans, mod-`P` back-pointer bijectivity, and 1-hop
   cyclic neighbor constraints immediately on partial assignments.
3. **Full Soundness & Certified `[D3]` Rigidity (`1 ≤ P ≤ 12`)**: proves soundness for
   `IsVanEckFrom`, certifies `P = 4..12` in `< 3s` per `decide +kernel` check, and establishes
   `isVanEckFrom_periodic_le_twelve_is_const_one` and `vanEck_not_eventually_periodic_le_twelve`.
-/

namespace R10Sub01

/-- Zero-dictionary `Nat` continuation avoiding `HAdd` thunks during kernel WHNF reduction. -/
def forceNatPrim {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | .zero => k .zero
  | .succ p => k (.succ p)

/-- Unboxed `(index, value)` list avoiding `Prod` allocations in kernel WHNF reduction. -/
inductive PairList : Type
  | nil : PairList
  | cons : ℕ → ℕ → PairList → PairList

/-- Accumulator-based 1-indexed distance to `w` in a reversed prefix (`0` if absent). -/
def findDistPrim (w acc : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    cond (Nat.beq x w) acc (forceNatPrim (Nat.add acc 1) (fun a1 => findDistPrim w a1 xs))

/-- Lookup a forced value at `pos` (`0` if unforced). -/
def lookupForcedPrim (pos : ℕ) : PairList → ℕ
  | .nil => 0
  | .cons p v rest => cond (Nat.beq p pos) v (lookupForcedPrim pos rest)

/-- Check whether `val` is forbidden at `pos` by any suffix ban `(lo, v)` (`lo ≤ pos`). -/
def isBannedPrim (pos val : ℕ) : PairList → Bool
  | .nil => false
  | .cons lo v rest =>
    cond (Nat.ble lo pos) (cond (Nat.beq v val) true (isBannedPrim pos val rest))
      (isBannedPrim pos val rest)

/-- Check whether any forced binding at `p ≥ lo` already carries value `val`. -/
def hasConflictAfterPrim (lo val : ℕ) : PairList → Bool
  | .nil => false
  | .cons p v rest =>
    cond (Nat.ble lo p) (cond (Nat.beq v val) true (hasConflictAfterPrim lo val rest))
      (hasConflictAfterPrim lo val rest)

/-- Zero-dictionary `Nat` list membership test. -/
def memNatPrim (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNatPrim x ys)

/-- Structural `Nat.rec` universal quantifier over `[cur, cur + cnt)`. -/
def allRangePrim (f : ℕ → Bool) (cur : ℕ) : ℕ → Bool
  | .zero => true
  | .succ cnt =>
    cond (f cur) (forceNatPrim (Nat.add cur 1) (fun c1 => allRangePrim f c1 cnt)) false

/-- Record `g pos = val` (`pos < P`) if consistent with `[minV, P]`, `banned`, and `forced`. -/
def addForcedOne (P minV pos val : ℕ) (forced banned : PairList) : Option PairList :=
  cond (Nat.blt val minV) none
    (cond (Nat.blt P val) none
      (cond (isBannedPrim pos val banned) none
        (let fv := lookupForcedPrim pos forced
         cond (Nat.beq fv 0) (some (.cons pos val forced))
           (cond (Nat.beq fv val) (some forced) none))))

/-- Propagate 1-hop right cyclic neighbor `(t + 1) % P` from `g t = w`. -/
def propRight (P minV t w : ℕ) (nf banned : PairList) : Option PairList :=
  forceNatPrim (Nat.mod (Nat.add t 1) P) (fun nxt =>
    let dn := lookupForcedPrim nxt nf
    cond (Nat.beq dn 0) (some nf)
      (forceNatPrim (Nat.mod (Nat.sub (Nat.add t P) dn) P) (fun qn =>
        addForcedOne P minV qn w nf banned)))

/-- Propagate 1-hop left cyclic neighbor `(t + P - 1) % P` from `g t = w`. -/
def propLeft (P minV t w : ℕ) (nf banned : PairList) : Option PairList :=
  forceNatPrim (Nat.mod (Nat.sub (Nat.add t P) 1) P) (fun prv =>
    let wp := lookupForcedPrim prv nf
    cond (Nat.beq wp 0) (some nf)
      (forceNatPrim (Nat.mod (Nat.sub (Nat.add prv P) w) P) (fun qp =>
        addForcedOne P minV qp wp nf banned)))

/-- Assign `g idx = df` when `w = g (idx - 1)` occurred at distance `df` inside `prev`. -/
def trySeenCSP (recFn : List ℕ → PairList → PairList → List ℕ → Bool)
    (P minV idx idxPrev df : ℕ) (revPref : List ℕ)
    (forced banned : PairList) (used : List ℕ) : Bool :=
  forceNatPrim (Nat.mod (Nat.sub (Nat.add idxPrev P) df) P) (fun t =>
    cond (memNatPrim t used) true
      (match addForcedOne P minV idx df forced banned with
       | none => true
       | some nf => recFn (df :: revPref) nf banned (t :: used)))

/-- Assign `g idx = d` when `w = g (idx - 1)` is unseen in `prev`, propagating `g t = w`. -/
def tryUnseenCSP (recFn : List ℕ → PairList → PairList → List ℕ → Bool)
    (P minV idx idxPrev w d : ℕ) (revPref : List ℕ)
    (forced banned : PairList) (used : List ℕ) : Bool :=
  forceNatPrim (Nat.sub (Nat.add idxPrev P) d) (fun t =>
    cond (memNatPrim t used) true
      (forceNatPrim (Nat.add t 1) (fun t1 =>
        cond (hasConflictAfterPrim t1 w forced) true
          (let nb := PairList.cons t1 w banned
           match addForcedOne P minV idx d forced nb with
           | none => true
           | some nf1 =>
             match addForcedOne P minV t w nf1 nb with
             | none => true
             | some nf2 =>
               match propRight P minV t w nf2 nb with
               | none => true
               | some nf3 =>
                 match propLeft P minV t w nf3 nb with
                 | none => true
                 | some nf4 => recFn (d :: revPref) nf4 nb (t :: used)))))

/-- Pruned backtracking cyclic CSP refuter for non-constant `P`-periodic Van Eck orbits. -/
def cspCycleSearch (P minV : ℕ) :
    ℕ → List ℕ → PairList → PairList → List ℕ → Bool
  | .zero, revPref, _, _, _ =>
    Bool.not (revPref.any (· != 1) && verifyCycleSteps P (revPref ++ revPref ++ revPref))
  | .succ _, [], _, _, _ => true
  | .succ rem, w :: prev, forced, banned, used =>
    let recFn := cspCycleSearch P minV rem
    forceNatPrim (Nat.sub P (.succ rem)) (fun idx =>
      forceNatPrim (Nat.sub idx 1) (fun idxPrev =>
        let df := findDistPrim w 1 prev
        cond (Nat.beq df 0)
          (forceNatPrim (cond (Nat.ble minV idx) idx minV) (fun lo =>
            let fv := lookupForcedPrim idx forced
            cond (Nat.beq fv 0)
              (allRangePrim
                (fun d => tryUnseenCSP recFn P minV idx idxPrev w d (w :: prev) forced banned used)
                lo (Nat.sub (Nat.add P 1) lo))
              (cond (Nat.blt fv lo) true
                (cond (Nat.blt P fv) true
                  (tryUnseenCSP recFn P minV idx idxPrev w fv (w :: prev) forced banned used)))))
          (trySeenCSP recFn P minV idx idxPrev df (w :: prev) forced banned used)))

/-- Certify that all `P`-periodic Van Eck cycles (`P ≥ 4`) with `minV ≤ P / 2` equal `const 1`. -/
def checkCycleCSP (P : ℕ) : Bool :=
  allRangePrim (fun minV =>
    forceNatPrim (Nat.sub (Nat.sub P 1) minV) (fun u0 =>
      cspCycleSearch P minV (Nat.sub P 1) [minV] (.cons 0 minV .nil) .nil [u0]))
    1 (Nat.div P 2)

/-- Soundness invariant for forced `(pos, val)` bindings (`pos < P`, `1 ≤ val`, `g pos = val`). -/
def ValidForced (P : ℕ) (g : ℕ → ℕ) : PairList → Prop
  | .nil => True
  | .cons p v rest => (p < P ∧ 1 ≤ v ∧ g p = v) ∧ ValidForced P g rest

/-- Soundness invariant for suffix bans `(lo, val)` (`∀ j ∈ [lo, P), g j ≠ val`). -/
def ValidBanned (P : ℕ) (g : ℕ → ℕ) : PairList → Prop
  | .nil => True
  | .cons lo v rest => (∀ j, lo ≤ j → j < P → g j ≠ v) ∧ ValidBanned P g rest

/-- Soundness invariant for claimed mod-`P` back-pointer targets prior to `lo`. -/
def ValidUsed (P lo : ℕ) (g : ℕ → ℕ) (used : List ℕ) : Prop :=
  ∀ u ∈ used, ∀ i, lo ≤ i → i < P - 1 → (i + P - g (i + 1)) % P ≠ u

lemma forceNatPrim_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNatPrim n k = k n := by {
  cases n with
  | zero => rfl
  | succ _ => rfl
}

lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma nat_blt_beq_helpers :
    (∀ a b, b ≤ a → Nat.blt a b = false) ∧
      (∀ a b, a ≠ b → Nat.beq a b = false) ∧
      (∀ a b, Nat.beq a b = false → a ≠ b) := by {
  refine ⟨?_, ?_, ?_⟩
  · intro a b hle
    refine Bool.eq_false_iff.mpr (fun h => ?_)
    have hlt := Nat.blt_eq.mp h
    omega
  · intro a b hne
    exact Bool.eq_false_iff.mpr (fun h => hne (Nat.beq_eq.mp h))
  · intro a b hbf heq
    exact Bool.noConfusion (hbf.symm.trans (Nat.beq_eq.mpr heq))
}

lemma findDistPrim_spec (w acc : ℕ) (L : List ℕ) (hacc : 1 ≤ acc) :
    (findDist w L = none → findDistPrim w acc L = 0) ∧
      (∀ d, findDist w L = some d → findDistPrim w acc L = d + acc - 1) := by {
  induction L generalizing acc with
  | nil => exact ⟨fun _ => rfl, fun _ h => by { nomatch h }⟩
  | cons x xs ih =>
    simp only [findDist, findDistPrim, forceNatPrim_eq, Nat.add_eq]
    by_cases hxw : x = w
    · subst hxw
      rw [if_pos rfl, Nat.beq_refl x]
      dsimp only [cond]
      refine ⟨fun h => by { nomatch h }, fun d hd => ?_⟩
      have hd1 : 1 = d := Option.some.inj hd
      omega
    · rw [if_neg hxw, nat_blt_beq_helpers.2.1 x w hxw]
      dsimp only [cond]
      have ih1 := ih (acc + 1) (by { omega })
      refine ⟨fun hnone => ih1.1 (Option.map_eq_none_iff.mp hnone), fun d hsome => ?_⟩
      rcases Option.map_eq_some_iff.mp hsome with ⟨d0, hd0, rfl⟩
      have heq := ih1.2 d0 hd0
      omega
}

lemma lookupForcedPrim_spec (P pos : ℕ) (g : ℕ → ℕ) (forced : PairList)
    (hf : ValidForced P g forced) (hne : lookupForcedPrim pos forced ≠ 0) :
    pos < P ∧ g pos = lookupForcedPrim pos forced := by {
  induction forced with
  | nil => exact False.elim (hne rfl)
  | cons p v rest ih =>
    change cond (Nat.beq p pos) v (lookupForcedPrim pos rest) ≠ 0 at hne
    change pos < P ∧ g pos = cond (Nat.beq p pos) v (lookupForcedPrim pos rest)
    cases hbp : Nat.beq p pos with
    | true =>
      have hp : p = pos := Nat.beq_eq.mp hbp
      exact ⟨hp ▸ hf.1.1, hp ▸ hf.1.2.2⟩
    | false =>
      rw [hbp, cond_false] at hne
      exact ih hf.2 hne
}

lemma isBanned_and_conflict_false (P : ℕ) (g : ℕ → ℕ) :
    (∀ pos val banned, ValidBanned P g banned → pos < P → g pos = val →
      isBannedPrim pos val banned = false) ∧
    (∀ lo w forced, ValidForced P g forced → (∀ j, lo ≤ j → j < P → g j ≠ w) →
      hasConflictAfterPrim lo w forced = false) := by {
  refine ⟨?_, ?_⟩
  · intro pos val banned hb hlt hg
    induction banned with
    | nil => rfl
    | cons lo v rest ih =>
      unfold isBannedPrim
      cases hle : Nat.ble lo pos with
      | false => exact ih hb.2
      | true =>
        dsimp only [cond]
        have hne : v ≠ val := fun heq => hb.1 pos (Nat.ble_eq.mp hle) hlt (hg.trans heq.symm)
        rw [nat_blt_beq_helpers.2.1 v val hne]
        exact ih hb.2
  · intro lo w forced hf hno
    induction forced with
    | nil => rfl
    | cons p v rest ih =>
      unfold hasConflictAfterPrim
      cases hle : Nat.ble lo p with
      | false => exact ih hf.2
      | true =>
        dsimp only [cond]
        have hne : v ≠ w := fun heq => hno p (Nat.ble_eq.mp hle) hf.1.1 (hf.1.2.2.trans heq)
        rw [nat_blt_beq_helpers.2.1 v w hne]
        exact ih hf.2
}

lemma memNatPrim_and_allRangePrim_spec :
    (∀ x used, memNatPrim x used = true ↔ x ∈ used) ∧
      (∀ f cur cnt i, cur ≤ i → i < cur + cnt → allRangePrim f cur cnt = true → f i = true) := by {
  refine ⟨?_, ?_⟩
  · intro x used
    induction used with
    | nil =>
      unfold memNatPrim
      exact ⟨fun h => by { nomatch h }, fun h => by { nomatch h }⟩
    | cons y ys ih =>
      unfold memNatPrim
      rw [List.mem_cons]
      cases hxy : Nat.beq x y with
      | true => exact ⟨fun _ => Or.inl (Nat.beq_eq.mp hxy), fun _ => rfl⟩
      | false =>
        dsimp only [cond]
        have hne : x ≠ y := nat_blt_beq_helpers.2.2 x y hxy
        exact ⟨fun h => Or.inr (ih.mp h), fun h => ih.mpr (h.resolve_left hne)⟩
  · intro f cur cnt
    induction cnt generalizing cur with
    | zero => omega
    | succ c ih =>
      intro i hlo hhi hall
      simp only [allRangePrim, forceNatPrim_eq, Nat.add_eq] at hall
      cases hfc : f cur with
      | false =>
        rw [hfc] at hall
        nomatch hall
      | true =>
        rw [hfc] at hall
        dsimp only [cond] at hall
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · exact hfc
        · exact ih (cur + 1) i hgt (by { omega }) hall
}

lemma prv_succ_mod_eq (P t : ℕ) (hP : 4 ≤ P) (ht : t < P) :
    ((t + P - 1) % P + 1) % P = t := by {
  by_cases ht0 : t = 0
  · subst ht0
    have h0p : 0 + P - 1 = P - 1 := by { omega }
    have hm : (0 + P - 1) % P = P - 1 := by {
      rw [h0p]
      exact Nat.mod_eq_of_lt (by { omega })
    }
    have hp : P - 1 + 1 = P := by { omega }
    rw [hm, hp, Nat.mod_self]
  · have ha : t + P - 1 = (t - 1) + P := by { omega }
    have hm : (t + P - 1) % P = t - 1 := by {
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by { omega })]
    }
    have hp : t - 1 + 1 = t := by { omega }
    rw [hm, hp, Nat.mod_eq_of_lt ht]
}

lemma periodic_cyclic_neighbor_eq (P : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P)
    (hper : ∀ t, g t = g (P + t))
    (hg : ∀ m ≥ P, ∃ d, 1 ≤ d ∧ d ≤ P ∧ g (m + 1) = d ∧ g (m - d) = g m ∧
      ∀ j, m - d < j → j < m → g j ≠ g m) :
    (∀ t, 1 ≤ g t ∧ g t ≤ P) ∧
      (∀ pos < P, g ((pos + P - g ((pos + 1) % P)) % P) = g pos) := by {
  have hbnd : ∀ t, 1 ≤ g t ∧ g t ≤ P := fun t => by {
    rcases hg (P + P + t - 1) (by { omega }) with ⟨d, hd1, hdP, hgd, _, _⟩
    have ha : P + P + t - 1 + 1 = P + (P + t) := by { omega }
    rw [ha, ← hper (P + t), ← hper t] at hgd
    exact ⟨hgd ▸ hd1, hgd ▸ hdP⟩
  }
  refine ⟨hbnd, fun pos hpos => ?_⟩
  rcases hg (P + pos) (by { omega }) with ⟨d, hd1, hdP, hgd, hgprev, _⟩
  have hdn : d = g ((pos + 1) % P) := by {
    by_cases hlt : pos + 1 < P
    · have ha : P + pos + 1 = P + (pos + 1) := by { omega }
      rw [Nat.mod_eq_of_lt hlt, ← hgd, ha, ← hper (pos + 1)]
    · have hp1 : pos + 1 = P := by { omega }
      have ha : P + pos + 1 = P + P := by { omega }
      have hp0 : g P = g 0 := (Nat.add_zero P ▸ hper 0).symm
      rw [hp1, Nat.mod_self, ← hgd, ha, ← hper P, hp0]
  }
  rw [← hdn]
  rw [← hper pos] at hgprev
  by_cases hsub : pos + P - d < P
  · have ha : (pos + P - d) % P = P + pos - d := by {
      rw [Nat.mod_eq_of_lt hsub]
      omega
    }
    rw [ha, hgprev]
  · have ha : pos + P - d = (pos - d) + P := by { omega }
    have hm : (pos + P - d) % P = pos - d := by {
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by { omega })]
    }
    have hb : P + pos - d = P + (pos - d) := by { omega }
    rw [hm, hper (pos - d), ← hb, hgprev]
}

lemma addForcedOne_sound (P minV pos val : ℕ) (g : ℕ → ℕ) (hmin1 : 1 ≤ minV)
    (hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P) (hlt : pos < P) (hg : g pos = val)
    (forced banned : PairList) (hf : ValidForced P g forced) (hb : ValidBanned P g banned) :
    ∃ nf, addForcedOne P minV pos val forced banned = some nf ∧ ValidForced P g nf := by {
  unfold addForcedOne
  have hmin_v : minV ≤ val := hg ▸ (hbnd pos).1
  have hmax_v : val ≤ P := hg ▸ (hbnd pos).2
  rw [nat_blt_beq_helpers.1 val minV hmin_v, nat_blt_beq_helpers.1 P val hmax_v,
    (isBanned_and_conflict_false P g).1 pos val banned hb hlt hg]
  dsimp only [cond]
  cases hfv0 : Nat.beq (lookupForcedPrim pos forced) 0 with
  | true => exact ⟨.cons pos val forced, rfl, ⟨hlt, le_trans hmin1 hmin_v, hg⟩, hf⟩
  | false =>
    have hne0 := nat_blt_beq_helpers.2.2 _ 0 hfv0
    have hfv_eq : lookupForcedPrim pos forced = val :=
      (lookupForcedPrim_spec P pos g forced hf hne0).2.symm.trans hg
    rw [Nat.beq_eq.mpr hfv_eq]
    exact ⟨forced, rfl, hf⟩
}

lemma propRight_and_propLeft_sound (P minV t w : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hmin1 : 1 ≤ minV)
    (hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P)
    (hcyc : ∀ pos < P, g ((pos + P - g ((pos + 1) % P)) % P) = g pos)
    (ht : t < P) (htw : g t = w) (nf banned : PairList)
    (hnf : ValidForced P g nf) (hnb : ValidBanned P g banned) :
    (∃ nf1, propRight P minV t w nf banned = some nf1 ∧ ValidForced P g nf1) ∧
      (∃ nf2, propLeft P minV t w nf banned = some nf2 ∧ ValidForced P g nf2) := by {
  refine ⟨?_, ?_⟩
  · simp only [propRight, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq, nat_mod_eq]
    cases hdn : Nat.beq (lookupForcedPrim ((t + 1) % P) nf) 0 with
    | true => exact ⟨nf, rfl, hnf⟩
    | false =>
      dsimp only [cond]
      have hne0 := nat_blt_beq_helpers.2.2 _ 0 hdn
      have hgn := (lookupForcedPrim_spec P ((t + 1) % P) g nf hnf hne0).2
      exact addForcedOne_sound P minV _ w g hmin1 hbnd (Nat.mod_lt _ (by { omega }))
        (hgn ▸ (hcyc t ht).trans htw) nf banned hnf hnb
  · simp only [propLeft, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq, nat_mod_eq]
    let prv := (t + P - 1) % P
    cases hwp : Nat.beq (lookupForcedPrim prv nf) 0 with
    | true => exact ⟨nf, rfl, hnf⟩
    | false =>
      dsimp only [cond]
      have hne0 := nat_blt_beq_helpers.2.2 _ 0 hwp
      have hgprv := (lookupForcedPrim_spec P prv g nf hnf hne0).2
      have hqp : g ((prv + P - w) % P) = lookupForcedPrim prv nf := by {
        have hc := hcyc prv (Nat.mod_lt _ (by { omega }))
        rw [prv_succ_mod_eq P t hP ht, htw, hgprv] at hc
        exact hc
      }
      exact addForcedOne_sound P minV _ _ g hmin1 hbnd (Nat.mod_lt _ (by { omega }))
        hqp nf banned hnf hnb
}

lemma trySeenCSP_sound (recFn : List ℕ → PairList → PairList → List ℕ → Bool)
    (P minV idx : ℕ) (g : ℕ → ℕ) (hmin1 : 1 ≤ minV)
    (hidx1 : 1 ≤ idx) (hidxP : idx < P) (hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P)
    (hdisp : ∀ i1 < P, ∀ i2 < P,
      (i1 + P - g (i1 + 1)) % P = (i2 + P - g (i2 + 1)) % P → i1 = i2)
    (forced banned : PairList) (used : List ℕ)
    (hf : ValidForced P g forced) (hb : ValidBanned P g banned)
    (hu : ValidUsed P (idx - 1) g used)
    (hok : trySeenCSP recFn P minV idx (idx - 1) (g idx) (revInit idx g)
      forced banned used = true) :
    ∃ nf nu, ValidForced P g nf ∧ ValidUsed P idx g nu ∧
      recFn (g idx :: revInit idx g) nf banned nu = true := by {
  have hm := memNatPrim_and_allRangePrim_spec.1
  simp only [trySeenCSP, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq, nat_mod_eq] at hok
  set t := (idx - 1 + P - g idx) % P
  have h1 : idx - 1 + 1 = idx := by { omega }
  have ht_eq : (idx - 1 + P - g (idx - 1 + 1)) % P = t := by { rw [h1] }
  have hnot_mem : memNatPrim t used = false := Bool.eq_false_iff.mpr (fun hmem =>
    hu t ((hm t used).mp hmem) (idx - 1) (le_refl _) (by { omega }) ht_eq)
  rw [hnot_mem] at hok
  dsimp only [cond] at hok
  rcases addForcedOne_sound P minV idx (g idx) g hmin1 hbnd hidxP rfl forced banned hf hb with
    ⟨nf, hnf_eq, hnf⟩
  rw [hnf_eq] at hok
  refine ⟨nf, t :: used, hnf, ?_, hok⟩
  intro u hu_mem i hi1 hi2
  rcases List.mem_cons.mp hu_mem with rfl | hu_old
  · intro heq
    have hi_eq := hdisp i (by { omega }) (idx - 1) (by { omega }) (heq.trans ht_eq.symm)
    omega
  · exact hu u hu_old i (by { omega }) hi2
}

lemma tryUnseenCSP_sound (recFn : List ℕ → PairList → PairList → List ℕ → Bool)
    (P minV idx : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hmin1 : 1 ≤ minV)
    (hidx1 : 1 ≤ idx) (hidxP : idx < P) (hidx_le : idx ≤ g idx)
    (hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P)
    (hcyc : ∀ pos < P, g ((pos + P - g ((pos + 1) % P)) % P) = g pos)
    (hdisp : ∀ i1 < P, ∀ i2 < P,
      (i1 + P - g (i1 + 1)) % P = (i2 + P - g (i2 + 1)) % P → i1 = i2)
    (hgt : g (idx - 1 + P - g idx) = g (idx - 1))
    (hno : ∀ j, idx - 1 + P - g idx + 1 ≤ j → j < P → g j ≠ g (idx - 1))
    (forced banned : PairList) (used : List ℕ)
    (hf : ValidForced P g forced) (hb : ValidBanned P g banned)
    (hu : ValidUsed P (idx - 1) g used)
    (hok : tryUnseenCSP recFn P minV idx (idx - 1) (g (idx - 1)) (g idx)
      (revInit idx g) forced banned used = true) :
    ∃ nf nb nu, ValidForced P g nf ∧ ValidBanned P g nb ∧ ValidUsed P idx g nu ∧
      recFn (g idx :: revInit idx g) nf nb nu = true := by {
  have hm := memNatPrim_and_allRangePrim_spec.1
  simp only [tryUnseenCSP, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq] at hok
  set t := idx - 1 + P - g idx
  have hdP := (hbnd idx).2
  have ht_lt : t < P := by { omega }
  have h1_idx : idx - 1 + 1 = idx := by { omega }
  have ht_eq : (idx - 1 + P - g (idx - 1 + 1)) % P = t := by {
    rw [h1_idx]
    exact Nat.mod_eq_of_lt ht_lt
  }
  have hnot_mem : memNatPrim t used = false := Bool.eq_false_iff.mpr (fun hmem =>
    hu t ((hm t used).mp hmem) (idx - 1) (le_refl _) (by { omega }) ht_eq)
  rw [hnot_mem, (isBanned_and_conflict_false P g).2 (t + 1) (g (idx - 1)) forced hf hno] at hok
  dsimp only [cond] at hok
  set nb := PairList.cons (t + 1) (g (idx - 1)) banned
  have hnb : ValidBanned P g nb := ⟨hno, hb⟩
  rcases addForcedOne_sound P minV idx (g idx) g hmin1 hbnd hidxP rfl forced nb hf hnb with
    ⟨nf1, h1, hnf1⟩
  rcases addForcedOne_sound P minV t (g (idx - 1)) g hmin1 hbnd ht_lt hgt nf1 nb hnf1 hnb with
    ⟨nf2, h2, hnf2⟩
  rcases (propRight_and_propLeft_sound P minV t (g (idx - 1)) g hP hmin1 hbnd hcyc ht_lt hgt
    nf2 nb hnf2 hnb).1 with ⟨nf3, h3, hnf3⟩
  rcases (propRight_and_propLeft_sound P minV t (g (idx - 1)) g hP hmin1 hbnd hcyc ht_lt hgt
    nf3 nb hnf3 hnb).2 with ⟨nf4, h4, hnf4⟩
  simp only [h1, h2, h3, h4] at hok
  refine ⟨nf4, nb, t :: used, hnf4, hnb, ?_, hok⟩
  intro u hu_mem i hi1 hi2
  rcases List.mem_cons.mp hu_mem with rfl | hu_old
  · intro heq
    have hi_eq := hdisp i (by { omega }) (idx - 1) (by { omega }) (heq.trans ht_eq.symm)
    omega
  · exact hu u hu_old i (by { omega }) hi2
}

lemma extract_tryUnseen_from_branch (recFn : List ℕ → PairList → PairList → List ℕ → Bool)
    (P minV idx lo : ℕ) (g : ℕ → ℕ) (hlo_le : lo ≤ g idx) (hdP : g idx ≤ P)
    (forced banned : PairList) (used : List ℕ) (hf : ValidForced P g forced)
    (hok : cond (Nat.beq (lookupForcedPrim idx forced) 0)
      (allRangePrim
        (fun d => tryUnseenCSP recFn P minV idx (idx - 1) (g (idx - 1)) d
          (g (idx - 1) :: revInit (idx - 1) g) forced banned used)
        lo (P + 1 - lo))
      (cond (Nat.blt (lookupForcedPrim idx forced) lo) true
        (cond (Nat.blt P (lookupForcedPrim idx forced)) true
          (tryUnseenCSP recFn P minV idx (idx - 1) (g (idx - 1)) (lookupForcedPrim idx forced)
            (g (idx - 1) :: revInit (idx - 1) g) forced banned used))) = true) :
    tryUnseenCSP recFn P minV idx (idx - 1) (g (idx - 1)) (g idx)
      (g (idx - 1) :: revInit (idx - 1) g) forced banned used = true := by {
  cases hfv0 : Nat.beq (lookupForcedPrim idx forced) 0 with
  | true =>
    rw [hfv0] at hok
    dsimp only [cond] at hok
    exact memNatPrim_and_allRangePrim_spec.2 _ lo (P + 1 - lo) (g idx) hlo_le (by { omega }) hok
  | false =>
    rw [hfv0] at hok
    dsimp only [cond] at hok
    have hne0 := nat_blt_beq_helpers.2.2 _ 0 hfv0
    have hfv_eq : lookupForcedPrim idx forced = g idx :=
      (lookupForcedPrim_spec P idx g forced hf hne0).2.symm
    rw [hfv_eq, nat_blt_beq_helpers.1 (g idx) lo hlo_le, nat_blt_beq_helpers.1 P (g idx) hdP] at hok
    exact hok
}

lemma cspCycleSearch_unseen_case (P minV r idx : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hmin1 : 1 ≤ minV)
    (hrem : r + 1 < P) (hidx_def : idx = P - (r + 1)) (hper : ∀ t, g t = g (P + t))
    (hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P)
    (hcyc : ∀ pos < P, g ((pos + P - g ((pos + 1) % P)) % P) = g pos)
    (hdisp : ∀ i1 < P, ∀ i2 < P,
      (i1 + P - g (i1 + 1)) % P = (i2 + P - g (i2 + 1)) % P → i1 = i2)
    (hidx_le : idx ≤ g idx) (hgprev : g (P + (idx - 1) - g idx) = g (P + (idx - 1)))
    (hgno : ∀ j, P + (idx - 1) - g idx < j → j < P + (idx - 1) → g j ≠ g (P + (idx - 1)))
    (forced banned : PairList) (used : List ℕ)
    (hf : ValidForced P g forced) (hb : ValidBanned P g banned)
    (hu : ValidUsed P (idx - 1) g used)
    (hok : (let lo := cond (Nat.ble minV idx) idx minV
      cond (Nat.beq (lookupForcedPrim idx forced) 0)
        (allRangePrim (fun d => tryUnseenCSP (cspCycleSearch P minV r) P minV idx (idx - 1)
          (g (idx - 1)) d (g (idx - 1) :: revInit (idx - 1) g) forced banned used) lo (P + 1 - lo))
        (cond (Nat.blt (lookupForcedPrim idx forced) lo) true
          (cond (Nat.blt P (lookupForcedPrim idx forced)) true
            (tryUnseenCSP (cspCycleSearch P minV r) P minV idx (idx - 1) (g (idx - 1))
              (lookupForcedPrim idx forced) (g (idx - 1) :: revInit (idx - 1) g)
              forced banned used)))) = true) :
    ∃ nf nb nu, ValidForced P g nf ∧ ValidBanned P g nb ∧ ValidUsed P (P - r - 1) g nu ∧
      cspCycleSearch P minV r (revInit (P - r) g) nf nb nu = true := by {
  have hdP := (hbnd idx).2
  have hlo_le : cond (Nat.ble minV idx) idx minV ≤ g idx := by {
    cases Nat.ble minV idx with
    | true => exact hidx_le
    | false => exact (hbnd idx).1
  }
  have hunseen := extract_tryUnseen_from_branch (cspCycleSearch P minV r) P minV idx
    (cond (Nat.ble minV idx) idx minV) g hlo_le hdP forced banned used hf hok
  have hrev : revInit idx g = g (idx - 1) :: revInit (idx - 1) g :=
    (by { omega } : idx = (idx - 1) + 1).symm ▸ rfl
  have hnext : g idx :: revInit idx g = revInit (P - r) g :=
    (by { omega } : P - r = idx + 1).symm ▸ rfl
  rw [← hrev] at hunseen
  have hgt : g (idx - 1 + P - g idx) = g (idx - 1) :=
    (hper (idx - 1)) ▸ (by { omega } : P + (idx - 1) - g idx = idx - 1 + P - g idx) ▸ hgprev
  have hno : ∀ j, idx - 1 + P - g idx + 1 ≤ j → j < P → g j ≠ g (idx - 1) := fun j hj1 hj2 =>
    (hper (idx - 1)).symm ▸ hgno j (by { omega }) (by { omega })
  rcases tryUnseenCSP_sound (cspCycleSearch P minV r) P minV idx g hP hmin1 (by { omega })
      (by { omega }) hidx_le hbnd hcyc hdisp hgt hno forced banned used hf hb hu hunseen with
    ⟨nf, nb, nu, hnf, hnb, hnu, hrec⟩
  rw [hnext] at hrec
  exact ⟨nf, nb, nu, hnf, hnb, fun u hu_in i hi1 hi2 => hnu u hu_in i (by { omega }) hi2, hrec⟩
}

lemma cspCycleSearch_step (P minV r : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hmin1 : 1 ≤ minV)
    (hrem : r + 1 < P) (hper : ∀ t, g t = g (P + t)) (hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P)
    (hcyc : ∀ pos < P, g ((pos + P - g ((pos + 1) % P)) % P) = g pos)
    (hg : ∀ m ≥ P, ∃ d, 1 ≤ d ∧ d ≤ P ∧ g (m + 1) = d ∧ g (m - d) = g m ∧
      ∀ j, m - d < j → j < m → g j ≠ g m)
    (hdisp : ∀ i1 < P, ∀ i2 < P,
      (i1 + P - g (i1 + 1)) % P = (i2 + P - g (i2 + 1)) % P → i1 = i2)
    (forced banned : PairList) (used : List ℕ)
    (hf : ValidForced P g forced) (hb : ValidBanned P g banned)
    (hu : ValidUsed P (P - (r + 1) - 1) g used)
    (hok : cspCycleSearch P minV (r + 1) (revInit (P - (r + 1)) g) forced banned used = true) :
    ∃ nf nb nu, ValidForced P g nf ∧ ValidBanned P g nb ∧ ValidUsed P (P - r - 1) g nu ∧
      cspCycleSearch P minV r (revInit (P - r) g) nf nb nu = true := by {
  let idx := P - (r + 1)
  have hrev : revInit (P - (r + 1)) g = g (idx - 1) :: revInit (idx - 1) g :=
    (by { omega } : P - (r + 1) = (idx - 1) + 1).symm ▸ rfl
  rw [hrev] at hok
  simp only [cspCycleSearch, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq] at hok
  rcases hg (P + (idx - 1)) (by { omega }) with ⟨d, hd1, hdP, hgd, hgprev, hgno⟩
  have hgd_idx : g idx = d := by {
    have ha : P + (idx - 1) + 1 = P + idx := by { omega }
    rw [ha, ← hper idx] at hgd
    exact hgd
  }
  have hstep := noCycleSearch_step_findDist P idx d g (by { omega }) hper hd1 hdP hgprev hgno
  have hfspec := findDistPrim_spec (g (idx - 1)) 1 (revInit (idx - 1) g) (le_refl 1)
  by_cases hd_le : d ≤ idx - 1
  · have hdf : findDistPrim (g (idx - 1)) 1 (revInit (idx - 1) g) = g idx := by {
      have hs := hfspec.2 d (hstep.1 hd_le)
      omega
    }
    rw [hdf, nat_blt_beq_helpers.2.1 (g idx) 0 (by { omega }), ← hrev] at hok
    dsimp only [cond] at hok
    rcases trySeenCSP_sound (cspCycleSearch P minV r) P minV idx g hmin1 (by { omega })
        (by { omega }) hbnd hdisp forced banned used hf hb
        (fun u hu_in i hi1 hi2 => hu u hu_in i (by { omega }) hi2) hok with
      ⟨nf, nu, hnf, hnu, hrec⟩
    have hnext : g idx :: revInit (P - (r + 1)) g = revInit (P - r) g :=
      (by { omega } : P - r = (P - (r + 1)) + 1).symm ▸ rfl
    rw [hnext] at hrec
    exact ⟨nf, banned, nu, hnf, hb,
      fun u hu_in i hi1 hi2 => hnu u hu_in i (by { omega }) hi2, hrec⟩
  · have hnone := hstep.2 hd_le
    rw [hfspec.1 hnone.2, Nat.beq_refl 0] at hok
    dsimp only [cond] at hok
    exact cspCycleSearch_unseen_case P minV r idx g hP hmin1 hrem rfl hper hbnd hcyc hdisp
      (hgd_idx ▸ hnone.1) (hgd_idx ▸ hgprev) (hgd_idx ▸ hgno) forced banned used hf hb
      (fun u hu_in i hi1 hi2 => hu u hu_in i (by { omega }) hi2) hok
}

lemma cspCycleSearch_sound (P minV rem : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hmin1 : 1 ≤ minV)
    (hrem : rem < P) (hper : ∀ t, g t = g (P + t)) (hmin : ∀ t, minV ≤ g t)
    (hg : ∀ m ≥ P, ∃ d, 1 ≤ d ∧ d ≤ P ∧ g (m + 1) = d ∧ g (m - d) = g m ∧
      ∀ j, m - d < j → j < m → g j ≠ g m)
    (hdisp : ∀ i1 < P, ∀ i2 < P,
      (i1 + P - g (i1 + 1)) % P = (i2 + P - g (i2 + 1)) % P → i1 = i2)
    (h_nonconst : ∃ i < P, g i ≠ 1)
    (forced banned : PairList) (used : List ℕ)
    (hf : ValidForced P g forced) (hb : ValidBanned P g banned)
    (hu : ValidUsed P (P - rem - 1) g used)
    (hok : cspCycleSearch P minV rem (revInit (P - rem) g) forced banned used = true) :
    False := by {
  have hcyc_all := periodic_cyclic_neighbor_eq P g hP hper hg
  have hbnd : ∀ t, minV ≤ g t ∧ g t ≤ P := fun t => ⟨hmin t, (hcyc_all.1 t).2⟩
  induction rem generalizing forced banned used with
  | zero =>
    simp only [Nat.sub_zero, cspCycleSearch] at hok
    exact noCycleSearch_base_contra P g hP hper hg h_nonconst hok
  | succ r ih =>
    rcases cspCycleSearch_step P minV r g hP hmin1 hrem hper hbnd hcyc_all.2 hg hdisp
      forced banned used hf hb hu hok with ⟨nf, nb, nu, hnf, hnb, hnu, hrec⟩
    exact ih (by { omega }) nf nb nu hnf hnb hnu hrec
}

/-- **Sharp Half-Period Minimum Bound**: in any non-constant `P`-periodic tail (`2 ≤ |S|`) of
`IsVanEckFrom`, the minimum cycle element satisfies `2 * S.min' ≤ P` (`S.min' ≤ P / 2`). -/
theorem isVanEckFrom_periodic_two_mul_min_le_period (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 1 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hS : ((Finset.range P).image (fun i => f (k + i))).Nonempty)
    (hcard2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card) :
    2 * ((Finset.range P).image (fun i => f (k + i))).min' hS ≤ P ∧
      ((Finset.range P).image (fun i => f (k + i))).min' hS ≤ P / 2 := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P h_rec hk hP h_per hS hcard2
  change S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P at hsw
  have hsub : S ⊆ Finset.Icc (S.min' hS) P := fun v hv => by {
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S _ hv,
      (isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per i).2⟩
  }
  have hcard_le : S.card ≤ P + 1 - S.min' hS := by {
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    exact hc
  }
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨im, _, him_eq⟩
  have hmin_le_P : S.min' hS ≤ P :=
    him_eq ▸ (isVanEckFrom_periodic_pos_and_le f M_0 k P h_rec hk hP h_per im).2
  change 2 * S.min' hS ≤ P ∧ S.min' hS ≤ P / 2
  omega
}

lemma shifted_periodic_disp_inj (f : ℕ → ℕ) (M_0 k P i_min : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ i1 < P, ∀ i2 < P,
      (i1 + P - f (k + i_min + (i1 + 1))) % P = (i2 + P - f (k + i_min + (i2 + 1))) % P →
        i1 = i2 := by {
  intro i1 hi1 i2 hi2 hmod
  have hbij := isVanEckFrom_local_period_disp_bijective f M_0 (k + i_min) (k + i_min + P) P
    h_rec (by { omega }) (by { omega }) (by { omega }) (fun j _ => by {
      have hp := h_per (i_min + j)
      have ha1 : k + (i_min + j) = k + i_min + j := by { omega }
      have ha2 : k + P + (i_min + j) = k + i_min + P + j := by { omega }
      rw [ha1, ha2] at hp
      exact hp
    })
  have hsub : k + i_min + P - (k + i_min) = P := by { omega }
  have hp1 : f (k + i_min + P + i1 + 1) = f (k + i_min + (i1 + 1)) := by {
    have hp := h_per (i_min + (i1 + 1))
    have ha1 : k + (i_min + (i1 + 1)) = k + i_min + (i1 + 1) := by { omega }
    have ha2 : k + P + (i_min + (i1 + 1)) = k + i_min + P + i1 + 1 := by { omega }
    rw [ha1, ha2] at hp
    exact hp.symm
  }
  have hp2 : f (k + i_min + P + i2 + 1) = f (k + i_min + (i2 + 1)) := by {
    have hp := h_per (i_min + (i2 + 1))
    have ha1 : k + (i_min + (i2 + 1)) = k + i_min + (i2 + 1) := by { omega }
    have ha2 : k + P + (i_min + (i2 + 1)) = k + i_min + P + i2 + 1 := by { omega }
    rw [ha1, ha2] at hp
    exact hp.symm
  }
  have hinj := hbij.1 (a₁ := ⟨i1, by { omega }⟩) (a₂ := ⟨i2, by { omega }⟩) (by {
    apply Fin.ext
    dsimp only
    rw [hsub, hp1, hp2]
    exact hmod
  })
  exact congrArg Fin.val hinj
}

lemma init_validUsed_last (P minV : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hmin_half : minV ≤ P / 2)
    (hg_per : ∀ t, g t = g (P + t)) (hg0 : g 0 = minV)
    (hdisp : ∀ i1 < P, ∀ i2 < P,
      (i1 + P - g (i1 + 1)) % P = (i2 + P - g (i2 + 1)) % P → i1 = i2) :
    ValidUsed P (P - (P - 1) - 1) g [P - 1 - minV] := by {
  intro u hu_mem i _ hi_lt heq
  rw [List.mem_singleton.mp hu_mem] at heq
  have hgP : g ((P - 1) + 1) = minV := by {
    have ha : (P - 1) + 1 = P + 0 := by { omega }
    rw [ha, ← hg_per 0]
    exact hg0
  }
  have hlast : ((P - 1) + P - g ((P - 1) + 1)) % P = P - 1 - minV := by {
    rw [hgP]
    have ha : P - 1 + P - minV = (P - 1 - minV) + P := by { omega }
    rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by { omega })]
  }
  have hi_eq := hdisp i (by { omega }) (P - 1) (by { omega }) (heq.trans hlast.symm)
  omega
}

/-- **Soundness of `checkCycleCSP P`**: if `checkCycleCSP P = true` (`P ≥ 4`), then every
`P`-periodic tail of `IsVanEckFrom f M_0` (`M_0 ≤ k`) is identically `1`. -/
theorem isVanEckFrom_periodic_const_one_of_csp_cert (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP : 4 ≤ P)
    (h_per : ∀ t, f (k + t) = f (k + P + t))
    (hcert : checkCycleCSP P = true) :
    ∀ t, f (k + t) = 1 := by {
  let S := (Finset.range P).image (fun i => f (k + i))
  by_cases hcard : S.card ≤ 1
  · exact isVanEckFrom_periodic_card_le_one_is_const_one f M_0 k P h_rec hk (by { omega })
      h_per hcard
  · exfalso
    have hS : S.Nonempty := ⟨f (k + 0), Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (by { omega }))⟩
    have h2 : 2 ≤ ((Finset.range P).image (fun i => f (k + i))).card := by {
      change 2 ≤ S.card
      omega
    }
    have hsw := isVanEckFrom_periodic_min_lt_card_lt_max f M_0 k P h_rec hk (by { omega })
      h_per hS h2
    change S.min' hS < S.card ∧ S.card < S.max' hS ∧ S.card < P at hsw
    have hmh := (isVanEckFrom_periodic_two_mul_min_le_period f M_0 k P h_rec hk (by { omega })
      h_per hS h2).2
    change S.min' hS ≤ P / 2 at hmh
    rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨i_min, hi_min_mem, hi_min_eq⟩
    rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨imax, himax_mem, himax_eq⟩
    let g : ℕ → ℕ := fun t => f (k + i_min + t)
    have hg_per : ∀ t, g t = g (P + t) := fun t => by {
      change f (k + i_min + t) = f (k + i_min + (P + t))
      have ha1 : k + (i_min + t) = k + i_min + t := by { omega }
      have ha2 : k + P + (i_min + t) = k + i_min + (P + t) := by { omega }
      exact ha1 ▸ ha2 ▸ h_per (i_min + t)
    }
    have hmin1 : 1 ≤ S.min' hS := hi_min_eq ▸ (isVanEckFrom_periodic_pos_and_le f M_0 k P
      h_rec hk (by { omega }) h_per i_min).1
    have hdisp := shifted_periodic_disp_inj f M_0 k P i_min h_rec hk h_per
    have hall := memNatPrim_and_allRangePrim_spec.2 _ 1 (P / 2) (S.min' hS) hmin1
      (by { omega }) hcert
    simp only [forceNatPrim_eq, Nat.sub_eq] at hall
    have hrev1 : revInit (P - (P - 1)) g = [S.min' hS] :=
      (by { omega } : P - (P - 1) = 1).symm ▸ congrArg (· :: []) hi_min_eq
    rw [← hrev1] at hall
    exact cspCycleSearch_sound P (S.min' hS) (P - 1) g hP hmin1 (by { omega }) hg_per
      (shifted_periodic_min_bound f k P i_min (by { omega }) h_per hS)
      (shifted_periodic_step_spec f M_0 k P i_min h_rec hk (by { omega }) h_per) hdisp
      (shifted_periodic_exists_ne_one f k P i_min imax (by { omega }) h_per
        (Finset.mem_range.mp hi_min_mem) (Finset.mem_range.mp himax_mem) (by { omega }))
      (.cons 0 (S.min' hS) .nil) .nil [P - 1 - S.min' hS]
      ⟨⟨by { omega }, hmin1, hi_min_eq⟩, trivial⟩ trivial
      (init_validUsed_last P (S.min' hS) g hP hmh hg_per hi_min_eq hdisp) hall
}

/-- Kernel-verified cyclic CSP certificates for periods `4 ≤ P ≤ 11`. -/
lemma checkCycleCSP_four_to_eleven :
    checkCycleCSP 4 = true ∧ checkCycleCSP 5 = true ∧ checkCycleCSP 6 = true ∧
      checkCycleCSP 7 = true ∧ checkCycleCSP 8 = true ∧ checkCycleCSP 9 = true ∧
      checkCycleCSP 10 = true ∧ checkCycleCSP 11 = true := by {
  decide +kernel
}

/-- Kernel-verified cyclic CSP certificate for period `P = 12`. -/
lemma checkCycleCSP_twelve : checkCycleCSP 12 = true := by {
  decide +kernel
}

/-- **Certified Periodic-Tail Rigidity for `1 ≤ P ≤ 12` (`[D3]` Through Period `12`)**:
Every `P`-periodic tail (`1 ≤ P ≤ 12`, `M_0 ≤ k`) of `IsVanEckFrom f M_0` is identically `1`. -/
theorem isVanEckFrom_periodic_le_twelve_is_const_one (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP12 : P ≤ 12)
    (h_per : ∀ t, f (k + t) = f (k + P + t)) :
    ∀ t, f (k + t) = 1 := by {
  by_cases hle7 : P ≤ 7
  · exact isVanEckFrom_periodic_le_seven_is_const_one f M_0 k P h_rec hk hP1 hle7 h_per
  · have hc := checkCycleCSP_four_to_eleven
    have hc12 := checkCycleCSP_twelve
    interval_cases P
    · exact isVanEckFrom_periodic_const_one_of_csp_cert f M_0 k 8 h_rec hk (by { decide })
        h_per hc.2.2.2.2.1
    · exact isVanEckFrom_periodic_const_one_of_csp_cert f M_0 k 9 h_rec hk (by { decide })
        h_per hc.2.2.2.2.2.1
    · exact isVanEckFrom_periodic_const_one_of_csp_cert f M_0 k 10 h_rec hk (by { decide })
        h_per hc.2.2.2.2.2.2.1
    · exact isVanEckFrom_periodic_const_one_of_csp_cert f M_0 k 11 h_rec hk (by { decide })
        h_per hc.2.2.2.2.2.2.2
    · exact isVanEckFrom_periodic_const_one_of_csp_cert f M_0 k 12 h_rec hk (by { decide })
        h_per hc12
}

/-- **No Periodic Tail of Period `1 ≤ P ≤ 12` Under `(1, 1)`-Freeness (`IsVanEckFrom`)**:
No `(1, 1)`-free `IsVanEckFrom f M_0` sequence (`M_0 ≤ k`) can enter a `P`-periodic tail for
`1 ≤ P ≤ 12` — proved purely from post-cut `[D3]` rigidity without requiring any post-cut zero. -/
theorem isVanEckFrom_no_periodic_le_twelve_of_no_consec_ones (f : ℕ → ℕ) (M_0 k P : ℕ)
    (h_rec : IsVanEckFrom f M_0) (hk : M_0 ≤ k) (hP1 : 1 ≤ P) (hP12 : P ≤ 12)
    (h_no11 : ¬ (f k = 1 ∧ f (k + 1) = 1)) :
    ¬ (∀ t, f (k + t) = f (k + P + t)) := by {
  intro h_per
  have hconst := isVanEckFrom_periodic_le_twelve_is_const_one f M_0 k P h_rec hk hP1 hP12 h_per
  have h0 : f k = 1 := (Nat.add_zero k) ▸ hconst 0
  exact h_no11 ⟨h0, hconst 1⟩
}

/-- **Certified Non-Periodicity of `vanEckNthTerm` for `1 ≤ P ≤ 12` via `[D3]` Rigidity**:
`vanEckNthTerm` is never eventually periodic of any period `1 ≤ P ≤ 12`. -/
theorem vanEck_not_eventually_periodic_le_twelve (P k : ℕ) (hP1 : 1 ≤ P) (hP12 : P ≤ 12) :
    ¬ (∀ t, vanEckNthTerm (k + t) = vanEckNthTerm (k + P + t)) := by {
  exact isVanEckFrom_no_periodic_le_twelve_of_no_consec_ones vanEckNthTerm 0 k P
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le k) hP1 hP12 (vanEck_no_consecutive_ones k)
}

end R10Sub01
