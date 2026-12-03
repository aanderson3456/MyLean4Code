import Roads.Road07_ParityCascadeAndEvens
import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 07.01 — Pruned `VanEckTrie` Odd-DFS & Extended `OnlyOddsAndZeros` Cuts (`z_0 ≤ 15`)

Designs a pre-cut-pruned computable `VanEckTrie` verifier (`oddTrieDFS`, `refuteOddPreCut`),
proves soundness against `IsVanEckFrom` and `OnlyOddsAndZerosFrom`, and kernel-certifies universal
zero-cut refutations through `z_0 = 13, 14, 15` (`3 ≤ z_0 ≤ 15` unified) in `< 5s`.
-/

namespace R07Sub01

/-- Computable `VanEckTrie` odd-branching DFS verifier for positive-even gap forcing. -/
def oddTrieDFS (d : ℕ) : ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, cur, t, free =>
    forceNat (m + 1) (fun m1 =>
      match trieGet d t cur with
      | some q =>
        forceNat (m - q) (fun nxt =>
          if Nat.beq (nxt % 2) 0 then true
          else oddTrieDFS d fuel m1 nxt (trieSet d t cur m) free)
      | none =>
        let t' := trieSet d t cur m
        oddTrieDFS d fuel m1 0 t' free &&
          allFreeOdd (fun p =>
            forceNat (m - p) (fun nxt =>
              oddTrieDFS d fuel m1 nxt t' (removeFirst p free))) m free)

/-- Consistency guard checking `f idx = u` against known bindings and forbidden intervals. -/
def okVal (idx u : ℕ) (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) : Bool :=
  (match lookupHead idx known with | none => true | some kv => Nat.beq kv u) &&
    noBet.all (fun x => !(Nat.ble x.1 idx && Nat.ble (idx + 1) x.2.1 && Nat.beq u x.2.2))

/-- Checks that no known binding in `[lo, hi)` carries value `u`. -/
def okNoBet (lo hi u : ℕ) (known : List (ℕ × ℕ)) : Bool :=
  known.all (fun x => !(Nat.ble lo x.1 && Nat.ble (x.1 + 1) hi && Nat.beq x.2 u))

/-- Seeds known nonzero values from `[k, k + cnt)` chronologically into `VanEckTrie`. -/
def seedKnown (d : ℕ) (known : List (ℕ × ℕ)) (k : ℕ) : ℕ → VanEckTrie → VanEckTrie
  | 0, t => t
  | cnt + 1, t =>
    let tPrev := seedKnown d known k cnt t
    match lookupHead (k + cnt) known with
    | some val => if Nat.beq val 0 then tPrev else trieSet d tPrev val (k + cnt)
    | none => tPrev

/-- Single backward pre-cut consistency step at index `m` (`f (m + 1) = v`, `f m = u`). -/
def checkUnwindStep (recStep : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool)
    (m v u : ℕ) (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ) : Bool :=
  if !okVal m u known noBet then true
  else if Nat.beq v 0 then
    if Nat.beq u 0 || !okNoBet 0 m u known then true
    else recStep m u ((m, u) :: known) ((0, m, u) :: noBet) usedP
  else if !Nat.ble v m then true
  else
    forceNat (m - v) (fun p =>
      let minP := if Nat.beq u 0 then 1 else 2
      if usedP.any (Nat.beq p) || !Nat.ble minP p || !okVal p u known noBet ||
          !okNoBet (p + 1) m u known then true
      else recStep m u ((m, u) :: (p, u) :: known) ((p + 1, m, u) :: noBet) (p :: usedP))

/-- Recursive pre-cut backward unwinder pruning dead branches and `(V, 0, V) → 2` MUCs. -/
def unwindPreCut (d z0 fuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | 0, k, _, zPrev, known, _, usedP =>
    forceNat (z0 - zPrev) (fun g0 =>
      if match lookupHead (z0 - 1) known with | some vz1 => Nat.beq vz1 g0 | none => false then true
      else
        let t0 := seedKnown d known k (z0 - k) (trieSet d .empty 0 z0)
        let free := (List.range k).filter (fun p =>
          Nat.ble 2 p && !(match lookupHead p known with | some 0 => true | _ => false) &&
            !usedP.any (Nat.beq p))
        forceNat (z0 + 1) (fun m0 => oddTrieDFS d fuel m0 g0 t0 free))
  | steps + 1, k, v, zPrev, known, noBet, usedP =>
    forceNat (k - 1) (fun m =>
      let recFn := fun m' u' kn' nb' up' => unwindPreCut d z0 fuel steps m' u' zPrev kn' nb' up'
      match lookupHead m known with
      | some kv => checkUnwindStep recFn m v kv known noBet usedP
      | none =>
        checkUnwindStep recFn m v 0 known noBet usedP &&
          (List.range (m / 2)).all (fun j =>
            forceNat (2 * j + 1) (fun u => checkUnwindStep recFn m v u known noBet usedP)))

/-- Universal `OnlyOddsAndZeros` pre-cut certificate checker at zero `z0`. -/
def refuteOddPreCut (d steps z0 fuel : ℕ) : Bool :=
  (List.range z0).all (fun zPrev =>
    if Nat.ble 1 zPrev && Nat.beq ((z0 - zPrev) % 2) 1 then
      unwindPreCut d z0 fuel steps z0 0 zPrev
        [(z0, 0), (zPrev, 0), (1, 0), (0, 0)] [(zPrev + 1, z0, 0)] []
    else true)

/-- Compact abstraction invariant for `oddTrieDFS` at trie bit-depth `d`. -/
structure ValidOddTrie (f : ℕ → ℕ) (d z_0 m cur : ℕ) (t : VanEckTrie) (free : List ℕ) : Prop where
  hm : z_0 < m
  hcur : f m = cur
  hclt : cur < m
  h0 : ∃ qz, trieGet d t 0 = some qz
  hsome : ∀ v < 2 ^ d, ∀ q, trieGet d t v = some q → q < m ∧ lastOccBeforeFn f m v = some q
  hmiss : ∀ v < 2 ^ d, v ≠ 0 → trieGet d t v = none → ∀ p, lastOccBeforeFn f m v = some p → p ∈ free

lemma validOddTrie_step (f : ℕ → ℕ) (d z_0 m cur nxt : ℕ) (t : VanEckTrie) (free free' : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hs : ValidOddTrie f d z_0 m cur t free)
    (hnxt : f (m + 1) = nxt)
    (hfr' : ∀ v < 2 ^ d, v ≠ 0 → v ≠ cur → trieGet d t v = none →
      ∀ p, lastOccBeforeFn f m v = some p → p ∈ free') :
    ValidOddTrie f d z_0 (m + 1) nxt (trieSet d t cur m) free' := by {
  have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hclt hm_lt
  have h0_lt : 0 < 2 ^ d := by { omega }
  have hnxt_le := isVanEckFrom_succ_le f z_0 m h_rec (Nat.le_of_lt hs.hm)
  refine ⟨Nat.lt_succ_of_lt hs.hm, hnxt, by { omega }, ?_, ?_, ?_⟩
  · rw [trieGet_trieSet d t cur m 0 hc_lt h0_lt]
    split_ifs
    · exact ⟨m, rfl⟩
    · exact hs.h0
  · intro v hv q hget
    rw [trieGet_trieSet d t cur m v hc_lt hv] at hget
    split_ifs at hget with hvc
    · injection hget with hqm
      have hfm : f m = v := hs.hcur.trans hvc.symm
      exact ⟨hqm ▸ Nat.lt_succ_self m, hqm ▸ by { simp [lastOccBeforeFn, hfm] }⟩
    · have hprev := hs.hsome v hv q hget
      have hfm : f m ≠ v := fun heq => hvc (heq.symm.trans hs.hcur)
      exact ⟨Nat.lt_succ_of_lt hprev.1, by { simp [lastOccBeforeFn, if_neg hfm, hprev.2] }⟩
  · intro v hv hv0 hget p hp
    rw [trieGet_trieSet d t cur m v hc_lt hv] at hget
    split_ifs at hget with hvc
    have hfm : f m ≠ v := fun heq => hvc (heq.symm.trans hs.hcur)
    simp only [lastOccBeforeFn, if_neg hfm] at hp
    exact hfr' v hv hv0 hvc hget p hp
}

lemma oddTrieDFS_miss (f : ℕ → ℕ) (d z_0 fl m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d)
    (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' cur' t' free', m' + fl ≤ 2 ^ d → oddTrieDFS d fl m' cur' t' free' = true →
      ValidOddTrie f d z_0 m' cur' t' free' → ∃ r, m' < r ∧ r ≤ m' + fl ∧ 0 < f r ∧ f r % 2 = 0)
    (hs : ValidOddTrie f d z_0 m cur t free) (hgt : trieGet d t cur = none)
    (h0 : oddTrieDFS d fl (m + 1) 0 (trieSet d t cur m) free = true)
    (hfr_all : allFreeOdd
      (fun p => oddTrieDFS d fl (m + 1) (m - p) (trieSet d t cur m) (removeFirst p free))
      m free = true) :
    ∃ r, m < r ∧ r ≤ m + (fl + 1) ∧ 0 < f r ∧ f r % 2 = 0 := by {
  have hcnz : cur ≠ 0 := fun hc0 => by {
    rcases hs.h0 with ⟨_, hqz⟩
    rw [← hc0, hgt] at hqz
    nomatch hqz
  }
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  rw [hs.hcur] at hr
  cases ho : lastOccBeforeFn f m cur with
  | none =>
    rw [ho] at hr
    rcases ih (m + 1) 0 _ free (by { omega }) h0 (validOddTrie_step f d z_0 m cur 0 t free free
      h_rec hm_lt hs hr (fun v hv hv0 _ hg p hp => hs.hmiss v hv hv0 hg p hp))
      with ⟨r, hr1, hr2, hrp, hre⟩
    exact ⟨r, by { omega }, by { omega }, hrp, hre⟩
  | some p =>
    rw [ho] at hr
    change f (m + 1) = m - p at hr
    have hp_sp := lastOccBeforeFn_eq_some_spec f m cur p ho
    by_cases hev : (m - p) % 2 = 0
    · have hplt := hp_sp.1
      exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, by { omega }, hr.symm ▸ hev⟩
    · have href := allFreeOdd_spec _ m free hfr_all p (hs.hmiss cur hc_lt hcnz hgt p ho)
        (by { omega })
      rcases ih (m + 1) (m - p) _ (removeFirst p free) (by { omega }) href
        (validOddTrie_step f d z_0 m cur (m - p) t free (removeFirst p free) h_rec hm_lt hs hr
          (fun v hv hv0 hvc hg p' hp' => mem_removeFirst_of_ne p p' free
            (hs.hmiss v hv hv0 hg p' hp') (fun heq => hvc ((lastOccBeforeFn_eq_some_spec f m v
              p' hp').2.1.symm.trans (heq ▸ hp_sp.2.1))))) with ⟨r, hr1, hr2, hrp, hre⟩
      exact ⟨r, by { omega }, by { omega }, hrp, hre⟩
}

/-- Soundness of `oddTrieDFS`: any valid state with `oddTrieDFS = true` emits a positive even
term within `fuel` steps. -/
theorem oddTrieDFS_sound (f : ℕ → ℕ) (d z_0 : ℕ) (h_rec : IsVanEckFrom f z_0) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie) (free : List ℕ), m + fuel ≤ 2 ^ d →
      oddTrieDFS d fuel m cur t free = true → ValidOddTrie f d z_0 m cur t free →
      ∃ r, m < r ∧ r ≤ m + fuel ∧ 0 < f r ∧ f r % 2 = 0 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ h
    simp [oddTrieDFS] at h
  | succ fl ih =>
    intro m cur t free h_bnd h hs
    have hm_lt : m < 2 ^ d := by { omega }
    have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hclt hm_lt
    simp only [oddTrieDFS, forceNat_eq] at h
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hgt] at h
      dsimp only at h
      have hq := hs.hsome cur hc_lt q hgt
      have hr := h_rec m (Nat.le_of_lt hs.hm)
      rw [hs.hcur, hq.2] at hr
      change f (m + 1) = m - q at hr
      cases hb : Nat.beq ((m - q) % 2) 0 with
      | true =>
        have hq_lt := hq.1
        exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, by { omega }, hr.symm ▸ Nat.beq_eq.mp hb⟩
      | false =>
        rw [hb, if_neg (by { decide })] at h
        rcases ih (m + 1) (m - q) _ free (by { omega }) h (validOddTrie_step f d z_0 m cur (m - q)
          t free free h_rec hm_lt hs hr (fun v hv hv0 _ hg p hp => hs.hmiss v hv hv0 hg p hp))
          with ⟨r, hr1, hr2, hrp, hre⟩
        exact ⟨r, by { omega }, by { omega }, hrp, hre⟩
    | none =>
      rw [hgt, Bool.and_eq_true] at h
      exact oddTrieDFS_miss f d z_0 fl m cur t free h_rec hm_lt hc_lt h_bnd ih hs hgt h.1 h.2
}

/-- Pre-cut unwinding invariant at index `k` (`M_0 < k ≤ z_0`). -/
structure ValidPreCut (f : ℕ → ℕ) (z_0 k v zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ) : Prop where
  hk_le : k ≤ z_0
  hfk : f k = v
  hzp : 1 ≤ zPrev ∧ zPrev < z_0 ∧ lastOccBeforeFn f z_0 0 = some zPrev
  hkn : ∀ x ∈ known, f x.1 = x.2
  htail : ∀ j, k ≤ j → j < z_0 → lookupHead j known = some (f j)
  hnb : ∀ x ∈ noBet, ∀ j, x.1 ≤ j → j < x.2.1 → f j ≠ x.2.2
  hup : ∀ p ∈ usedP, ∃ j, k ≤ j ∧ j < z_0 ∧ lastOccBeforeFn f j (f j) = some p

lemma lookupHead_and_guards {f : ℕ → ℕ} {known : List (ℕ × ℕ)} {noBet : List (ℕ × ℕ × ℕ)}
    (hkn : ∀ x ∈ known, f x.1 = x.2)
    (hnb : ∀ x ∈ noBet, ∀ j, x.1 ≤ j → j < x.2.1 → f j ≠ x.2.2) :
    (∀ i val, lookupHead i known = some val → f i = val) ∧
      (∀ idx, okVal idx (f idx) known noBet = true) ∧
      (∀ lo hi u, (∀ j, lo ≤ j → j < hi → f j ≠ u) → okNoBet lo hi u known = true) := by {
  have hlk_eq : ∀ i val, lookupHead i known = some val → f i = val := by {
    intro i val hlk
    induction known with
    | nil => nomatch hlk
    | cons hd tl ih =>
      rw [lookupHead_cons] at hlk
      split_ifs at hlk with hiw
      · injection hlk with hqv
        exact hiw ▸ hqv ▸ hkn hd (List.mem_cons.mpr (Or.inl rfl))
      · exact ih (fun x hx => hkn x (List.mem_cons.mpr (Or.inr hx))) hlk
  }
  refine ⟨hlk_eq, fun idx => ?_, fun lo hi u hno => List.all_eq_true.mpr (fun x hx => ?_)⟩
  · unfold okVal
    rw [Bool.and_eq_true]
    refine ⟨?_, List.all_eq_true.mpr (fun x hx => ?_)⟩
    · cases hlk : lookupHead idx known with
      | none => rfl
      | some kv => exact Nat.beq_eq.mpr (hlk_eq idx kv hlk).symm
    · cases hc : (Nat.ble x.1 idx && Nat.ble (idx + 1) x.2.1 && Nat.beq (f idx) x.2.2) with
      | false => rfl
      | true =>
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        exact False.elim (hnb x hx idx (Nat.ble_eq.mp hc.1.1) (Nat.ble_eq.mp hc.1.2)
          (Nat.beq_eq.mp hc.2))
  · cases hc : (Nat.ble lo x.1 && Nat.ble (x.1 + 1) hi && Nat.beq x.2 u) with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      exact False.elim (hno x.1 (Nat.ble_eq.mp hc.1.1) (Nat.ble_eq.mp hc.1.2)
        ((hkn x hx).trans (Nat.beq_eq.mp hc.2)))
}

lemma seedKnown_spec (f : ℕ → ℕ) (d k : ℕ) (known : List (ℕ × ℕ)) (t : VanEckTrie) (cnt : ℕ)
    (htail : ∀ j, k ≤ j → j < k + cnt → lookupHead j known = some (f j) ∧ f j < 2 ^ d) :
    trieGet d (seedKnown d known k cnt t) 0 = trieGet d t 0 ∧
      ∀ w < 2 ^ d, w ≠ 0 →
        (∃ q < k + cnt, trieGet d (seedKnown d known k cnt t) w = some q ∧
          lastOccBeforeFn f (k + cnt) w = some q) ∨
        (trieGet d (seedKnown d known k cnt t) w = trieGet d t w ∧
          ∀ j, k ≤ j → j < k + cnt → f j ≠ w) := by {
  induction cnt with
  | zero => exact ⟨rfl, fun _ _ _ => Or.inr ⟨rfl, fun _ hj1 hj2 => by { omega }⟩⟩
  | succ c ih =>
    have hprev := ih (fun j hj1 hj2 => htail j hj1 (by { omega }))
    have htop := htail (k + c) (by { omega }) (by { omega })
    have h0_lt : 0 < 2 ^ d := by { omega }
    refine ⟨?_, fun w hw hwnz => ?_⟩
    · simp only [seedKnown, htop.1]
      split_ifs with hb0
      · exact hprev.1
      · have hfnz : f (k + c) ≠ 0 := fun h0 => hb0 (Nat.beq_eq.mpr h0)
        rw [trieGet_trieSet d _ (f (k + c)) (k + c) 0 htop.2 h0_lt, if_neg hfnz.symm]
        exact hprev.1
    · simp only [seedKnown, htop.1]
      by_cases hfw : f (k + c) = w
      · left
        rw [nat_beq_false_of_ne _ 0 (hfw.trans_ne hwnz), if_neg (by { decide }),
          trieGet_trieSet d _ (f (k + c)) (k + c) w htop.2 hw, if_pos hfw.symm]
        exact ⟨k + c, by { omega }, rfl, by { simp [lastOccBeforeFn, hfw] }⟩
      · have hge : trieGet d (if Nat.beq (f (k + c)) 0 = true then seedKnown d known k c t
            else trieSet d (seedKnown d known k c t) (f (k + c)) (k + c)) w =
            trieGet d (seedKnown d known k c t) w := by {
          split_ifs
          · rfl
          · rw [trieGet_trieSet d _ (f (k + c)) (k + c) w htop.2 hw, if_neg (Ne.symm hfw)]
        }
        rw [hge]
        rcases hprev.2 w hw hwnz with ⟨q, hq2, hgt, hocc⟩ | ⟨hgt, hno⟩
        · exact Or.inl ⟨q, by { omega }, hgt, by { simp [lastOccBeforeFn, if_neg hfw, hocc] }⟩
        · exact Or.inr ⟨hgt, fun j hj1 hj2 =>
            if hje : j = k + c then hje ▸ hfw else hno j hj1 (by { omega })⟩
}

lemma preCut_miss_mem_free (f : ℕ → ℕ) (z_0 k v zPrev w p : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (up : List ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (hw0 : w ≠ 0)
    (hv : ValidPreCut f z_0 k v zPrev known noBet up)
    (hno_k : ∀ j, k ≤ j → j < z_0 → f j ≠ w) (hp_occ : lastOccBeforeFn f (z_0 + 1) w = some p) :
    p ∈ (List.range k).filter (fun q => Nat.ble 2 q &&
      !(match lookupHead q known with | some 0 => true | _ => false) && !up.any (Nat.beq q)) := by {
  simp only [lastOccBeforeFn, if_neg (hfz0.trans_ne (Ne.symm hw0))] at hp_occ
  have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 w p hp_occ
  have hp_lt_k : p < k := by_contra fun hge => hno_k p (by { omega }) hp_sp.1 hp_sp.2.1
  have hp2 : 2 ≤ p := by_contra fun hlt => if hp0 : p = 0
    then hw0 (hp_sp.2.1.symm.trans (hp0 ▸ hf0))
    else hw0 (hp_sp.2.1.symm.trans ((by { omega } : p = 1) ▸ hf1))
  have hlk_eq := (lookupHead_and_guards hv.hkn hv.hnb).1
  have hnot0 : (match lookupHead p known with | some 0 => true | _ => false) = false := by {
    cases hlk : lookupHead p known with
    | none => rfl
    | some kv =>
      cases kv with
      | zero => exact False.elim (hw0 (hp_sp.2.1.symm.trans (hlk_eq p 0 hlk)))
      | succ _ => rfl
  }
  have hnot_up : up.any (Nat.beq p) = false := by {
    cases ha : up.any (Nat.beq p) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp ha with ⟨p', hp'm, hp'eq⟩
      rcases hv.hup p' hp'm with ⟨j, _, hjz, hjp⟩
      have hjp_sp := lastOccBeforeFn_eq_some_spec f j (f j) p (Nat.beq_eq.mp hp'eq ▸ hjp)
      exact False.elim (hp_sp.2.2 j hjp_sp.1 hjz (hjp_sp.2.1.symm.trans hp_sp.2.1))
  }
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hp_lt_k, ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, hnot0, hnot_up]
  exact ⟨⟨hp2, rfl⟩, rfl⟩
}

lemma validOddTrie_of_preCut (f : ℕ → ℕ) (d M_0 z_0 k v zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (up : List ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (hz0_lt : z_0 < 2 ^ d)
    (h_rec : IsVanEckFrom f M_0) (hMk : M_0 < k) (hv : ValidPreCut f z_0 k v zPrev known noBet up) :
    let t0 := seedKnown d known k (z_0 - k) (trieSet d .empty 0 z_0)
    let free := (List.range k).filter (fun p =>
      Nat.ble 2 p && !(match lookupHead p known with | some 0 => true | _ => false) &&
        !up.any (Nat.beq p))
    ValidOddTrie f d z_0 (z_0 + 1) (z_0 - zPrev) t0 free := by {
  intro t0 free
  have h0_lt : 0 < 2 ^ d := by { omega }
  have hkle := hv.hk_le
  have hzp_lt := hv.hzp.2.1
  have hk_add : k + (z_0 - k) = z_0 := Nat.add_sub_of_le hkle
  have hsd := seedKnown_spec f d k known (trieSet d .empty 0 z_0) (z_0 - k) (fun j hj1 hj2 => by {
    have hfj_le := isVanEckFrom_succ_le f M_0 (j - 1) h_rec (by { omega })
    rw [(by { omega } : j - 1 + 1 = j)] at hfj_le
    exact ⟨hv.htail j hj1 (by { omega }), by { omega }⟩
  })
  have hf1_eq : f (z_0 + 1) = z_0 - zPrev :=
    (h_rec z_0 (by { omega })).trans (by { rw [hfz0, hv.hzp.2.2] })
  have ht0_0 : trieGet d t0 0 = some z_0 :=
    hsd.1.trans (by { rw [trieGet_trieSet d .empty 0 z_0 0 h0_lt h0_lt, if_pos rfl] })
  refine ⟨Nat.lt_succ_self z_0, hf1_eq, by { omega }, ⟨z_0, ht0_0⟩, ?_, ?_⟩
  · intro w hw q hget
    by_cases hw0 : w = 0
    · subst hw0
      injection hget.symm.trans ht0_0 with hqz
      rw [hqz]
      exact ⟨Nat.lt_succ_self z_0, by { simp [lastOccBeforeFn, hfz0] }⟩
    · rcases hsd.2 w hw hw0 with ⟨q', hq2, hgq, hoq⟩ | ⟨hge, _⟩
      · rw [hk_add] at hq2 hoq
        injection hget.symm.trans hgq with hqq
        subst hqq
        exact ⟨by { omega },
          by { simp [lastOccBeforeFn, if_neg (hfz0.trans_ne (Ne.symm hw0)), hoq] }⟩
      · rw [hge, trieGet_trieSet d .empty 0 z_0 w h0_lt hw, if_neg hw0, trieGet_empty] at hget
        nomatch hget
  · intro w hw hw0 hget p hp_occ
    rcases hsd.2 w hw hw0 with ⟨_, _, hgq, _⟩ | ⟨_, hno_k⟩
    · nomatch hget.symm.trans hgq
    · rw [hk_add] at hno_k
      exact preCut_miss_mem_free f z_0 k v zPrev w p known noBet up hf0 hf1 hfz0 hw0 hv hno_k hp_occ
}

lemma checkUnwindStep_zero_sound (f : ℕ → ℕ) (M_0 z_0 k zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ)
    (recStep : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool)
    (hf0 : f 0 = 0) (h_rec : IsVanEckFrom f M_0) (hMm : M_0 < k - 1)
    (hv_pre : ValidPreCut f z_0 k 0 zPrev known noBet usedP)
    (h_ih : ∀ u' kn' nb' up', recStep (k - 1) u' kn' nb' up' = true →
      ValidPreCut f z_0 (k - 1) u' zPrev kn' nb' up' → False)
    (h_chk : (if Nat.beq (f (k - 1)) 0 || !okNoBet 0 (k - 1) (f (k - 1)) known then true
      else recStep (k - 1) (f (k - 1)) ((k - 1, f (k - 1)) :: known)
        ((0, k - 1, f (k - 1)) :: noBet) usedP) = true) :
    False := by {
  set m := k - 1
  have hkle := hv_pre.hk_le
  have hv0 : f (m + 1) = 0 := (by { omega } : m + 1 = k).symm ▸ hv_pre.hfk
  have hfirst := (isVanEckFrom_zero_iff_first_occ f M_0 m h_rec (by { omega })).mp hv0
  have hfnz : f m ≠ 0 := fun h0 => hfirst 0 (by { omega }) (hf0.trans h0.symm)
  have hnb0 := (lookupHead_and_guards hv_pre.hkn hv_pre.hnb).2.2 0 m (f m)
    (fun j _ hj => hfirst j hj)
  simp only [nat_beq_false_of_ne (f m) 0 hfnz, hnb0, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at h_chk
  refine h_ih (f m) _ _ _ h_chk ⟨by { omega }, rfl, hv_pre.hzp, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · rfl
    · exact hv_pre.hkn x htl
  · intro j hj1 hj2
    rw [lookupHead_cons]
    split_ifs with hjm
    · exact congrArg Option.some (congrArg f hjm.symm)
    · exact hv_pre.htail j (by { omega }) hj2
  · intro x hx j hj1 hj2
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hfirst j hj2
    · exact hv_pre.hnb x htl j hj1 hj2
  · exact fun p hp => (hv_pre.hup p hp).imp fun j hj => ⟨by { omega }, hj.2⟩
}

lemma validPreCut_step_pos (f : ℕ → ℕ) (z_0 k v p zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ)
    (hk1 : 1 ≤ k) (hv_pre : ValidPreCut f z_0 k v zPrev known noBet usedP)
    (ho : lastOccBeforeFn f (k - 1) (f (k - 1)) = some p) :
    ValidPreCut f z_0 (k - 1) (f (k - 1)) zPrev
      ((k - 1, f (k - 1)) :: (p, f (k - 1)) :: known)
      ((p + 1, k - 1, f (k - 1)) :: noBet) (p :: usedP) := by {
  have hkle := hv_pre.hk_le
  have hp_sp := lastOccBeforeFn_eq_some_spec f (k - 1) (f (k - 1)) p ho
  have hplt := hp_sp.1
  refine ⟨by { omega }, rfl, hv_pre.hzp, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | htl
    · rfl
    · exact hp_sp.2.1
    · exact hv_pre.hkn x htl
  · intro j hj1 hj2
    rw [lookupHead_cons, lookupHead_cons]
    split_ifs with hjm hjp
    · exact congrArg Option.some (congrArg f hjm.symm)
    · omega
    · exact hv_pre.htail j (by { omega }) hj2
  · intro x hx j hj1 hj2
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hp_sp.2.2 j (by { omega }) hj2
    · exact hv_pre.hnb x htl j hj1 hj2
  · intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | htl
    · exact ⟨k - 1, le_rfl, by { omega }, ho⟩
    · exact (hv_pre.hup p' htl).imp fun j hj => ⟨by { omega }, hj.2⟩
}

lemma preCut_pos_guards (f : ℕ → ℕ) (z_0 k m p zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hm2 : 2 ≤ m) (hmk : m < k)
    (hv_pre : ValidPreCut f z_0 k (f k) zPrev known noBet usedP)
    (ho : lastOccBeforeFn f m (f m) = some p) :
    usedP.any (Nat.beq p) = false ∧
      Nat.ble (if Nat.beq (f m) 0 then 1 else 2) p = true := by {
  have hp_sp := lastOccBeforeFn_eq_some_spec f m (f m) p ho
  refine ⟨?_, ?_⟩
  · cases ha : usedP.any (Nat.beq p) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp ha with ⟨p', hp'm, hp'eq⟩
      rcases hv_pre.hup p' hp'm with ⟨j, hjk, _, hjp⟩
      have hjp_sp := lastOccBeforeFn_eq_some_spec f j (f j) p (Nat.beq_eq.mp hp'eq ▸ hjp)
      exact False.elim (hjp_sp.2.2 m hp_sp.1 (by { omega }) (hp_sp.2.1.symm.trans hjp_sp.2.1))
  · rw [Nat.ble_eq]
    split_ifs with hb0
    · exact by_contra fun h0 => hp_sp.2.2 1 (by { omega }) (by { omega })
        (hf1.trans (Nat.beq_eq.mp hb0).symm)
    · have hfnz : f m ≠ 0 := fun h0 => hb0 (Nat.beq_eq.mpr h0)
      exact by_contra fun hlt2 => if hp0 : p = 0 then hfnz (hp_sp.2.1.symm.trans (hp0 ▸ hf0))
        else hfnz (hp_sp.2.1.symm.trans ((by { omega } : p = 1) ▸ hf1))
}

lemma checkUnwindStep_pos_sound (f : ℕ → ℕ) (M_0 z_0 k v zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ)
    (recStep : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hM1 : 1 ≤ M_0) (h_rec : IsVanEckFrom f M_0)
    (hMm : M_0 < k - 1) (hvnz : v ≠ 0) (hv_pre : ValidPreCut f z_0 k v zPrev known noBet usedP)
    (h_ih : ∀ u' kn' nb' up', recStep (k - 1) u' kn' nb' up' = true →
      ValidPreCut f z_0 (k - 1) u' zPrev kn' nb' up' → False)
    (h_chk : (if !Nat.ble v (k - 1) then true else
      let p := (k - 1) - v
      let minP := if Nat.beq (f (k - 1)) 0 then 1 else 2
      if usedP.any (Nat.beq p) || !Nat.ble minP p || !okVal p (f (k - 1)) known noBet ||
          !okNoBet (p + 1) (k - 1) (f (k - 1)) known then true
      else recStep (k - 1) (f (k - 1)) ((k - 1, f (k - 1)) :: (p, f (k - 1)) :: known)
        ((p + 1, k - 1, f (k - 1)) :: noBet) (p :: usedP)) = true) :
    False := by {
  set m := k - 1
  have hkle := hv_pre.hk_le
  have hgds := lookupHead_and_guards hv_pre.hkn hv_pre.hnb
  have hr := (h_rec m (by { omega })).symm.trans ((by { omega } : m + 1 = k) ▸ hv_pre.hfk)
  cases ho : lastOccBeforeFn f m (f m) with
  | none => exact hvnz (hr.symm.trans (by { rw [ho] }))
  | some p =>
    rw [ho] at hr
    change m - p = v at hr
    have hp_sp := lastOccBeforeFn_eq_some_spec f m (f m) p ho
    have hplt := hp_sp.1
    have hvm : Nat.ble v m = true := Nat.ble_eq.mpr (by { omega })
    simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_chk
    rw [(by { omega } : m - v = p)] at h_chk
    have hpg := preCut_pos_guards f z_0 k m p zPrev known noBet usedP hf0 hf1
      (by { omega }) (by { omega }) (hv_pre.hfk ▸ hv_pre) ho
    have hokp : okVal p (f m) known noBet = true := hp_sp.2.1 ▸ hgds.2.1 p
    have hnbp := hgds.2.2 (p + 1) m (f m) (fun j hj1 hj2 => hp_sp.2.2 j (by { omega }) hj2)
    simp only [hpg.1, hpg.2, hokp, hnbp, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte] at h_chk
    exact h_ih (f m) _ _ _ h_chk
      (validPreCut_step_pos f z_0 k v p zPrev known noBet usedP (by { omega }) hv_pre ho)
}

lemma checkUnwindStep_sound (f : ℕ → ℕ) (M_0 z_0 k v zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ)
    (recStep : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hM1 : 1 ≤ M_0) (h_rec : IsVanEckFrom f M_0)
    (hMm : M_0 < k - 1) (hv_pre : ValidPreCut f z_0 k v zPrev known noBet usedP)
    (h_ih : ∀ u' kn' nb' up', recStep (k - 1) u' kn' nb' up' = true →
      ValidPreCut f z_0 (k - 1) u' zPrev kn' nb' up' → False)
    (h_chk : checkUnwindStep recStep (k - 1) v (f (k - 1)) known noBet usedP = true) :
    False := by {
  unfold checkUnwindStep at h_chk
  simp only [forceNat_eq, (lookupHead_and_guards hv_pre.hkn hv_pre.hnb).2.1 (k - 1),
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_chk
  cases hbv : Nat.beq v 0 with
  | true =>
    simp only [hbv, ↓reduceIte] at h_chk
    exact checkUnwindStep_zero_sound f M_0 z_0 k zPrev known noBet usedP recStep
      hf0 h_rec hMm ((Nat.beq_eq.mp hbv) ▸ hv_pre) h_ih h_chk
  | false =>
    simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h_chk
    have hvnz : v ≠ 0 := fun h0 => Bool.noConfusion (hbv.symm.trans (Nat.beq_eq.mpr h0))
    exact checkUnwindStep_pos_sound f M_0 z_0 k v zPrev known noBet usedP recStep
      hf0 hf1 hM1 h_rec hMm hvnz hv_pre h_ih h_chk
}

lemma unwindPreCut_zero_sound (f : ℕ → ℕ) (d M_0 z_0 fuel k v zPrev : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (hM1 : 1 ≤ M_0) (hfl1 : 1 ≤ fuel)
    (hbnd : z_0 + 1 + fuel ≤ 2 ^ d) (h_rec : IsVanEckFrom f M_0)
    (hno_ev : ∀ r, M_0 < r → r ≤ z_0 + 1 + fuel → f r = 0 ∨ f r % 2 = 1)
    (hk_eq : M_0 + 1 = k) (hv_pre : ValidPreCut f z_0 k v zPrev known noBet usedP)
    (h_unw : unwindPreCut d z_0 fuel 0 k v zPrev known noBet usedP = true) :
    False := by {
  have hkle := hv_pre.hk_le
  have hzplt := hv_pre.hzp.2.1
  simp only [unwindPreCut, forceNat_eq] at h_unw
  split_ifs at h_unw with hmuc
  · cases hlk : lookupHead (z_0 - 1) known with
    | none =>
      rw [hlk] at hmuc
      nomatch hmuc
    | some vz1 =>
      rw [hlk] at hmuc
      have hbirth : f (z_0 - 1) = z_0 - zPrev :=
        ((lookupHead_and_guards hv_pre.hkn hv_pre.hnb).1 _ _ hlk).trans (Nat.beq_eq.mp hmuc)
      have hf2 := (isVanEckFrom_muc_birth_eq_zero_gap f M_0 zPrev z_0 h_rec (by { omega })
        (by { omega }) hfz0 hv_pre.hzp.2.2 hbirth).2
      rcases hno_ev (z_0 + 2) (by { omega }) (by { omega }) with hz | ho
      · omega
      · omega
  · have hs0 := validOddTrie_of_preCut f d M_0 z_0 k v zPrev known noBet usedP
      hf0 hf1 hfz0 (by { omega }) h_rec (by { omega }) hv_pre
    rcases oddTrieDFS_sound f d z_0 (fun m hm => h_rec m (by { omega })) fuel (z_0 + 1)
      (z_0 - zPrev) _ _ hbnd h_unw hs0 with ⟨r, hr1, hr2, hrp, hre⟩
    rcases hno_ev r (by { omega }) hr2 with hz | ho
    · omega
    · omega
}

lemma unwindPreCut_sound (f : ℕ → ℕ) (d M_0 z_0 fuel : ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (hM1 : 1 ≤ M_0) (hfl1 : 1 ≤ fuel)
    (hbnd : z_0 + 1 + fuel ≤ 2 ^ d) (h_rec : IsVanEckFrom f M_0)
    (hno_ev : ∀ r, M_0 < r → r ≤ z_0 + 1 + fuel → f r = 0 ∨ f r % 2 = 1) :
    ∀ (steps k v zPrev : ℕ) (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (usedP : List ℕ),
      M_0 + steps + 1 = k → unwindPreCut d z_0 fuel steps k v zPrev known noBet usedP = true →
      ValidPreCut f z_0 k v zPrev known noBet usedP → False := by {
  intro steps
  induction steps with
  | zero =>
    intro k v zPrev known noBet usedP hk_eq h_unw hv_pre
    exact unwindPreCut_zero_sound f d M_0 z_0 fuel k v zPrev known noBet usedP
      hf0 hf1 hfz0 hM1 hfl1 hbnd h_rec hno_ev hk_eq hv_pre h_unw
  | succ s ih =>
    intro k v zPrev known noBet usedP hk_eq h_unw hv_pre
    have hkle := hv_pre.hk_le
    simp only [unwindPreCut, forceNat_eq] at h_unw
    have hMm : M_0 < k - 1 := by { omega }
    have h_ih : ∀ u' kn' nb' up',
        unwindPreCut d z_0 fuel s (k - 1) u' zPrev kn' nb' up' = true →
        ValidPreCut f z_0 (k - 1) u' zPrev kn' nb' up' → False :=
      fun u' kn' nb' up' hu hv' => ih (k - 1) u' zPrev kn' nb' up' (by { omega }) hu hv'
    cases hlk : lookupHead (k - 1) known with
    | some kv =>
      rw [hlk, ((lookupHead_and_guards hv_pre.hkn hv_pre.hnb).1 _ _ hlk).symm] at h_unw
      exact checkUnwindStep_sound f M_0 z_0 k v zPrev known noBet usedP _ hf0 hf1 hM1 h_rec hMm
        hv_pre h_ih h_unw
    | none =>
      rw [hlk, Bool.and_eq_true] at h_unw
      rcases hno_ev (k - 1) hMm (by { omega }) with h0 | hodd
      · rw [← h0] at h_unw
        exact checkUnwindStep_sound f M_0 z_0 k v zPrev known noBet usedP _ hf0 hf1 hM1 h_rec hMm
          hv_pre h_ih h_unw.1
      · have hle := isVanEckFrom_succ_le f M_0 (k - 2) h_rec (by { omega })
        rw [(by { omega } : k - 2 + 1 = k - 1)] at hle
        have h_all := (List.all_eq_true.mp h_unw.2) (f (k - 1) / 2)
          (List.mem_range.mpr (by { omega }))
        rw [(by { omega } : 2 * (f (k - 1) / 2) + 1 = f (k - 1))] at h_all
        exact checkUnwindStep_sound f M_0 z_0 k v zPrev known noBet usedP _ hf0 hf1 hM1 h_rec hMm
          hv_pre h_ih h_all
}

/-- **Soundness of `refuteOddPreCut`**: any sequence `f` (`f 0 = 0`, `f 1 = 0`, `f z_0 = 0`)
obeying `IsVanEckFrom f (z_0 - (steps + 1))` emits a positive even term in
`(z_0 - (steps + 1), z_0 + 1 + fuel]`, refuting `OnlyOddsAndZerosFrom f (z_0 - (steps + 1))`. -/
theorem refuteOddPreCut_sound (f : ℕ → ℕ) (d steps z_0 fuel : ℕ)
    (h_le : steps + 2 ≤ z_0) (hfl1 : 1 ≤ fuel) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - (steps + 1)))
    (h_cert : refuteOddPreCut d steps z_0 fuel = true) :
    (∃ r, z_0 - (steps + 1) < r ∧ r ≤ z_0 + 1 + fuel ∧ 0 < f r ∧ f r % 2 = 0) ∧
      ¬ OnlyOddsAndZerosFrom f (z_0 - (steps + 1)) := by {
  have hex : ∃ r, z_0 - (steps + 1) < r ∧ r ≤ z_0 + 1 + fuel ∧ 0 < f r ∧ f r % 2 = 0 := by {
    by_contra h_none
    have hno_ev : ∀ r, z_0 - (steps + 1) < r → r ≤ z_0 + 1 + fuel → f r = 0 ∨ f r % 2 = 1 :=
      fun r hr1 hr2 => if h0 : f r = 0 then Or.inl h0
        else Or.inr (by_contra fun hno => h_none ⟨r, hr1, hr2, by { omega }, by { omega }⟩)
    cases hocc0 : lastOccBeforeFn f z_0 0 with
    | none => exact ((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1
    | some zPrev =>
      have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 zPrev hocc0
      have hzp1 : 1 ≤ zPrev := by_contra fun hc => hzp_sp.2.2 1 (by { omega }) (by { omega }) hf1
      have hf1_eq : f (z_0 + 1) = z_0 - zPrev :=
        (h_rec z_0 (by { omega })).trans (by { rw [hfz0, hocc0] })
      rcases hno_ev (z_0 + 1) (by { omega }) (by { omega }) with hz1 | hodd
      · have hzp_lt := hzp_sp.1
        omega
      · rw [hf1_eq] at hodd
        have hall := (List.all_eq_true.mp h_cert) zPrev (List.mem_range.mpr hzp_sp.1)
        rw [Nat.ble_eq.mpr hzp1, Nat.beq_eq.mpr hodd, Bool.and_self, if_pos rfl] at hall
        refine unwindPreCut_sound f d (z_0 - (steps + 1)) z_0 fuel hf0 hf1 hfz0 (by { omega })
          hfl1 hbnd h_rec hno_ev steps z_0 0 zPrev _ _ [] (by { omega }) hall
          ⟨le_rfl, hfz0, ⟨hzp1, hzp_sp.1, hocc0⟩, ?_, fun _ hj1 hj2 => by { omega }, ?_,
            fun _ hp => nomatch hp⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hnil
          · exact hfz0
          · exact hzp_sp.2.1
          · exact hf1
          · exact hf0
          · nomatch hnil
        · intro x hx j hj1 hj2
          rcases List.mem_cons.mp hx with rfl | hnil
          · exact hzp_sp.2.2 j (by { omega }) hj2
          · nomatch hnil
  }
  refine ⟨hex, fun h_odds => ?_⟩
  rcases hex with ⟨r, hr1, _, hrp, hre⟩
  rcases h_odds r hr1 with hz | ho
  · omega
  · omega
}

lemma refuteOddPreCut_z13_z14_certs :
    refuteOddPreCut 5 7 13 4 = true ∧ refuteOddPreCut 5 7 14 8 = true := by {
  decide +kernel
}

lemma refuteOddPreCut_z15_cert : refuteOddPreCut 5 8 15 7 = true := by {
  decide +kernel
}

/-- **Extended Universal `OnlyOddsAndZeros` Zero-Cut Certificates (`z_0 = 13, 14, 15`)**:
kernel-certifies `W = 8` cuts at `z_0 = 13, 14` (`IsVanEckFrom f 5` / `f 6`) and `W = 9` cut at
`z_0 = 15` (`IsVanEckFrom f 6`). -/
theorem z0_thirteen_to_fifteen_universal_obstruction (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (f 13 = 0 → IsVanEckFrom f 5 →
      (∃ r, 5 < r ∧ r ≤ 18 ∧ 0 < f r ∧ f r % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 5) ∧
    (f 14 = 0 → IsVanEckFrom f 6 →
      (∃ r, 6 < r ∧ r ≤ 23 ∧ 0 < f r ∧ f r % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 6) ∧
    (f 15 = 0 → IsVanEckFrom f 6 →
      (∃ r, 6 < r ∧ r ≤ 23 ∧ 0 < f r ∧ f r % 2 = 0) ∧ ¬ OnlyOddsAndZerosFrom f 6) := by {
  have hc := refuteOddPreCut_z13_z14_certs
  exact ⟨fun hz hr => refuteOddPreCut_sound f 5 7 13 4 (by { omega }) (by { omega })
      (by { decide }) hf0 hf1 hz hr hc.1,
    fun hz hr => refuteOddPreCut_sound f 5 7 14 8 (by { omega }) (by { omega })
      (by { decide }) hf0 hf1 hz hr hc.2,
    fun hz hr => refuteOddPreCut_sound f 5 8 15 7 (by { omega }) (by { omega })
      (by { decide }) hf0 hf1 hz hr refuteOddPreCut_z15_cert⟩
}

/-- **Unified Universal `OnlyOddsAndZeros` Zero-Cut Refutation (`3 ≤ z_0 ≤ 15`)**:
extends Road 07's `only_odds_zero_cut_refuted_le_twelve` across `z_0 = 13, 14, 15`: every
`f` (`f 0 = 0`, `f 1 = 0`, `f z_0 = 0`) obeying `IsVanEckFrom f (z_0 - 9)` emits a positive even
term in `(z_0 - 9, z_0 + 46]` and refutes `OnlyOddsAndZerosFrom f (z_0 - 9)`. -/
theorem only_odds_zero_cut_refuted_le_fifteen (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 3 ≤ z_0) (hle : z_0 ≤ 15) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 9)) :
    (∃ r, z_0 - 9 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0) ∧
      ¬ OnlyOddsAndZerosFrom f (z_0 - 9) := by {
  have hex : ∃ r, z_0 - 9 < r ∧ r ≤ z_0 + 46 ∧ 0 < f r ∧ f r % 2 = 0 := by {
    by_cases hz12 : z_0 ≤ 12
    · rcases only_odds_zero_cut_refuted_le_twelve z_0 hge hz12 with ⟨fuel, hfl_le, hcert⟩
      rcases refuteZ0Fast_sound f z_0 fuel (by { omega }) hf0 hf1 hfz0
        (fun m hm => h_rec m (by { omega })) hcert with ⟨r, hr1, hr2, hrnz, hrev⟩
      exact ⟨r, by { omega }, by { omega }, Nat.pos_of_ne_zero hrnz, hrev⟩
    · have hext := z0_thirteen_to_fifteen_universal_obstruction f hf0 hf1
      interval_cases z_0
      · rcases (hext.1 hfz0 (fun m hm => h_rec m (by { omega }))).1 with ⟨r, hr1, hr2, hp, he⟩
        exact ⟨r, by { omega }, by { omega }, hp, he⟩
      · rcases (hext.2.1 hfz0 (fun m hm => h_rec m (by { omega }))).1 with ⟨r, hr1, hr2, hp, he⟩
        exact ⟨r, by { omega }, by { omega }, hp, he⟩
      · rcases (hext.2.2 hfz0 h_rec).1 with ⟨r, hr1, hr2, hp, he⟩
        exact ⟨r, by { omega }, by { omega }, hp, he⟩
  }
  refine ⟨hex, fun h_odds => ?_⟩
  rcases hex with ⟨r, hr1, _, hrp, hre⟩
  rcases h_odds r hr1 with hz | ho
  · omega
  · omega
}

/-- **Pre-Cut Zero-Cut Bridge to `InfinitePosEvens` (`[C1]`)**: refuting `refuteOddPreCut` at any
pre-cut window `steps` for all `z_0 ≥ 16` unconditionally implies `InfinitePosEvens`. -/
theorem infinitePosEvens_of_precut_zero_cut_refuted (steps : ℕ)
    (h_cut : ∀ z_0 ≥ 16, steps + 2 ≤ z_0 →
      ∃ d fuel, 1 ≤ fuel ∧ z_0 + 1 + fuel ≤ 2 ^ d ∧ refuteOddPreCut d steps z_0 fuel = true) :
    InfinitePosEvens := by {
  intro N
  rcases infinite_zeros_vanEck (max (N + steps + 2) 16) with ⟨z_0, hz0_gt, hz0_zero⟩
  rcases h_cut z_0 (by { omega }) (by { omega }) with ⟨d, fuel, hfl1, hbnd, hcert⟩
  rcases (refuteOddPreCut_sound vanEckNthTerm d steps z_0 fuel (by { omega }) hfl1 hbnd
    rfl rfl hz0_zero (vanEckNthTerm_isVanEckFrom _) hcert).1 with ⟨r, hr1, _, hrp, hre⟩
  exact ⟨r, by { omega }, hrp, hre⟩
}

end R07Sub01
