import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.08 — Pair-Excluded (`{1, 2}`-Free & `{2, 3}`-Free) Universal Zero-Cut Certificates

Adapts the `VanEckTrie` zero-cut refutation engine to arbitrary excluded pairs `{a, b}`:
1. **Spine-Strict Boolean `VanEckTrie` (`trieGetFast`, `trieSetFast`)**: eliminates propositional
   `Decidable` proof terms and `trieLeft`/`trieRight` lazy thunks in `O(d)` per step (`= trieGet`,
   `= trieSet` propositionally).
2. **Parametric Pair-Exclusion Engine (`trieRefutePair_sound`, `trieRefutePairW2_sound`)**:
   unified soundness for any excluded pair `{a, b}` (`2 ∈ {a, b}`) and known-zero list `zs`.
3. **Kernel-Certified Universal Zero Cuts up to `z_0 = 9` (Unconditional) & `z_0 = 10` (`zs`)**:
   - Symbolic collapse for `3 ≤ z_0 ≤ 6` (`{1, 2}`-free `W = 2` hits `{1, 2}` at `z_0 ± 1`).
   - Unconditional `W = 2` cuts for `3 ≤ z_0 ≤ 9` on both `{1, 2}`-free and `{2, 3}`-free tails.
   - Zero-skeleton (`{0, 1, 3, 5}`) `W = 2` cuts at `z_0 = 10` on both `{1, 2}` and `{2, 3}` tails.
-/

namespace R01Sub08

/-- Boolean-branching `O(d)` lookup on `VanEckTrie` avoiding propositional `Decidable` overhead. -/
def trieGetFast : ℕ → VanEckTrie → ℕ → Option ℕ
  | 0, .leaf v, _ => v
  | 0, _, _ => none
  | d + 1, .branch l r, k =>
    if Nat.beq (k % 2) 0 then trieGetFast d l (k / 2) else trieGetFast d r (k / 2)
  | _ + 1, _, _ => none

/-- Spine-strict Boolean `O(d)` update on `VanEckTrie` forcing the updated root-to-leaf path. -/
def trieSetFast : ℕ → VanEckTrie → ℕ → ℕ → VanEckTrie
  | 0, _, _, val => forceNat val (fun v' => .leaf (some v'))
  | d + 1, .branch l r, k, val =>
    if Nat.beq (k % 2) 0 then
      match trieSetFast d l (k / 2) val with | .empty => .branch .empty r | l' => .branch l' r
    else
      match trieSetFast d r (k / 2) val with | .empty => .branch l .empty | r' => .branch l r'
  | d + 1, _, k, val =>
    if Nat.beq (k % 2) 0 then
      match trieSetFast d .empty (k / 2) val with
      | .empty => .branch .empty .empty | l' => .branch l' .empty
    else
      match trieSetFast d .empty (k / 2) val with
      | .empty => .branch .empty .empty | r' => .branch .empty r'

/-- Strictly force the head constructor of a `VanEckTrie` before continuing. -/
def withTrie (t : VanEckTrie) (k : VanEckTrie → Bool) : Bool :=
  match t with
  | .empty => k .empty
  | t' => k t'

/-- Boolean membership test `x ∈ {a, b}`. -/
def isPairHit (a b x : ℕ) : Bool :=
  Nat.beq x a || Nat.beq x b

/-- Check predicate `g` across all free anchors `p ∈ free` whose gap `m - p ∉ {a, b}`. -/
def allFreeNePair (a b : ℕ) : (ℕ → Bool) → ℕ → List ℕ → Bool
  | _, _, [] => true
  | g, m, p :: ps =>
    (if isPairHit a b (m - p) then true else g p) && allFreeNePair a b g m ps

/-- Deterministic zero-branching `{a, b}`-hit loop once `free = []`. -/
def trieDetPair (d a b : ℕ) : ℕ → ℕ → ℕ → VanEckTrie → Bool
  | 0, _, _, _ => false
  | fuel + 1, m, cur, t =>
    match trieGetFast d t cur with
    | some q =>
      forceNat (m - q) (fun nxt =>
        if isPairHit a b nxt then true
        else forceNat (m + 1) (fun m' =>
          withTrie (trieSetFast d t cur m) (fun t' => trieDetPair d a b fuel m' nxt t')))
    | none =>
      forceNat (m + 1) (fun m' =>
        withTrie (trieSetFast d t cur m) (fun t' => trieDetPair d a b fuel m' 0 t'))

/-- Parametric `{a, b}`-free `VanEckTrie` DFS refutation checker (`Nat.rec` on `fuel`). -/
def trieRefutePair (d a b : ℕ) : ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, cur, t, free =>
    match free with
    | [] => trieDetPair d a b (fuel + 1) m cur t
    | _ :: _ =>
      match trieGetFast d t cur with
      | some q =>
        forceNat (m - q) (fun nxt =>
          if isPairHit a b nxt then true
          else forceNat (m + 1) (fun m' =>
            withTrie (trieSetFast d t cur m) (fun t' => trieRefutePair d a b fuel m' nxt t' free)))
      | none =>
        forceNat (m + 1) (fun m' =>
          withTrie (trieSetFast d t cur m) (fun t' =>
            trieRefutePair d a b fuel m' 0 t' free &&
              allFreeNePair a b (fun p =>
                forceNat (m - p) (fun nxt =>
                  trieRefutePair d a b fuel m' nxt t' (removeFirst p free))) m free))

/-- Universal `W = 2` pair-excluded zero-cut checker at `z_0` with extra known zeros `zs`. -/
def trieRefutePairW2 (d a b z_0 fuel : ℕ) (zs : List ℕ) : Bool :=
  let zMin := zs.foldl max 1
  (List.range (z_0 - 2)).all (fun zPrev =>
    if Nat.ble zMin zPrev && !isPairHit a b (z_0 - zPrev) then
      (List.range (z_0 - 2)).all (fun pGen =>
        if Nat.ble 2 pGen && !Nat.beq pGen zPrev && !(zs.any (Nat.beq pGen)) then
          let vBirth := (z_0 - 2) - pGen
          if isPairHit a b vBirth || Nat.beq vBirth 0 then true
          else
            let t0 := trieSetFast d (trieSetFast d .empty 0 z_0) vBirth (z_0 - 1)
            let free := (List.range (z_0 - 1)).filter (fun p =>
              Nat.ble 2 p && !Nat.beq p zPrev && !Nat.beq p pGen && !(zs.any (Nat.beq p)))
            trieRefutePair d a b fuel (z_0 + 1) (z_0 - zPrev) t0 free
        else true)
    else true)

lemma trieGetFast_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (q : ℕ), trieGetFast d t q = trieGet d t q := by {
  induction d with
  | zero =>
    intro t q
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | branch _ _ => rfl
  | succ d ih =>
    intro t q
    rw [trieGet_succ]
    cases t with
    | empty =>
      dsimp only [trieGetFast, trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | leaf _ =>
      dsimp only [trieGetFast, trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | branch l r =>
      dsimp only [trieGetFast, trieLeft, trieRight]
      by_cases hq : q % 2 = 0
      · rw [if_pos hq, Nat.beq_eq.mpr hq, if_pos rfl, ih l (q / 2)]
      · rw [if_neg hq, nat_beq_false_of_ne _ _ hq, if_neg (by { decide }), ih r (q / 2)]
}

lemma trieSetFast_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (k val : ℕ),
      (∀ g, withTrie t g = g t) ∧ trieSetFast d t k val = trieSet d t k val := by {
  have hwt : ∀ (u : VanEckTrie) g, withTrie u g = g u := fun u _ => by {
    cases u with | empty => rfl | leaf _ => rfl | branch _ _ => rfl
  }
  have hml : ∀ u r : VanEckTrie,
      (match u with | .empty => VanEckTrie.branch .empty r | l' => VanEckTrie.branch l' r) =
        VanEckTrie.branch u r := fun u _ =>
    by { cases u with | empty => rfl | leaf _ => rfl | branch _ _ => rfl }
  have hmr : ∀ l u : VanEckTrie,
      (match u with | .empty => VanEckTrie.branch l .empty | r' => VanEckTrie.branch l r') =
        VanEckTrie.branch l u := fun _ u =>
    by { cases u with | empty => rfl | leaf _ => rfl | branch _ _ => rfl }
  induction d with
  | zero => exact fun t _ val => ⟨hwt t, forceNat_eq val _⟩
  | succ d ih =>
    intro t k val
    refine ⟨hwt t, ?_⟩
    cases t with
    | empty =>
      dsimp only [trieSetFast, trieSet, trieLeft, trieRight]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, Nat.beq_eq.mpr hk, if_pos rfl, hml, (ih .empty (k / 2) val).2]
      · rw [if_neg hk, nat_beq_false_of_ne _ _ hk, if_neg (by { decide }), hmr,
          (ih .empty (k / 2) val).2]
    | leaf _ =>
      dsimp only [trieSetFast, trieSet, trieLeft, trieRight]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, Nat.beq_eq.mpr hk, if_pos rfl, hml, (ih .empty (k / 2) val).2]
      · rw [if_neg hk, nat_beq_false_of_ne _ _ hk, if_neg (by { decide }), hmr,
          (ih .empty (k / 2) val).2]
    | branch l r =>
      dsimp only [trieSetFast, trieSet, trieLeft, trieRight]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, Nat.beq_eq.mpr hk, if_pos rfl, hml, (ih l (k / 2) val).2]
      · rw [if_neg hk, nat_beq_false_of_ne _ _ hk, if_neg (by { decide }), hmr,
          (ih r (k / 2) val).2]
}

lemma isPairHit_and_allFree_spec (a b : ℕ) :
    (∀ x, isPairHit a b x = true ↔ x = a ∨ x = b) ∧
      ∀ (g : ℕ → Bool) (m : ℕ) (free : List ℕ),
        allFreeNePair a b g m free = true →
        ∀ p ∈ free, isPairHit a b (m - p) = false → g p = true := by {
  have hp : ∀ x, isPairHit a b x = true ↔ x = a ∨ x = b := fun x => by {
    unfold isPairHit
    rw [Bool.or_eq_true_iff, Nat.beq_eq, Nat.beq_eq]
  }
  refine ⟨hp, fun g m free => ?_⟩
  induction free with
  | nil => exact fun _ _ hmem => nomatch hmem
  | cons q qs ih =>
    intro hall p hmem hne
    simp only [allFreeNePair, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hne, if_neg (by { decide })] at hall
      exact hall.1
    · exact ih hall.2 p htl hne
}

lemma triePair_none_zero_step (f : ℕ → ℕ) (d K z_0 m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur .empty t free) (hgt : trieGet d t cur = none)
    (hno_k : cur ≠ 0 → ∀ p, lastOccBeforeFn f z_0 cur = some p → p < K) :
    f (m + 1) = 0 ∧ ValidTrieBaseState f d K z_0 (m + 1) 0 .empty (trieSet d t cur m) free := by {
  have hc_nz : cur ≠ 0 := fun hc0 => by {
    rcases hs.hzero with ⟨qz, hqz⟩
    rw [← hc0, hgt] at hqz
    nomatch hqz
  }
  have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
    (hs.ht_none cur hc_lt hgt)
  have hocc_k := lastOccBeforeFn_eq_of_lt_bound f K z_0 cur hs.hk_le (hno_k hc_nz)
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  rw [hs.hcur, hocc_m, hocc_k, ← hs.hbase cur hc_lt hc_nz, trieGet_empty] at hr
  change f (m + 1) = 0 at hr
  exact ⟨hr, validTrieBaseState_step f d K z_0 m cur 0 .empty t free free h_rec hm_lt hs hr
    (trieBase_preserve_free f d K z_0 m cur t free hc_lt hs.hfree)⟩
}

lemma trieDetPair_sound (f : ℕ → ℕ) (d K z_0 a b : ℕ) (h_rec : IsVanEckFrom f z_0) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie),
      m + fuel ≤ 2 ^ d →
      trieDetPair d a b fuel m cur t = true →
      ValidTrieBaseState f d K z_0 m cur .empty t [] →
      ∃ k, m < k ∧ k ≤ m + fuel ∧ (f k = a ∨ f k = b) := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t _ h
    simp [trieDetPair] at h
  | succ fl ih =>
    intro m cur t hbnd h hs
    have hm_lt : m < 2 ^ d := by { omega }
    have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
    simp only [trieDetPair, trieGetFast_eq] at h
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hgt] at h
      dsimp only at h
      rw [forceNat_eq] at h
      have hr := h_rec m (Nat.le_of_lt hs.hm)
      rw [hs.hcur, (hs.ht_some cur hc_lt q hgt).2] at hr
      change f (m + 1) = m - q at hr
      cases hb : isPairHit a b (m - q) with
      | true =>
        have hp := ((isPairHit_and_allFree_spec a b).1 (m - q)).mp hb
        rw [← hr] at hp
        exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hp⟩
      | false =>
        rw [hb, if_neg (by { decide }), forceNat_eq,
          (trieSetFast_eq d (trieSetFast d t cur m) 0 0).1, (trieSetFast_eq d t cur m).2] at h
        rcases ih (m + 1) (m - q) (trieSet d t cur m) (by { omega }) h
          (validTrieBaseState_step f d K z_0 m cur (m - q) .empty t [] [] h_rec hm_lt hs hr
            (trieBase_preserve_free f d K z_0 m cur t [] hc_lt hs.hfree)) with ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, by { omega }, hk⟩
    | none =>
      rw [hgt] at h
      dsimp only at h
      rw [forceNat_eq, (trieSetFast_eq d (trieSetFast d t cur m) 0 0).1,
        (trieSetFast_eq d t cur m).2] at h
      have hzs := triePair_none_zero_step f d K z_0 m cur t [] h_rec hm_lt hc_lt hs hgt
        (fun hc_nz p hp => by {
          by_contra hge
          nomatch hs.hfree cur hc_lt p hc_nz hgt (by { omega }) hp
        })
      rcases ih (m + 1) 0 (trieSet d t cur m) (by { omega }) h hzs.2 with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma trieBase_remove_free (f : ℕ → ℕ) (d K z_0 m cur p : ℕ) (t : VanEckTrie) (free : List ℕ)
    (hc_lt : cur < 2 ^ d) (ho : lastOccBeforeFn f z_0 cur = some p)
    (hfr : ∀ v < 2 ^ d, ∀ p', v ≠ 0 → trieGet d t v = none → K ≤ p' →
      lastOccBeforeFn f z_0 v = some p' → p' ∈ free) :
    ∀ v < 2 ^ d, ∀ p', v ≠ 0 → trieGet d (trieSet d t cur m) v = none → K ≤ p' →
      lastOccBeforeFn f z_0 v = some p' → p' ∈ removeFirst p free := by {
  intro v hv p' hpv hgv hkp' hp'
  rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
  split_ifs at hgv with hvc
  have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 cur p ho
  have hp'_sp := lastOccBeforeFn_eq_some_spec f z_0 v p' hp'
  have hne_p : p' ≠ p := fun heq => hvc (hp'_sp.2.1.symm.trans (heq ▸ hp_sp.2.1))
  exact mem_removeFirst_of_ne p p' free (hfr v hv p' hpv hgv hkp' hp') hne_p
}

lemma trieRefutePair_none_branch (f : ℕ → ℕ) (d K z_0 a b fl m cur : ℕ)
    (t : VanEckTrie) (free : List ℕ) (h_rec : IsVanEckFrom f z_0)
    (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d) (hbnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' cur' t' fr', m' + fl ≤ 2 ^ d → trieRefutePair d a b fl m' cur' t' fr' = true →
      ValidTrieBaseState f d K z_0 m' cur' .empty t' fr' →
      ∃ k, m' < k ∧ k ≤ m' + fl ∧ (f k = a ∨ f k = b))
    (hs : ValidTrieBaseState f d K z_0 m cur .empty t free) (hgt : trieGet d t cur = none)
    (h0 : trieRefutePair d a b fl (m + 1) 0 (trieSet d t cur m) free = true)
    (hfr : allFreeNePair a b (fun p => forceNat (m - p) (fun nxt =>
      trieRefutePair d a b fl (m + 1) nxt (trieSet d t cur m) (removeFirst p free))) m free =
      true) :
    ∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ (f k = a ∨ f k = b) := by {
  by_cases hex : ∃ p, K ≤ p ∧ lastOccBeforeFn f z_0 cur = some p
  · rcases hex with ⟨p, hkp, ho⟩
    have hc_nz : cur ≠ 0 := fun hc0 => by {
      rcases hs.hzero with ⟨_, hqz⟩
      rw [← hc0, hgt] at hqz
      nomatch hqz
    }
    have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
      (hs.ht_none cur hc_lt hgt)
    have hr := h_rec m (Nat.le_of_lt hs.hm)
    rw [hs.hcur, hocc_m, ho] at hr
    change f (m + 1) = m - p at hr
    cases hb : isPairHit a b (m - p) with
    | true =>
      exact ⟨m + 1, Nat.lt_succ_self m, by { omega },
        (((isPairHit_and_allFree_spec a b).1 (m - p)).mp hb).imp (hr.trans ·) (hr.trans ·)⟩
    | false =>
      have href' := (isPairHit_and_allFree_spec a b).2 _ m free hfr p
        (hs.hfree cur hc_lt p hc_nz hgt hkp ho) hb
      rw [forceNat_eq] at href'
      rcases ih (m + 1) (m - p) (trieSet d t cur m) (removeFirst p free) (by { omega }) href'
        (validTrieBaseState_step f d K z_0 m cur (m - p) .empty t free (removeFirst p free)
          h_rec hm_lt hs hr (trieBase_remove_free f d K z_0 m cur p t free hc_lt ho hs.hfree))
        with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
  · have hzs := triePair_none_zero_step f d K z_0 m cur t free h_rec hm_lt hc_lt hs hgt
      (fun _ p hp => by {
        by_contra hge
        exact hex ⟨p, by { omega }, hp⟩
      })
    rcases ih (m + 1) 0 (trieSet d t cur m) free (by { omega }) h0 hzs.2 with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, by { omega }, by { omega }, hk⟩
}

/-- Parametric Soundness of `trieRefutePair`: for any pair `{a, b}`, a `true` run on a valid
`VanEckTrie` state guarantees `f k = a ∨ f k = b` at some `m < k ≤ m + fuel`. -/
theorem trieRefutePair_sound (f : ℕ → ℕ) (d K z_0 a b : ℕ) (h_rec : IsVanEckFrom f z_0) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie) (free : List ℕ),
      m + fuel ≤ 2 ^ d →
      trieRefutePair d a b fuel m cur t free = true →
      ValidTrieBaseState f d K z_0 m cur .empty t free →
      ∃ k, m < k ∧ k ≤ m + fuel ∧ (f k = a ∨ f k = b) := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t free _ h
    simp [trieRefutePair] at h
  | succ fl ih =>
    intro m cur t free hbnd h hs
    cases free with
    | nil => exact trieDetPair_sound f d K z_0 a b h_rec (fl + 1) m cur t hbnd h hs
    | cons pf pfs =>
      have hm_lt : m < 2 ^ d := by { omega }
      have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
      simp only [trieRefutePair, trieGetFast_eq] at h
      cases hgt : trieGet d t cur with
      | some q =>
        rw [hgt] at h
        dsimp only at h
        rw [forceNat_eq] at h
        have hr := h_rec m (Nat.le_of_lt hs.hm)
        rw [hs.hcur, (hs.ht_some cur hc_lt q hgt).2] at hr
        change f (m + 1) = m - q at hr
        cases hb : isPairHit a b (m - q) with
        | true =>
          have hp := ((isPairHit_and_allFree_spec a b).1 (m - q)).mp hb
          rw [← hr] at hp
          exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hp⟩
        | false =>
          rw [hb, if_neg (by { decide }), forceNat_eq,
            (trieSetFast_eq d (trieSetFast d t cur m) 0 0).1, (trieSetFast_eq d t cur m).2] at h
          rcases ih (m + 1) (m - q) (trieSet d t cur m) (pf :: pfs) (by { omega }) h
            (validTrieBaseState_step f d K z_0 m cur (m - q) .empty t (pf :: pfs) (pf :: pfs)
              h_rec hm_lt hs hr (trieBase_preserve_free f d K z_0 m cur t (pf :: pfs) hc_lt
                hs.hfree)) with ⟨k, hk1, hk2, hk⟩
          exact ⟨k, by { omega }, by { omega }, hk⟩
      | none =>
        rw [hgt] at h
        dsimp only at h
        rw [forceNat_eq, (trieSetFast_eq d (trieSetFast d t cur m) 0 0).1,
          (trieSetFast_eq d t cur m).2, Bool.and_eq_true] at h
        exact trieRefutePair_none_branch f d K z_0 a b fl m cur t (pf :: pfs) h_rec hm_lt hc_lt
          hbnd ih hs hgt h.1 h.2
}

lemma foldl_max_le_and_any_false (f : ℕ → ℕ) (zs : List ℕ) (z_prev : ℕ)
    (hzs0 : ∀ z ∈ zs, f z = 0) :
    (∀ init, init ≤ z_prev → (∀ z ∈ zs, z ≤ z_prev) → zs.foldl max init ≤ z_prev) ∧
      ∀ p, f p ≠ 0 → zs.any (Nat.beq p) = false := by {
  refine ⟨?_, fun p hfp => ?_⟩
  · clear hzs0
    induction zs with
    | nil => exact fun _ hi _ => hi
    | cons z tl ih =>
      intro init hi hall
      exact ih (max init z) (max_le hi (hall z (List.mem_cons.mpr (Or.inl rfl))))
        (fun w hw => hall w (List.mem_cons.mpr (Or.inr hw)))
  · cases ha : zs.any (Nat.beq p) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp ha with ⟨z, hz, hbz⟩
      exact False.elim (hfp ((Nat.beq_eq.mp hbz) ▸ hzs0 z hz))
}

lemma trieRefutePairW2_extract (d a b z_0 fuel z_prev vB : ℕ) (zs : List ℕ)
    (h_cert : trieRefutePairW2 d a b z_0 fuel zs = true)
    (hzp_min : zs.foldl max 1 ≤ z_prev) (hzp_le : z_prev ≤ z_0 - 3)
    (hgap : isPairHit a b (z_0 - z_prev) = false)
    (hvB_pos : 0 < vB) (hvB_np : isPairHit a b vB = false)
    (hpG2 : 2 ≤ z_0 - 2 - vB) (hpG_lt : z_0 - 2 - vB < z_0 - 2)
    (hpG_ne : z_0 - 2 - vB ≠ z_prev) (hpG_nzs : zs.any (Nat.beq (z_0 - 2 - vB)) = false) :
    let pG := z_0 - 2 - vB
    let t0 := trieSet d (trieSet d .empty 0 z_0) vB (z_0 - 1)
    let free := (List.range (z_0 - 1)).filter (fun p =>
      Nat.ble 2 p && !Nat.beq p z_prev && !Nat.beq p pG && !(zs.any (Nat.beq p)))
    trieRefutePair d a b fuel (z_0 + 1) (z_0 - z_prev) t0 free = true := by {
  intro pG t0 free
  have hz1 := (List.all_eq_true.mp h_cert) z_prev (List.mem_range.mpr (by { omega }))
  have hc1 : (Nat.ble (zs.foldl max 1) z_prev && !isPairHit a b (z_0 - z_prev)) = true := by {
    rw [Bool.and_eq_true, Nat.ble_eq, hgap]
    exact ⟨hzp_min, rfl⟩
  }
  rw [hc1, if_pos rfl] at hz1
  have hz2 := (List.all_eq_true.mp hz1) pG (List.mem_range.mpr hpG_lt)
  have hc2 : (Nat.ble 2 pG && !Nat.beq pG z_prev && !(zs.any (Nat.beq pG))) = true := by {
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, nat_beq_false_of_ne _ _ hpG_ne, hpG_nzs]
    exact ⟨⟨hpG2, rfl⟩, rfl⟩
  }
  rw [hc2, if_pos rfl] at hz2
  have hv_eq : (z_0 - 2) - pG = vB := by { omega }
  dsimp only at hz2
  rw [hv_eq, hvB_np, nat_beq_false_of_ne vB 0 (by { omega }), if_neg (by { decide }),
    (trieSetFast_eq d _ _ _).2, (trieSetFast_eq d .empty 0 z_0).2] at hz2
  exact hz2
}

lemma validTrieBaseState_init_w2_zs (f : ℕ → ℕ) (d z_0 z_prev : ℕ) (zs : List ℕ)
    (hz0 : 3 ≤ z_0) (hz0_lt : z_0 < 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (hzs : ∀ z ∈ zs, z < z_0 ∧ f z = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hne2 : z_0 - z_prev ≠ 2)
    (hf1_z0 : f (z_0 + 1) = z_0 - z_prev) :
    let vB := f (z_0 - 1)
    let pG := z_0 - 2 - vB
    let t0 := trieSet d (trieSet d .empty 0 z_0) vB (z_0 - 1)
    let free := (List.range (z_0 - 1)).filter (fun p =>
      Nat.ble 2 p && !Nat.beq p z_prev && !Nat.beq p pG && !(zs.any (Nat.beq p)))
    zs.foldl max 1 ≤ z_prev ∧ zs.any (Nat.beq pG) = false ∧
      ValidTrieBaseState f d 2 z_0 (z_0 + 1) (z_0 - z_prev) .empty t0 free := by {
  intro vB pG t0 free
  have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hz0 hf0 hfz0 h_rec
  have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hz0 hf0 hf1 hfz0 h_rec hocc0 hne2
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hs_raw := validTrieBaseState_init_w2 f d z_0 z_prev hz0 hz0_lt hf0 hf1 hfz0 h_rec hocc0
    hne2 hf1_z0
  have hfma := foldl_max_le_and_any_false f zs z_prev (fun z hz => (hzs z hz).2)
  have hzp_min := hfma.1 1 (by {
    by_contra hc
    exact hzp_sp.2.2 1 (by { omega }) (by { omega }) hf1
  }) (fun z hz => by {
    by_contra hc
    exact hzp_sp.2.2 z (by { omega }) (hzs z hz).1 (hzs z hz).2
  })
  have hpG_nz : f pG ≠ 0 := fun h0 => hzp_sp.2.2 (z_0 - 2) (by { omega }) (by { omega })
    ((lastOccBeforeFn_eq_some_spec f _ _ _ hbg.2.2.2).2.1.symm.trans h0)
  refine ⟨hzp_min, hfma.2 pG hpG_nz, hs_raw.hk_le, hs_raw.hm, hs_raw.hcur, hs_raw.hcur_lt,
    hs_raw.hzero, hs_raw.ht_some, hs_raw.ht_none, hs_raw.hbase, fun v hv p hv0 hg hp2 hp_occ => ?_⟩
  have hm0 := List.mem_filter.mp (hs_raw.hfree v hv p hv0 hg hp2 hp_occ)
  have hfp : f p ≠ 0 := (lastOccBeforeFn_eq_some_spec f z_0 v p hp_occ).2.1.symm ▸ hv0
  refine List.mem_filter.mpr ⟨hm0.1, ?_⟩
  rw [Bool.and_eq_true, hm0.2, hfma.2 p hfp]
  exact ⟨rfl, rfl⟩
}

/-- Universal `W = 2` Pair-Excluded Soundness: whenever `2 ∈ {a, b}`, `f 0 = 0`, `f 1 = 0`,
`f z_0 = 0`, `∀ z ∈ zs, z < z_0 ∧ f z = 0`, and `IsVanEckFrom f (z_0 - 2)`, a `true` certificate
forces `f k = a ∨ f k = b` at some `z_0 - 2 < k ≤ z_0 + 1 + fuel`. -/
theorem trieRefutePairW2_sound (f : ℕ → ℕ) (d a b z_0 fuel : ℕ) (zs : List ℕ)
    (hz0 : 3 ≤ z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d) (h2 : a = 2 ∨ b = 2)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (hzs : ∀ z ∈ zs, z < z_0 ∧ f z = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) (h_cert : trieRefutePairW2 d a b z_0 fuel zs = true) :
    ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 1 + fuel ∧ (f k = a ∨ f k = b) := by {
  cases hvb : isPairHit a b (f (z_0 - 1)) with
  | true =>
    exact ⟨z_0 - 1, by { omega }, by { omega }, (isPairHit_and_allFree_spec a b).1 _ |>.mp hvb⟩
  | false =>
    cases hocc0 : lastOccBeforeFn f z_0 0 with
    | none =>
      exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
    | some z_prev =>
      have hrec_z0 : IsVanEckFrom f z_0 := fun m hm => h_rec m (by { omega })
      have hf1_z0 := hrec_z0 z_0 le_rfl
      rw [hfz0, hocc0] at hf1_z0
      change f (z_0 + 1) = z_0 - z_prev at hf1_z0
      cases hgap : isPairHit a b (z_0 - z_prev) with
      | true =>
        have hp := ((isPairHit_and_allFree_spec a b).1 (z_0 - z_prev)).mp hgap
        rw [← hf1_z0] at hp
        exact ⟨z_0 + 1, by { omega }, by { omega }, hp⟩
      | false =>
        have hne2 : z_0 - z_prev ≠ 2 := fun heq => by {
          have hit2 : isPairHit a b (z_0 - z_prev) = true :=
            (isPairHit_and_allFree_spec a b).1 _ |>.mpr (h2.imp (fun h => heq.trans h.symm)
              (fun h => heq.trans h.symm))
          exact Bool.noConfusion (hgap.symm.trans hit2)
        }
        have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hz0 hf0 hfz0 h_rec
        have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hz0 hf0 hf1 hfz0 h_rec hocc0 hne2
        have hinit := validTrieBaseState_init_w2_zs f d z_0 z_prev zs hz0 (by { omega })
          hf0 hf1 hfz0 hzs h_rec hocc0 hne2 hf1_z0
        have hextr := trieRefutePairW2_extract d a b z_0 fuel z_prev (f (z_0 - 1)) zs h_cert
          hinit.1 hpr.1 hgap hbg.1 hvb hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1 hinit.2.1
        rcases trieRefutePair_sound f d 2 z_0 a b hrec_z0 fuel (z_0 + 1) (z_0 - z_prev)
          _ _ hbnd hextr hinit.2.2 with ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, hk2, hk⟩
}

/-- Symbolic Immediate-Obstruction Theorem (`3 ≤ z_0 ≤ 6`): every `W = 2` zero cut up to `z_0 = 6`
already hits `{1, 2}` at `z_0 - 1` or `z_0 + 1` with zero post-cut search (`fuel = 0`). -/
theorem w2_one_two_free_le_six_immediate (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 3 ≤ z_0) (hle : z_0 ≤ 6) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) :
    (f (z_0 - 1) = 1 ∨ f (z_0 - 1) = 2) ∨ (f (z_0 + 1) = 1 ∨ f (z_0 + 1) = 2) := by {
  by_cases hv : f (z_0 - 1) = 1 ∨ f (z_0 - 1) = 2
  · exact Or.inl hv
  · right
    cases hocc0 : lastOccBeforeFn f z_0 0 with
    | none =>
      exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
    | some z_prev =>
      have hzp_lt := (lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0).1
      have hf1_z0 := h_rec z_0 (by { omega })
      rw [hfz0, hocc0] at hf1_z0
      change f (z_0 + 1) = z_0 - z_prev at hf1_z0
      by_cases hg12 : z_0 - z_prev = 1 ∨ z_0 - z_prev = 2
      · exact hf1_z0 ▸ hg12
      · have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hge hf0 hfz0 h_rec
        have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hge hf0 hf1 hfz0 h_rec hocc0
          (fun h2 => hg12 (Or.inr h2))
        have hv_ge3 : 3 ≤ f (z_0 - 1) := by { omega }
        have hpG_ge2 : 2 ≤ z_0 - 2 - f (z_0 - 1) := hpr.2.2.1
        omega
}

/-- Kernel-Checked Unconditional `W = 2` Universal `{1, 2}`-Free Obstruction (`3 ≤ z_0 ≤ 9`,
sharp fuels `0, 0, 0, 0, 40, 58, 129`, `32,799` steps at `z_0 = 9` vs `7.06M` for `{2}` at `8`). -/
theorem one_two_free_w2_universal_obstruction_le_nine (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 3 ≤ z_0) (hle : z_0 ≤ 9) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) :
    ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 130 ∧ (f k = 1 ∨ f k = 2) := by {
  have hex : ∃ fuel ≤ 129, trieRefutePairW2 8 1 2 z_0 fuel [] = true := by {
    interval_cases z_0
    · exact ⟨0, by { decide }, by { decide +kernel }⟩
    · exact ⟨0, by { decide }, by { decide +kernel }⟩
    · exact ⟨0, by { decide }, by { decide +kernel }⟩
    · exact ⟨0, by { decide }, by { decide +kernel }⟩
    · exact ⟨40, by { decide }, by { decide +kernel }⟩
    · exact ⟨58, by { decide }, by { decide +kernel }⟩
    · exact ⟨129, by { decide }, by { decide +kernel }⟩
  }
  rcases hex with ⟨fuel, hfl, hcert⟩
  rcases trieRefutePairW2_sound f 8 1 2 z_0 fuel [] hge (by { omega }) (Or.inr rfl)
    hf0 hf1 hfz0 (fun _ hz => nomatch hz) h_rec hcert with ⟨k, hk1, hk2, hk⟩
  exact ⟨k, hk1, by { omega }, hk⟩
}

/-- Kernel-Checked Unconditional `W = 2` Universal `{2, 3}`-Free Obstruction (`3 ≤ z_0 ≤ 9`,
sharp fuels `0, 0, 2, 7, 20, 44, 131`, `14,918` steps at `z_0 = 9`). -/
theorem two_three_free_w2_universal_obstruction_le_nine (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 3 ≤ z_0) (hle : z_0 ≤ 9) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) :
    ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 132 ∧ (f k = 2 ∨ f k = 3) := by {
  have hex : ∃ fuel ≤ 131, trieRefutePairW2 8 2 3 z_0 fuel [] = true := by {
    interval_cases z_0
    · exact ⟨0, by { decide }, by { decide +kernel }⟩
    · exact ⟨0, by { decide }, by { decide +kernel }⟩
    · exact ⟨2, by { decide }, by { decide +kernel }⟩
    · exact ⟨7, by { decide }, by { decide +kernel }⟩
    · exact ⟨20, by { decide }, by { decide +kernel }⟩
    · exact ⟨44, by { decide }, by { decide +kernel }⟩
    · exact ⟨131, by { decide }, by { decide +kernel }⟩
  }
  rcases hex with ⟨fuel, hfl, hcert⟩
  rcases trieRefutePairW2_sound f 8 2 3 z_0 fuel [] hge (by { omega }) (Or.inl rfl)
    hf0 hf1 hfz0 (fun _ hz => nomatch hz) h_rec hcert with ⟨k, hk1, hk2, hk⟩
  exact ⟨k, hk1, by { omega }, hk⟩
}

/-- Kernel-Checked `{0, 1, 3, 5}` Zero-Skeleton `W = 2` Obstruction at `z_0 = 10` (`1,197` steps
at `fuel = 100` for `{1, 2}`-free, and `1,850` steps at `fuel = 65` for `{2, 3}`-free). -/
theorem pair_zero_skeleton_z10_obstruction (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf3 : f 3 = 0) (hf5 : f 5 = 0)
    (hf10 : f 10 = 0) (h_rec : IsVanEckFrom f 8) :
    (∃ k, 8 < k ∧ k ≤ 111 ∧ (f k = 1 ∨ f k = 2)) ∧
      (∃ k, 8 < k ∧ k ≤ 76 ∧ (f k = 2 ∨ f k = 3)) := by {
  have hzs : ∀ z ∈ ([3, 5] : List ℕ), z < 10 ∧ f z = 0 := fun z hz => by {
    rcases List.mem_cons.mp hz with rfl | htl
    · exact ⟨by { omega }, hf3⟩
    · rcases List.mem_singleton.mp htl with rfl
      exact ⟨by { omega }, hf5⟩
  }
  have hc12 : trieRefutePairW2 8 1 2 10 100 [3, 5] = true := by { decide +kernel }
  have hc23 : trieRefutePairW2 7 2 3 10 65 [3, 5] = true := by { decide +kernel }
  exact ⟨trieRefutePairW2_sound f 8 1 2 10 100 [3, 5] (by { omega }) (by { decide })
    (Or.inr rfl) hf0 hf1 hf10 hzs h_rec hc12,
    trieRefutePairW2_sound f 7 2 3 10 65 [3, 5] (by { omega }) (by { decide })
      (Or.inl rfl) hf0 hf1 hf10 hzs h_rec hc23⟩
}

/-- Pair-Excluded Zero-Cut Bridge to `vanEckNthTerm`: refuting `[3, 5]`-skeleton `W = 2` cuts for
all `z_0 ≥ 8` (`2 ∈ {a, b}`) forces `vanEckNthTerm` to hit `{a, b}` infinitely often. -/
theorem infinite_pair_of_w2_zero_cut_refuted (a b : ℕ) (h2 : a = 2 ∨ b = 2)
    (h_cut : ∀ z_0 ≥ 8, ∃ d fuel, z_0 + 1 + fuel ≤ 2 ^ d ∧
      trieRefutePairW2 d a b z_0 fuel [3, 5] = true) :
    ∀ N, ∃ m > N, vanEckNthTerm m = a ∨ vanEckNthTerm m = b := by {
  intro N
  rcases infinite_zeros_vanEck (max (N + 2) 7) with ⟨z_0, hz0_gt, hz0_zero⟩
  rcases h_cut z_0 (by { omega }) with ⟨d, fuel, hbnd, hcert⟩
  have hzs : ∀ z ∈ ([3, 5] : List ℕ), z < z_0 ∧ vanEckNthTerm z = 0 := fun z hz => by {
    rcases List.mem_cons.mp hz with rfl | htl
    · exact ⟨by { omega }, rfl⟩
    · rcases List.mem_singleton.mp htl with rfl
      exact ⟨by { omega }, rfl⟩
  }
  rcases trieRefutePairW2_sound vanEckNthTerm d a b z_0 fuel [3, 5] (by { omega }) hbnd h2
    rfl rfl hz0_zero hzs (vanEckNthTerm_isVanEckFrom (z_0 - 2)) hcert with ⟨k, hk_gt, _, hk⟩
  exact ⟨k, by { omega }, hk⟩
}

end R01Sub08
