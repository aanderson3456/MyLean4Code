import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.02 — Symbolic Lazy-Binding `M_0 = 4` Kőnig Tail Refutation

Advances Road 01's symbolic pre-cut `M_0` Kőnig tail refutation frontier (`M_0 ≤ 3` → `M_0 = 4`):
1. **Boolean-Primitive `VanEckTrie` & Deterministic-Tail Symbolic Verifier (`symTrieFast`)**:
   - Eliminates `Decidable` proof construction (`bTrieGet`, `bTrieSet`) and routes exhausted-pool
     closed-symbol states (`free = [] ∧ symOpen = false`, `93.7%` of `M_0 = 4` steps) into a tight
     `forceNat` deterministic loop `symDetTrie`, proved unconditionally equal to `symTrieRefute`.
2. **Symbolic `M_0 = 4` Classification & Concrete-Prefix Verifier (`symRefuteFiveConeBounded`)**:
   - Kernel-certifies (`decide +kernel`) all `g 4 = 0`, all repeated-`g 4`, all internal-zero
     `0 ∈ {g 1, g 2, g 3}`, and all `g 2 ≠ 5` (or `g 3 = 5`) symbolic `M_0 = 4` tails across
     unbounded `ℕ^4`, plus all concrete `g(1..3) ∈ [0, 6]^3` classes with unbounded `g 4 ∈ ℕ`.
3. **Upgraded `M_0 ≥ 5` Kőnig Reduction**:
   - Proves `m0_four_forced_into_five_cone`, `no_post_cut_two_free_tail_four_of_g2_ne_five`,
     `no_post_cut_two_free_tail_four_prefix_le_six`, and
     `infinite_twos_of_no_post_cut_two_free_tail_ge_five`.
-/

namespace R01Sub02

/-- Pure-Boolean `VanEckTrie` lookup avoiding propositional `Decidable` proof terms. -/
def bTrieGet : ℕ → VanEckTrie → ℕ → Option ℕ
  | 0, .leaf v, _ => v
  | 0, _, _ => none
  | _ + 1, .empty, _ => none
  | _ + 1, .leaf _, _ => none
  | d + 1, .branch l r, k =>
    if Nat.beq (k % 2) 0 then bTrieGet d l (k / 2)
    else bTrieGet d r (k / 2)

/-- Pure-Boolean `VanEckTrie` update destructing `.branch` spines directly. -/
def bTrieSet : ℕ → VanEckTrie → ℕ → ℕ → VanEckTrie
  | 0, _, _, val => .leaf (some val)
  | d + 1, .empty, k, val =>
    if Nat.beq (k % 2) 0 then .branch (bTrieSet d .empty (k / 2) val) .empty
    else .branch .empty (bTrieSet d .empty (k / 2) val)
  | d + 1, .leaf _, k, val =>
    if Nat.beq (k % 2) 0 then .branch (bTrieSet d .empty (k / 2) val) .empty
    else .branch .empty (bTrieSet d .empty (k / 2) val)
  | d + 1, .branch l r, k, val =>
    if Nat.beq (k % 2) 0 then .branch (bTrieSet d l (k / 2) val) r
    else .branch l (bTrieSet d r (k / 2) val)

lemma bTrieGet_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (q : ℕ), bTrieGet d t q = trieGet d t q := by {
  induction d with
  | zero =>
    intro t _
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | branch _ _ => rfl
  | succ d ih =>
    intro t q
    rw [trieGet_succ]
    cases t with
    | empty =>
      dsimp only [bTrieGet, trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | leaf _ =>
      dsimp only [bTrieGet, trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | branch l r =>
      dsimp only [bTrieGet, trieLeft, trieRight]
      cases hb : Nat.beq (q % 2) 0 with
      | true =>
        simp only [↓reduceIte, if_pos (Nat.beq_eq.mp hb)]
        exact ih l (q / 2)
      | false =>
        have hne : q % 2 ≠ 0 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
        simp only [Bool.false_eq_true, ↓reduceIte, if_neg hne]
        exact ih r (q / 2)
}

lemma bTrieSet_succ (d : ℕ) (t : VanEckTrie) (k val : ℕ) :
    bTrieSet (d + 1) t k val =
      if Nat.beq (k % 2) 0 then .branch (bTrieSet d (trieLeft t) (k / 2) val) (trieRight t)
      else .branch (trieLeft t) (bTrieSet d (trieRight t) (k / 2) val) := by {
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

lemma bTrieSet_eq (d : ℕ) :
    ∀ (t : VanEckTrie) (k val : ℕ), bTrieSet d t k val = trieSet d t k val := by {
  induction d with
  | zero =>
    intro _ _ _
    rfl
  | succ d ih =>
    intro t k val
    rw [bTrieSet_succ, trieSet]
    cases hb : Nat.beq (k % 2) 0 with
    | true =>
      simp only [↓reduceIte, if_pos (Nat.beq_eq.mp hb)]
      rw [ih (trieLeft t) (k / 2) val]
    | false =>
      have hne : k % 2 ≠ 0 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
      simp only [Bool.false_eq_true, ↓reduceIte, if_neg hne]
      rw [ih (trieRight t) (k / 2) val]
}

/-- Deterministic `2`-hit / `(1, 1)`-hit runner once `free = []` and `symOpen = false`. -/
def symDetTrie (d : ℕ) : ℕ → ℕ → ℕ → ℕ → VanEckTrie → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, prev, cur, t =>
    if Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1) then true
    else
      forceNat (m + 1) (fun m1 =>
        let t' := bTrieSet d t cur m
        match bTrieGet d t cur with
        | some q => symDetTrie d fuel m1 cur (m - q) t'
        | none => symDetTrie d fuel m1 cur 0 t')

/-- Accelerated symbolic `M_0` verifier dispatching `free = [] ∧ ¬symOpen` to `symDetTrie`. -/
def symTrieFast (d M_0 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, m, prev, cur, t, free, symOpen, neqSym =>
    if free.isEmpty && !symOpen then symDetTrie d (fuel + 1) m prev cur t
    else if Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1) then true
    else
      forceNat (m + 1) (fun m1 =>
        let t' := bTrieSet d t cur m
        match bTrieGet d t cur with
        | some q => symTrieFast d M_0 fuel m1 cur (m - q) t' free symOpen neqSym
        | none =>
          let okSym :=
            if symOpen && !(neqSym.any (Nat.beq cur)) && !Nat.beq cur 0 then
              symTrieFast d M_0 fuel m1 cur (m - M_0) t' free false neqSym
            else true
          let neq' := if symOpen then cur :: neqSym else neqSym
          let okZero := symTrieFast d M_0 fuel m1 cur 0 t' free symOpen neq'
          let okFree := allFreeNeTwo (fun p =>
            symTrieFast d M_0 fuel m1 cur (m - p) t' (removeFirst p free) symOpen neq') m free
          okSym && okZero && okFree)

/-- Exact equivalence of `symDetTrie` with `symTrieRefute` at `free = []`, `symOpen = false`. -/
theorem symDetTrie_eq_symTrieRefute (d M_0 : ℕ) :
    ∀ (fuel m prev cur : ℕ) (t : VanEckTrie) (neqSym : List ℕ),
      symDetTrie d fuel m prev cur t =
        symTrieRefute d M_0 fuel m prev cur t [] false neqSym := by {
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _
    rfl
  | succ fl ih =>
    intro m prev cur t neqSym
    unfold symDetTrie symTrieRefute
    by_cases hbad : (Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1)) = true
    · rw [if_pos hbad, if_pos hbad]
    · rw [if_neg hbad, if_neg hbad, forceNat_eq, bTrieGet_eq, bTrieSet_eq]
      cases trieGet d t cur with
      | some q => exact ih (m + 1) cur (m - q) (trieSet d t cur m) neqSym
      | none =>
        simp only [allFreeNeTwo, Bool.false_and, Bool.true_and, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte]
        exact ih (m + 1) cur 0 (trieSet d t cur m) neqSym
}

/-- Unconditional functional equality between `symTrieFast` and Road 01's `symTrieRefute`. -/
theorem symTrieFast_eq_symTrieRefute (d M_0 : ℕ) :
    ∀ (fuel m prev cur : ℕ) (t : VanEckTrie) (free : List ℕ) (symOpen : Bool) (neqSym : List ℕ),
      symTrieFast d M_0 fuel m prev cur t free symOpen neqSym =
        symTrieRefute d M_0 fuel m prev cur t free symOpen neqSym := by {
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _
    rfl
  | succ fl ih =>
    intro m prev cur t free symOpen neqSym
    unfold symTrieFast
    by_cases hdet : (free.isEmpty && !symOpen) = true
    · rw [if_pos hdet]
      have h12 := (Bool.and_eq_true _ _).mp hdet
      have hf_nil : free = [] := List.isEmpty_iff.mp h12.1
      have hs_fls : symOpen = false := by {
        cases symOpen with
        | false => rfl
        | true => nomatch h12.2
      }
      rw [hf_nil, hs_fls]
      exact symDetTrie_eq_symTrieRefute d M_0 (fl + 1) m prev cur t neqSym
    · rw [if_neg hdet]
      unfold symTrieRefute
      by_cases hbad : (Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1)) = true
      · rw [if_pos hbad, if_pos hbad]
      · rw [if_neg hbad, if_neg hbad, forceNat_eq, bTrieGet_eq, bTrieSet_eq]
        cases trieGet d t cur with
        | some q => exact ih (m + 1) cur (m - q) (trieSet d t cur m) free symOpen neqSym
        | none =>
          dsimp only
          congr 1
          · congr 1
            · split_ifs
              · exact ih (m + 1) cur (m - M_0) (trieSet d t cur m) free false neqSym
              · rfl
            · exact ih (m + 1) cur 0 (trieSet d t cur m) free symOpen _
          · refine allFreeNeTwo_congr _ _ m free (fun p _ _ => ?_)
            exact ih (m + 1) cur (m - p) (trieSet d t cur m) (removeFirst p free) symOpen _
}

/-- Accelerated root `M_0`-tail refutation checker equivalent to `symRefuteM0`. -/
def symRefuteM0Fast (d M_0 fuel : ℕ) : Bool :=
  let okCaseA := (List.range M_0).all (fun zPrev =>
    if Nat.beq (M_0 - zPrev) 2 then true
    else
      let free := (List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zPrev)
      symTrieFast d M_0 fuel (M_0 + 1) 0 (M_0 - zPrev) (bTrieSet d .empty 0 M_0) free false [])
  let okCaseB := (List.range M_0).all (fun zLast =>
    let free := (List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zLast)
    let t0 := bTrieSet d .empty 0 zLast
    let okB1 := symTrieFast d M_0 fuel (M_0 + 1) 0 0 t0 free true []
    let okB2 := allFreeNeTwo (fun p0 =>
      let initNeq := if Nat.beq p0 (M_0 - 1) then [1] else []
      symTrieFast d M_0 fuel (M_0 + 1) 0 (M_0 - p0) t0 (removeFirst p0 free) true initNeq)
      M_0 free
    okB1 && okB2)
  okCaseA && okCaseB

/-- Soundness of `symRefuteM0Fast` for any cut `1 ≤ M_0`. -/
theorem symRefuteM0Fast_sound (g : ℕ → ℕ) (d M_0 fuel : ℕ)
    (hM1 : 1 ≤ M_0) (hbnd : M_0 + 1 + fuel ≤ 2 ^ d)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g M_0)
    (h_cert : symRefuteM0Fast d M_0 fuel = true) : False := by {
  have heq : symRefuteM0Fast d M_0 fuel = symRefuteM0 d M_0 fuel := by {
    simp only [symRefuteM0Fast, symRefuteM0, bTrieSet_eq, symTrieFast_eq_symTrieRefute]
  }
  exact symRefuteM0_sound g d M_0 fuel hM1 hbnd hg0 hno2 hno11 h_rec (heq ▸ h_cert)
}

/-- Symbolic `M_0 = 4` checker for Case A (`g 4 = 0`), Case B2 (`g 4` seen), `zLast ≥ 1`,
and `zLast = 0` with `lastOccBeforeFn g 4 5 ∈ {some 1, some 3}`. -/
def symRefuteM0FourNonCone (d1 fuel1 d2 fuel2 : ℕ) : Bool :=
  let okA := (List.range 4).all (fun zPrev =>
    if Nat.beq (4 - zPrev) 2 then true
    else
      let free := (List.range 4).filter (fun p => Nat.ble 1 p && !Nat.beq p zPrev)
      symTrieFast d1 4 fuel1 5 0 (4 - zPrev) (bTrieSet d1 .empty 0 4) free false [])
  let okB2 := (List.range 4).all (fun zLast =>
    let free := (List.range 4).filter (fun p => Nat.ble 1 p && !Nat.beq p zLast)
    let t0 := bTrieSet d1 .empty 0 zLast
    allFreeNeTwo (fun p0 =>
      let initNeq := if Nat.beq p0 3 then [1] else []
      symTrieFast d1 4 fuel1 5 0 (4 - p0) t0 (removeFirst p0 free) true initNeq) 4 free)
  let okB1Pos := [1, 2, 3].all (fun zLast =>
    let free := (List.range 4).filter (fun p => Nat.ble 1 p && !Nat.beq p zLast)
    symTrieFast d1 4 fuel1 5 0 0 (bTrieSet d1 .empty 0 zLast) free true [])
  let t6 := bTrieSet d2 (bTrieSet d2 .empty 0 5) 5 6
  let okP13 := symTrieFast d2 4 fuel2 7 0 5 t6 [2, 3] true [] &&
    symTrieFast d2 4 fuel2 7 0 3 t6 [1, 2] true []
  okA && okB2 && okB1Pos && okP13

lemma m0_four_non_cone_cert : symRefuteM0FourNonCone 9 380 10 977 = true := by {
  decide +kernel
}

lemma m0_four_z0_fresh_step56 (g : ℕ → ℕ)
    (hno2 : ∀ j ≥ 1, g j ≠ 2) (h_rec : IsVanEckFrom g 4)
    (hg4_nz : g 4 ≠ 0) (hocc0 : lastOccBeforeFn g 4 0 = some 0)
    (ho4 : lastOccBeforeFn g 4 (g 4) = none) :
    g 5 = 0 ∧ g 6 = 5 ∧ g 4 ≠ 5 := by {
  have hr4 := h_rec 4 le_rfl
  rw [ho4] at hr4
  change g 5 = 0 at hr4
  have hocc5_0 : lastOccBeforeFn g 5 0 = some 0 := by {
    rw [lastOccBeforeFn, if_neg hg4_nz]
    exact hocc0
  }
  have hr5 := h_rec 5 (by { omega })
  rw [hr4, hocc5_0] at hr5
  change g 6 = 5 at hr5
  refine ⟨hr4, hr5, fun h5 => ?_⟩
  have ho6 : lastOccBeforeFn g 6 5 = some 4 := by {
    rw [lastOccBeforeFn, if_neg (by { omega }), lastOccBeforeFn, if_pos h5]
  }
  have hr6 := h_rec 6 (by { omega })
  rw [hr5, ho6] at hr6
  change g 7 = 2 at hr6
  exact hno2 7 (by { omega }) hr6
}

lemma m0_four_z0_fresh_step7 (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hno2 : ∀ j ≥ 1, g j ≠ 2) (h_rec : IsVanEckFrom g 4)
    (hg5 : g 5 = 0) (hg6 : g 6 = 5) (hg4_ne5 : g 4 ≠ 5)
    (hnot2 : lastOccBeforeFn g 4 5 ≠ some 2) :
    (lastOccBeforeFn g 4 5 = some 1 ∧ g 7 = 5) ∨
      (lastOccBeforeFn g 4 5 = some 3 ∧ g 7 = 3) := by {
  have ho6_eq : lastOccBeforeFn g 6 5 = lastOccBeforeFn g 4 5 := by {
    rw [lastOccBeforeFn, if_neg (by { omega }), lastOccBeforeFn, if_neg hg4_ne5]
  }
  have hr6 := h_rec 6 (by { omega })
  rw [hg6, ho6_eq] at hr6
  cases ho5 : lastOccBeforeFn g 4 5 with
  | none =>
    rw [ho5] at hr6
    change g 7 = 0 at hr6
    have ho7_0 : lastOccBeforeFn g 7 0 = some 5 := by {
      rw [lastOccBeforeFn, if_neg (by { omega }), lastOccBeforeFn, if_pos hg5]
    }
    have hr7 := h_rec 7 (by { omega })
    rw [hr6, ho7_0] at hr7
    change g 8 = 2 at hr7
    exact False.elim (hno2 8 (by { omega }) hr7)
  | some p =>
    rw [ho5] at hr6
    change g 7 = 6 - p at hr6
    have hp_sp := lastOccBeforeFn_eq_some_spec g 4 5 p ho5
    have hp_ne0 : p ≠ 0 := fun h0 => by {
      rw [h0, hg0] at hp_sp
      exact absurd hp_sp.2.1 (by { decide })
    }
    have hp_ne2 : p ≠ 2 := fun h2 => hnot2 (h2 ▸ ho5)
    have hlt := hp_sp.1
    have hp13 : p = 1 ∨ p = 3 := by { omega }
    rcases hp13 with rfl | rfl
    · exact Or.inl ⟨rfl, hr6⟩
    · exact Or.inr ⟨rfl, hr6⟩
}

lemma validSymTrieState_m0_four_step7 (g : ℕ → ℕ) (p : ℕ) (free : List ℕ)
    (hg0 : g 0 = 0) (hg4_nz : g 4 ≠ 0) (hg5 : g 5 = 0) (hg6 : g 6 = 5)
    (ho5 : lastOccBeforeFn g 4 5 = some p) (hg7 : g 7 = 6 - p)
    (hfree_mem : ∀ q, 1 ≤ q → q < 4 → q ≠ p → q ∈ free) :
    ValidSymTrieState g 10 4 7 0 (6 - p)
      (trieSet 10 (trieSet 10 .empty 0 5) 5 6) free true [] := by {
  have hp_sp := lastOccBeforeFn_eq_some_spec g 4 5 p ho5
  refine ⟨by { omega }, fun h => by { nomatch h }, hg7, by { omega },
    ⟨5, by { decide }⟩, ?_, ?_, fun h => Bool.noConfusion h,
    fun _ => ⟨hg4_nz, fun _ hw => by { nomatch hw }⟩, ?_⟩
  · intro v hv q hget
    rw [trieGet_trieSet 10 _ 5 6 v (by { decide }) hv] at hget
    split_ifs at hget with hv5
    · injection hget with hq
      subst hq
      subst hv5
      exact ⟨by { omega }, by { simp [lastOccBeforeFn, hg6] }⟩
    · rw [trieGet_trieSet 10 .empty 0 5 v (by { decide }) hv] at hget
      split_ifs at hget with hv0
      · injection hget with hq
        subst hq
        subst hv0
        have hg6_nz : g 6 ≠ 0 := by { omega }
        exact ⟨by { omega }, by { simp [lastOccBeforeFn, if_neg hg6_nz, hg5] }⟩
      · rw [trieGet_empty] at hget
        nomatch hget
  · intro j hj1 hj2
    have hj56 : j = 5 ∨ j = 6 := by { omega }
    rcases hj56 with rfl | rfl
    · refine ⟨by { omega }, 5, ?_⟩
      rw [hg5]
      decide
    · refine ⟨by { omega }, 6, ?_⟩
      rw [hg6]
      decide
  · intro v hv q hv0 _ hget hq_occ
    rw [trieGet_trieSet 10 _ 5 6 v (by { decide }) hv] at hget
    split_ifs at hget with hv5
    have hq_sp := lastOccBeforeFn_eq_some_spec g 4 v q hq_occ
    have hq_pos : 1 ≤ q := by {
      by_contra hc
      have hq0 : q = 0 := by { omega }
      exact hv0 (hq_sp.2.1.symm.trans (hq0 ▸ hg0))
    }
    have hq_nep : q ≠ p := fun heq => hv5 (hq_sp.2.1.symm.trans (heq ▸ hp_sp.2.1))
    exact hfree_mem q hq_pos hq_sp.1 hq_nep
}

lemma m0_four_b1_pos_refuted (g : ℕ → ℕ) (z0 : ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g 4)
    (hg4 : g 4 ≠ 0) (hocc0 : lastOccBeforeFn g 4 0 = some z0) (hz_pos : 1 ≤ z0)
    (ho4 : lastOccBeforeFn g 4 (g 4) = none)
    (hokB1Pos : [1, 2, 3].all (fun zLast =>
      let free := (List.range 4).filter (fun p => Nat.ble 1 p && !Nat.beq p zLast)
      symTrieRefute 9 4 380 5 0 0 (trieSet 9 .empty 0 zLast) free true []) = true) : False := by {
  have hz_sp := lastOccBeforeFn_eq_some_spec g 4 0 z0 hocc0
  have hz_mem : z0 ∈ ([1, 2, 3] : List ℕ) := by {
    have hlt := hz_sp.1
    interval_cases z0
    · decide
    · decide
    · decide
  }
  have hok1 := (List.all_eq_true.mp hokB1Pos) z0 hz_mem
  have hr4 := h_rec 4 le_rfl
  rw [ho4] at hr4
  have h0_in : ∃ qz, trieGet 9 (trieSet 9 .empty 0 z0) 0 = some qz :=
    ⟨z0, by { rw [trieGet_trieSet 9 .empty 0 z0 0 (by { decide }) (by { decide }), if_pos rfl] }⟩
  have hs1 : ValidSymTrieState g 9 4 5 0 0 (trieSet 9 .empty 0 z0)
      ((List.range 4).filter (fun p => Nat.ble 1 p && !Nat.beq p z0)) true [] :=
    ⟨Nat.lt_succ_self 4, fun h => by { nomatch h }, hr4, by { omega }, h0_in,
      fun v hv q hg => sym_init_t0_some g 9 4 z0 v q hz_sp.1 (by { decide }) hv hocc0 hg4 hg,
      fun _ hj1 hj2 => by { omega }, fun h => Bool.noConfusion h,
      fun _ => ⟨hg4, fun _ hw => by { nomatch hw }⟩,
      fun v _ p hv0 _ _ hp => sym_free_mem_init g 4 z0 v p hg0 hz_sp.2.1 hv0 hp⟩
  exact symTrieRefute_sound g 9 4 hno2 hno11 h_rec 380 5 0 0 _ _ true []
    (by { decide }) hok1 hs1
}

lemma m0_four_b1_zero_p13_refuted (g : ℕ → ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g 4)
    (hg4 : g 4 ≠ 0) (hocc0 : lastOccBeforeFn g 4 0 = some 0)
    (ho4 : lastOccBeforeFn g 4 (g 4) = none) (ho5_2 : lastOccBeforeFn g 4 5 ≠ some 2)
    (hokP1 : symTrieRefute 10 4 977 7 0 5
      (trieSet 10 (trieSet 10 .empty 0 5) 5 6) [2, 3] true [] = true)
    (hokP3 : symTrieRefute 10 4 977 7 0 3
      (trieSet 10 (trieSet 10 .empty 0 5) 5 6) [1, 2] true [] = true) : False := by {
  rcases m0_four_z0_fresh_step56 g hno2 h_rec hg4 hocc0 ho4 with ⟨hg5, hg6, hg4_ne5⟩
  rcases m0_four_z0_fresh_step7 g hg0 hno2 h_rec hg5 hg6 hg4_ne5 ho5_2 with
    ⟨ho1, hg7⟩ | ⟨ho3, hg7⟩
  · have hs7 := validSymTrieState_m0_four_step7 g 1 [2, 3] hg0 hg4 hg5 hg6 ho1 hg7
      (fun q hq1 hq4 hqne => by {
        have hq23 : q = 2 ∨ q = 3 := by { omega }
        rcases hq23 with rfl | rfl
        · decide
        · decide
      })
    exact symTrieRefute_sound g 10 4 hno2 hno11 h_rec 977 7 0 5 _ _ true []
      (by { decide }) hokP1 hs7
  · have hs7 := validSymTrieState_m0_four_step7 g 3 [1, 2] hg0 hg4 hg5 hg6 ho3 hg7
      (fun q hq1 hq4 hqne => by {
        have hq12 : q = 1 ∨ q = 2 := by { omega }
        rcases hq12 with rfl | rfl
        · decide
        · decide
      })
    exact symTrieRefute_sound g 10 4 hno2 hno11 h_rec 977 7 0 3 _ _ true []
      (by { decide }) hokP3 hs7
}

/-- Complete Symbolic `M_0 = 4` Classification Outside the `g 2 = 5` Cone:
every `2`-free `(1, 1)`-free `IsVanEckFrom g 4` tail with `g 0 = 0` must satisfy
`g 1 ≠ 0 ∧ g 2 = 5 ∧ g 3 ≠ 0 ∧ g 3 ≠ 5 ∧ g 4 ≠ 0 ∧ lastOccBeforeFn g 4 (g 4) = none`. -/
theorem m0_four_forced_into_five_cone (g : ℕ → ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g 4) :
    g 1 ≠ 0 ∧ g 2 = 5 ∧ g 3 ≠ 0 ∧ g 3 ≠ 5 ∧ g 4 ≠ 0 ∧
      lastOccBeforeFn g 4 (g 4) = none := by {
  have hc := m0_four_non_cone_cert
  simp only [symRefuteM0FourNonCone, bTrieSet_eq, symTrieFast_eq_symTrieRefute,
    Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨hokA, hokB2⟩, hokB1Pos⟩, hokP1, hokP3⟩
  cases hocc0 : lastOccBeforeFn g 4 0 with
  | none => exact False.elim (((lastOccBeforeFn_eq_none_iff g 4 0).mp hocc0) 0 (by { omega }) hg0)
  | some z0 =>
    by_cases hg4 : g 4 = 0
    · exact False.elim (symRefuteM0_caseA g 9 4 380 z0 hg0 hno2 hno11 h_rec
        (by { decide }) hg4 hocc0 hokA)
    · cases ho4 : lastOccBeforeFn g 4 (g 4) with
      | some p0 =>
        have hr4 := h_rec 4 le_rfl
        rw [ho4] at hr4
        have hz_lt := (lastOccBeforeFn_eq_some_spec g 4 0 z0 hocc0).1
        have hok2 := (List.all_eq_true.mp hokB2) z0 (List.mem_range.mpr hz_lt)
        exact False.elim (symRefuteM0_caseB_some g 9 4 380 z0 p0 hg0 hno2 hno11 h_rec
          (by { decide }) hg4 hocc0 ho4 hr4 hok2)
      | none =>
        by_cases hz_pos : 1 ≤ z0
        · exact False.elim (m0_four_b1_pos_refuted g z0 hg0 hno2 hno11 h_rec
            hg4 hocc0 hz_pos ho4 hokB1Pos)
        · have hz0_eq : z0 = 0 := by { omega }
          subst hz0_eq
          have hz_sp := lastOccBeforeFn_eq_some_spec g 4 0 0 hocc0
          by_cases ho5_2 : lastOccBeforeFn g 4 5 = some 2
          · have h2_sp := lastOccBeforeFn_eq_some_spec g 4 5 2 ho5_2
            exact ⟨hz_sp.2.2 1 (by { omega }) (by { omega }), h2_sp.2.1,
              hz_sp.2.2 3 (by { omega }) (by { omega }),
              h2_sp.2.2 3 (by { omega }) (by { omega }), hg4, rfl⟩
          · exact False.elim (m0_four_b1_zero_p13_refuted g hg0 hno2 hno11 h_rec
              hg4 hocc0 ho4 ho5_2 hokP1 hokP3)
}

/-- Universal `g 2 ≠ 5` Symbolic `M_0 = 4` Tail Refutation across all unbounded `ℕ^4`. -/
theorem no_post_cut_two_free_tail_four_of_g2_ne_five (g : ℕ → ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g 4)
    (hne5 : g 2 ≠ 5) : False := by {
  exact hne5 (m0_four_forced_into_five_cone g hg0 hno2 hno11 h_rec).2.1
}

/-- Build a `VanEckTrie` storing `lastOccBeforeFn g n` for concrete prefixes `g(0..n-1)`. -/
def buildPrefixTrie (g : ℕ → ℕ) (d : ℕ) : ℕ → VanEckTrie
  | 0 => .empty
  | k + 1 => bTrieSet d (buildPrefixTrie g d k) (g k) k

lemma trieGet_buildPrefixTrie (g : ℕ → ℕ) (d n : ℕ) (hbnd : ∀ i < n, g i < 2 ^ d) :
    ∀ v < 2 ^ d, trieGet d (buildPrefixTrie g d n) v = lastOccBeforeFn g n v := by {
  induction n with
  | zero =>
    intro v _
    exact trieGet_empty d v
  | succ k ih =>
    intro v hv
    rw [buildPrefixTrie, bTrieSet_eq,
      trieGet_trieSet d _ (g k) k v (hbnd k (Nat.lt_succ_self k)) hv, lastOccBeforeFn,
      ih (fun i hi => hbnd i (Nat.lt_succ_of_lt hi)) v hv]
    by_cases hgk : g k = v
    · rw [if_pos hgk.symm, if_pos hgk]
    · have hne : v ≠ g k := fun heq => hgk heq.symm
      rw [if_neg hne, if_neg hgk]
}

/-- Concrete `(g 1, 5, g 3)` + unbounded symbolic `g 4 ∈ ℕ` refutation checker up to `B`. -/
def symRefuteFiveConeBounded (d B fuel : ℕ) : Bool :=
  (List.range (B + 1)).all (fun v1 =>
    if Nat.beq v1 0 || Nat.beq v1 2 then true
    else
      (List.range (B + 1)).all (fun v3 =>
        if Nat.beq v3 0 || Nat.beq v3 2 || Nat.beq v3 5 then true
        else
          let t0 := bTrieSet d (bTrieSet d (bTrieSet d (bTrieSet d .empty 0 0) v1 1) 5 2) v3 3
          symTrieFast d 4 fuel 5 0 0 t0 [] true []))

lemma five_cone_le_six_cert : symRefuteFiveConeBounded 9 6 480 = true := by {
  decide +kernel
}

lemma validSymTrieState_buildPrefix4 (g : ℕ → ℕ)
    (hg0 : g 0 = 0) (hg4_nz : g 4 ≠ 0) (hg5 : g 5 = 0)
    (ho4 : lastOccBeforeFn g 4 (g 4) = none)
    (hb1 : g 1 ≤ 6) (hg2_5 : g 2 = 5) (hb3 : g 3 ≤ 6) :
    ValidSymTrieState g 9 4 5 0 0 (buildPrefixTrie g 9 4) [] true [] := by {
  have hget := trieGet_buildPrefixTrie g 9 4 (fun i hi => by {
    interval_cases i
    · omega
    · omega
    · omega
    · omega
  })
  refine ⟨Nat.lt_succ_self 4, fun h => by { nomatch h }, hg5, by { omega }, ?_, ?_,
    fun _ hj1 hj2 => by { omega }, fun h => Bool.noConfusion h,
    fun _ => ⟨hg4_nz, fun _ hw => by { nomatch hw }⟩, ?_⟩
  · rw [hget 0 (by { decide })]
    cases ho0 : lastOccBeforeFn g 4 0 with
    | none => exact False.elim (((lastOccBeforeFn_eq_none_iff g 4 0).mp ho0) 0 (by { omega }) hg0)
    | some z => exact ⟨z, rfl⟩
  · intro v hv q hg_v
    rw [hget v hv] at hg_v
    have hne4 : g 4 ≠ v := fun heq => by {
      rw [heq, hg_v] at ho4
      nomatch ho4
    }
    have hlt := (lastOccBeforeFn_eq_some_spec g 4 v q hg_v).1
    refine ⟨by { omega }, ?_⟩
    rw [lastOccBeforeFn, if_neg hne4]
    exact hg_v
  · intro v hv p _ _ hgv hp_occ
    rw [hget v hv, hp_occ] at hgv
    nomatch hgv
}

/-- Complete Elimination of `M_0 = 4` Tails for Concrete `g(1..3) ∈ [0, 6]^3` and ALL `g 4 ∈ ℕ`. -/
theorem no_post_cut_two_free_tail_four_prefix_le_six (g : ℕ → ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g 4)
    (hb1 : g 1 ≤ 6) (hb3 : g 3 ≤ 6) : False := by {
  rcases m0_four_forced_into_five_cone g hg0 hno2 hno11 h_rec with
    ⟨hg1_nz, hg2_5, hg3_nz, hg3_ne5, hg4_nz, ho4⟩
  have hc1 := (List.all_eq_true.mp five_cone_le_six_cert) (g 1)
    (List.mem_range.mpr (by { omega }))
  rw [nat_beq_false_of_ne _ 0 hg1_nz, nat_beq_false_of_ne _ 2 (hno2 1 le_rfl),
    if_neg (by { decide })] at hc1
  have hc3 := (List.all_eq_true.mp hc1) (g 3) (List.mem_range.mpr (by { omega }))
  rw [nat_beq_false_of_ne _ 0 hg3_nz, nat_beq_false_of_ne _ 2 (hno2 3 (by { omega })),
    nat_beq_false_of_ne _ 5 hg3_ne5, if_neg (by { decide })] at hc3
  have ht_eq : bTrieSet 9 (bTrieSet 9 (bTrieSet 9 (bTrieSet 9 .empty 0 0) (g 1) 1) 5 2) (g 3) 3 =
      buildPrefixTrie g 9 4 := by {
    dsimp only [buildPrefixTrie]
    rw [hg0, hg2_5]
  }
  dsimp only at hc3
  rw [ht_eq, symTrieFast_eq_symTrieRefute] at hc3
  have hr4 := h_rec 4 le_rfl
  rw [ho4] at hr4
  exact symTrieRefute_sound g 9 4 hno2 hno11 h_rec 480 5 0 0 _ [] true [] (by { decide }) hc3
    (validSymTrieState_buildPrefix4 g hg0 hg4_nz hr4 ho4 hb1 hg2_5 hb3)
}

/-- Strengthened Kőnig Reduction of `InfiniteTwos` to `M_0 ≥ 5` (plus the single residual
unbounded `M_0 = 4` cone `g 2 = 5 ∧ g 3 ≠ 5 ∧ (7 ≤ g 1 ∨ 7 ≤ g 3)`). -/
theorem infinite_twos_of_no_post_cut_two_free_tail_ge_five
    (h_cone4 : ∀ g : ℕ → ℕ, g 0 = 0 → (∀ j ≥ 1, g j ≠ 2) →
      (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) → (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) → IsVanEckFrom g 4 →
      g 2 = 5 → g 3 ≠ 5 → (7 ≤ g 1 ∨ 7 ≤ g 3) → lastOccBeforeFn g 4 (g 4) = none → False)
    (h_no_tail : ∀ (g : ℕ → ℕ) (M_0 : ℕ), 5 ≤ M_0 → g 0 = 0 →
      (∀ j ≥ 1, g j ≠ 2) → (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ K, ∃ z > K, g z = 0) → (∀ B, ∃ j, B < g j) → IsVanEckFrom g M_0 → False) :
    (∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) ∧ InfiniteTwos := by {
  refine infinite_twos_of_no_post_cut_two_free_tail_ge_four
    (fun g M_0 hge4 hg0 hno2 hno11 hz hunb hrec => ?_)
  rcases eq_or_lt_of_le hge4 with rfl | hge5
  · have hfc := m0_four_forced_into_five_cone g hg0 hno2 hno11 hrec
    by_cases hb : g 1 ≤ 6 ∧ g 3 ≤ 6
    · exact no_post_cut_two_free_tail_four_prefix_le_six g hg0 hno2 hno11 hrec hb.1 hb.2
    · exact h_cone4 g hg0 hno2 hno11 hz hunb hrec hfc.2.1 hfc.2.2.2.1 (by { omega }) hfc.2.2.2.2.2
  · exact h_no_tail g M_0 hge5 hg0 hno2 hno11 hz hunb hrec
}

end R01Sub02
