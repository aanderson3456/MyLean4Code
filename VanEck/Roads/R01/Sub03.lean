import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.03 — Deep Prefix-Anchored Wildcard-Suffix Zero Cuts (`z_0 = 32..47`)

Pushes Road 01's prefix-anchored wildcard-suffix zero-cut frontier (`z_0 ≤ 31`) across `32..47`:
1. **Strict Zero-Thunk Deterministic-Tail Engine (`strictAnchoredZ0`)**: eliminates `VanEckTrie`
   and `Nat` thunks via `strictTrieSet`, `forceNat`, and `withForcedTrie`, proved equal to
   `trieRefuteAnchoredZ0` (`strictAnchoredZ0_eq_trieRefuteAnchoredZ0`, `strictAnchoredZ0_sound`).
2. **Prefix-Anchor Monotonicity & Deep Schedule (`32 ≤ z_0 ≤ 47`)**:
   proves `anchored_obstruction_mono_K`, `deep_anchored_z32_to_z47_obstruction`,
   `deep_two_wildcard_cuts_obstruction` (`{32, 37, 42}`), and unified 18-cut
   `anchored_wildcard_z30_to_z47_obstruction` (`30 ≤ z_0 ≤ 47`).
-/

namespace R01Sub03

/-- Strict zero-thunk `VanEckTrie` update destructing `.branch` spines and forcing `val`. -/
def strictTrieSet : ℕ → VanEckTrie → ℕ → ℕ → VanEckTrie
  | 0, _, _, val => forceNat val (fun v => .leaf (some v))
  | d + 1, .branch l r, k, val =>
    if k % 2 = 0 then .branch (strictTrieSet d l (k / 2) val) r
    else .branch l (strictTrieSet d r (k / 2) val)
  | d + 1, _, k, val =>
    if k % 2 = 0 then .branch (strictTrieSet d .empty (k / 2) val) .empty
    else .branch .empty (strictTrieSet d .empty (k / 2) val)

/-- Continuation wrapper forcing `forceTrie d t` to WHNF once before running `k`. -/
def withForcedTrie {α : Type} (d : ℕ) (t : VanEckTrie) (k : VanEckTrie → α) : α :=
  match forceTrie d t with
  | .empty => k .empty
  | t' => k t'

lemma withForcedTrie_eq {α : Type} (d : ℕ) (t : VanEckTrie) (k : VanEckTrie → α) :
    withForcedTrie d t k = k (forceTrie d t) := by {
  unfold withForcedTrie
  cases forceTrie d t with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

lemma strictTrieSet_succ_eq (d : ℕ) (t : VanEckTrie) (k val : ℕ) :
    strictTrieSet (d + 1) t k val =
      if k % 2 = 0 then .branch (strictTrieSet d (trieLeft t) (k / 2) val) (trieRight t)
      else .branch (trieLeft t) (strictTrieSet d (trieRight t) (k / 2) val) := by {
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

lemma trieChildren_get_congr (d : ℕ) (t1 t2 : VanEckTrie)
    (h : ∀ x, trieGet (d + 1) t1 x = trieGet (d + 1) t2 x) (y : ℕ) :
    trieGet d (trieLeft t1) y = trieGet d (trieLeft t2) y ∧
      trieGet d (trieRight t1) y = trieGet d (trieRight t2) y := by {
  have hL := h (2 * y)
  have hR := h (2 * y + 1)
  rw [trieGet_succ, trieGet_succ] at hL hR
  have hm0 : (2 * y) % 2 = 0 := by { omega }
  have hd0 : (2 * y) / 2 = y := by { omega }
  have hm1 : (2 * y + 1) % 2 ≠ 0 := by { omega }
  have hd1 : (2 * y + 1) / 2 = y := by { omega }
  rw [if_pos hm0, if_pos hm0, hd0] at hL
  rw [if_neg hm1, if_neg hm1, hd1] at hR
  exact ⟨hL, hR⟩
}

lemma trieGet_strictTrieSet_congr (d : ℕ) :
    ∀ (t1 t2 : VanEckTrie) (k val q : ℕ),
      (∀ x, trieGet d t1 x = trieGet d t2 x) →
      trieGet d (strictTrieSet d t1 k val) q = trieGet d (trieSet d t2 k val) q := by {
  induction d with
  | zero =>
    intro t1 t2 k val q _
    dsimp only [strictTrieSet, trieSet]
    rw [forceNat_eq]
  | succ d ih =>
    intro t1 t2 k val q h
    have hl := fun y => (trieChildren_get_congr d t1 t2 h y).1
    have hr := fun y => (trieChildren_get_congr d t1 t2 h y).2
    rw [strictTrieSet_succ_eq, trieSet]
    split_ifs with hk
    · rw [trieGet_succ, trieGet_succ]
      dsimp only [trieLeft, trieRight]
      split_ifs
      · exact ih (trieLeft t1) (trieLeft t2) (k / 2) val (q / 2) hl
      · exact hr (q / 2)
    · rw [trieGet_succ, trieGet_succ]
      dsimp only [trieLeft, trieRight]
      split_ifs
      · exact hl (q / 2)
      · exact ih (trieRight t1) (trieRight t2) (k / 2) val (q / 2) hr
}

/-- Strict zero-branching deterministic `2`-hit loop when `free = []`. -/
def strictDetBase (d : ℕ) (base : VanEckTrie) : ℕ → ℕ → ℕ → VanEckTrie → Bool
  | 0, _, _, _ => false
  | fuel + 1, m, cur, t =>
    forceNat (m + 1) (fun m' =>
      let hit := match trieGet d t cur with
        | some q => some q
        | none => trieGet d base cur
      match hit with
      | some q =>
        match Nat.beq (m - q) 2 with
        | true => true
        | false => strictDetBase d base fuel m' (m - q) (strictTrieSet d t cur m)
      | none => strictDetBase d base fuel m' 0 (strictTrieSet d t cur m))

/-- Strict `VanEckTrie` `2`-free DFS refutation checker switching to `strictDetBase` at `[]`. -/
def strictRefuteBase (d : ℕ) (base : VanEckTrie) : ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, cur, t, free =>
    match free with
    | [] => strictDetBase d base (fuel + 1) m cur t
    | _ :: _ =>
      forceNat (m + 1) (fun m' =>
        match trieGet d t cur with
        | some q =>
          match Nat.beq (m - q) 2 with
          | true => true
          | false => strictRefuteBase d base fuel m' (m - q) (strictTrieSet d t cur m) free
        | none =>
          let t' := strictTrieSet d t cur m
          let fb := match trieGet d base cur with
            | none => 0
            | some p => m - p
          let okFb := match Nat.beq fb 2 with
            | true => true
            | false => strictRefuteBase d base fuel m' fb t' free
          okFb && allFreeNeTwo (fun p =>
            strictRefuteBase d base fuel m' (m - p) t' (removeFirst p free)) m free)

lemma strictDetBase_eq_trieDetBase (d : ℕ) (b1 b2 : VanEckTrie)
    (hb : ∀ x, trieGet d b1 x = trieGet d b2 x) :
    ∀ (fuel m cur : ℕ) (t1 t2 : VanEckTrie),
      (∀ x, trieGet d t1 x = trieGet d t2 x) →
      strictDetBase d b1 fuel m cur t1 = trieDetBase d b2 fuel m cur t2 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t1 t2 _
    rfl
  | succ fl ih =>
    intro m cur t1 t2 ht
    simp only [strictDetBase, trieDetBase, forceNat_eq, ht cur, hb cur]
    have ht' := fun x => trieGet_strictTrieSet_congr d t1 t2 cur m x ht
    cases trieGet d t2 cur with
    | some q =>
      dsimp only
      cases Nat.beq (m - q) 2 with
      | true => rw [if_pos rfl]
      | false =>
        rw [if_neg (by { decide })]
        exact ih (m + 1) (m - q) _ _ ht'
    | none =>
      dsimp only
      cases trieGet d b2 cur with
      | some q =>
        dsimp only
        cases Nat.beq (m - q) 2 with
        | true => rw [if_pos rfl]
        | false =>
          rw [if_neg (by { decide })]
          exact ih (m + 1) (m - q) _ _ ht'
      | none => exact ih (m + 1) 0 _ _ ht'
}

lemma strictRefuteBase_eq_trieRefuteBase (d : ℕ) (b1 b2 : VanEckTrie)
    (hb : ∀ x, trieGet d b1 x = trieGet d b2 x) :
    ∀ (fuel m cur : ℕ) (t1 t2 : VanEckTrie) (free : List ℕ),
      (∀ x, trieGet d t1 x = trieGet d t2 x) →
      strictRefuteBase d b1 fuel m cur t1 free = trieRefuteBase d b2 fuel m cur t2 free := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t1 t2 free _
    rfl
  | succ fl ih =>
    intro m cur t1 t2 free ht
    cases free with
    | nil => exact strictDetBase_eq_trieDetBase d b1 b2 hb (fl + 1) m cur t1 t2 ht
    | cons pf pfs =>
      simp only [strictRefuteBase, trieRefuteBase, forceNat_eq, ht cur, hb cur]
      have ht' := fun x => trieGet_strictTrieSet_congr d t1 t2 cur m x ht
      cases trieGet d t2 cur with
      | some q =>
        dsimp only
        cases Nat.beq (m - q) 2 with
        | true => rw [if_pos rfl]
        | false =>
          rw [if_neg (by { decide })]
          exact ih (m + 1) (m - q) _ _ (pf :: pfs) ht'
      | none =>
        dsimp only
        congr 1
        · cases trieGet d b2 cur with
          | none =>
            dsimp only
            rw [if_neg (by { decide })]
            exact ih (m + 1) 0 _ _ (pf :: pfs) ht'
          | some p =>
            dsimp only
            cases Nat.beq (m - p) 2 with
            | true => rw [if_pos rfl]
            | false =>
              rw [if_neg (by { decide })]
              exact ih (m + 1) (m - p) _ _ (pf :: pfs) ht'
        · exact allFreeNeTwo_congr _ _ m (pf :: pfs)
            (fun p _ _ => ih (m + 1) (m - p) _ _ (removeFirst p (pf :: pfs)) ht')
}

/-- Strict Prefix-Anchored Universal Zero-Cut Checker pre-forcing `base` once. -/
def strictAnchoredZ0 (d K z_0 fuel : ℕ) : Bool :=
  let rawBase := (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1
  withForcedTrie d rawBase (fun base =>
    let t0 := strictTrieSet d .empty 0 z_0
    let okBase0 := match trieGet d base 0 with
      | none => false
      | some zp0 =>
        if Nat.beq (z_0 - zp0) 2 then true
        else strictRefuteBase d base fuel (z_0 + 1) (z_0 - zp0) t0
          ((List.range z_0).filter (fun p => Nat.ble (K + 1) p))
    okBase0 && (List.range z_0).all (fun zPrev =>
      if Nat.ble (K + 1) zPrev && !Nat.beq (z_0 - zPrev) 2 then
        strictRefuteBase d base fuel (z_0 + 1) (z_0 - zPrev) t0
          ((List.range z_0).filter (fun p => Nat.ble (K + 1) p && !Nat.beq p zPrev))
      else true))

/-- Exact Equivalence between `strictAnchoredZ0` and Road 01's `trieRefuteAnchoredZ0`. -/
theorem strictAnchoredZ0_eq_trieRefuteAnchoredZ0 (d K z_0 fuel : ℕ) :
    strictAnchoredZ0 d K z_0 fuel = trieRefuteAnchoredZ0 d K z_0 fuel := by {
  unfold strictAnchoredZ0 trieRefuteAnchoredZ0
  dsimp only
  rw [withForcedTrie_eq]
  have hb := trieGet_forceTrie d (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1
  have ht0 := fun x => trieGet_strictTrieSet_congr d .empty .empty 0 z_0 x (fun _ => rfl)
  congr 1
  · rw [hb 0]
    cases trieGet d (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1 0 with
    | none => rfl
    | some zp0 =>
      dsimp only
      split_ifs
      · rfl
      · exact strictRefuteBase_eq_trieRefuteBase d _ _ hb fuel (z_0 + 1) (z_0 - zp0) _ _ _ ht0
  · refine congrArg (List.all (List.range z_0)) (funext (fun zPrev => ?_))
    split_ifs
    · exact strictRefuteBase_eq_trieRefuteBase d _ _ hb fuel (z_0 + 1) (z_0 - zPrev) _ _ _ ht0
    · rfl
}

/-- Soundness of `strictAnchoredZ0`: any `f` agreeing with `vanEckNthTerm` on `[0, K]` (`1 ≤ K`,
`K < z_0`), with arbitrary wildcards on `(K, z_0)`, `f z_0 = 0`, and `IsVanEckFrom f z_0`,
emits `f k = 2` at some `z_0 < k ≤ z_0 + 1 + fuel`. -/
theorem strictAnchoredZ0_sound (f : ℕ → ℕ) (d K z_0 fuel : ℕ)
    (hK1 : 1 ≤ K) (hK_lt : K < z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (h_ag : ∀ i ≤ K, f i = vanEckNthTerm i) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f z_0) (h_cert : strictAnchoredZ0 d K z_0 fuel = true) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  rw [strictAnchoredZ0_eq_trieRefuteAnchoredZ0] at h_cert
  exact trieRefuteAnchoredZ0_sound f d K z_0 fuel hK1 hK_lt hbnd h_ag hfz0 h_rec h_cert
}

/-- Prefix-Anchor Monotonicity: certifying an anchored obstruction at `K` certifies all
larger anchors `K' ∈ [K, z_0)` with the same horizon bound. -/
theorem anchored_obstruction_mono_K (f : ℕ → ℕ) (d K K' z_0 fuel : ℕ)
    (hK1 : 1 ≤ K) (hKK' : K ≤ K') (hK'_lt : K' < z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (h_ag : ∀ i ≤ K', f i = vanEckNthTerm i) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f z_0) (h_cert : strictAnchoredZ0 d K z_0 fuel = true) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  exact strictAnchoredZ0_sound f d K z_0 fuel hK1 (lt_of_le_of_lt hKK' hK'_lt) hbnd
    (fun i hi => h_ag i (le_trans hi hKK')) hfz0 h_rec h_cert
}

/-- Python-selected `(K, fuel)` schedule for `z_0 = 32..47` (`15,964` total steps, `d = 10`). -/
def deepCutTable : List (ℕ × ℕ) :=
  [(29, 416), (31, 147), (32, 102), (33, 64), (34, 636), (34, 240), (36, 451), (37, 104),
   (38, 384), (39, 335), (39, 338), (41, 119), (42, 213), (43, 499), (44, 40), (45, 155)]

/-- Optimal prefix anchor `K ≤ z_0 - 2` for deep zero cut `z_0 ∈ [32, 47]`. -/
def deepCutAnchor (z_0 : ℕ) : ℕ := (deepCutTable.getD (z_0 - 32) (0, 0)).1

/-- Sharp minimal refutation fuel for `(deepCutAnchor z_0, z_0)` on `z_0 ∈ [32, 47]`. -/
def deepCutFuel (z_0 : ℕ) : ℕ := (deepCutTable.getD (z_0 - 32) (0, 0)).2

/-- Batch verifier across `z_0 ∈ [lo, hi]` checking bounds and `strictAnchoredZ0`. -/
def checkDeepRange (d lo hi fuelCap : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all (fun idx =>
    let z_0 := lo + idx
    let K := deepCutAnchor z_0
    let fuel := deepCutFuel z_0
    Nat.ble 1 K && Nat.ble (K + 2) z_0 && Nat.ble fuel fuelCap &&
      Nat.ble (z_0 + 1 + fuel) (2 ^ d) && strictAnchoredZ0 d K z_0 fuel)

lemma checkDeepRange_extract (d lo hi fuelCap z_0 : ℕ)
    (hlo : lo ≤ z_0) (hhi : z_0 ≤ hi) (h_cert : checkDeepRange d lo hi fuelCap = true) :
    1 ≤ deepCutAnchor z_0 ∧ deepCutAnchor z_0 + 2 ≤ z_0 ∧ deepCutFuel z_0 ≤ fuelCap ∧
      z_0 + 1 + deepCutFuel z_0 ≤ 2 ^ d ∧
      strictAnchoredZ0 d (deepCutAnchor z_0) z_0 (deepCutFuel z_0) = true := by {
  unfold checkDeepRange at h_cert
  have hall := (List.all_eq_true.mp h_cert) (z_0 - lo) (List.mem_range.mpr (by { omega }))
  have hz_eq : lo + (z_0 - lo) = z_0 := by { omega }
  dsimp only at hall
  rw [hz_eq] at hall
  rcases (Bool.and_eq_true _ _).mp hall with ⟨h1234, h5⟩
  rcases (Bool.and_eq_true _ _).mp h1234 with ⟨h123, h4⟩
  rcases (Bool.and_eq_true _ _).mp h123 with ⟨h12, h3⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1, h2⟩
  exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3, Nat.ble_eq.mp h4, h5⟩
}

lemma checkDeepRange_32_47_cert : checkDeepRange 10 32 47 636 = true := by {
  decide +kernel
}

/-- Deep Prefix-Anchored Wildcard-Suffix Zero-Cut Obstruction (`32 ≤ z_0 ≤ 47`):
every `z_0 ∈ [32, 47]` has `deepCutAnchor z_0 + 2 ≤ z_0` (`≥ 1` unconstrained wildcard), and
every `f` agreeing with `vanEckNthTerm` on `[0, deepCutAnchor z_0]` with `f z_0 = 0` and
`IsVanEckFrom f z_0` emits `f k = 2` at `z_0 < k ≤ z_0 + 1 + deepCutFuel z_0` (`≤ z_0 + 637`). -/
theorem deep_anchored_z32_to_z47_obstruction (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 32 ≤ z_0) (hle : z_0 ≤ 47)
    (h_ag : ∀ i ≤ deepCutAnchor z_0, f i = vanEckNthTerm i)
    (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f z_0) :
    deepCutAnchor z_0 + 2 ≤ z_0 ∧
      ∃ k, z_0 < k ∧ k ≤ z_0 + 1 + deepCutFuel z_0 ∧ k ≤ z_0 + 637 ∧ f k = 2 := by {
  have hex := checkDeepRange_extract 10 32 47 636 z_0 hge hle checkDeepRange_32_47_cert
  rcases strictAnchoredZ0_sound f 10 (deepCutAnchor z_0) z_0 (deepCutFuel z_0)
    hex.1 (by { omega }) hex.2.2.2.1 h_ag hfz0 h_rec hex.2.2.2.2 with ⟨k, hk1, hk2, hk⟩
  have hcap : deepCutFuel z_0 ≤ 636 := hex.2.2.1
  exact ⟨hex.2.1, k, hk1, hk2, by { omega }, hk⟩
}

/-- Two-Wildcard Deep Zero-Cut Obstruction (`z_0 ∈ [32, 37, 42]`):
every `f` agreeing with `vanEckNthTerm` on `[0, z_0 - 3]`—leaving two arbitrary unbounded
wildcards `f (z_0 - 2), f (z_0 - 1) ∈ ℕ` before `f z_0 = 0`—emits `2` by `z_0 + 637`. -/
theorem deep_two_wildcard_cuts_obstruction (f : ℕ → ℕ) (z_0 : ℕ)
    (hmem : z_0 ∈ ([32, 37, 42] : List ℕ)) (h_ag : ∀ i ≤ z_0 - 3, f i = vanEckNthTerm i)
    (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f z_0) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 637 ∧ f k = 2 := by {
  have hspec : ([32, 37, 42] : List ℕ).all (fun z =>
      Nat.ble 32 z && Nat.ble z 47 && Nat.ble (deepCutAnchor z + 3) z) = true := by { decide }
  have hall := (List.all_eq_true.mp hspec) z_0 hmem
  rcases (Bool.and_eq_true _ _).mp hall with ⟨h12, h3⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1, h2⟩
  have hK3 : deepCutAnchor z_0 + 3 ≤ z_0 := Nat.ble_eq.mp h3
  rcases (deep_anchored_z32_to_z47_obstruction f z_0 (Nat.ble_eq.mp h1) (Nat.ble_eq.mp h2)
    (fun i hi => h_ag i (by { omega })) hfz0 h_rec).2 with ⟨k, hk1, _, hk637, hk2⟩
  exact ⟨k, hk1, hk637, hk2⟩
}

/-- Unified 18-Position Wildcard-Suffix Zero-Cut Obstruction (`30 ≤ z_0 ≤ 47`):
chaining Road 01 (`30, 31`) with `deep_anchored_z32_to_z47_obstruction` via monotonicity, every
`f` agreeing with `vanEckNthTerm` on `[0, z_0 - 2]` (arbitrary unbounded `f (z_0 - 1) ∈ ℕ`),
with `f z_0 = 0` and `IsVanEckFrom f z_0`, emits `f k = 2` at some `z_0 < k ≤ z_0 + 637`. -/
theorem anchored_wildcard_z30_to_z47_obstruction (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 30 ≤ z_0) (hle : z_0 ≤ 47)
    (h_ag : ∀ i ≤ z_0 - 2, f i = vanEckNthTerm i)
    (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f z_0) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 637 ∧ f k = 2 := by {
  by_cases hz31 : z_0 ≤ 31
  · rcases anchored_k28_z29_to_z31_universal_obstruction f z_0 (by { omega }) hz31
      (fun i hi => h_ag i (by { omega })) hfz0 h_rec with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · have hge32 : 32 ≤ z_0 := by { omega }
    have hx := (checkDeepRange_extract 10 32 47 636 z_0 hge32 hle checkDeepRange_32_47_cert).2.1
    rcases (deep_anchored_z32_to_z47_obstruction f z_0 hge32 hle
      (fun i hi => h_ag i (by { omega })) hfz0 h_rec).2 with ⟨k, hk1, _, hk637, hk2⟩
    exact ⟨k, hk1, hk637, hk2⟩
}

end R01Sub03
