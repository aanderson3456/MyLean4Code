/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 09.08: Exact Sharpness Witnesses & Upper Bounds for Escape-Free Walk Lengths `L_max(H)`.
-/
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R09Sub08
open Road09

/-! ## Section 1: Concrete `IsVanEckFrom` Extension & Sharpness Witnesses (`H = 2..7`) -/

/-- Exact maximum post-birth escape-free walk length `L_max(H)` (`1, 3, 5, 5, 7, 11` for `2..7`). -/
def lMaxHorizon : ℕ → ℕ | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 5 | 6 => 7 | 7 => 11 | _ => 0

/-- Minimal pre-anchor Van Eck margin `W_pre(H)` (`0, 0, 3, 4, 3` for `H = 2..6`). -/
def wPreHorizon : ℕ → ℕ | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 4 | 6 => 3 | _ => 0

/-- Post-walk survival margin `K_post(H)` (`0, 1, 0, 0, 1` for `H = 2..6`). -/
def kPostHorizon : ℕ → ℕ | 3 => 1 | 6 => 1 | _ => 0

/-- Iterate the Van Eck recurrence `n` steps past cut `C` on initial function `init`. -/
def iterStepFrom (init : ℕ → ℕ) (C : ℕ) : ℕ → ℕ → ℕ
  | 0, k => init k
  | n + 1, k =>
    let f := iterStepFrom init C n
    if k = C + n + 1 then
      match lastOccBeforeFn f (C + n) (f (C + n)) with | none => 0 | some p => C + n - p
    else f k

/-- Canonical `IsVanEckFrom · C` extension preserving `init` on `[0, C]`. -/
def extendFrom (init : ℕ → ℕ) (C k : ℕ) : ℕ := iterStepFrom init C (k - C) k

/-- Zero-proof-term `Bool` validator checking `IsVanEckFrom` on `[M_0, a + L + 2)` and walk data. -/
def validWitnessList (H M_0 a L : ℕ) (xs : List ℕ) : Bool :=
  let C := a + L + 2
  (xs.getD 0 0 == 0) &&
    (List.range (C - M_0)).all (fun d =>
      let m := M_0 + d
      xs.getD (m + 1) 0 ==
        match lastOccBeforeFn (fun i => xs.getD i 0) m (xs.getD m 0) with
        | none => 0 | some p => m - p) &&
    (List.range (H + 1)).all (fun v =>
      (v == 2) || (List.range M_0).any (fun i => xs.getD i 0 == v)) &&
    (List.range (C + 1)).all (fun j => xs.getD j 0 != 2) &&
    (List.range C).all (fun j => !(xs.getD j 0 == 1 && xs.getD (j + 1) 0 == 1)) &&
    (List.range L).all (fun t => Nat.ble 1 (xs.getD (a + t + 1) 0) &&
      Nat.ble (xs.getD (a + t + 1) 0) H) &&
    Nat.ble (H + 1) (xs.getD (a + L + 1) 0)

/-- `extendFrom` agrees with `init` on `[0, C]` and obeys `IsVanEckFrom · M_0` once `[M_0, C)` is
checked. -/
lemma extendFrom_prefix_and_isVanEckFrom (init : ℕ → ℕ) (M_0 C : ℕ)
    (hstep : ∀ d < C - M_0, init (M_0 + d + 1) =
      match lastOccBeforeFn init (M_0 + d) (init (M_0 + d)) with
      | none => 0 | some p => M_0 + d - p) :
    (∀ i ≤ C, extendFrom init C i = init i) ∧ IsVanEckFrom (extendFrom init C) M_0 := by {
  have hstab : ∀ n k d, k ≤ C + n → iterStepFrom init C (n + d) k = iterStepFrom init C n k :=
    fun n k d hk => by {
      induction d with
      | zero => rfl
      | succ d ih => rw [Nat.add_succ, iterStepFrom, if_neg (by { omega }), ih] }
  have hcongr : ∀ (f1 f2 : ℕ → ℕ) u v, (∀ i < u, f1 i = f2 i) →
      lastOccBeforeFn f1 u v = lastOccBeforeFn f2 u v := fun f1 f2 u v => by {
    induction u with
    | zero => exact fun _ => rfl
    | succ u ih =>
      exact fun h => by { simp only [lastOccBeforeFn, h u (Nat.lt_succ_self u),
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi))] } }
  have hpre : ∀ i ≤ C, extendFrom init C i = init i := fun i hi => by {
    rw [extendFrom, Nat.sub_eq_zero_of_le hi, iterStepFrom] }
  refine ⟨hpre, fun m hm => ?_⟩
  by_cases hmC : m < C
  · have hs := hstep (m - M_0) (by { omega })
    rw [(by { omega } : M_0 + (m - M_0) = m)] at hs
    rw [hpre (m + 1) (by { omega }), hs, ← hpre m (by { omega }),
      hcongr init (extendFrom init C) m _ (fun i hi => (hpre i (by { omega })).symm)]
    rfl
  · have heq : ∀ i ≤ m, extendFrom init C i = iterStepFrom init C (m - C) i := fun i hi => by {
      rw [extendFrom, (by { omega } : m - C = (i - C) + ((m - C) - (i - C))),
        hstab (i - C) i _ (by { omega })] }
    rw [extendFrom, (by { omega } : m + 1 - C = (m - C) + 1), iterStepFrom,
      (by { omega } : C + (m - C) = m), if_pos rfl, ← heq m le_rfl,
      hcongr _ _ m _ (fun i hi => (heq i (Nat.le_of_lt hi)).symm)]
    rfl
}

/-- Lifts `validWitnessList = true` to a full post-birth `IsVanEckFrom` escape-free witness. -/
lemma extendFrom_validWitnessList (H M_0 a L : ℕ) (xs : List ℕ) (hM : 1 ≤ M_0) (hMa : M_0 ≤ a)
    (hv : validWitnessList H M_0 a L xs = true) :
    let g := extendFrom (fun i => xs.getD i 0) (a + L + 2)
    IsVanEckFrom g M_0 ∧ g 0 = 0 ∧
      (∀ v, 1 ≤ v → v ≤ H → v ≠ 2 → ∃ i < M_0, g i = v) ∧
      (∀ m ≥ M_0, g m ≠ 2 → g m ≤ H → g (m + 1) ≠ 0) ∧
      (∀ j ≤ a + L + 2, g j ≠ 2) ∧ (∀ j ≤ a + L + 1, ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
      (∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H) ∧ H < g (a + L + 1) := by {
  dsimp only
  unfold validWitnessList at hv
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq, Bool.not_eq_true'] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hg0, hstep⟩, hseen⟩, hno2⟩, hno11⟩, hwalk⟩, hesc⟩
  rcases extendFrom_prefix_and_isVanEckFrom (fun i => xs.getD i 0) M_0 (a + L + 2) hstep with
    ⟨hpre, hrec⟩
  have hseen' : ∀ v, 1 ≤ v → v ≤ H → v ≠ 2 →
      ∃ i < M_0, extendFrom (fun i => xs.getD i 0) (a + L + 2) i = v :=
    fun v _ _ hne2 => by {
      rcases hseen v (by { omega }) with rfl | ⟨i, hi, hiv⟩
      · exact False.elim (hne2 rfl)
      · exact ⟨i, hi, (hpre i (by { omega })).trans hiv⟩ }
  refine ⟨hrec, (hpre 0 (by { omega })).trans hg0, hseen', fun m hm hne2 hle hz => ?_,
    fun j hj => (hpre j hj) ▸ hno2 j (by { omega }),
    fun j hj ⟨h1, h2⟩ => by {
      rw [hpre j (by { omega })] at h1
      rw [hpre (j + 1) (by { omega })] at h2
      have hf := hno11 j (by { omega })
      rw [h1, h2] at hf
      nomatch hf },
    fun t ht => (hpre (a + t + 1) (by { omega })) ▸ hwalk t ht,
    by {
      rw [hpre (a + L + 1) (by { omega })]
      omega }⟩
  have hfirst := (isVanEckFrom_zero_iff_first_occ _ M_0 m hrec hm).mp hz
  by_cases hm0 : extendFrom (fun i => xs.getD i 0) (a + L + 2) m = 0
  · exact hfirst 0 (by { omega }) (((hpre 0 (by { omega })).trans hg0).trans hm0.symm)
  · rcases hseen' _ (Nat.pos_of_ne_zero hm0) hle hne2 with ⟨i, hi, hiv⟩
    exact hfirst i (by { omega }) hiv
}

/-- **Concrete `IsVanEckFrom` Sharpness Witnesses (`H = 2..7`)**: realizes `L_max(H) = 1, 3, 5, 5,
7, 11` via genuine `2`-free, `(1, 1)`-free post-birth sequences (`{1..H} \ {2}` seen `< M_0`). -/
theorem sharp_escape_free_witnesses_H2_to_H7 (H : ℕ) (hH2 : 2 ≤ H) (hH7 : H ≤ 7) :
    ∃ (g : ℕ → ℕ) (M_0 a : ℕ),
      IsVanEckFrom g M_0 ∧ g 0 = 0 ∧ M_0 + max H 4 ≤ a ∧
        (∀ v, 1 ≤ v → v ≤ H → v ≠ 2 → ∃ i < M_0, g i = v) ∧
        (∀ m ≥ M_0, g m ≠ 2 → g m ≤ H → g (m + 1) ≠ 0) ∧
        (∀ j ≤ a + lMaxHorizon H + 2, g j ≠ 2) ∧
        (∀ j ≤ a + lMaxHorizon H + 1, ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
        (∀ t < lMaxHorizon H, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H) ∧
        H < g (a + lMaxHorizon H + 1) := by {
  interval_cases H
  · have hw := extendFrom_validWitnessList 2 8 12 1
      [0, 1, 16, 3, 15, 5, 6, 4, 5, 3, 6, 4, 4, 1, 12, 0] (by { omega }) (by { omega }) rfl
    exact ⟨_, 8, 12, hw.1, hw.2.1, by { omega }, hw.2.2⟩
  · have hw := extendFrom_validWitnessList 3 10 14 3
      [0, 1, 3, 13, 10, 14, 15, 0, 9, 12, 1, 9, 3, 10, 9, 3, 3, 1, 7, 0]
      (by { omega }) (by { omega }) rfl
    exact ⟨_, 10, 14, hw.1, hw.2.1, by { omega }, hw.2.2⟩
  · have hw := extendFrom_validWitnessList 4 12 16 5
      [0, 1, 3, 4, 24, 25, 4, 8, 23, 1, 3, 7, 7, 1, 4, 8, 8, 1, 4, 4, 1, 3, 11, 0]
      (by { omega }) (by { omega }) rfl
    exact ⟨_, 12, 16, hw.1, hw.2.1, by { omega }, hw.2.2⟩
  · have hw := extendFrom_validWitnessList 5 14 19 5
      [0, 1, 3, 4, 5, 27, 28, 29, 30, 5, 4, 7, 1, 26, 5, 5, 1, 4, 7, 7, 1, 4, 4, 1, 3, 22, 0]
      (by { omega }) (by { omega }) rfl
    exact ⟨_, 14, 19, hw.1, hw.2.1, by { omega }, hw.2.2⟩
  · have hw := extendFrom_validWitnessList 6 16 22 7
      [0, 1, 3, 4, 5, 6, 12, 32, 33, 31, 9, 3, 5, 4, 4, 1, 9, 6, 12, 12, 1, 5, 9, 6, 6, 1, 5, 5,
        1, 3, 18, 0] (by { omega }) (by { omega }) rfl
    exact ⟨_, 16, 22, hw.1, hw.2.1, by { omega }, hw.2.2⟩
  · have hw := extendFrom_validWitnessList 7 18 25 11
      [0, 1, 3, 4, 5, 6, 7, 39, 40, 7, 11, 41, 3, 6, 4, 10, 38, 1, 10, 3, 7, 11, 11, 1, 6, 11, 3,
        7, 7, 1, 6, 6, 1, 3, 7, 6, 4, 22, 0] (by { omega }) (by { omega }) rfl
    exact ⟨_, 18, 25, hw.1, hw.2.1, by { omega }, hw.2.2⟩
}

/-! ## Section 2: Zero-Proof-Term `EscTree` Link-Propagation Verifier & `H = 2..6` Upper Bounds -/

abbrev SymCell : Type := Option ℕ × List ℕ
abbrev SymArr : Type := List SymCell

/-- First-order escape-free refutation certificate tree with precomputed propagation indices. -/
inductive EscTree where
  | dn : EscTree
  | di : List ℕ → EscTree
  | c0 : List ℕ → List (List ℕ) → EscTree
  | pr : List ℕ → EscTree → EscTree
  | fo : List ℕ → EscTree → EscTree
  | tr : EscTree → EscTree → EscTree

def arrSet : SymArr → ℕ → SymCell → SymArr
  | [], _, _ => [] | _ :: xs, 0, v => v :: xs | x :: xs, i + 1, v => x :: arrSet xs i v

def knownNe (cell : SymCell) (c : ℕ) : Bool :=
  cell.2.any (· == c) || match cell.1 with | some c' => c' != c | none => false

def assignCode (st : SymArr) (idx c : ℕ) : Option SymArr :=
  let cell := st.getD idx (none, [])
  if cell.2.any (· == c) then none
  else match cell.1 with
    | some c' => if c' == c then some st else none
    | none => some (arrSet st idx (some c, cell.2))

def forbidCode (st : SymArr) (idx c : ℕ) : Option SymArr :=
  let cell := st.getD idx (none, [])
  if cell.1 == some c then none
  else if cell.2.any (· == c) then some st
  else some (arrSet st idx (cell.1, c :: cell.2))

def forbidRange (st : SymArr) (lo : ℕ) : ℕ → ℕ → Option SymArr
  | 0, _ => some st
  | cnt + 1, c =>
    match forbidCode st lo c with
    | none => none | some s1 => forbidRange s1 (lo + 1) cnt c

def allKnownNeRange (st : SymArr) (lo : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, c => knownNe (st.getD lo (none, [])) c && allKnownNeRange st (lo + 1) cnt c

def findFwdAux (st : SymArr) (idx cc : ℕ) : ℕ → Option ℕ
  | 0 => none
  | q + 1 =>
    let cq := st.getD q (none, [])
    if cq.1 == some cc then if allKnownNeRange st (q + 1) (idx - q - 1) cc then some q else none
    else if knownNe cq cc then findFwdAux st idx cc q else none

def stepBack (H : ℕ) (st : SymArr) (idx : ℕ) : Option SymArr :=
  match (st.getD (idx + 1) (none, [])).1 with
  | none => some st
  | some cn =>
    if Nat.ble 1 cn && Nat.ble cn H && Nat.ble cn idx then
      let prev := idx - cn
      match ((st.getD idx (none, [])).1).or ((st.getD prev (none, [])).1) with
      | none => some st
      | some cb =>
        match assignCode st prev cb with
        | none => none
        | some s1 =>
          match assignCode s1 idx cb with
          | none => none | some s2 => forbidRange s2 (prev + 1) (cn - 1) cb
    else some st

def stepFwd (H : ℕ) (st : SymArr) (idx : ℕ) : Option SymArr :=
  match (st.getD idx (none, [])).1 with
  | none => some st
  | some cc =>
    match findFwdAux st idx cc idx with
    | none => some st
    | some q =>
      let d := idx - q
      if (d == 2) || (cc == 1 && d == 1) then none
      else if Nat.ble d H then assignCode st (idx + 1) d
      else match (st.getD (idx + 1) (none, [])).1 with
        | some cn2 => if Nat.ble cn2 H then none else some st | none => some st

def runIdxs (H hi : ℕ) : SymArr → List ℕ → Option SymArr
  | st, [] => some st
  | st, idx :: rest =>
    if Nat.ble H idx && Nat.ble (idx + 1) hi then
      match stepBack H st idx with
      | none => none
      | some s1 =>
        match stepFwd H s1 idx with
        | none => none | some s2 => runIdxs H hi s2 rest
    else some st

def verifyC0List (H B hi : ℕ) (st : SymArr) : ℕ → List (List ℕ) → Bool
  | c0, [] => Nat.ble (H + 2) c0
  | c0, u2 :: rest =>
    (if (c0 == 2) || knownNe (st.getD B (none, [])) c0 then true
     else match assignCode st B c0 with
       | none => true | some s1 => (runIdxs H hi s1 u2).isNone) &&
      verifyC0List H B hi st (c0 + 1) rest

def verifyEsc (H L B hi : ℕ) : ℕ → ℕ → SymArr → EscTree → Bool
  | t, dn, _, .dn => Nat.ble (t + 1) L && Nat.ble (H + 1) dn
  | _, _, st, .di idxs => (runIdxs H hi st idxs).isNone
  | _, _, st, .c0 idxs c0s =>
    match runIdxs H hi st idxs with
    | none => true | some s1 => verifyC0List H B hi s1 0 c0s
  | t, _, st, .pr idxs sub =>
    match runIdxs H hi st idxs with
    | none => true | some s1 => verifyEsc H L B hi t 1 s1 sub
  | t, _, st, .fo idxs sub =>
    Nat.ble (t + 1) L &&
      match runIdxs H hi st idxs with
      | none => true
      | some s1 =>
        match (s1.getD (B + t + 1) (none, [])).1 with
        | none => false
        | some v =>
          if !(Nat.ble 1 v && Nat.ble v H) || (v == 2) then true
          else verifyEsc H L B hi (t + 1) 1 s1 sub
  | t, dn, st, .tr sub rest =>
    Nat.ble (t + 1) L &&
      (if (dn == 2) || knownNe (st.getD (B + t + 1) (none, [])) dn then true
       else match assignCode st (B + t + 1) dn with
         | none => true | some s1 => verifyEsc H L B hi (t + 1) 1 s1 sub) &&
      verifyEsc H L B hi t (dn + 1) st rest

def checkEscCert (H L W K : ℕ) (tr : EscTree) : Bool :=
  let B := W + H
  let hi := B + L + K
  verifyEsc H L B hi 0 1 (List.replicate (hi + 1) (none, [])) tr

def escTree_H2 : EscTree :=
  .tr (.tr (.di [3]) (.tr (.dn) (.dn))) (.tr (.dn) (.dn))

def escTree_H3 : EscTree :=
  .tr (.tr (.di [4]) (.tr (.dn) (.tr (.pr [4] (.tr (.di [5]) (.tr (.dn) (.tr (.di [5,6,7,3])
  (.dn))))) (.dn)))) (.tr (.dn) (.tr (.tr (.pr [4,3] (.tr (.di [5]) (.tr (.dn) (.tr (.di [5,6])
  (.dn))))) (.tr (.dn) (.tr (.fo [4,5] (.tr (.di [6]) (.tr (.dn) (.tr (.di [6,7]) (.dn)))))
  (.dn)))) (.dn)))

def escTree_H4 : EscTree :=
  .tr (.tr (.di [8]) (.tr (.dn) (.tr (.pr [8] (.tr (.di [9]) (.tr (.dn) (.tr (.di [9,10,5,7])
  (.tr (.di [9]) (.dn)))))) (.tr (.pr [8] (.tr (.di [9]) (.tr (.dn) (.tr (.di [9,7]) (.tr (.fo
  [9,10,4] (.fo [11,11] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12]) (.tr (.di [12]) (.dn)))))))
  (.dn)))))) (.dn))))) (.tr (.dn) (.tr (.tr (.pr [8,7] (.tr (.di [9]) (.tr (.dn) (.tr (.di
  [9,10]) (.tr (.di [9,4,6]) (.dn)))))) (.tr (.dn) (.tr (.fo [8,9] (.tr (.di [10]) (.tr (.dn)
  (.tr (.di [10,11]) (.tr (.di [10,5,7]) (.dn)))))) (.tr (.di [8,7]) (.dn))))) (.tr (.tr (.pr
  [8,7] (.tr (.di [9]) (.tr (.dn) (.tr (.pr [9,6] (.tr (.di [10]) (.tr (.dn) (.tr (.di [10])
  (.tr (.di [10]) (.dn)))))) (.tr (.di [9,10]) (.dn)))))) (.tr (.dn) (.tr (.pr [8] (.tr (.di
  [9]) (.tr (.dn) (.tr (.fo [9,10,5] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11]) (.tr (.di
  [11,12,6]) (.dn)))))) (.tr (.di [9]) (.dn)))))) (.tr (.fo [8,9] (.tr (.di [10]) (.tr (.dn)
  (.tr (.pr [10,7] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11]) (.tr (.di [11]) (.dn)))))) (.tr
  (.di [10,11]) (.dn)))))) (.dn))))) (.dn))))

def escTree_H5 : EscTree :=
  .tr (.tr (.di [10]) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di
  [11,12,7,9]) (.tr (.di [11]) (.tr (.pr [11,6,5] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12,13])
  (.tr (.di [12,7]) (.tr (.di [12]) (.dn))))))) (.dn))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr
  (.dn) (.tr (.di [11,9]) (.tr (.fo [11,12,6] (.fo [13,13] (.tr (.di [14]) (.tr (.dn) (.tr (.di
  [14]) (.tr (.di [14]) (.tr (.c0 [14,9,7,8] [[],[],[],[5],[],[],[]]) (.dn)))))))) (.tr (.di
  [11]) (.dn))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,9]) (.tr (.pr [11]
  (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9,7,8] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13])
  (.tr (.di [13]) (.tr (.di [13]) (.dn))))))) (.tr (.di [12,13,7,9]) (.tr (.di [12]) (.dn)))))))
  (.tr (.fo [11,12,5] (.fo [13,13] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14])
  (.tr (.di [14,8]) (.dn)))))))) (.dn))))))) (.dn)))))) (.tr (.dn) (.tr (.tr (.pr [10,9] (.tr
  (.di [11]) (.tr (.dn) (.tr (.di [11,12]) (.tr (.di [11,6,8]) (.tr (.di [11]) (.dn))))))) (.tr
  (.dn) (.tr (.fo [10,11] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12,13]) (.tr (.di [12,7,9]) (.tr
  (.di [12]) (.dn))))))) (.tr (.di [10,9]) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di
  [11,12]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12,13,9,13,5,6]) (.tr (.fo
  [12,13,7] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,8])
  (.dn))))))) (.tr (.di [12]) (.dn))))))) (.tr (.di [11,12,5,9]) (.dn))))))) (.dn)))))) (.tr
  (.tr (.pr [10,9] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11,8] (.tr (.di [12]) (.tr (.dn) (.tr
  (.di [12]) (.tr (.di [12]) (.tr (.pr [12,7,5,6] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13])
  (.tr (.di [13]) (.tr (.di [13]) (.dn))))))) (.dn))))))) (.tr (.di [11,12]) (.tr (.di [11,5,8])
  (.dn))))))) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.fo [11,12,7] (.tr (.di
  [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,14,8]) (.tr (.di [13]) (.dn))))))) (.tr (.di
  [11]) (.tr (.di [11,6,5]) (.dn))))))) (.tr (.fo [10,11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr
  [12,9,5] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.pr [13,8,6,7] (.tr
  (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14]) (.dn))))))) (.dn)))))))
  (.tr (.di [12,13]) (.tr (.di [12,6,9]) (.dn))))))) (.tr (.di [10,9]) (.dn)))))) (.tr (.tr (.pr
  [10,9] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11,8] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12])
  (.tr (.di [12]) (.tr (.di [12,13,6]) (.dn))))))) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn)
  (.tr (.di [12]) (.tr (.di [12,13,7,8]) (.tr (.di [12]) (.dn))))))) (.tr (.di [11,12])
  (.dn))))))) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,12,7,9]) (.tr
  (.di [11]) (.tr (.di [11,12]) (.dn))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.pr
  [11] (.tr (.di [12]) (.tr (.dn) (.tr (.fo [12,13,8,9,5] (.tr (.di [14]) (.tr (.dn) (.tr (.di
  [14]) (.tr (.di [14]) (.tr (.di [14]) (.dn))))))) (.tr (.di [12]) (.tr (.di [12,13,6,7])
  (.dn))))))) (.tr (.fo [11,12,6] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,14])
  (.tr (.di [13,14,7]) (.dn))))))) (.tr (.di [11]) (.dn))))))) (.tr (.fo [10,11] (.tr (.di [12])
  (.tr (.dn) (.tr (.pr [12,9] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr
  (.di [13,14,7]) (.dn))))))) (.tr (.pr [12] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr
  (.di [13,14,8,9]) (.tr (.di [13]) (.dn))))))) (.tr (.di [12,13]) (.dn))))))) (.dn))))))
  (.dn)))))

def escTree_H6_d1 : EscTree :=
  .tr (.di [10]) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,12,13,7,9])
  (.tr (.di [11]) (.tr (.pr [11,6] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12,13]) (.tr (.di
  [12,7,9]) (.tr (.di [12]) (.tr (.di [12]) (.dn)))))))) (.tr (.di [11,6]) (.dn)))))))) (.tr
  (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,9]) (.tr (.fo [11,12,13,6,13] (.fo [] (.tr
  (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.pr [14,9,7,8] (.tr (.di [15])
  (.tr (.dn) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.dn)))))))) (.tr
  (.di [14,7,9]) (.dn))))))))) (.tr (.di [11]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr
  (.pr [12,9,8] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13]) (.tr
  (.di [13,14]) (.dn)))))))) (.tr (.di [12,13]) (.tr (.pr [12,6] (.tr (.di [13]) (.tr (.dn) (.tr
  (.di [13]) (.tr (.fo [13,14,9,14,7,8] (.tr (.di [15]) (.tr (.dn) (.tr (.di [15]) (.tr (.di
  [15]) (.tr (.di [15]) (.tr (.di [15]) (.dn)))))))) (.tr (.di [13,14,15,7,9]) (.tr (.di [13])
  (.dn)))))))) (.tr (.di [12]) (.dn)))))))) (.dn)))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr
  (.dn) (.tr (.di [11,9]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9,7,8] (.tr
  (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13])
  (.dn)))))))) (.tr (.di [12,13,14,7,9]) (.tr (.di [12]) (.tr (.pr [12,6] (.tr (.di [13]) (.tr
  (.dn) (.tr (.di [13]) (.tr (.di [13,14]) (.tr (.di [13,14,7]) (.tr (.di [13]) (.dn))))))))
  (.dn)))))))) (.tr (.fo [11,12,13,13] (.fo [] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr
  (.di [14]) (.tr (.di [14,15,16]) (.tr (.di [14,9]) (.dn))))))))) (.tr (.di [11]) (.dn))))))))
  (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,9]) (.tr (.pr [11] (.tr (.di [12])
  (.tr (.dn) (.tr (.di [12,8]) (.tr (.di [12,13,14,7,9]) (.tr (.di [12]) (.tr (.di [12,13])
  (.dn)))))))) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9,8] (.tr (.di [13]) (.tr
  (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13,14,15]) (.dn)))))))) (.tr
  (.di [12,9]) (.tr (.fo [12,13,14,6,14] (.fo [] (.tr (.di [15]) (.tr (.dn) (.tr (.di [15]) (.tr
  (.di [15]) (.tr (.di [15]) (.tr (.di [15,16,17,8]) (.dn))))))))) (.tr (.di [12]) (.dn))))))))
  (.tr (.fo [11,12,13,13] (.fo [] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14])
  (.tr (.di [14,8]) (.tr (.di [14,15,16]) (.dn))))))))) (.dn)))))))) (.dn))))))

def escTree_H6_d3 : EscTree :=
  .tr (.pr [10,9] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,12]) (.tr (.di [11,6,8]) (.tr (.di
  [11]) (.tr (.di [11,8]) (.dn)))))))) (.tr (.dn) (.tr (.fo [10,11] (.tr (.di [12]) (.tr (.dn)
  (.tr (.di [12,13]) (.tr (.di [12,7,9]) (.tr (.di [12]) (.tr (.di [12,6,9]) (.dn)))))))) (.tr
  (.di [10,9]) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,12]) (.tr (.pr [11] (.tr
  (.di [12]) (.tr (.dn) (.tr (.fo [12,13,14,9,13,6] (.fo [] (.tr (.di [15]) (.tr (.dn) (.tr (.di
  [15]) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.dn))))))))) (.tr (.fo [12,13,7] (.tr
  (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,15,16,8]) (.tr (.di [14])
  (.dn)))))))) (.tr (.di [12]) (.tr (.di [12,6,9]) (.dn)))))))) (.tr (.di [11,12,9]) (.tr (.di
  [11]) (.dn)))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di [11,12]) (.tr (.pr [11]
  (.tr (.di [12]) (.tr (.dn) (.tr (.di [12,13,14,8]) (.tr (.fo [12,13,7] (.tr (.di [14]) (.tr
  (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,8]) (.tr (.di [14]) (.dn)))))))) (.tr (.di
  [12]) (.tr (.di [12,13]) (.dn)))))))) (.tr (.di [11,9]) (.tr (.fo [11,12] (.tr (.di [13]) (.tr
  (.dn) (.tr (.di [13]) (.tr (.pr [13,9] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di
  [14]) (.tr (.di [14]) (.tr (.fo [14,15,16,8,15,16,6,7] (.di [17])) (.dn)))))))) (.tr (.pr [13]
  (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,15,16,8,9,16,7]) (.tr
  (.di [14]) (.dn)))))))) (.tr (.di [13,14]) (.dn)))))))) (.dn)))))))) (.dn))))))

def escTree_H6_d4 : EscTree :=
  .tr (.pr [10,9] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11,8] (.tr (.di [12]) (.tr (.dn) (.tr
  (.di [12]) (.tr (.di [12]) (.tr (.pr [12,7,6] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr
  (.di [13]) (.tr (.di [13]) (.tr (.di [13]) (.dn)))))))) (.tr (.di [12,7]) (.dn)))))))) (.tr
  (.di [11,12]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12]) (.tr (.fo [12,13,8,13]
  (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14])
  (.dn)))))))) (.tr (.fo [12,13,14,6,14] (.fo [] (.tr (.di [15]) (.tr (.dn) (.tr (.di [15]) (.tr
  (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.dn))))))))) (.tr (.di [12]) (.dn)))))))) (.tr
  (.di [11]) (.dn)))))))) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.fo
  [11,12,7] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,14,15,8]) (.tr (.di [13])
  (.tr (.di [13]) (.dn)))))))) (.tr (.di [11]) (.tr (.pr [11,6] (.tr (.di [12]) (.tr (.dn) (.tr
  (.di [12,13]) (.tr (.di [12,13,14,7]) (.tr (.di [12]) (.tr (.di [12]) (.dn)))))))) (.tr (.di
  [11,9]) (.dn)))))))) (.tr (.fo [10,11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9] (.tr (.di
  [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.pr [13,8,6,7] (.tr (.di [14]) (.tr
  (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14]) (.dn)))))))) (.tr (.di
  [13,6,8]) (.dn)))))))) (.tr (.di [12,13]) (.tr (.di [12,6,9]) (.tr (.di [12]) (.dn))))))))
  (.tr (.di [10,9]) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11] (.tr (.di [12])
  (.tr (.dn) (.tr (.di [12,13,8,9]) (.tr (.di [12]) (.tr (.pr [12,7] (.tr (.di [13]) (.tr (.dn)
  (.tr (.di [13]) (.tr (.di [13,14,15,8,9,14,6]) (.tr (.di [13]) (.tr (.di [13]) (.dn))))))))
  (.tr (.di [12,13]) (.dn)))))))) (.tr (.di [11,12]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn)
  (.tr (.pr [12,9] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13,14])
  (.tr (.di [13,14,15]) (.dn)))))))) (.tr (.fo [12,13,13] (.tr (.di [14]) (.tr (.dn) (.tr (.di
  [14]) (.tr (.di [14]) (.tr (.di [14,15,16]) (.tr (.di [14]) (.dn)))))))) (.tr (.fo [12,13,6]
  (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,15]) (.tr (.di
  [14,15,16,7]) (.dn)))))))) (.tr (.di [12]) (.dn)))))))) (.tr (.di [11,12,9]) (.dn))))))))
  (.dn))))))

def escTree_H6_d5 : EscTree :=
  .tr (.pr [10,9] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11,8] (.tr (.di [12]) (.tr (.dn) (.tr
  (.di [12]) (.tr (.di [12]) (.tr (.di [12,13,14]) (.tr (.di [12,7]) (.dn)))))))) (.tr (.pr [11]
  (.tr (.di [12]) (.tr (.dn) (.tr (.di [12]) (.tr (.di [12,13,14,7,8]) (.tr (.di [12]) (.tr (.pr
  [12,6] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.fo
  [13,14,15,7,8,14,15] (.fo [] (.tr (.di [16]) (.tr (.dn) (.tr (.di [16]) (.tr (.di [16]) (.tr
  (.di [16]) (.tr (.di [16]) (.dn))))))))) (.tr (.di [13]) (.dn)))))))) (.dn)))))))) (.tr (.di
  [11,12]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12]) (.tr (.pr [12,8] (.tr (.di
  [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13,14])
  (.dn)))))))) (.tr (.fo [12,13,13] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14])
  (.tr (.di [14]) (.tr (.di [14,15,16]) (.dn)))))))) (.tr (.fo [12,13,14,14] (.fo [] (.tr (.di
  [15]) (.tr (.dn) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.dn)))))))))
  (.dn)))))))) (.dn)))))))) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.di
  [11,12,7,9]) (.tr (.di [11]) (.tr (.di [11,12]) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr
  (.di [12,13]) (.tr (.di [12,7,6]) (.tr (.di [12]) (.tr (.fo [12,13,6] (.tr (.di [14]) (.tr
  (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,15,16,8]) (.tr (.di [14,15]) (.dn))))))))
  (.dn)))))))) (.dn)))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11] (.tr (.di
  [12]) (.tr (.dn) (.tr (.fo [12,13,8,9] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di
  [14]) (.tr (.di [14]) (.tr (.di [14]) (.dn)))))))) (.tr (.di [12]) (.tr (.di [12,13,14]) (.tr
  (.di [12]) (.dn)))))))) (.tr (.fo [11,12,6] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr
  (.di [13,14]) (.tr (.di [13,14,15,7]) (.tr (.di [13]) (.dn)))))))) (.tr (.di [11]) (.tr (.pr
  [11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13])
  (.tr (.di [13]) (.tr (.di [13,14,15,7]) (.tr (.di [13,14]) (.dn)))))))) (.tr (.di [12,13])
  (.tr (.fo [12,13,6,13] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di
  [14,15]) (.tr (.di [14,15,16]) (.dn)))))))) (.tr (.di [12]) (.dn)))))))) (.dn)))))))) (.tr
  (.fo [10,11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9] (.tr (.di [13]) (.tr (.dn) (.tr (.di
  [13]) (.tr (.di [13]) (.tr (.di [13,14,15]) (.tr (.di [13,8]) (.dn)))))))) (.tr (.pr [12] (.tr
  (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,14,15,8,9]) (.tr (.di [13]) (.tr (.pr
  [13,7,6] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,15,16,8])
  (.tr (.di [14]) (.dn)))))))) (.dn)))))))) (.tr (.di [12,13]) (.tr (.pr [12] (.tr (.di [13])
  (.tr (.dn) (.tr (.di [13]) (.tr (.pr [13,9] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr
  (.di [14]) (.tr (.di [14]) (.tr (.di [14,15]) (.dn)))))))) (.tr (.fo [13,14,14] (.tr (.di
  [15]) (.tr (.dn) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15,16,17])
  (.dn)))))))) (.tr (.fo [13,14,15,6,15] (.fo [] (.tr (.di [16]) (.tr (.dn) (.tr (.di [16]) (.tr
  (.di [16]) (.tr (.di [16]) (.tr (.di [16]) (.dn))))))))) (.dn)))))))) (.dn)))))))) (.tr (.di
  [10,9]) (.dn))))))

def escTree_H6_d6 : EscTree :=
  .tr (.pr [10,9] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11,8] (.tr (.di [12]) (.tr (.dn) (.tr
  (.di [12]) (.tr (.di [12]) (.tr (.di [12,6]) (.tr (.di [12,13,14]) (.dn)))))))) (.tr (.pr [11]
  (.tr (.di [12]) (.tr (.dn) (.tr (.di [12]) (.tr (.di [12,13,14,7]) (.tr (.di [12]) (.tr (.fo
  [12,13,6,13] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14]) (.tr
  (.di [14,15]) (.dn)))))))) (.dn)))))))) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.di
  [12]) (.tr (.di [12,8,7]) (.tr (.fo [12,13,14,6,14] (.fo [] (.tr (.di [15]) (.tr (.dn) (.tr
  (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.dn))))))))) (.tr (.di [12])
  (.dn)))))))) (.tr (.di [11,12]) (.dn)))))))) (.tr (.dn) (.tr (.pr [10] (.tr (.di [11]) (.tr
  (.dn) (.tr (.fo [11,12,7] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,8]) (.tr
  (.di [13]) (.tr (.di [13]) (.dn)))))))) (.tr (.di [11]) (.tr (.pr [11,6] (.tr (.di [12]) (.tr
  (.dn) (.tr (.di [12,13]) (.tr (.pr [12,7] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.fo
  [13,14,8,9] (.tr (.di [15]) (.tr (.dn) (.tr (.di [15]) (.tr (.di [15]) (.tr (.di [15]) (.tr
  (.di [15]) (.dn)))))))) (.tr (.di [13]) (.tr (.di [13]) (.dn)))))))) (.tr (.di [12]) (.tr (.di
  [12]) (.dn)))))))) (.tr (.di [11,12]) (.dn)))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn)
  (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.di [12,13,8,9,7]) (.tr (.di [12]) (.tr (.di
  [12,6,7]) (.tr (.di [12]) (.dn)))))))) (.tr (.fo [11,12,6] (.tr (.di [13]) (.tr (.dn) (.tr
  (.di [13]) (.tr (.di [13,14]) (.tr (.di [13,7]) (.tr (.di [13]) (.dn)))))))) (.tr (.di [11])
  (.tr (.di [11,12]) (.dn)))))))) (.tr (.pr [10] (.tr (.di [11]) (.tr (.dn) (.tr (.pr [11] (.tr
  (.di [12]) (.tr (.dn) (.tr (.di [12,13,8]) (.tr (.di [12]) (.tr (.di [12,13]) (.tr (.di
  [12,13,14]) (.dn)))))))) (.tr (.pr [11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9] (.tr (.di
  [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13,14,15]) (.tr (.di [13])
  (.dn)))))))) (.tr (.di [12,13,7,9]) (.tr (.di [12]) (.tr (.fo [12,13,6,13] (.tr (.di [14])
  (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14,15,16,8]) (.tr (.di [14,15])
  (.dn)))))))) (.dn)))))))) (.tr (.fo [11,12] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr
  (.pr [13,9] (.tr (.di [14]) (.tr (.dn) (.tr (.di [14]) (.tr (.di [14]) (.tr (.di [14]) (.tr
  (.di [14,15,16,7]) (.dn)))))))) (.tr (.di [13,14]) (.tr (.di [13,14,6]) (.dn)))))))) (.tr (.di
  [11]) (.dn)))))))) (.tr (.fo [10,11] (.tr (.di [12]) (.tr (.dn) (.tr (.pr [12,9] (.tr (.di
  [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13]) (.tr (.di [13,7]) (.tr (.di [13,14,15])
  (.dn)))))))) (.tr (.pr [12] (.tr (.di [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,14,15,8])
  (.tr (.di [13]) (.tr (.fo [13,14,7,14,6] (.tr (.di [15]) (.tr (.dn) (.tr (.di [15]) (.tr (.di
  [15]) (.tr (.di [15]) (.tr (.di [15,16]) (.dn)))))))) (.dn)))))))) (.tr (.pr [12] (.tr (.di
  [13]) (.tr (.dn) (.tr (.di [13]) (.tr (.di [13,9,8]) (.tr (.fo [13,14,15,7,15] (.fo [] (.tr
  (.di [16]) (.tr (.dn) (.tr (.di [16]) (.tr (.di [16]) (.tr (.di [16]) (.tr (.di [16])
  (.dn))))))))) (.tr (.di [13]) (.dn)))))))) (.tr (.di [12,13]) (.dn)))))))) (.dn))))))

def escTree_H6 : EscTree :=
  .tr escTree_H6_d1 (.tr .dn (.tr escTree_H6_d3
    (.tr escTree_H6_d4 (.tr escTree_H6_d5 (.tr escTree_H6_d6 .dn)))))

/-- Semantic invariant at anchor `a` and shift `B`: every assigned or forbidden code at `idx`
carries `B ≤ a + idx` and agrees with `g (a + idx - B)`. -/
def ValidArr (f : ℕ → ℕ) (mCode a B : ℕ) (g : ℕ → ℕ) (st : SymArr) : Prop :=
  ∀ idx, (∀ c, (st.getD idx (none, [])).1 = some c →
      B ≤ a + idx ∧ c ≤ mCode ∧ g (a + idx - B) = f c) ∧
    (∀ c, (st.getD idx (none, [])).2.any (· == c) = true → B ≤ a + idx ∧ g (a + idx - B) ≠ f c)

lemma arrSet_getD (st : SymArr) (idx j : ℕ) (v : SymCell) :
    (arrSet st idx v).getD j (none, []) = st.getD j (none, []) ∨
      (j = idx ∧ (arrSet st idx v).getD j (none, []) = v) := by {
  induction st generalizing idx j with
  | nil => exact Or.inl rfl
  | cons _ xs ih =>
    cases idx with
    | zero => cases j with | zero => exact Or.inr ⟨rfl, rfl⟩ | succ _ => exact Or.inl rfl
    | succ i => cases j with
      | zero => exact Or.inl rfl
      | succ k => exact (ih i k).imp id (fun h => ⟨congrArg Nat.succ h.1, h.2⟩)
}

/-- Soundness of `forbidCode` and `forbidRange` with respect to `ValidArr`. -/
lemma forbid_and_range_sound {f : ℕ → ℕ} {mCode a B : ℕ} {g : ℕ → ℕ} :
    (∀ st idx c, ValidArr f mCode a B g st → B ≤ a + idx → g (a + idx - B) ≠ f c →
      match forbidCode st idx c with | none => False | some s' => ValidArr f mCode a B g s') ∧
    (∀ cnt st lo c, ValidArr f mCode a B g st → B ≤ a + lo →
      (∀ i < cnt, g (a + (lo + i) - B) ≠ f c) →
      match forbidRange st lo cnt c with
      | none => False | some s' => ValidArr f mCode a B g s') := by {
  have hforb : ∀ st idx c, ValidArr f mCode a B g st → B ≤ a + idx → g (a + idx - B) ≠ f c →
      match forbidCode st idx c with | none => False | some s' => ValidArr f mCode a B g s' := by {
    intro st idx c hv hBi hne
    unfold forbidCode
    dsimp only
    split_ifs with h1 h2
    · exact hne ((hv idx).1 c (beq_iff_eq.mp h1)).2.2
    · exact hv
    · intro k
      rcases arrSet_getD st idx k _ with hk | ⟨rfl, hk⟩
      · rw [hk]
        exact hv k
      · rw [hk]
        refine ⟨(hv k).1, fun c'' hc'' => ?_⟩
        simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hc''
        rcases hc'' with rfl | hold
        · exact ⟨hBi, hne⟩
        · exact (hv k).2 c'' hold }
  refine ⟨hforb, fun cnt => ?_⟩
  induction cnt with
  | zero => exact fun _ _ _ hv _ _ => hv
  | succ cnt ih =>
    intro st lo c hv hBlo hne
    unfold forbidRange
    have h0 := hforb st lo c hv hBlo (by { simpa using hne 0 (Nat.zero_lt_succ cnt) })
    cases hf : forbidCode st lo c with
    | none =>
      rw [hf] at h0
      exact h0
    | some s1 =>
      rw [hf] at h0
      exact ih s1 (lo + 1) c h0 (by { omega }) (fun i hi => by {
        have h := hne (i + 1) (Nat.succ_lt_succ hi)
        rwa [(by { omega } : a + (lo + 1 + i) - B = a + (lo + (i + 1)) - B)] })
}

/-- Soundness of `knownNe` and `assignCode` under injectivity of `f` on `0 .. mCode`. -/
lemma knownNe_and_assign_sound {f : ℕ → ℕ} {mCode a B : ℕ} {g : ℕ → ℕ}
    (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2) :
    (∀ st idx c, ValidArr f mCode a B g st → c ≤ mCode →
      knownNe (st.getD idx (none, [])) c = true → B ≤ a + idx ∧ g (a + idx - B) ≠ f c) ∧
    (∀ st idx c, ValidArr f mCode a B g st → B ≤ a + idx → c ≤ mCode → g (a + idx - B) = f c →
      match assignCode st idx c with | none => False | some s' => ValidArr f mCode a B g s') := by {
  refine ⟨fun st idx c hv hc hk => ?_, fun st idx c hv hBi hc heq => ?_⟩
  · unfold knownNe at hk
    rw [Bool.or_eq_true] at hk
    rcases hk with hbad | hopt
    · exact (hv idx).2 c hbad
    · cases h1 : (st.getD idx (none, [])).1 with
      | none =>
        rw [h1] at hopt
        nomatch hopt
      | some c' =>
        rw [h1, bne_iff_ne] at hopt
        rcases (hv idx).1 c' h1 with ⟨hBi, hc', heq'⟩
        exact ⟨hBi, fun heq => hopt (hinj c' hc' c hc (heq'.symm.trans heq))⟩
  · unfold assignCode
    dsimp only
    split_ifs with hbad
    · exact ((hv idx).2 c hbad).2 heq
    · cases h1 : (st.getD idx (none, [])).1 with
      | some c' =>
        dsimp only
        split_ifs with hcc
        · exact hv
        · have hne_cc : c' ≠ c := fun h => hcc (beq_iff_eq.mpr h)
          rcases (hv idx).1 c' h1 with ⟨_, hc', heq'⟩
          exact hne_cc (hinj c' hc' c hc (heq'.symm.trans heq))
      | none =>
        intro k
        rcases arrSet_getD st idx k _ with hk | ⟨rfl, hk⟩
        · rw [hk]
          exact hv k
        · rw [hk]
          exact ⟨fun _ hc'' => Option.some.inj hc'' ▸ ⟨hBi, hc, heq⟩, (hv k).2⟩
}

lemma opt_or_pair_valid {f : ℕ → ℕ} {mCode a B i1 i2 cb : ℕ} {g : ℕ → ℕ} {st : SymArr}
    (hv : ValidArr f mCode a B g st) (heq_pos : g (a + i2 - B) = g (a + i1 - B))
    (hopt : ((st.getD i1 (none, [])).1).or ((st.getD i2 (none, [])).1) = some cb) :
    cb ≤ mCode ∧ g (a + i1 - B) = f cb ∧ g (a + i2 - B) = f cb := by {
  cases hi : (st.getD i1 (none, [])).1 with
  | some c1 =>
    rw [hi] at hopt
    rcases Option.some.inj hopt with rfl
    exact ⟨((hv i1).1 c1 hi).2.1, ((hv i1).1 c1 hi).2.2, heq_pos.trans ((hv i1).1 c1 hi).2.2⟩
  | none =>
    rw [hi] at hopt
    have hpv := (hv i2).1 cb hopt
    exact ⟨hpv.2.1, heq_pos.symm.trans hpv.2.2, hpv.2.2⟩
}

/-- Soundness of backward link propagation `stepBack` at index `idx ≥ H` (`B = W + H`). -/
lemma stepBack_sound {f : ℕ → ℕ} {M_0 H W mCode a idx : ℕ} {g : ℕ → ℕ} {st : SymArr}
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a) (hHi : H ≤ idx) (hsm : ∀ c ≤ H, f c = c)
    (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hv : ValidArr f mCode a (W + H) g st) :
    match stepBack H st idx with
    | none => False | some s' => ValidArr f mCode a (W + H) g s' := by {
  have hasg := (knownNe_and_assign_sound (a := a) (B := W + H) (g := g) hinj).2
  have hfr := (forbid_and_range_sound (f := f) (mCode := mCode) (a := a) (B := W + H) (g := g)).2
  unfold stepBack
  cases hcn : (st.getD (idx + 1) (none, [])).1 with
  | none => exact hv
  | some cn =>
    dsimp only
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      rcases hcond with ⟨⟨h1, hH⟩, hle⟩
      have hg1 : g (a + idx - (W + H) + 1) = cn := by {
        have h := ((hv (idx + 1)).1 cn hcn).2.2.trans (hsm cn hH)
        rwa [(by { omega } : a + (idx + 1) - (W + H) = a + idx - (W + H) + 1)] at h }
      have hlk := isVanEckFrom_pos_link g M_0 (a + idx - (W + H)) h_rec
        (by { omega }) (by { omega })
      have hp_eq : a + idx - (W + H) - g (a + idx - (W + H) + 1) =
          a + (idx - cn) - (W + H) := by { omega }
      cases hopt : ((st.getD idx (none, [])).1).or ((st.getD (idx - cn) (none, [])).1) with
      | none => exact hv
      | some cb =>
        dsimp only
        have hcb := opt_or_pair_valid hv (hp_eq ▸ hlk.2.1) hopt
        have hs1 := hasg st (idx - cn) cb hv (by { omega }) hcb.1 hcb.2.2
        cases ha1 : assignCode st (idx - cn) cb with
        | none =>
          rw [ha1] at hs1
          exact hs1
        | some s1 =>
          rw [ha1] at hs1
          dsimp only
          have hs2 := hasg s1 idx cb hs1 (by { omega }) hcb.1 hcb.2.1
          cases ha2 : assignCode s1 idx cb with
          | none =>
            rw [ha2] at hs2
            exact hs2
          | some s2 =>
            rw [ha2] at hs2
            exact hfr (cn - 1) s2 (idx - cn + 1) cb hs2 (by { omega }) (fun i hi => by {
              rw [← hcb.2.1]
              exact hlk.2.2 (a + (idx - cn + 1 + i) - (W + H)) (by { omega }) (by { omega }) })
    · exact hv
}

lemma findFwdAux_spec (st : SymArr) (idx cc rem q : ℕ) (h : findFwdAux st idx cc rem = some q) :
    q < rem ∧ (st.getD q (none, [])).1 = some cc ∧
      ∀ i < idx - q - 1, knownNe (st.getD (q + 1 + i) (none, [])) cc = true := by {
  have hall : ∀ cnt lo c, allKnownNeRange st lo cnt c = true →
      ∀ i < cnt, knownNe (st.getD (lo + i) (none, [])) c = true := by {
    intro cnt
    induction cnt with
    | zero => exact fun _ _ _ _ hi => by { omega }
    | succ cnt ih =>
      intro lo c ha i hi
      simp only [allKnownNeRange, Bool.and_eq_true] at ha
      cases i with
      | zero => simpa using ha.1
      | succ u =>
        have hu := ih (lo + 1) c ha.2 u (Nat.lt_of_succ_lt_succ hi)
        rwa [(by { omega } : lo + 1 + u = lo + (u + 1))] at hu }
  induction rem with
  | zero => nomatch h
  | succ r ih =>
    unfold findFwdAux at h
    dsimp only at h
    split_ifs at h with h1 h2 h3
    · injection h with hq
      subst hq
      exact ⟨Nat.lt_succ_self _, beq_iff_eq.mp h1, hall _ _ _ h2⟩
    · rcases ih h with ⟨hlt, heq, hno⟩
      exact ⟨Nat.lt_succ_of_lt hlt, heq, hno⟩
}

/-- Soundness of forward link propagation `stepFwd` at a single index `H ≤ idx < hi`. -/
lemma stepFwd_sound {f : ℕ → ℕ} {M_0 H W hi mCode a idx : ℕ} {g : ℕ → ℕ} {st : SymArr}
    (hH2 : 2 ≤ H) (hHm : H ≤ mCode) (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a)
    (hHi : H ≤ idx) (hih : idx < hi) (hsm : ∀ c ≤ H, f c = c)
    (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hno2 : ∀ j, a - W < j → j ≤ a + hi - (W + H) → g j ≠ 2)
    (hno11 : ∀ j, a - W ≤ j → j < a + hi - (W + H) → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hv : ValidArr f mCode a (W + H) g st) :
    match stepFwd H st idx with
    | none => False | some s' => ValidArr f mCode a (W + H) g s' := by {
  rcases knownNe_and_assign_sound hinj with ⟨hkn, hasg⟩
  unfold stepFwd
  cases hcc : (st.getD idx (none, [])).1 with
  | none => exact hv
  | some cc =>
    dsimp only
    cases hq : findFwdAux st idx cc idx with
    | none => exact hv
    | some q =>
      dsimp only
      rcases findFwdAux_spec st idx cc idx q hq with ⟨hq_lt, hq_eq, hq_no⟩
      rcases (hv idx).1 cc hcc with ⟨_, hcc_m, hg_idx⟩
      rcases (hv q).1 cc hq_eq with ⟨hBq, _, hg_q⟩
      have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (a + q - (W + H)) (a + idx - (W + H))
        h_rec (by { omega }) (by { omega }) (hg_q.trans hg_idx.symm) (fun k hk1 hk2 => by {
          have hne := (hkn st (q + 1 + (k - (a + q - (W + H) + 1))) cc hv hcc_m
            (hq_no (k - (a + q - (W + H) + 1)) (by { omega }))).2
          rw [(by { omega } : a + (q + 1 + (k - (a + q - (W + H) + 1))) - (W + H) = k)] at hne
          rwa [hg_idx] })
      split_ifs with hbad hdH
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
        exact hbad.elim (fun hd2 => hno2 (a + idx - (W + H) + 1) (by { omega }) (by { omega })
          (by { omega })) (fun ⟨hc1, hd1⟩ => hno11 (a + idx - (W + H)) (by { omega })
          (by { omega }) ⟨hg_idx.trans (hc1 ▸ hsm 1 (by { omega })), by { omega }⟩)
      · rw [Nat.ble_eq] at hdH
        exact hasg st (idx + 1) (idx - q) hv (by { omega }) (by { omega })
          ((by { omega } : a + (idx + 1) - (W + H) = a + idx - (W + H) + 1) ▸
            (hgap.trans (by { omega } : a + idx - (W + H) - (a + q - (W + H)) = idx - q)).trans
            (hsm (idx - q) hdH).symm)
      · cases hcn2 : (st.getD (idx + 1) (none, [])).1 with
        | none => exact hv
        | some cn2 =>
          dsimp only
          split_ifs with hc2H
          · have hg2 := ((hv (idx + 1)).1 cn2 hcn2).2.2.trans (hsm cn2 (Nat.ble_eq.mp hc2H))
            have hc2_le : cn2 ≤ H := Nat.ble_eq.mp hc2H
            rw [(by { omega } : a + (idx + 1) - (W + H) = a + idx - (W + H) + 1)] at hg2
            exact absurd (Nat.ble_eq.mpr (by { omega } : idx - q ≤ H)) hdH
          · exact hv
}

/-- Soundness of indexed propagation list `runIdxs`. -/
lemma runIdxs_sound {f : ℕ → ℕ} {M_0 H W hi mCode a : ℕ} {g : ℕ → ℕ}
    (hH2 : 2 ≤ H) (hHm : H ≤ mCode) (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a)
    (hsm : ∀ c ≤ H, f c = c) (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hno2 : ∀ j, a - W < j → j ≤ a + hi - (W + H) → g j ≠ 2)
    (hno11 : ∀ j, a - W ≤ j → j < a + hi - (W + H) → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    ∀ (idxs : List ℕ) (st : SymArr), ValidArr f mCode a (W + H) g st →
      match runIdxs H hi st idxs with
      | none => False | some s' => ValidArr f mCode a (W + H) g s' := by {
  intro idxs
  induction idxs with
  | nil => exact fun _ hv => hv
  | cons idx rest ih =>
    intro st hv
    unfold runIdxs
    split_ifs with hbd
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hbd
      have hb := stepBack_sound (idx := idx) h_rec ha hbd.1 hsm hinj hv
      cases hsb : stepBack H st idx with
      | none =>
        rw [hsb] at hb
        exact hb
      | some s1 =>
        rw [hsb] at hb
        dsimp only
        have hf := stepFwd_sound hH2 hHm h_rec ha hbd.1 (by { omega }) hsm hinj hno2 hno11 hb
        cases hsf : stepFwd H s1 idx with
        | none =>
          rw [hsf] at hf
          exact hf
        | some s2 =>
          rw [hsf] at hf
          exact ih s2 hf
    · exact hv
}

/-- Soundness of leaf `c0` list checker `verifyC0List` (`c0 = 0 .. H + 1`). -/
lemma verifyC0List_sound {f : ℕ → ℕ} {M_0 H L W K mCode a : ℕ} {g : ℕ → ℕ}
    (hH2 : 2 ≤ H) (hHm : H ≤ mCode) (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a)
    (hsm : ∀ c ≤ H, f c = c) (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hno2 : ∀ j, a - W ≤ j → j ≤ a + L + K → g j ≠ 2)
    (hno11 : ∀ j, a - W ≤ j → j < a + L + K → ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    ∀ (c0s : List (List ℕ)) (c0 : ℕ) (st : SymArr),
      verifyC0List H (W + H) (W + H + L + K) st c0 c0s = true →
      ValidArr f mCode a (W + H) g st →
      ∀ c, c0 ≤ c → c < H + 2 → c ≤ mCode → c ≠ 2 → g a = f c → False := by {
  rcases knownNe_and_assign_sound hinj with ⟨hkn, hasg⟩
  have hrun := runIdxs_sound (hi := W + H + L + K) hH2 hHm h_rec ha hsm hinj
    (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
    (fun j hj1 hj2 => hno11 j hj1 (by { omega }))
  intro c0s
  induction c0s with
  | nil =>
    intro c0 _ hv_c0 _ c hc_ge hc_lt _ _ _
    simp only [verifyC0List, Nat.ble_eq] at hv_c0
    omega
  | cons u2 rest ih =>
    intro c0 st hv_c0 hv c hc_ge hc_lt hcm hc2 hgc
    simp only [verifyC0List, Bool.and_eq_true] at hv_c0
    rcases eq_or_lt_of_le hc_ge with rfl | hgt
    · have hl1 := hv_c0.1
      have hga_eq : g (a + (W + H) - (W + H)) = f c0 := (Nat.add_sub_cancel a (W + H)).symm ▸ hgc
      split_ifs at hl1 with hskip
      · rw [Bool.or_eq_true] at hskip
        rcases hskip with heq2 | hk
        · exact hc2 (beq_iff_eq.mp heq2)
        · exact (hkn st (W + H) c0 hv hcm hk).2 hga_eq
      · have ha1 := hasg st (W + H) c0 hv (Nat.le_add_left _ _) hcm hga_eq
        cases hs1 : assignCode st (W + H) c0 with
        | none =>
          rw [hs1] at ha1
          exact ha1
        | some s1 =>
          rw [hs1] at ha1 hl1
          have hr := hrun u2 s1 ha1
          rw [Option.isNone_iff_eq_none.mp hl1] at hr
          exact hr
    · exact ih (c0 + 1) st hv_c0.2 hv c hgt hc_lt hcm hc2 hgc
}

lemma verifyEsc_fo_sound {f : ℕ → ℕ} {H L W K mCode a t : ℕ} {g : ℕ → ℕ} {s1 : SymArr}
    {sub : EscTree} (hsm : ∀ c ≤ H, f c = c) (hgt_f : ∀ c, ¬ c ≤ H → f c = g a)
    (hm_or : mCode = H ∨ H < g a) (hw1 : 1 ≤ g (a + t + 1))
    (hwH : g (a + t + 1) ≤ H) (hne2 : g (a + t + 1) ≠ 2) (hr : ValidArr f mCode a (W + H) g s1)
    (hv2 : (match (s1.getD (W + H + t + 1) (none, [])).1 with
      | none => false
      | some v => if !(Nat.ble 1 v && Nat.ble v H) || (v == 2) then true
        else verifyEsc H L (W + H) (W + H + L + K) (t + 1) 1 s1 sub) = true)
    (ih : verifyEsc H L (W + H) (W + H + L + K) (t + 1) 1 s1 sub = true →
      ValidArr f mCode a (W + H) g s1 → False) : False := by {
  cases hget : (s1.getD (W + H + t + 1) (none, [])).1 with
  | none =>
    rw [hget] at hv2
    nomatch hv2
  | some v =>
    rw [hget] at hv2
    rcases (hr _).1 v hget with ⟨_, hvm, hgv⟩
    rw [(by { omega } : a + (W + H + t + 1) - (W + H) = a + t + 1)] at hgv
    have hvH : v ≤ H := by {
      by_contra hgt
      rcases hm_or with rfl | hga_gt
      · omega
      · have hfv := hgv.trans (hgt_f v hgt)
        omega }
    have hgv' : g (a + t + 1) = v := hgv.trans (hsm v hvH)
    have hcond : ((!(Nat.ble 1 v && Nat.ble v H)) || (v == 2)) = false := by {
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, Nat.ble_eq,
        beq_eq_false_iff_ne]
      exact ⟨⟨by { omega }, hvH⟩, hgv' ▸ hne2⟩ }
    dsimp only at hv2
    rw [hcond] at hv2
    exact ih hv2 hr
}

lemma verifyEsc_tr_sound {f : ℕ → ℕ} {H L W K mCode a t dn : ℕ} {g : ℕ → ℕ} {st : SymArr}
    {sub : EscTree} (hHm : H ≤ mCode) (hsm : ∀ c ≤ H, f c = c)
    (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hwH : g (a + t + 1) ≤ H) (hv : ValidArr f mCode a (W + H) g st)
    (htry : (if (dn == 2) || knownNe (st.getD (W + H + t + 1) (none, [])) dn then true
       else match assignCode st (W + H + t + 1) dn with
         | none => true
         | some s1 => verifyEsc H L (W + H) (W + H + L + K) (t + 1) 1 s1 sub) = true)
    (ih_sub : ∀ s1, verifyEsc H L (W + H) (W + H + L + K) (t + 1) 1 s1 sub = true →
      ValidArr f mCode a (W + H) g s1 → False)
    (hd2 : dn ≠ 2) (hgd : g (a + t + 1) = dn) : False := by {
  rcases knownNe_and_assign_sound hinj with ⟨hkn, hasg⟩
  have hgd' : g (a + (W + H + t + 1) - (W + H)) = f dn :=
    (by { omega } : a + (W + H + t + 1) - (W + H) = a + t + 1) ▸
      hgd.trans (hsm dn (hgd ▸ hwH)).symm
  split_ifs at htry with hskip
  · rw [Bool.or_eq_true] at hskip
    exact hskip.elim (fun h2 => hd2 (beq_iff_eq.mp h2))
      (fun hk => (hkn st _ dn hv (by { omega }) hk).2 hgd')
  · have ha1 := hasg st _ dn hv (by { omega }) (by { omega }) hgd'
    cases hs1 : assignCode st (W + H + t + 1) dn with
    | none =>
      rw [hs1] at ha1
      exact ha1
    | some s1 =>
      rw [hs1] at ha1 htry
      exact ih_sub s1 htry ha1
}

lemma runIdxs_elim {f : ℕ → ℕ} {M_0 H L W K mCode a : ℕ} {g : ℕ → ℕ}
    (hH2 : 2 ≤ H) (hHm : H ≤ mCode) (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a)
    (hsm : ∀ c ≤ H, f c = c) (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hno2 : ∀ j, a - W ≤ j → j ≤ a + L + K → g j ≠ 2)
    (hno11 : ∀ j, a - W ≤ j → j < a + L + K → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (idxs : List ℕ) (st : SymArr) (k : SymArr → Bool) (hv : ValidArr f mCode a (W + H) g st)
    (hk : (match runIdxs H (W + H + L + K) st idxs with | none => true | some s1 => k s1) = true)
    (hcont : ∀ s1, ValidArr f mCode a (W + H) g s1 → k s1 = true → False) : False := by {
  have hr := runIdxs_sound (hi := W + H + L + K) hH2 hHm h_rec ha hsm hinj
    (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
    (fun j hj1 hj2 => hno11 j hj1 (by { omega })) idxs st hv
  cases hs1 : runIdxs H (W + H + L + K) st idxs with
  | none => rwa [hs1] at hr
  | some s1 =>
    rw [hs1] at hr hk
    exact hcont s1 hr hk
}

/-- Structural induction soundness of `verifyEsc` across all 6 `EscTree` constructors. -/
lemma verifyEsc_sound {f : ℕ → ℕ} {M_0 H L W K c0 mCode a : ℕ} {g : ℕ → ℕ}
    (hH2 : 2 ≤ H) (hHm : H ≤ mCode) (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a)
    (hsm : ∀ c ≤ H, f c = c) (hgt_f : ∀ c, ¬ c ≤ H → f c = g a)
    (hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2)
    (hc0_p : c0 < H + 2 ∧ c0 ≤ mCode ∧ c0 ≠ 2 ∧ g a = f c0 ∧ (mCode = H ∨ H < g a))
    (hno2 : ∀ j, a - W ≤ j → j ≤ a + L + K → g j ≠ 2)
    (hno11 : ∀ j, a - W ≤ j → j < a + L + K → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hwalk : ∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H) :
    ∀ (sub : EscTree) (t dn : ℕ) (st : SymArr),
      verifyEsc H L (W + H) (W + H + L + K) t dn st sub = true → ValidArr f mCode a (W + H) g st →
      (∀ d, 1 ≤ d → d < dn → d ≠ 2 → g (a + t + 1) ≠ d) → False := by {
  let hrun := runIdxs_elim hH2 hHm h_rec ha hsm hinj hno2 hno11
  have hc0s := verifyC0List_sound hH2 hHm h_rec ha hsm hinj hno2 hno11
  intro sub
  induction sub with
  | dn =>
    intro t dn _ hv_e _ hprev
    simp only [verifyEsc, Bool.and_eq_true, Nat.ble_eq] at hv_e
    have hw := hwalk t hv_e.1
    exact hprev (g (a + t + 1)) hw.1 (by { omega }) (hno2 _ (by { omega }) (by { omega })) rfl
  | di idxs =>
    intro _ _ st hv_e hv _
    exact hrun idxs st (fun _ => false) hv (by {
      rw [Option.isNone_iff_eq_none.mp hv_e] }) (fun _ _ h => nomatch h)
  | c0 idxs c0s =>
    exact fun _ _ st hv_e hv _ => hrun idxs st _ hv hv_e fun s1 hr h =>
      hc0s c0s 0 s1 h hr c0 (Nat.zero_le _) hc0_p.1 hc0_p.2.1 hc0_p.2.2.1 hc0_p.2.2.2.1
  | pr idxs sub ih =>
    exact fun t _ st hv_e hv _ => hrun idxs st _ hv hv_e fun s1 hr h =>
      ih t 1 s1 h hr (fun _ _ hlt => by { omega })
  | fo idxs sub ih =>
    intro t _ st hv_e hv _
    simp only [verifyEsc, Bool.and_eq_true, Nat.ble_eq] at hv_e
    exact hrun idxs st _ hv hv_e.2 fun s1 hr h =>
      verifyEsc_fo_sound hsm hgt_f hc0_p.2.2.2.2 (hwalk t hv_e.1).1 (hwalk t hv_e.1).2
        (hno2 (a + t + 1) (by { omega }) (by { omega })) hr h
        (fun h1 h2 => ih (t + 1) 1 s1 h1 h2 (fun _ _ hlt => by { omega }))
  | tr sub rest ih_sub ih_rest =>
    intro t dn st hv_e hv hprev
    simp only [verifyEsc, Bool.and_eq_true, Nat.ble_eq] at hv_e
    refine ih_rest t (dn + 1) st hv_e.2 hv (fun d hd1 hlt hd2 hgd => ?_)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
    · exact hprev d hd1 hlt' hd2 hgd
    · exact verifyEsc_tr_sound hHm hsm hinj (hwalk t hv_e.1.1).2 hv hv_e.1.2
        (fun s1 h1 h2 => ih_sub (t + 1) 1 s1 h1 h2 (fun _ _ hlt'' => by { omega })) hd2 hgd
}

/-- Master soundness of `checkEscCert`: a verified `EscTree` refutes `L`-step escape-free walks. -/
lemma checkEscCert_sound (g : ℕ → ℕ) (M_0 H a L W K : ℕ) (tr : EscTree) (hH2 : 2 ≤ H)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 + W ≤ a)
    (hno2 : ∀ j, a - W ≤ j → j ≤ a + L + K → g j ≠ 2)
    (hno11 : ∀ j, a - W ≤ j → j < a + L + K → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hwalk : ∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H)
    (hcert : checkEscCert H L W K tr = true) : False := by {
  let f : ℕ → ℕ := fun c => if c ≤ H then c else g a
  let c0 : ℕ := if g a ≤ H then g a else H + 1
  let mCode : ℕ := if g a ≤ H then H else H + 1
  have hHm : H ≤ mCode := by {
    dsimp only [mCode]
    split_ifs with h
    · exact le_rfl
    · exact Nat.le_succ H }
  have hinj : ∀ c1 ≤ mCode, ∀ c2 ≤ mCode, f c1 = f c2 → c1 = c2 := fun c1 hc1 c2 hc2 heq => by {
    dsimp only [f, mCode] at hc1 hc2 heq
    by_cases hga : g a ≤ H
    · rw [if_pos hga] at hc1 hc2
      rwa [if_pos hc1, if_pos hc2] at heq
    · rw [if_neg hga] at hc1 hc2
      split_ifs at heq
      · exact heq
      · omega
      · omega
      · omega }
  have hc0_p : c0 < H + 2 ∧ c0 ≤ mCode ∧ c0 ≠ 2 ∧ g a = f c0 ∧ (mCode = H ∨ H < g a) := by {
    have hneA := hno2 a (by { omega }) (by { omega })
    dsimp only [f, c0, mCode]
    by_cases h : g a ≤ H
    · rw [if_pos h, if_pos h, if_pos h]
      exact ⟨by { omega }, h, hneA, rfl, Or.inl rfl⟩
    · rw [if_neg h, if_neg h, if_neg (by { omega })]
      exact ⟨by { omega }, le_rfl, by { omega }, rfl, Or.inr (by { omega })⟩ }
  have hrep : ∀ n j, (List.replicate n ((none, []) : SymCell)).getD j (none, []) = (none, []) :=
    fun n => by {
      induction n with
      | zero => exact fun _ => rfl
      | succ _ ih => exact fun j => match j with | 0 => rfl | k + 1 => ih k }
  exact verifyEsc_sound (f := f) hH2 hHm h_rec ha (fun _ hc => if_pos hc) (fun _ hc => if_neg hc)
    hinj hc0_p hno2 hno11 hwalk tr 0 1 _ hcert
    (fun idx => by {
      rw [hrep]
      exact ⟨fun _ h => by { cases h }, fun _ h => by { cases h }⟩ })
    (fun _ _ hlt => by { omega })
}

/-- Select the precomputed refutation tree `escTree_H2` .. `escTree_H6`. -/
def escTreeOf : ℕ → EscTree
  | 2 => escTree_H2 | 3 => escTree_H3 | 4 => escTree_H4 | 5 => escTree_H5 | 6 => escTree_H6
  | _ => .dn

/-- **Sharp `H = 6` Escape-Free Walk Upper Bound (`L_max(6) = 7`)**: in any `IsVanEckFrom g M_0`
sequence with `M_0 + 3 ≤ a` that is `2`-free on `[a - 3, a + L + 1]` and `(1, 1)`-free on
`[a - 3, a + L]`, every escape-free walk (`1 ≤ g(a + t + 1) ≤ 6`) has length `L ≤ 7`. -/
theorem escape_free_walk_le_seven_H6 (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha : M_0 + 3 ≤ a)
    (hno2 : ∀ j, a - 3 ≤ j → j ≤ a + L + 1 → g j ≠ 2)
    (hno11 : ∀ j, a - 3 ≤ j → j ≤ a + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hwalk : ∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ 6) : L ≤ 7 := by {
  by_contra hgt
  exact checkEscCert_sound g M_0 6 a 8 3 1 escTree_H6 (by { omega }) h_rec ha
    (fun j hj1 hj2 => hno2 j hj1 (by { omega }))
    (fun j hj1 hj2 => hno11 j hj1 (by { omega }))
    (fun t ht => hwalk t (by { omega })) rfl
}

/-- **Master Sharp Escape-Free Walk Characterization (`H = 2..6` Upper & `H = 2..7` Lower)**:
proves both the tight upper bounds `L ≤ L_max(H) = 1, 3, 5, 5, 7` for `H = 2..6` (sharpening
Road 09's burn-in bounds `5, 9, 11` on `H = 3..5` and establishing `L_max(6) = 7`) and exact
attainment of `1, 3, 5, 5, 7, 11` across `H = 2..7` by concrete post-birth witnesses. -/
theorem escape_free_walk_sharp_bounds_H2_to_H6 (H : ℕ) (hH2 : 2 ≤ H) (hH6 : H ≤ 6) :
    (∀ (g : ℕ → ℕ) (M_0 a L : ℕ), IsVanEckFrom g M_0 → M_0 + wPreHorizon H ≤ a →
      (∀ j, a - wPreHorizon H ≤ j → j ≤ a + L + 1 → g j ≠ 2) →
      (∀ j, a - wPreHorizon H ≤ j → j ≤ a + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ t < L, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H) → L ≤ lMaxHorizon H) ∧
    (∃ (g : ℕ → ℕ) (M_0 a : ℕ), IsVanEckFrom g M_0 ∧ g 0 = 0 ∧ M_0 + max H 4 ≤ a ∧
      (∀ v, 1 ≤ v → v ≤ H → v ≠ 2 → ∃ i < M_0, g i = v) ∧
      (∀ j ≤ a + lMaxHorizon H + 2, g j ≠ 2) ∧
      (∀ j ≤ a + lMaxHorizon H + 1, ¬ (g j = 1 ∧ g (j + 1) = 1)) ∧
      (∀ t < lMaxHorizon H, 1 ≤ g (a + t + 1) ∧ g (a + t + 1) ≤ H)) := by {
  refine ⟨fun g M_0 a L h_rec ha hno2 hno11 hwalk => ?_, ?_⟩
  · by_contra hgt
    have hcert : checkEscCert H (lMaxHorizon H + 1) (wPreHorizon H) (kPostHorizon H)
        (escTreeOf H) = true := by {
      interval_cases H
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl }
    have hk_le : kPostHorizon H ≤ 1 := by {
      interval_cases H
      · decide
      · decide
      · decide
      · decide
      · decide }
    exact checkEscCert_sound g M_0 H a (lMaxHorizon H + 1) (wPreHorizon H) (kPostHorizon H)
      (escTreeOf H) hH2 h_rec ha (fun j hj1 hj2 => hno2 j hj1 (by { omega }))
      (fun j hj1 hj2 => hno11 j hj1 (by { omega }))
      (fun t ht => hwalk t (by { omega })) hcert
  · rcases sharp_escape_free_witnesses_H2_to_H7 H hH2 (by { omega }) with
      ⟨g, M_0, a, h1, h2, h3, h4, _, h6, h7, h8, _⟩
    exact ⟨g, M_0, a, h1, h2, h3, h4, h6, h7, h8⟩
}

/-- **Unconditional `vanEckNthTerm` Escape-Free Caps & Sharpened Zero-Free Window Bounds
(`H = 2..6`)**: holds on every `2`-free window of `vanEckNthTerm` (`wPreHorizon H ≤ a`, with NO
`66 ≤ a` cutoff!) and tightens zero-free post-cut window lengths to `W ≤ 2, 4, 9, 10, 11`. -/
theorem vanEck_and_zero_free_window_sharp_bounds (H : ℕ) (hH2 : 2 ≤ H) (hH6 : H ≤ 6) :
    (∀ a L, wPreHorizon H ≤ a →
      (∀ j, a - wPreHorizon H ≤ j → j ≤ a + L + 1 → vanEckNthTerm j ≠ 2) →
      (∀ t < L, 1 ≤ vanEckNthTerm (a + t + 1) ∧ vanEckNthTerm (a + t + 1) ≤ H) →
      L ≤ lMaxHorizon H) ∧
    (∀ (g : ℕ → ℕ) (M_0 A W : ℕ), IsVanEckFrom g M_0 → M_0 ≤ A → (∀ i ≤ A, g i ≤ H) →
      (∀ j, A ≤ j → j ≤ A + W → g j ≠ 2) →
      (∀ j, A ≤ j → j < A + W → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ k, 1 ≤ k → k ≤ W → g (A + k) ≠ 0) →
      W ≤ wPreHorizon H + lMaxHorizon H + 1) := by {
  have hub := (escape_free_walk_sharp_bounds_H2_to_H6 H hH2 hH6).1
  refine ⟨fun a L ha hno2 hwalk => hub vanEckNthTerm 0 a L (vanEckNthTerm_isVanEckFrom 0)
    (by { omega }) hno2 (fun j _ _ => vanEck_no_consecutive_ones j) hwalk,
    fun g M_0 A W h_rec hA hpref hno2 hno11 hzf => ?_⟩
  by_contra hWgt
  have hloc := (zero_free_window_bounded_by_prefix g M_0 H A W h_rec hA hpref hzf).2
  have hle := hub g M_0 (A + wPreHorizon H) (lMaxHorizon H + 1) h_rec (by { omega })
    (fun j hj1 hj2 => hno2 j (by { omega }) (by { omega }))
    (fun j hj1 hj2 => hno11 j (by { omega }) (by { omega }))
    (fun t ht => by {
      have hb := hloc (wPreHorizon H + t) (by { omega })
      rwa [(by { omega } : A + (wPreHorizon H + t) + 1 = A + wPreHorizon H + t + 1)] at hb })
  omega
}

end R09Sub08
