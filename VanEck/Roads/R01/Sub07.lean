import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.07 — Compact Witness-Tree Verifier (`O(true_branches)`) & Raw `W = 0, z_0 = 6`

1. **Unboxed `Space1024` Lookup Engine over `VanEckTrie`**:
   - Mirrors depth-`10` `VanEckTrie` states (`spaceOfVanEck`) into a sparse `2 × 8 × 8 × 8` unboxed
     table (`spaceGet_spaceSet`, `spaceGet_spaceOfVanEck`) for fast `decide +kernel` reduction.
2. **Compact Inductive `CutWitnessTree` (`O(true_branches)`) & `verifyCutWitness`**:
   - Collapses deterministic runs (`98.7%` of `z_0 = 6` steps) into `.hit steps`, `.checkpoint`, and
     `.branch steps bvar zeroChild freeBranches` recording chosen unbound branch variable `bvar`.
   - `verifyCutWitness_sound` and `verifySpineSegment_sound` prove compositional soundness over
     `VanEckTrie` without trusting the Radix-91 decoder.
3. **Kernel-Certified Raw `W = 0, z_0 = 6` Universal Obstruction (`1,974` True Branches)**:
   - Certifies raw `W = 0` `z_0 = 6` (`z0_six_raw_w0_universal_obstruction`, sharp bound `k ≤ 984`),
     refutes all `2`-free `IsVanEckFrom f 6` (`z0_six_no_two_free_isVanEckFrom`), certifies `1,974`
     true branches (`rawCutZ0_six_branches_eq_1974`), and bridges `z_0 ≥ 7` to `InfiniteTwos`.
-/

namespace R01Sub07

/-!
## 1. Non-Recursive Unboxed `Space1024` Accelerator over `VanEckTrie`
-/

/-- Sparse 8-way vector node avoiding allocation on `.empty` subtrees. -/
inductive OctVec (α : Type) where
  | empty : OctVec α
  | mk : α → α → α → α → α → α → α → α → OctVec α

/-- Force a `Nat` to a height-1 GMP literal expression `Nat.add p 1`. -/
def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | .zero => k 0
  | .succ p => k (Nat.add p 1)

lemma forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by {
  cases n with
  | zero => rfl
  | succ _ => rfl
}

/-- Strictly evaluate an `OctVec` constructor before continuing. -/
def withOct {α β : Type} (v : OctVec α) (k : OctVec α → β) : β :=
  match v with
  | .empty => k .empty
  | u => k u

lemma withOct_eq {α β : Type} (v : OctVec α) (k : OctVec α → β) : withOct v k = k v := by {
  cases v with
  | empty => rfl
  | mk _ _ _ _ _ _ _ _ => rfl
}

/-- Balanced 3-bit lookup in an `OctVec α` (`0 ≤ i < 8`). -/
def octGet {α : Type} (dflt : α) (t : OctVec α) (i : ℕ) : α :=
  match t with
  | .empty => dflt
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    match Nat.ble i 3 with
    | true =>
      match Nat.ble i 1 with
      | true => match Nat.beq i 0 with | true => x0 | false => x1
      | false => match Nat.beq i 2 with | true => x2 | false => x3
    | false =>
      match Nat.ble i 5 with
      | true => match Nat.beq i 4 with | true => x4 | false => x5
      | false => match Nat.beq i 6 with | true => x6 | false => x7

/-- Balanced 3-bit functional update on `OctVec α` (`0 ≤ i < 8`). -/
def octSet {α : Type} (dflt : α) (t : OctVec α) (i : ℕ) (v : α) : OctVec α :=
  match t with
  | .empty =>
    match Nat.ble i 3 with
    | true =>
      match Nat.ble i 1 with
      | true =>
        match Nat.beq i 0 with
        | true => .mk v dflt dflt dflt dflt dflt dflt dflt
        | false => .mk dflt v dflt dflt dflt dflt dflt dflt
      | false =>
        match Nat.beq i 2 with
        | true => .mk dflt dflt v dflt dflt dflt dflt dflt
        | false => .mk dflt dflt dflt v dflt dflt dflt dflt
    | false =>
      match Nat.ble i 5 with
      | true =>
        match Nat.beq i 4 with
        | true => .mk dflt dflt dflt dflt v dflt dflt dflt
        | false => .mk dflt dflt dflt dflt dflt v dflt dflt
      | false =>
        match Nat.beq i 6 with
        | true => .mk dflt dflt dflt dflt dflt dflt v dflt
        | false => .mk dflt dflt dflt dflt dflt dflt dflt v
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    match Nat.ble i 3 with
    | true =>
      match Nat.ble i 1 with
      | true =>
        match Nat.beq i 0 with
        | true => .mk v x1 x2 x3 x4 x5 x6 x7
        | false => .mk x0 v x2 x3 x4 x5 x6 x7
      | false =>
        match Nat.beq i 2 with
        | true => .mk x0 x1 v x3 x4 x5 x6 x7
        | false => .mk x0 x1 x2 v x4 x5 x6 x7
    | false =>
      match Nat.ble i 5 with
      | true =>
        match Nat.beq i 4 with
        | true => .mk x0 x1 x2 x3 v x5 x6 x7
        | false => .mk x0 x1 x2 x3 x4 v x6 x7
      | false =>
        match Nat.beq i 6 with
        | true => .mk x0 x1 x2 x3 x4 x5 v x7
        | false => .mk x0 x1 x2 x3 x4 x5 x6 v

lemma nat_ble_false_of_gt (a b : ℕ) (h : b < a) : Nat.ble a b = false := by {
  cases hb : Nat.ble a b with
  | false => rfl
  | true =>
    have hle := Nat.ble_eq.mp hb
    omega
}

lemma octGet_mk_hi {α : Type} (dflt x0 x1 x2 x3 x4 x5 x6 x7 : α) (j : ℕ) (hj : 4 ≤ j) :
    octGet dflt (.mk x0 x1 x2 x3 x4 x5 x6 x7) j =
      match Nat.ble j 5 with
      | true => match Nat.beq j 4 with | true => x4 | false => x5
      | false => match Nat.beq j 6 with | true => x6 | false => x7 := by {
  unfold octGet
  rw [nat_ble_false_of_gt j 3 (by { omega })]
}

lemma octGet_mk_lo {α : Type} (dflt x0 x1 x2 x3 x4 x5 x6 x7 : α) (j : ℕ) (hj : j ≤ 3) :
    octGet dflt (.mk x0 x1 x2 x3 x4 x5 x6 x7) j =
      match Nat.ble j 1 with
      | true => match Nat.beq j 0 with | true => x0 | false => x1
      | false => match Nat.beq j 2 with | true => x2 | false => x3 := by {
  unfold octGet
  rw [Nat.ble_eq.mpr hj]
}

lemma octGet_octSet_mk_lo {α : Type} (dflt x0 x1 x2 x3 x4 x5 x6 x7 v : α) (i j : ℕ)
    (hi : i < 4) (hj : j < 8) :
    octGet dflt (octSet dflt (.mk x0 x1 x2 x3 x4 x5 x6 x7) i v) j =
      if j = i then v else octGet dflt (.mk x0 x1 x2 x3 x4 x5 x6 x7) j := by {
  by_cases hj4 : 4 ≤ j
  · have hne : j ≠ i := by { omega }
    rw [if_neg hne, octGet_mk_hi dflt x0 x1 x2 x3 x4 x5 x6 x7 j hj4]
    interval_cases i
    · exact octGet_mk_hi dflt v x1 x2 x3 x4 x5 x6 x7 j hj4
    · exact octGet_mk_hi dflt x0 v x2 x3 x4 x5 x6 x7 j hj4
    · exact octGet_mk_hi dflt x0 x1 v x3 x4 x5 x6 x7 j hj4
    · exact octGet_mk_hi dflt x0 x1 x2 v x4 x5 x6 x7 j hj4
  · have hj_lt : j < 4 := by { omega }
    interval_cases i
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
}

lemma octGet_octSet_mk_hi {α : Type} (dflt x0 x1 x2 x3 x4 x5 x6 x7 v : α) (i j : ℕ)
    (hi4 : 4 ≤ i) (hi8 : i < 8) (hj : j < 8) :
    octGet dflt (octSet dflt (.mk x0 x1 x2 x3 x4 x5 x6 x7) i v) j =
      if j = i then v else octGet dflt (.mk x0 x1 x2 x3 x4 x5 x6 x7) j := by {
  by_cases hj3 : j ≤ 3
  · have hne : j ≠ i := by { omega }
    rw [if_neg hne, octGet_mk_lo dflt x0 x1 x2 x3 x4 x5 x6 x7 j hj3]
    interval_cases i
    · exact octGet_mk_lo dflt x0 x1 x2 x3 v x5 x6 x7 j hj3
    · exact octGet_mk_lo dflt x0 x1 x2 x3 x4 v x6 x7 j hj3
    · exact octGet_mk_lo dflt x0 x1 x2 x3 x4 x5 v x7 j hj3
    · exact octGet_mk_lo dflt x0 x1 x2 x3 x4 x5 x6 v j hj3
  · have hj4 : 4 ≤ j := by { omega }
    interval_cases i
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
}

lemma octSet_empty_eq {α : Type} (dflt : α) (i : ℕ) (v : α) :
    octSet dflt .empty i v = octSet dflt (.mk dflt dflt dflt dflt dflt dflt dflt dflt) i v := by {
  rfl
}

lemma octGet_const_mk {α : Type} (dflt : α) (j : ℕ) :
    octGet dflt (.mk dflt dflt dflt dflt dflt dflt dflt dflt) j = dflt := by {
  unfold octGet
  cases Nat.ble j 3 with
  | true =>
    cases Nat.ble j 1 with
    | true => cases Nat.beq j 0 with | true => rfl | false => rfl
    | false => cases Nat.beq j 2 with | true => rfl | false => rfl
  | false =>
    cases Nat.ble j 5 with
    | true => cases Nat.beq j 4 with | true => rfl | false => rfl
    | false => cases Nat.beq j 6 with | true => rfl | false => rfl
}

lemma octGet_octSet {α : Type} (dflt : α) (t : OctVec α) (i j : ℕ) (v : α)
    (hi : i < 8) (hj : j < 8) :
    octGet dflt (octSet dflt t i v) j = if j = i then v else octGet dflt t j := by {
  cases t with
  | empty =>
    rw [octSet_empty_eq]
    have hm : octGet dflt .empty j = octGet dflt (.mk dflt dflt dflt dflt dflt dflt dflt dflt) j :=
      (octGet_const_mk dflt j).symm
    rw [hm]
    by_cases hi4 : i < 4
    · exact octGet_octSet_mk_lo dflt dflt dflt dflt dflt dflt dflt dflt dflt v i j hi4 hj
    · exact octGet_octSet_mk_hi dflt dflt dflt dflt dflt dflt dflt dflt dflt v i j
        (by { omega }) hi hj
  | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    by_cases hi4 : i < 4
    · exact octGet_octSet_mk_lo dflt x0 x1 x2 x3 x4 x5 x6 x7 v i j hi4 hj
    · exact octGet_octSet_mk_hi dflt x0 x1 x2 x3 x4 x5 x6 x7 v i j (by { omega }) hi hj
}

/-- Unboxed 1024-entry table (`2 × 8 × 8 × 8`) storing `0` for `none` and `q + 1` for `some q`. -/
structure Space1024 where
  lo : OctVec (OctVec (OctVec ℕ))
  hi : OctVec (OctVec (OctVec ℕ))

def blockGet (b : OctVec (OctVec ℕ)) (k : ℕ) : ℕ :=
  match b with
  | .empty => 0
  | _ =>
    forceN (Nat.div k 8) (fun i =>
      forceN (Nat.mod k 8) (fun j => octGet 0 (octGet .empty b i) j))

def blockSet (b : OctVec (OctVec ℕ)) (k v : ℕ) : OctVec (OctVec ℕ) :=
  forceN (Nat.div k 8) (fun i =>
    forceN (Nat.mod k 8) (fun j =>
      withOct (octSet 0 (octGet .empty b i) j v) (fun u => octSet .empty b i u)))

def cubeGet (c : OctVec (OctVec (OctVec ℕ))) (k : ℕ) : ℕ :=
  match c with
  | .empty => 0
  | _ =>
    forceN (Nat.div k 64) (fun i =>
      forceN (Nat.mod k 64) (fun j => blockGet (octGet .empty c i) j))

def cubeSet (c : OctVec (OctVec (OctVec ℕ))) (k v : ℕ) : OctVec (OctVec (OctVec ℕ)) :=
  forceN (Nat.div k 64) (fun i =>
    forceN (Nat.mod k 64) (fun j =>
      withOct (blockSet (octGet .empty c i) j v) (fun u => octSet .empty c i u)))

def spaceGet (s : Space1024) (k : ℕ) : ℕ :=
  match Nat.ble k 511 with
  | true => cubeGet s.lo k
  | false => forceN (Nat.sub k 512) (fun k1 => cubeGet s.hi k1)

def spaceSet (s : Space1024) (k v : ℕ) : Space1024 :=
  match Nat.ble k 511 with
  | true => withOct (cubeSet s.lo k v) (fun lo1 => ⟨lo1, s.hi⟩)
  | false =>
    forceN (Nat.sub k 512) (fun k1 => withOct (cubeSet s.hi k1 v) (fun hi1 => ⟨s.lo, hi1⟩))

lemma blockGet_eq (b : OctVec (OctVec ℕ)) (k : ℕ) :
    blockGet b k = octGet 0 (octGet .empty b (k / 8)) (k % 8) := by {
  cases b with
  | empty => rfl
  | mk _ _ _ _ _ _ _ _ =>
    dsimp only [blockGet]
    rw [forceN_eq, forceN_eq]
    rfl
}

lemma blockGet_blockSet (b : OctVec (OctVec ℕ)) (k q v : ℕ) (hk : k < 64) (hq : q < 64) :
    blockGet (blockSet b k v) q = if q = k then v else blockGet b q := by {
  unfold blockSet
  rw [forceN_eq, forceN_eq, withOct_eq, blockGet_eq, blockGet_eq]
  change octGet 0 (octGet .empty (octSet .empty b (k / 8)
      (octSet 0 (octGet .empty b (k / 8)) (k % 8) v)) (q / 8)) (q % 8) = _
  rw [octGet_octSet .empty b (k / 8) (q / 8) _ (by { omega }) (by { omega })]
  by_cases hdiv : q / 8 = k / 8
  · rw [if_pos hdiv, hdiv, octGet_octSet 0 _ (k % 8) (q % 8) v (by { omega }) (by { omega })]
    by_cases hqk : q = k
    · rw [if_pos (congrArg (· % 8) hqk), if_pos hqk]
    · have hmod : q % 8 ≠ k % 8 := by { omega }
      rw [if_neg hmod, if_neg hqk]
  · have hqk : q ≠ k := fun heq => hdiv (congrArg (· / 8) heq)
    rw [if_neg hdiv, if_neg hqk]
}

lemma cubeGet_eq (c : OctVec (OctVec (OctVec ℕ))) (k : ℕ) :
    cubeGet c k = blockGet (octGet .empty c (k / 64)) (k % 64) := by {
  cases c with
  | empty => rfl
  | mk _ _ _ _ _ _ _ _ =>
    dsimp only [cubeGet]
    rw [forceN_eq, forceN_eq]
    rfl
}

lemma cubeGet_cubeSet (c : OctVec (OctVec (OctVec ℕ))) (k q v : ℕ) (hk : k < 512) (hq : q < 512) :
    cubeGet (cubeSet c k v) q = if q = k then v else cubeGet c q := by {
  unfold cubeSet
  rw [forceN_eq, forceN_eq, withOct_eq, cubeGet_eq, cubeGet_eq]
  change blockGet (octGet .empty (octSet .empty c (k / 64)
      (blockSet (octGet .empty c (k / 64)) (k % 64) v)) (q / 64)) (q % 64) = _
  rw [octGet_octSet .empty c (k / 64) (q / 64) _ (by { omega }) (by { omega })]
  by_cases hdiv : q / 64 = k / 64
  · rw [if_pos hdiv, hdiv, blockGet_blockSet _ (k % 64) (q % 64) v (by { omega }) (by { omega })]
    by_cases hqk : q = k
    · rw [if_pos (congrArg (· % 64) hqk), if_pos hqk]
    · have hmod : q % 64 ≠ k % 64 := by { omega }
      rw [if_neg hmod, if_neg hqk]
  · have hqk : q ≠ k := fun heq => hdiv (congrArg (· / 64) heq)
    rw [if_neg hdiv, if_neg hqk]
}

lemma spaceGet_spaceSet (s : Space1024) (k q v : ℕ) (hk : k < 1024) (hq : q < 1024) :
    spaceGet (spaceSet s k v) q = if q = k then v else spaceGet s q := by {
  unfold spaceSet spaceGet
  by_cases hk5 : k ≤ 511
  · rw [Nat.ble_eq.mpr hk5]
    dsimp only
    rw [withOct_eq]
    by_cases hq5 : q ≤ 511
    · rw [Nat.ble_eq.mpr hq5]
      exact cubeGet_cubeSet s.lo k q v (by { omega }) (by { omega })
    · rw [nat_ble_false_of_gt q 511 (by { omega }), if_neg (by { omega })]
  · rw [nat_ble_false_of_gt k 511 (by { omega })]
    dsimp only
    rw [forceN_eq, withOct_eq]
    by_cases hq5 : q ≤ 511
    · rw [Nat.ble_eq.mpr hq5, if_neg (by { omega })]
    · rw [nat_ble_false_of_gt q 511 (by { omega })]
      dsimp only
      have hks : Nat.sub k 512 = k - 512 := rfl
      have hqs : Nat.sub q 512 = q - 512 := rfl
      rw [hks, hqs, forceN_eq, forceN_eq,
        cubeGet_cubeSet s.hi (k - 512) (q - 512) v (by { omega }) (by { omega })]
      by_cases hqk : q = k
      · rw [if_pos (congrArg (· - 512) hqk), if_pos hqk]
      · have hsub : q - 512 ≠ k - 512 := by { omega }
        rw [if_neg hsub, if_neg hqk]
}

/-- Single-pass 3-bit lens reading `octGet dflt t i` and constructing `octSet dflt t i v`. -/
def octLens {α R : Type} (dflt : α) (t : OctVec α) (i : ℕ)
    (f : α → (α → OctVec α) → R) : R :=
  match t with
  | .empty =>
    match Nat.ble i 3 with
    | true =>
      match Nat.ble i 1 with
      | true =>
        match Nat.beq i 0 with
        | true => f dflt (fun v => .mk v dflt dflt dflt dflt dflt dflt dflt)
        | false => f dflt (fun v => .mk dflt v dflt dflt dflt dflt dflt dflt)
      | false =>
        match Nat.beq i 2 with
        | true => f dflt (fun v => .mk dflt dflt v dflt dflt dflt dflt dflt)
        | false => f dflt (fun v => .mk dflt dflt dflt v dflt dflt dflt dflt)
    | false =>
      match Nat.ble i 5 with
      | true =>
        match Nat.beq i 4 with
        | true => f dflt (fun v => .mk dflt dflt dflt dflt v dflt dflt dflt)
        | false => f dflt (fun v => .mk dflt dflt dflt dflt dflt v dflt dflt)
      | false =>
        match Nat.beq i 6 with
        | true => f dflt (fun v => .mk dflt dflt dflt dflt dflt dflt v dflt)
        | false => f dflt (fun v => .mk dflt dflt dflt dflt dflt dflt dflt v)
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    match Nat.ble i 3 with
    | true =>
      match Nat.ble i 1 with
      | true =>
        match Nat.beq i 0 with
        | true => f x0 (fun v => .mk v x1 x2 x3 x4 x5 x6 x7)
        | false => f x1 (fun v => .mk x0 v x2 x3 x4 x5 x6 x7)
      | false =>
        match Nat.beq i 2 with
        | true => f x2 (fun v => .mk x0 x1 v x3 x4 x5 x6 x7)
        | false => f x3 (fun v => .mk x0 x1 x2 v x4 x5 x6 x7)
    | false =>
      match Nat.ble i 5 with
      | true =>
        match Nat.beq i 4 with
        | true => f x4 (fun v => .mk x0 x1 x2 x3 v x5 x6 x7)
        | false => f x5 (fun v => .mk x0 x1 x2 x3 x4 v x6 x7)
      | false =>
        match Nat.beq i 6 with
        | true => f x6 (fun v => .mk x0 x1 x2 x3 x4 x5 v x7)
        | false => f x7 (fun v => .mk x0 x1 x2 x3 x4 x5 x6 v)

lemma octLens_eq {α R : Type} (dflt : α) (t : OctVec α) (i : ℕ)
    (f : α → (α → OctVec α) → R) :
    octLens dflt t i f = f (octGet dflt t i) (fun v => octSet dflt t i v) := by {
  cases t with
  | empty =>
    dsimp only [octLens, octGet, octSet]
    cases Nat.ble i 3 with
    | true =>
      cases Nat.ble i 1 with
      | true => cases Nat.beq i 0 with | true => rfl | false => rfl
      | false => cases Nat.beq i 2 with | true => rfl | false => rfl
    | false =>
      cases Nat.ble i 5 with
      | true => cases Nat.beq i 4 with | true => rfl | false => rfl
      | false => cases Nat.beq i 6 with | true => rfl | false => rfl
  | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    dsimp only [octLens, octGet, octSet]
    cases Nat.ble i 3 with
    | true =>
      cases Nat.ble i 1 with
      | true => cases Nat.beq i 0 with | true => rfl | false => rfl
      | false => cases Nat.beq i 2 with | true => rfl | false => rfl
    | false =>
      cases Nat.ble i 5 with
      | true => cases Nat.beq i 4 with | true => rfl | false => rfl
      | false => cases Nat.beq i 6 with | true => rfl | false => rfl
}

/-- Result of a single-pass lookup-and-update on `Space1024`. -/
inductive SwapRes where
  | mk : ℕ → Space1024 → SwapRes

def cubeSwap (c : OctVec (OctVec (OctVec ℕ))) (k v : ℕ)
    (ret : ℕ → OctVec (OctVec (OctVec ℕ)) → SwapRes) : SwapRes :=
  octLens .empty c (Nat.div k 64) (fun b mkC =>
    let j := Nat.mod k 64
    octLens .empty b (Nat.div j 8) (fun row mkB =>
      octLens 0 row (Nat.mod j 8) (fun old mkR =>
        ret old (mkC (mkB (mkR v))))))

def spaceSwap (s : Space1024) (k v : ℕ) : SwapRes :=
  match s with
  | ⟨lo, hi⟩ =>
    match Nat.ble k 511 with
    | true => cubeSwap lo k v (fun old lo1 => .mk old ⟨lo1, hi⟩)
    | false => cubeSwap hi (Nat.sub k 512) v (fun old hi1 => .mk old ⟨lo, hi1⟩)

lemma cubeSwap_eq (c : OctVec (OctVec (OctVec ℕ))) (k v : ℕ)
    (ret : ℕ → OctVec (OctVec (OctVec ℕ)) → SwapRes) :
    cubeSwap c k v ret = ret (cubeGet c k) (cubeSet c k v) := by {
  unfold cubeSwap cubeSet
  rw [octLens_eq, octLens_eq, octLens_eq, forceN_eq, forceN_eq, withOct_eq]
  unfold blockSet
  rw [forceN_eq, forceN_eq, withOct_eq, cubeGet_eq, blockGet_eq]
  rfl
}

lemma spaceSwap_eq (s : Space1024) (k v : ℕ) :
    spaceSwap s k v = .mk (spaceGet s k) (spaceSet s k v) := by {
  cases s with
  | mk lo hi =>
    unfold spaceSwap spaceGet spaceSet
    cases Nat.ble k 511 with
    | true =>
      dsimp only
      rw [cubeSwap_eq, withOct_eq]
    | false =>
      dsimp only
      rw [cubeSwap_eq, forceN_eq, forceN_eq, withOct_eq]
}


/-- Populate `Space1024` from keys `[0, n)` of a depth-`10` `VanEckTrie`. -/
def spaceBuild (t : VanEckTrie) : ℕ → Space1024 → Space1024
  | 0, s => s
  | n + 1, s =>
    let s' := match trieGet 10 t n with
      | none => s
      | some q => spaceSet s n (q + 1)
    spaceBuild t n s'

/-- Mirror any depth-`10` `VanEckTrie` into an unboxed `Space1024` lookup table. -/
def spaceOfVanEck (t : VanEckTrie) : Space1024 :=
  spaceBuild t 1024 ⟨.empty, .empty⟩

lemma spaceGet_spaceBuild (t : VanEckTrie) :
    ∀ (n : ℕ) (s : Space1024) (v : ℕ), n ≤ 1024 → v < 1024 →
      spaceGet (spaceBuild t n s) v =
        if v < n then
          match trieGet 10 t v with
          | none => spaceGet s v
          | some q => q + 1
        else spaceGet s v := by {
  intro n
  induction n with
  | zero =>
    intro s v _ _
    rw [if_neg (by { omega })]
    rfl
  | succ m ih =>
    intro s v hm hv
    dsimp only [spaceBuild]
    rw [ih _ v (by { omega }) hv]
    by_cases hvm : v < m
    · rw [if_pos hvm, if_pos (by { omega })]
      cases trieGet 10 t v with
      | none =>
        cases trieGet 10 t m with
        | none => rfl
        | some q =>
          exact (spaceGet_spaceSet s m v (q + 1) (by { omega }) hv).trans (if_neg (by { omega }))
      | some qv => rfl
    · rw [if_neg hvm]
      by_cases hveq : v = m
      · subst hveq
        rw [if_pos (Nat.lt_succ_self v)]
        cases trieGet 10 t v with
        | none => rfl
        | some q => exact spaceGet_spaceSet s v v (q + 1) (by { omega }) hv |>.trans (if_pos rfl)
      · rw [if_neg (by { omega })]
        cases trieGet 10 t m with
        | none => rfl
        | some q => exact spaceGet_spaceSet s m v (q + 1) (by { omega }) hv |>.trans (if_neg hveq)
}

lemma spaceGet_empty_zero (v : ℕ) : spaceGet ⟨.empty, .empty⟩ v = 0 := by {
  unfold spaceGet
  cases Nat.ble v 511 with
  | true => rfl
  | false =>
    dsimp only
    rw [forceN_eq]
    rfl
}

lemma spaceGet_spaceOfVanEck (t : VanEckTrie) (v : ℕ) (hv : v < 1024) :
    spaceGet (spaceOfVanEck t) v =
      match trieGet 10 t v with
      | none => 0
      | some q => q + 1 := by {
  unfold spaceOfVanEck
  rw [spaceGet_spaceBuild t 1024 ⟨.empty, .empty⟩ v le_rfl hv, if_pos hv, spaceGet_empty_zero]
}

/-- Valid `Space1024` post-cut state backed by `ValidTrieBaseState` at bit-depth `10`. -/
def ValidSpaceState (f : ℕ → ℕ) (z_0 m cur : ℕ) (s : Space1024) (free : List ℕ) : Prop :=
  ∃ t : VanEckTrie,
    ValidTrieBaseState f 10 2 z_0 m cur .empty t free ∧
    ∀ v < 1024, spaceGet s v = match trieGet 10 t v with | none => 0 | some q => q + 1

lemma validSpaceState_step (f : ℕ → ℕ) (z_0 m cur nxt : ℕ) (s : Space1024)
    (free free' : List ℕ) (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 1024)
    (hs : ValidSpaceState f z_0 m cur s free) (hnxt : f (m + 1) = nxt)
    (hfree' : ∀ t : VanEckTrie, ValidTrieBaseState f 10 2 z_0 m cur .empty t free →
      ∀ v < 1024, ∀ p, v ≠ 0 → trieGet 10 (trieSet 10 t cur m) v = none → 2 ≤ p →
        lastOccBeforeFn f z_0 v = some p → p ∈ free') :
    ValidSpaceState f z_0 (m + 1) nxt (spaceSet s cur (m + 1)) free' := by {
  rcases hs with ⟨t, hst, hmir⟩
  have hc_lt : cur < 1024 := Nat.lt_trans hst.hcur_lt hm_lt
  refine ⟨trieSet 10 t cur m, validTrieBaseState_step f 10 2 z_0 m cur nxt .empty t free free'
    h_rec hm_lt hst hnxt (hfree' t hst), fun v hv => ?_⟩
  rw [spaceGet_spaceSet s cur v (m + 1) hc_lt hv, trieGet_trieSet 10 t cur m v hc_lt hv]
  split_ifs
  · rfl
  · exact hmir v hv
}

/-!
## 2. Compact Inductive `CutWitnessTree` (`O(true_branches)`) & `verifyCutWitness`
-/

/-- Compact `O(true_branches)` witness tree for zero-cut refutations:
- `hit steps`: deterministic rollout of `steps` steps terminating at an emitted `2`.
- `checkpoint`: spine continuation marker for compositional multi-segment certificates.
- `branch steps bvar zeroChild freeBranches`: `steps` deterministic `some`-hits reaching chosen
  unbound branch variable `bvar`, with `zeroChild` (`lastOcc = none`) and `freeBranches`.
- `freeNil` / `freeSkip` / `freeCons`: case dispatch parallel to `free` anchors. -/
inductive CutWitnessTree where
  | hit (steps : ℕ) : CutWitnessTree
  | checkpoint : CutWitnessTree
  | branch (steps : ℕ) (bvar : ℕ) (zeroChild : CutWitnessTree)
      (freeBranches : CutWitnessTree) : CutWitnessTree
  | freeNil : CutWitnessTree
  | freeSkip (rest : CutWitnessTree) : CutWitnessTree
  | freeCons (p : ℕ) (child : CutWitnessTree) (rest : CutWitnessTree) : CutWitnessTree

/-- Maximum step horizon of a `CutWitnessTree` from its entry index `m`. -/
def witnessDepth : CutWitnessTree → ℕ
  | .hit steps => steps
  | .checkpoint => 0
  | .branch steps _ zeroChild freeBrs =>
    steps + 1 + max (witnessDepth zeroChild) (witnessDepth freeBrs)
  | .freeNil => 0
  | .freeSkip rest => witnessDepth rest
  | .freeCons _ child rest => max (witnessDepth child) (witnessDepth rest)

/-- Exact count of non-deterministic `.branch` nodes inside a `CutWitnessTree`. -/
def witnessBranchCount : CutWitnessTree → ℕ
  | .hit _ => 0
  | .checkpoint => 0
  | .branch _ _ zeroChild freeBrs =>
    1 + witnessBranchCount zeroChild + witnessBranchCount freeBrs
  | .freeNil => 0
  | .freeSkip rest => witnessBranchCount rest
  | .freeCons _ child rest => witnessBranchCount child + witnessBranchCount rest

/-- Verify `steps` deterministic steps ending at `2` (`allowZeroMiss = true` when `free = []`). -/
def verifyDetHit (allowZeroMiss : Bool) : ℕ → ℕ → ℕ → Space1024 → Bool
  | 0, _, _, _ => false
  | steps + 1, m, cur, s =>
    forceN (Nat.add m 1) (fun m1 =>
      match spaceSwap s cur m1 with
      | .mk (.succ q) s1 =>
        let nxt := Nat.sub m q
        match Nat.beq nxt 2 with
        | true => true
        | false => verifyDetHit allowZeroMiss steps m1 nxt s1
      | .mk .zero s1 =>
        match allowZeroMiss with
        | true => verifyDetHit allowZeroMiss steps m1 0 s1
        | false => false)

/-- Advance `steps` deterministic `some`-hits (`nxt ≠ 2`) to reach a branch state. -/
def advanceSpaceBranch : ℕ → ℕ → ℕ → Space1024 → Option (ℕ × ℕ × Space1024)
  | 0, m, cur, s => some (m, cur, s)
  | steps + 1, m, cur, s =>
    forceN (Nat.add m 1) (fun m1 =>
      match spaceSwap s cur m1 with
      | .mk (.succ q) s1 =>
        let nxt := Nat.sub m q
        match Nat.beq nxt 2 with
        | true => none
        | false => advanceSpaceBranch steps m1 nxt s1
      | .mk .zero _ => none)

/-- Pure structural verifier (`optRem = none` for nodes, `some remFree` for `free` cases). -/
def verifyCutNode :
    CutWitnessTree → ℕ → ℕ → Space1024 → List ℕ → Option (List ℕ) → Bool
  | .hit steps, m, cur, s, fullFree, none =>
    verifyDetHit fullFree.isEmpty steps m cur s
  | .branch steps bvar zeroChild freeBrs, m, cur, s, fullFree, none =>
    match advanceSpaceBranch steps m cur s with
    | none => false
    | some (m', cur', s') =>
      if !Nat.beq cur' bvar then false
      else
        forceN (Nat.add m' 1) (fun m'' =>
          match spaceSwap s' bvar m'' with
          | .mk (.succ _) _ => false
          | .mk .zero s'' =>
            verifyCutNode zeroChild m'' 0 s'' fullFree none &&
              verifyCutNode freeBrs m' m'' s'' fullFree (some fullFree))
  | .freeNil, _, _, _, _, some [] => true
  | .freeSkip rest, m', m'', s'', fullFree, some (q :: qs) =>
    Nat.beq (Nat.sub m' q) 2 && verifyCutNode rest m' m'' s'' fullFree (some qs)
  | .freeCons p child rest, m', m'', s'', fullFree, some (q :: qs) =>
    Nat.beq p q &&
      verifyCutNode child m'' (Nat.sub m' q) s'' (removeFirst q fullFree) none &&
      verifyCutNode rest m' m'' s'' fullFree (some qs)
  | _, _, _, _, _, _ => false

/-- Verify a `CutWitnessTree` from `(m, cur, t, free)` over `VanEckTrie` (bit-depth `10`). -/
def verifyCutWitness (w : CutWitnessTree) (m cur : ℕ)
    (t : VanEckTrie) (free : List ℕ) : Bool :=
  verifyCutNode w m cur (spaceOfVanEck t) free none

/-- Advance along deterministic `0`-spine hops `sts` (`none` lookback at each branch). -/
def runZeroSpine : List ℕ → ℕ → ℕ → Space1024 → Option (ℕ × ℕ × Space1024)
  | [], m, cur, s => some (m, cur, s)
  | st :: sts, m, cur, s =>
    match advanceSpaceBranch st m cur s with
    | none => none
    | some (m', bvar, s') =>
      forceN (Nat.add m' 1) (fun m'' =>
        match spaceSwap s' bvar m'' with
        | .mk (.succ _) _ => none
        | .mk .zero s'' => runZeroSpine sts m'' 0 s'')

/-- Verify a spine prefix ending in `.checkpoint` in lockstep with `sts`. -/
def verifySpineSegment : CutWitnessTree → List ℕ → ℕ → ℕ → Space1024 → List ℕ → Bool
  | .checkpoint, [], _, _, _, _ => true
  | .branch steps bvar zc fb, st :: sts, m, cur, s, free =>
    if !Nat.beq st steps then false
    else
      match advanceSpaceBranch steps m cur s with
      | none => false
      | some (m', cur', s') =>
        if !Nat.beq cur' bvar then false
        else
          forceN (Nat.add m' 1) (fun m'' =>
            match spaceSwap s' bvar m'' with
            | .mk (.succ _) _ => false
            | .mk .zero s'' =>
              verifyCutNode fb m' m'' s'' free (some free) &&
                verifySpineSegment zc sts m'' 0 s'' free)
  | _, _, _, _, _, _ => false

/-!
## 3. Soundness of `verifyCutWitness` & Compositional Spine Segments
-/

lemma spaceGet_eq_zero_iff (f : ℕ → ℕ) (z_0 m cur v : ℕ) (s : Space1024) (free : List ℕ)
    (t : VanEckTrie) (hst : ValidTrieBaseState f 10 2 z_0 m cur .empty t free)
    (hmir : ∀ x < 1024, spaceGet s x = match trieGet 10 t x with | none => 0 | some q => q + 1)
    (hv : v < 1024) :
    (spaceGet s v = 0 ↔ trieGet 10 t v = none) ∧
      (∀ q, spaceGet s v = q + 1 → trieGet 10 t v = some q) := by {
  have hm := hmir v hv
  have _ := hst.hk_le
  refine ⟨?_, ?_⟩
  · cases htr : trieGet 10 t v with
    | none =>
      rw [htr] at hm
      exact ⟨fun _ => rfl, fun _ => hm⟩
    | some q =>
      have hm_eq : spaceGet s v = q + 1 := hm.trans (by { rw [htr] })
      rw [hm_eq]
      exact ⟨fun h => False.elim (Nat.succ_ne_zero q h), fun h => by { nomatch h }⟩
  · intro q hsq
    cases htr : trieGet 10 t v with
    | none =>
      have hm_eq : spaceGet s v = 0 := hm.trans (by { rw [htr] })
      exact False.elim (Nat.succ_ne_zero q (hsq.symm.trans hm_eq))
    | some q2 =>
      have hm_eq : spaceGet s v = q2 + 1 := hm.trans (by { rw [htr] })
      have hqq : q2 = q := Nat.add_right_cancel (hm_eq.symm.trans hsq)
      rw [hqq]
}

lemma empty_miss_next_zero (f : ℕ → ℕ) (z_0 m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hc_lt : cur < 1024)
    (hs : ValidTrieBaseState f 10 2 z_0 m cur .empty t free) (hgt : trieGet 10 t cur = none)
    (hno_p : ¬ ∃ p, 2 ≤ p ∧ lastOccBeforeFn f z_0 cur = some p) :
    f (m + 1) = 0 := by {
  have hcur_nz : cur ≠ 0 := fun hc0 => by {
    rcases hs.hzero with ⟨qz, hqz⟩
    rw [← hc0, hgt] at hqz
    nomatch hqz
  }
  have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
    (hs.ht_none cur hc_lt hgt)
  have hocc_2 := lastOccBeforeFn_eq_of_lt_bound f 2 z_0 cur hs.hk_le (fun p hp => by {
    by_contra hge
    exact hno_p ⟨p, by { omega }, hp⟩
  })
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  have hb := hs.hbase cur hc_lt hcur_nz
  rw [trieGet_empty] at hb
  rw [hs.hcur, hocc_m, hocc_2, hb.symm] at hr
  exact hr
}

lemma verifyDetHit_none_step (f : ℕ → ℕ) (z_0 st m cur : ℕ) (s : Space1024)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 1024) (hbnd : m + (st + 1) ≤ 1024)
    (ih : ∀ m' cur' s', m' + st ≤ 1024 → verifyDetHit true st m' cur' s' = true →
      ValidSpaceState f z_0 m' cur' s' [] → ∃ k, m' < k ∧ k ≤ m' + st ∧ f k = 2)
    (hs : ValidSpaceState f z_0 m cur s []) (hsz : spaceGet s cur = 0)
    (h : verifyDetHit true st (m + 1) 0 (spaceSet s cur (m + 1)) = true) :
    ∃ k, m < k ∧ k ≤ m + (st + 1) ∧ f k = 2 := by {
  rcases hs with ⟨t, hst, hmir⟩
  have hc_lt : cur < 1024 := Nat.lt_trans hst.hcur_lt hm_lt
  have hgt : trieGet 10 t cur = none :=
    (spaceGet_eq_zero_iff f z_0 m cur cur s [] t hst hmir hc_lt).1.mp hsz
  have hr0 := empty_miss_next_zero f z_0 m cur t [] h_rec hc_lt hst hgt
    (fun ⟨p, hp2, hp⟩ => by {
      have hcz : cur ≠ 0 := fun hc0 => by {
        rcases hst.hzero with ⟨qz, hqz⟩
        rw [← hc0, hgt] at hqz
        nomatch hqz
      }
      nomatch hst.hfree cur hc_lt p hcz hgt hp2 hp
    })
  have hs1 := validSpaceState_step f z_0 m cur 0 s [] [] h_rec hm_lt ⟨t, hst, hmir⟩ hr0
    (fun t0 hst0 => trieBase_preserve_free f 10 2 z_0 m cur t0 []
      (Nat.lt_trans hst0.hcur_lt hm_lt) hst0.hfree)
  rcases ih (m + 1) 0 (spaceSet s cur (m + 1)) (by { omega }) h hs1 with ⟨k, hk1, hk2, hk⟩
  exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma verifyDetHit_sound (f : ℕ → ℕ) (z_0 : ℕ) (free : List ℕ) (h_rec : IsVanEckFrom f z_0) :
    ∀ (steps m cur : ℕ) (s : Space1024),
      m + steps ≤ 1024 →
      verifyDetHit free.isEmpty steps m cur s = true →
      ValidSpaceState f z_0 m cur s free →
      ∃ k, m < k ∧ k ≤ m + steps ∧ f k = 2 := by {
  intro steps
  induction steps with
  | zero =>
    intro m cur s _ h
    simp [verifyDetHit] at h
  | succ st ih =>
    intro m cur s hbnd h hs
    have hm_lt : m < 1024 := by { omega }
    simp only [verifyDetHit] at h
    rw [forceN_eq, spaceSwap_eq] at h
    cases hsg : spaceGet s cur with
    | succ q =>
      rw [hsg] at h
      dsimp only at h
      rcases hs with ⟨t, hst, hmir⟩
      have hc_lt : cur < 1024 := Nat.lt_trans hst.hcur_lt hm_lt
      have hgt : trieGet 10 t cur = some q :=
        (spaceGet_eq_zero_iff f z_0 m cur cur s free t hst hmir hc_lt).2 q hsg
      have hr := h_rec m (Nat.le_of_lt hst.hm)
      rw [hst.hcur, (hst.ht_some cur hc_lt q hgt).2] at hr
      change f (m + 1) = m - q at hr
      cases hb : Nat.beq (Nat.sub m q) 2 with
      | true => exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hr.trans (Nat.beq_eq.mp hb)⟩
      | false =>
        rw [hb] at h
        have hs1 := validSpaceState_step f z_0 m cur (m - q) s free free h_rec hm_lt ⟨t, hst, hmir⟩
          hr (fun t0 hst0 => trieBase_preserve_free f 10 2 z_0 m cur t0 free
            (Nat.lt_trans hst0.hcur_lt hm_lt) hst0.hfree)
        rcases ih (m + 1) (m - q) (spaceSet s cur (m + 1)) (by { omega }) h hs1 with
          ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, by { omega }, hk⟩
    | zero =>
      rw [hsg] at h
      cases hfe : free with
      | cons _ _ =>
        rw [hfe] at h
        nomatch h
      | nil =>
        rw [hfe] at h hs ih
        dsimp only [List.isEmpty] at h ih
        exact verifyDetHit_none_step f z_0 st m cur s h_rec hm_lt hbnd ih hs hsg h
}

lemma advanceSpaceBranch_sound (f : ℕ → ℕ) (z_0 : ℕ) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) :
    ∀ (steps m cur m' cur' : ℕ) (s s' : Space1024),
      m + steps ≤ 1024 →
      advanceSpaceBranch steps m cur s = some (m', cur', s') →
      ValidSpaceState f z_0 m cur s free →
      m' = m + steps ∧ ValidSpaceState f z_0 m' cur' s' free := by {
  intro steps
  induction steps with
  | zero =>
    intro m cur m' cur' s s' _ h hs
    simp only [advanceSpaceBranch, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨(Nat.add_zero m).symm, hs⟩
  | succ st ih =>
    intro m cur m' cur' s s' hbnd h hs
    have hm_lt : m < 1024 := by { omega }
    simp only [advanceSpaceBranch] at h
    rw [forceN_eq, spaceSwap_eq] at h
    cases hsg : spaceGet s cur with
    | zero =>
      rw [hsg] at h
      nomatch h
    | succ q =>
      rw [hsg] at h
      dsimp only at h
      cases hb : Nat.beq (Nat.sub m q) 2 with
      | true =>
        rw [hb] at h
        nomatch h
      | false =>
        rw [hb] at h
        rcases hs with ⟨t, hst, hmir⟩
        have hc_lt : cur < 1024 := Nat.lt_trans hst.hcur_lt hm_lt
        have hgt : trieGet 10 t cur = some q :=
          (spaceGet_eq_zero_iff f z_0 m cur cur s free t hst hmir hc_lt).2 q hsg
        have hr := h_rec m (Nat.le_of_lt hst.hm)
        rw [hst.hcur, (hst.ht_some cur hc_lt q hgt).2] at hr
        change f (m + 1) = m - q at hr
        have hs1 := validSpaceState_step f z_0 m cur (m - q) s free free h_rec hm_lt ⟨t, hst, hmir⟩
          hr (fun t0 hst0 => trieBase_preserve_free f 10 2 z_0 m cur t0 free
            (Nat.lt_trans hst0.hcur_lt hm_lt) hst0.hfree)
        have hih := ih (m + 1) (m - q) m' cur' (spaceSet s cur (m + 1)) s' (by { omega }) h hs1
        exact ⟨by { omega }, hih.2⟩
}

/-- Dual soundness invariant (node mode & `free`-case list mode) on `CutWitnessTree`. -/
def CutWitnessSound (f : ℕ → ℕ) (z_0 : ℕ) (w : CutWitnessTree) : Prop :=
  (∀ (m cur : ℕ) (s : Space1024) (free : List ℕ),
    m + witnessDepth w ≤ 1024 →
    verifyCutNode w m cur s free none = true →
    ValidSpaceState f z_0 m cur s free →
    ∃ k, m < k ∧ k ≤ m + witnessDepth w ∧ f k = 2) ∧
  (∀ (m' bvar p : ℕ) (s' : Space1024) (fullFree remFree : List ℕ),
    (m' + 1) + witnessDepth w ≤ 1024 →
    ValidSpaceState f z_0 m' bvar s' fullFree →
    spaceGet s' bvar = 0 →
    lastOccBeforeFn f z_0 bvar = some p →
    f (m' + 1) = m' - p →
    p ∈ remFree →
    verifyCutNode w m' (m' + 1) (spaceSet s' bvar (m' + 1)) fullFree (some remFree) = true →
    ∃ k, m' < k ∧ k ≤ m' + 1 + witnessDepth w ∧ f k = 2)

lemma space_branch_dichotomy (f : ℕ → ℕ) (z_0 m' bvar : ℕ) (s' : Space1024) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hm'_lt : m' < 1024)
    (hs' : ValidSpaceState f z_0 m' bvar s' free) (hsz : spaceGet s' bvar = 0) :
    (∃ p, 2 ≤ p ∧ p ∈ free ∧ lastOccBeforeFn f z_0 bvar = some p ∧ f (m' + 1) = m' - p) ∨
      ValidSpaceState f z_0 (m' + 1) 0 (spaceSet s' bvar (m' + 1)) free := by {
  rcases hs' with ⟨t, hst, hmir⟩
  have hb_lt : bvar < 1024 := Nat.lt_trans hst.hcur_lt hm'_lt
  have hgt : trieGet 10 t bvar = none :=
    (spaceGet_eq_zero_iff f z_0 m' bvar bvar s' free t hst hmir hb_lt).1.mp hsz
  by_cases hex : ∃ p, 2 ≤ p ∧ lastOccBeforeFn f z_0 bvar = some p
  · left
    rcases hex with ⟨p, hp2, ho⟩
    have hb_nz : bvar ≠ 0 := fun hb0 => by {
      rcases hst.hzero with ⟨qz, hqz⟩
      rw [← hb0, hgt] at hqz
      nomatch hqz
    }
    have hocc_m := lastOccBeforeFn_split_cut f z_0 m' bvar (Nat.le_of_lt hst.hm)
      (hst.ht_none bvar hb_lt hgt)
    have hr := h_rec m' (Nat.le_of_lt hst.hm)
    rw [hst.hcur, hocc_m, ho] at hr
    exact ⟨p, hp2, hst.hfree bvar hb_lt p hb_nz hgt hp2 ho, ho, hr⟩
  · right
    have hr0 := empty_miss_next_zero f z_0 m' bvar t free h_rec hb_lt hst hgt hex
    exact validSpaceState_step f z_0 m' bvar 0 s' free free h_rec hm'_lt ⟨t, hst, hmir⟩ hr0
      (fun t0 hst0 => trieBase_preserve_free f 10 2 z_0 m' bvar t0 free
        (Nat.lt_trans hst0.hcur_lt hm'_lt) hst0.hfree)
}

lemma cutWitness_branch_sound (f : ℕ → ℕ) (z_0 steps bvar : ℕ)
    (zeroChild freeBrs : CutWitnessTree) (h_rec : IsVanEckFrom f z_0)
    (ih_zc : CutWitnessSound f z_0 zeroChild) (ih_fb : CutWitnessSound f z_0 freeBrs)
    (m cur : ℕ) (s : Space1024) (free : List ℕ)
    (hbnd : m + witnessDepth (.branch steps bvar zeroChild freeBrs) ≤ 1024)
    (h : verifyCutNode (.branch steps bvar zeroChild freeBrs) m cur s free none = true)
    (hs : ValidSpaceState f z_0 m cur s free) :
    ∃ k, m < k ∧ k ≤ m + witnessDepth (.branch steps bvar zeroChild freeBrs) ∧ f k = 2 := by {
  have hd_zc : witnessDepth zeroChild ≤ max (witnessDepth zeroChild) (witnessDepth freeBrs) :=
    le_max_left _ _
  have hd_fb : witnessDepth freeBrs ≤ max (witnessDepth zeroChild) (witnessDepth freeBrs) :=
    le_max_right _ _
  dsimp only [witnessDepth] at hbnd ⊢
  simp only [verifyCutNode] at h
  cases hadv : advanceSpaceBranch steps m cur s with
  | none =>
    rw [hadv] at h
    nomatch h
  | some st' =>
    rcases st' with ⟨m', cur', s'⟩
    rw [hadv] at h
    dsimp only at h
    cases hbc : Nat.beq cur' bvar with
    | false =>
      rw [hbc] at h
      nomatch h
    | true =>
      have hcb : cur' = bvar := Nat.beq_eq.mp hbc
      subst hcb
      rw [hbc, Bool.not_true, if_neg (by { decide }), forceN_eq, spaceSwap_eq] at h
      cases hsg : spaceGet s' cur' with
      | succ _ =>
        rw [hsg] at h
        nomatch h
      | zero =>
        rw [hsg] at h
        dsimp only at h
        rw [Bool.and_eq_true] at h
        have hadv_s := advanceSpaceBranch_sound f z_0 free h_rec steps m cur m' cur' s s'
          (by { omega }) hadv hs
        rcases space_branch_dichotomy f z_0 m' cur' s' free h_rec (by { omega }) hadv_s.2 hsg with
          ⟨p, _, hp_mem, ho, hr⟩ | hs_zero
        · rcases ih_fb.2 m' cur' p s' free free (by { omega }) hadv_s.2 hsg ho hr hp_mem h.2 with
            ⟨k, hk1, hk2, hk⟩
          exact ⟨k, by { omega }, by { omega }, hk⟩
        · rcases ih_zc.1 (m' + 1) 0 (spaceSet s' cur' (m' + 1)) free (by { omega }) h.1 hs_zero
            with ⟨k, hk1, hk2, hk⟩
          exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma cutWitness_freeCons_sound (f : ℕ → ℕ) (z_0 pw : ℕ) (child rest : CutWitnessTree)
    (h_rec : IsVanEckFrom f z_0) (ih_c : CutWitnessSound f z_0 child)
    (ih_r : CutWitnessSound f z_0 rest) (m' bvar p : ℕ) (s' : Space1024)
    (fullFree remFree : List ℕ)
    (hbnd : (m' + 1) + witnessDepth (.freeCons pw child rest) ≤ 1024)
    (hs' : ValidSpaceState f z_0 m' bvar s' fullFree)
    (hsz : spaceGet s' bvar = 0) (ho : lastOccBeforeFn f z_0 bvar = some p)
    (hr : f (m' + 1) = m' - p) (hp_mem : p ∈ remFree)
    (h : verifyCutNode (.freeCons pw child rest) m' (m' + 1)
      (spaceSet s' bvar (m' + 1)) fullFree (some remFree) = true) :
    ∃ k, m' < k ∧ k ≤ m' + 1 + witnessDepth (.freeCons pw child rest) ∧ f k = 2 := by {
  have hd_c : witnessDepth child ≤ max (witnessDepth child) (witnessDepth rest) := le_max_left _ _
  have hd_r : witnessDepth rest ≤ max (witnessDepth child) (witnessDepth rest) := le_max_right _ _
  dsimp only [witnessDepth] at hbnd ⊢
  cases remFree with
  | nil => nomatch hp_mem
  | cons q qs =>
    simp only [verifyCutNode, Bool.and_eq_true] at h
    rcases h with ⟨⟨_, hch⟩, hrest⟩
    rcases List.mem_cons.mp hp_mem with rfl | hqs
    · have hm'_lt : m' < 1024 := by { omega }
      have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 bvar p ho
      have hs1 := validSpaceState_step f z_0 m' bvar (m' - p) s' fullFree (removeFirst p fullFree)
        h_rec hm'_lt hs' hr (fun t0 hst0 v hv p' hpv hgv hp2' hp' => by {
          have hb_lt : bvar < 1024 := Nat.lt_trans hst0.hcur_lt hm'_lt
          rw [trieGet_trieSet 10 t0 bvar m' v hb_lt hv] at hgv
          split_ifs at hgv with hvb
          have hp'_sp := lastOccBeforeFn_eq_some_spec f z_0 v p' hp'
          have hne_p : p' ≠ p := fun heq => hvb (hp'_sp.2.1.symm.trans (heq ▸ hp_sp.2.1))
          exact mem_removeFirst_of_ne p p' fullFree (hst0.hfree v hv p' hpv hgv hp2' hp') hne_p
        })
      rcases ih_c.1 (m' + 1) (m' - p) (spaceSet s' bvar (m' + 1)) (removeFirst p fullFree)
        (by { omega }) hch hs1 with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
    · rcases ih_r.2 m' bvar p s' fullFree qs (by { omega }) hs' hsz ho hr hqs hrest with
        ⟨k, hk1, hk2, hk⟩
      exact ⟨k, hk1, by { omega }, hk⟩
}

lemma verifyCutNode_sound (f : ℕ → ℕ) (z_0 : ℕ) (h_rec : IsVanEckFrom f z_0) :
    ∀ (w : CutWitnessTree), CutWitnessSound f z_0 w := by {
  intro w
  induction w with
  | hit steps =>
    refine ⟨fun m cur s free hbnd h hs =>
      verifyDetHit_sound f z_0 free h_rec steps m cur s hbnd h hs,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => by { nomatch h }⟩
  | checkpoint =>
    exact ⟨fun _ _ _ _ _ h _ => by { nomatch h },
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => by { nomatch h }⟩
  | branch steps bvar zc fb ih_zc ih_fb =>
    exact ⟨cutWitness_branch_sound f z_0 steps bvar zc fb h_rec ih_zc ih_fb,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => by { nomatch h }⟩
  | freeNil =>
    refine ⟨fun _ _ _ _ _ h _ => by { nomatch h },
      fun _ _ _ _ _ remFree _ _ _ _ _ hp h => ?_⟩
    cases remFree with
    | nil => nomatch hp
    | cons _ _ => nomatch h
  | freeSkip rest ih_rest =>
    refine ⟨fun _ _ _ _ _ h _ => by { nomatch h },
      fun m' bvar p s' fullFree remFree hbnd hs' hsz ho hr hp h => ?_⟩
    cases remFree with
    | nil => nomatch hp
    | cons q qs =>
      simp only [verifyCutNode, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hqs
      · exact ⟨m' + 1, Nat.lt_succ_self m', by { omega }, hr.trans (Nat.beq_eq.mp h.1)⟩
      · exact ih_rest.2 m' bvar p s' fullFree qs hbnd hs' hsz ho hr hqs h.2
  | freeCons pw child rest ih_c ih_r =>
    exact ⟨fun _ _ _ _ _ h _ => by { nomatch h },
      cutWitness_freeCons_sound f z_0 pw child rest h_rec ih_c ih_r⟩
}

/-- Soundness of `verifyCutWitness` over `VanEckTrie`: if `verifyCutWitness w m cur t free = true`
with `m + witnessDepth w ≤ 1024`, then `f` emits `2` in `(m, m + witnessDepth w]`. -/
theorem verifyCutWitness_sound (f : ℕ → ℕ) (z_0 : ℕ) (w : CutWitnessTree)
    (m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hbnd : m + witnessDepth w ≤ 1024)
    (h_ver : verifyCutWitness w m cur t free = true)
    (hs : ValidTrieBaseState f 10 2 z_0 m cur .empty t free) :
    ∃ k, m < k ∧ k ≤ m + witnessDepth w ∧ f k = 2 := by {
  exact (verifyCutNode_sound f z_0 h_rec w).1 m cur (spaceOfVanEck t) free hbnd h_ver
    ⟨t, hs, spaceGet_spaceOfVanEck t⟩
}

/-- Postcondition of `verifySpineSegment`: either `2` is emitted or `runZeroSpine` advances. -/
def SpineSegPost (f : ℕ → ℕ) (z_0 : ℕ) (sts : List ℕ) (w : CutWitnessTree)
    (m cur : ℕ) (s : Space1024) (free : List ℕ) : Prop :=
  (∃ k, m < k ∧ k ≤ m + witnessDepth w ∧ f k = 2) ∨
    ∃ m' cur' s', runZeroSpine sts m cur s = some (m', cur', s') ∧
      m ≤ m' ∧ m' ≤ m + witnessDepth w ∧ ValidSpaceState f z_0 m' cur' s' free

lemma verifySpineSegment_step (f : ℕ → ℕ) (z_0 st bvar m m' : ℕ) (sts' : List ℕ)
    (zc fb : CutWitnessTree) (s' : Space1024) (free : List ℕ) (h_rec : IsVanEckFrom f z_0)
    (ih : ∀ (w : CutWitnessTree) (m0 c0 : ℕ) (s0 : Space1024),
      m0 + witnessDepth w ≤ 1024 → verifySpineSegment w sts' m0 c0 s0 free = true →
      ValidSpaceState f z_0 m0 c0 s0 free → SpineSegPost f z_0 sts' w m0 c0 s0 free)
    (hbnd : m + (st + 1 + max (witnessDepth zc) (witnessDepth fb)) ≤ 1024)
    (hm'_eq : m' = m + st) (hs' : ValidSpaceState f z_0 m' bvar s' free)
    (hsg : spaceGet s' bvar = 0)
    (hfb : verifyCutNode fb m' (m' + 1) (spaceSet s' bvar (m' + 1)) free (some free) = true)
    (hzc : verifySpineSegment zc sts' (m' + 1) 0 (spaceSet s' bvar (m' + 1)) free = true) :
    (∃ k, m < k ∧ k ≤ m + (st + 1 + max (witnessDepth zc) (witnessDepth fb)) ∧ f k = 2) ∨
      ∃ m1 c1 s1, runZeroSpine sts' (m' + 1) 0 (spaceSet s' bvar (m' + 1)) = some (m1, c1, s1) ∧
        m ≤ m1 ∧ m1 ≤ m + (st + 1 + max (witnessDepth zc) (witnessDepth fb)) ∧
          ValidSpaceState f z_0 m1 c1 s1 free := by {
  have hd_zc : witnessDepth zc ≤ max (witnessDepth zc) (witnessDepth fb) := le_max_left _ _
  have hd_fb : witnessDepth fb ≤ max (witnessDepth zc) (witnessDepth fb) := le_max_right _ _
  rcases space_branch_dichotomy f z_0 m' bvar s' free h_rec (by { omega }) hs' hsg with
    ⟨p, _, hp_mem, ho, hr⟩ | hs_zero
  · left
    rcases (verifyCutNode_sound f z_0 h_rec fb).2 m' bvar p s' free free
      (by { omega }) hs' hsg ho hr hp_mem hfb with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, by { omega }, by { omega }, hk⟩
  · rcases ih zc (m' + 1) 0 (spaceSet s' bvar (m' + 1)) (by { omega }) hzc hs_zero with
      ⟨k, hk1, hk2, hk⟩ | ⟨mF, cF, sF, hrun, hmF1, hmF2, hsF⟩
    · exact Or.inl ⟨k, by { omega }, by { omega }, hk⟩
    · exact Or.inr ⟨mF, cF, sF, hrun, by { omega }, by { omega }, hsF⟩
}

lemma verifySpineSegment_branch (f : ℕ → ℕ) (z_0 st steps bvar : ℕ) (sts' : List ℕ)
    (zc fb : CutWitnessTree) (m cur : ℕ) (s : Space1024) (free : List ℕ) (hr : IsVanEckFrom f z_0)
    (ih : ∀ (w : CutWitnessTree) (m0 c0 : ℕ) (s0 : Space1024),
      m0 + witnessDepth w ≤ 1024 → verifySpineSegment w sts' m0 c0 s0 free = true →
      ValidSpaceState f z_0 m0 c0 s0 free → SpineSegPost f z_0 sts' w m0 c0 s0 free)
    (hbnd : m + witnessDepth (.branch steps bvar zc fb) ≤ 1024)
    (h : verifySpineSegment (.branch steps bvar zc fb) (st :: sts') m cur s free = true)
    (hs : ValidSpaceState f z_0 m cur s free) :
    SpineSegPost f z_0 (st :: sts') (.branch steps bvar zc fb) m cur s free := by {
  unfold SpineSegPost
  dsimp only [witnessDepth] at hbnd ⊢
  simp only [verifySpineSegment, runZeroSpine] at h ⊢
  cases hst_eq : Nat.beq st steps with
  | false =>
    rw [hst_eq] at h
    nomatch h
  | true =>
    rcases Nat.beq_eq.mp hst_eq with rfl
    rw [hst_eq, Bool.not_true, if_neg (by { decide })] at h
    cases hadv : advanceSpaceBranch st m cur s with
    | none =>
      rw [hadv] at h
      nomatch h
    | some st' =>
      rcases st' with ⟨m', cur', s'⟩
      rw [hadv] at h
      dsimp only at h ⊢
      cases hbc : Nat.beq cur' bvar with
      | false =>
        rw [hbc] at h
        nomatch h
      | true =>
        rcases Nat.beq_eq.mp hbc with rfl
        rw [hbc, Bool.not_true, if_neg (by { decide }), forceN_eq, spaceSwap_eq] at h
        rw [forceN_eq, spaceSwap_eq]
        cases hsg : spaceGet s' cur' with
        | succ _ =>
          rw [hsg] at h
          nomatch h
        | zero =>
          rw [hsg] at h
          dsimp only at h ⊢
          rw [Bool.and_eq_true] at h
          have hadv_s := advanceSpaceBranch_sound f z_0 free hr st m cur m' cur' s s'
            (by { omega }) hadv hs
          exact verifySpineSegment_step f z_0 st cur' m m' sts' zc fb s' free hr ih hbnd
            hadv_s.1 hadv_s.2 hsg h.1 h.2
}

lemma verifySpineSegment_sound (f : ℕ → ℕ) (z_0 : ℕ) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) :
    ∀ (sts : List ℕ) (w : CutWitnessTree) (m cur : ℕ) (s : Space1024),
      m + witnessDepth w ≤ 1024 →
      verifySpineSegment w sts m cur s free = true →
      ValidSpaceState f z_0 m cur s free →
      SpineSegPost f z_0 sts w m cur s free := by {
  intro sts
  induction sts with
  | nil =>
    intro w m cur s _ h hs
    cases w with
    | checkpoint => exact Or.inr ⟨m, cur, s, rfl, le_rfl, by { omega }, hs⟩
    | hit _ => nomatch h
    | branch _ _ _ _ => nomatch h
    | freeNil => nomatch h
    | freeSkip _ => nomatch h
    | freeCons _ _ _ => nomatch h
  | cons st sts' ih =>
    intro w m cur s hbnd h hs
    cases w with
    | hit _ => nomatch h
    | checkpoint => nomatch h
    | freeNil => nomatch h
    | freeSkip _ => nomatch h
    | freeCons _ _ _ => nomatch h
    | branch steps bvar zc fb =>
      exact verifySpineSegment_branch f z_0 st steps bvar sts' zc fb m cur s free h_rec ih
        hbnd h hs
}


/-!
## 4. Untrusted 7-Bit Stream `CutWitnessTree` Decoder & Raw `W = 0, z_0 = 6` Certificate
-/

/-- Strict parser state holding decoded `CutWitnessTree` and remaining 7-bit stream. -/
inductive ParseState where
  | mk : CutWitnessTree → ℕ → List ℕ → ParseState

/-- Pop one 7-bit token (`0..90`) from `(w, ws)` with top sentinel `1`. -/
def popTok (w : ℕ) (ws : List ℕ) (k : ℕ → ℕ → List ℕ → ParseState) : ParseState :=
  match Nat.ble w 1 with
  | false =>
    forceN (Nat.mod w 128) (fun d =>
      forceN (Nat.div w 128) (fun w1 => k d w1 ws))
  | true =>
    match ws with
    | [] => .mk .freeNil 0 []
    | w0 :: ws0 =>
      forceN (Nat.mod w0 128) (fun d =>
        forceN (Nat.div w0 128) (fun w1 => k d w1 ws0))

/-- Strict `O(nodes)` parser reconstructing a `CutWitnessTree` without `Prod` duplication. -/
def parseStream : ℕ → ℕ → List ℕ → ParseState
  | 0, w, ws => .mk .freeNil w ws
  | fuel + 1, w, ws =>
    popTok w ws (fun d w0 ws0 =>
      if Nat.beq d 0 then .mk .freeNil w0 ws0
      else if Nat.beq d 1 then
        match parseStream fuel w0 ws0 with
        | .mk r w1 ws1 => .mk (.freeSkip r) w1 ws1
      else if Nat.ble d 7 then
        match parseStream fuel w0 ws0 with
        | .mk ch w1 ws1 =>
          match parseStream fuel w1 ws1 with
          | .mk r w2 ws2 => .mk (.freeCons d ch r) w2 ws2
      else if Nat.ble d 21 then
        popTok w0 ws0 (fun b w1 ws1 =>
          match parseStream fuel w1 ws1 with
          | .mk zc w2 ws2 =>
            match parseStream fuel w2 ws2 with
            | .mk fb w3 ws3 => .mk (.branch (Nat.sub d 8) b zc fb) w3 ws3)
      else if Nat.ble d 35 then
        popTok w0 ws0 (fun b1 w1 ws1 =>
          popTok w1 ws1 (fun b2 w2 ws2 =>
            match parseStream fuel w2 ws2 with
            | .mk zc w3 ws3 =>
              match parseStream fuel w3 ws3 with
              | .mk fb w4 ws4 =>
                forceN (Nat.add (Nat.mul b1 91) b2) (fun bv =>
                  .mk (.branch (Nat.sub d 22) bv zc fb) w4 ws4)))
      else if Nat.ble d 88 then .mk (.hit (Nat.sub d 35)) w0 ws0
      else if Nat.beq d 89 then .mk .checkpoint w0 ws0
      else
        popTok w0 ws0 (fun s1 w1 ws1 =>
          popTok w1 ws1 (fun s2 w2 ws2 =>
            forceN (Nat.add (Nat.mul s1 91) s2) (fun st =>
              .mk (.hit st) w2 ws2))))

/-- Decode a packed 7-bit `List ℕ` stream into a `CutWitnessTree`. -/
def decodeCutWitness (ws : List ℕ) : CutWitnessTree :=
  match parseStream 5000 0 ws with
  | .mk tree _ _ => tree

/-- Graft `tail` in place of `.checkpoint` along the `zeroChild` spine. -/
def graftSpine : CutWitnessTree → CutWitnessTree → CutWitnessTree
  | .checkpoint, tail => tail
  | .branch st bv zc fb, tail => .branch st bv (graftSpine zc tail) fb
  | w, _ => w

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 2`. -/
def z6CodeZp2 : List ℕ := [
  0x80521528510100004e100270801b80b411205122060710140290a0138500b82a40c2428d102022506280890690208,
  0x200080009c1806606d034814481121402a0a0278500dc2805a1402e0a903891c3840b022c28806941880801205]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 3`. -/
def z6CodeZp3 : List ℕ := [
  0x8500ac2804e1403701682808c1403c0a0180500c02a71a2cc0a122cb8a0e3040d0c285080890209022c2880490188,
  0x8a102020000c0200561002b0801e84003015a0801802b41004c08025844e206151a2c607144450a1818509101402b,
  0x854a10404000138400b4200961003a0801a02b4100270802a84482048d1e2c5041428606181c40500ac2804e15387,
  0x804e1403c0a902890e2010000b01270c20280581402b0a0158500ec2a40a2450c0c28488049020902242004814028,
  0x8002000270402380b4092051210405]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 5`. -/
def z6CodeZp5 : List ℕ := [
  0x9118586951a2c6071428508181840400a02004e10027080190400b4224082458b142840c0e201a406242880490088,
  0xaa0601383009c1805c0c02e0601c83012805a0601383009c1805c0c0270601a0300b01a40824c0b2028c8d1a2848a,
  0x88181840400b42004e1003c08903090a344080490189082018000c81a508202004c1002b08903090628180009c180,
  0x805e0d20412184024a0c4040001382012c1240c2418a080130400b0225062830804000280401602004815a0490289,
  0x800001402011812408242880601483]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 1, p = 2`. -/
def z6CodeP2 : List ℕ := [
  0x931c4052514845951a1860b181c50e1428609101402a0a02a00b4140300a903891a38508089018910201a40824089,
  0xb90801b84002415a0800083b4100400800a83b41004101682281a29f8d3629b8e302d48a2e3490a4e30a0a642d18a,
  0x80681003008013840134200b40ad0400cc0da080238400880da0801f04002015a0802980b410032080178400ac200,
  0x82b41403801682a40c2488d1c2850c16201a40624388080002808015044a18687101402a0a9438b080002b0801384,
  0xd00a90189182840c122018001041804e0c0330601d03016005a0690309223470a14304880a01685009c2805e14029,
  0x8a5034b8a183040a2c2880d0e2870a143058806901890c20280009c180520d208120c60500ec05a0a0138500c4280,
  0xd3167062d143c52918e459d1c786c61ab06aa169c5c8144c6421a8452e15046bc16d05bf1e6458d164851a1c24514,
  0x8a702c50234f809bb23930a223eb8d403588a0804d3e1d306cb149070d046dd0d4a28a8a362da8d2404da21a60099,
  0x80ac02d04012405a080188400bc15a0800201b41004e0802301b4113c00475981363c09c642cc8138c411a5608cd0,
  0x801006d0401242009602d0400c42005a100280800d01b4100340368200501003a03682007c100160368200601ed04,
  0x81b41002f036820058100550168200501000403682008e1003b0800982b4100100368200580ad0400e02005806d04,
  0xda080238400fc05a0801b84016805a080188400c02005c100300802080b4100380968200941004a05682008e10011,
  0x804406d04010005a0801b80b410039016820082100360802000b410023036820080100390168200561004f0800c02,
  0x8a1030488060002b060138301601a40e2468e14202005610042080188400100da080158401542005e100480801a04,
  0xa40e2450e1620224062420a0c201800001b8301101804e0d207122c7081010028080208400dc15a0801e04480c48c,
  0x8810140280a01c054a0c5091010000541001c03682004e1000b0568227103080d16305080a01585009c2801406d05,
  0x8c0e289880690309143418b08202a408000260801484481c48312140270a01585482048314100005c1002e089418a,
  0x88080150400fc2240e248880600057060220300d8180500d415142c607144840400ac20088100360801404505450b,
  0x834a1840400b02004e11206121c4030001383009c1a5103c5080801404009c228143058806000270602403481c490,
  0x10000027]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 1, p = 4`. -/
def z6CodeP4 : List ℕ := [
  0x8500a02805c140280a01d0500f02804e140440a90489284090a223038a1e2858b182808c10201a408243080494188,
  0xae165c60c148053d16a861b142c60914785101a5850f164450d18605131438701182060716140420a02200b414028,
  0x830768180840c0160368180320ed03007c0da0601b0300a415a060188300780da0601d0300d81806206d03015c1a7,
  0xc90690389163840b022c2080a012054e044830002983015c05a0601b0301001809602d0300cc1800a0ad0300d0180,
  0x809009209126440300a4180900d20912684024a2078a181060112152030000801b40c0420600702b40c01e0968180,
  0x8201000da049030918201805c0c03206903091a20100009c1007e09206124440300a0180760d20612484020001802,
  0x80000158200f41240c24388060160300d01a40c244080400027]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 1, p = 3, zero`. -/
def z6CodeP3Zero : List ℕ := [
  0x8500ac28098140360a02c00b41403a0a9cd0b4a2908b482940808a470e163038a2a2850c0c2848a022c4080490189,
  0x8c2428d0a5c34e8c323068a482900b1c3498a422020000d82007c100360802c00b41003a089cd0b4a2908b4829388,
  0x9d8228b8a2604dcc180c09a0c04e941af06d01860684026530d1804d3414f86ca167053d188852522a052c164050c,
  0x81b41401707682807a14050016828078140540a02880b4140420a02c0500e02ab2228f8ab004dba0265d0b3c28081,
  0xda0a01405014c280601403603682804c0ad0500b82800206d0500b00da0a0218500d805a0a0218500ec2808414002,
  0x81b4140230368280581402c0a00802b4140280a0210500b02801c1ad0500d02801406d05011028056140360a01c80,
  0x8130bc818143451916446a31a5c68c149c51c183c6901a78521164c520101400003682806e06d0500f0280921402b,
  0xb30801f8400180da0801d840130200660ed04002c15a080208401502001a0ad0400d42007002d044f185961498581,
  0xbc186460d166059b1878597144069214704040002084013c2007e1002d03682005e10033036820094100100368200,
  0x806c140530a02180b4140310a01d80b41404101682a75a2e30a6c2d20aa04d50c263078a702a20d183928a5228a0e,
  0x805614058016828056140470a0140500ac280561403a056828094140060368280a81403c0a02380b41402f0a02c05,
  0x84014005a089cf8c6a2d90e1630a0b543628e1a3898a462878c3438f0b2e2880d2428d880a0170500dc05a0a02085,
  0x8400ac2002606d0401242005610045016820050100040368200a202d0400b00da0800001b41002c0802004014405a,
  0x87127c70b143c51810140280a01683b41402b0a02d01b41402e0a903893e3858a1e28c8808000520801b80b410048,
  0xda0a02400b41402b0a0170500cc2a40e2468e182880a262cb08080003701682001806d0400ac2009802d0400b8224,
  0xac03682a70e288880800027080258400d805a080158400b82006611207123470c14405131654405015005a0a00382,
  0xb60801f84481c4861c3440500a42804e1404f03682a40c2468d1c2020000f405a0801501b411387144040500b4280,
  0x8b142840500ac280621405a036828060140200568280621402403682a40e2460e1a2ca8b143030c162020000fc200,
  0x8a022c308080002408a03080a0140500e805a0aa430a0e20200009c2008006d0400c02005210033089c48a223838a,
  0xd716b061b164c596154861116b86a61c746141a20515149c68d1430518183870b184051a143c61710093871428589,
  0x82333851218ec59f167c09f7c3618136905890264c8aa241381371052f15587a916b46ab1ad46a1026640b9435c0b,
  0xda0a01903b4140480a0258500f42805a140350a02780b41404f0a01601b4153a018fc0997a3188132a409c2e08ca1,
  0xc5036828064140410a02200b41404e0a0278500e405a0a01682b41404705682809a140500a00781b41403b0a02801,
  0x80b4140440a00a81b4140450a0140500f405a0a01f00b41402c0a0280500b80da0a02a0500980da0a028050148280,
  0x8500781da0a0178501542804e1401a036828062140450a01f8500c82805e1404b0a01f80b4140510a00481b414040,
  0x8a383218b562cf0aae3960b9034c8c2630d8b2c2c88d2e3068a1828c0c1c3858c2028d0a1e30a080a02401b41404b,
  0x80b4080360402401b40802b0401f00b4080270401e00b40802f04023020160124102548f242910a5a3a00b0004ca0,
  0x950368100620804a0401581b4080480401882b4080490402b80b4080280401602006c0da040138200c8100640804c,
  0xa616745a7185850e16a478b146c5101830597163c78814485141008000360ad020158100920802f0402582009c100,
  0x8500c42801606d0500e42805406d0500e828058140380a0190500b8280300ad05013005a0a903893238a8a1a28e0c,
  0x8e16a478b146c5101830597163c788144851110140290a0158500f42809002d0500d42803606d0500c42806214028,
  0xb90402700b40803403681005808036040190200b81004406d02013005a04903893238a8a1a28e0c4c2ce8b4e30b0a,
  0x8c1e2898a1030808040002f040158200f41007e06d0200d41008602d02011c05a040188200a0100620804d0768100,
  0x81b41405701682804e140270a00781b41401305682809c1405a0168280100ad054e1c50a169052516446161a7468b,
  0x850568100760805601681270e2850b482928b2230b0d3a3458c1e2898a10306880a02385012c05a0a01e80b41402a,
  0x8a123500b243498a103438a16286880400047040158200d41002406d02013005a0401382009c1009e02d02011c100,
  0x8b702cc8130609220261d0e282cc8b3630881347c62614a07ad1a7053314a45ae189068e18406111494695145c60a,
  0x85014805a0a01b8500340da0a01b05016405a0a02c80b41401805682aa682cf8132d450f1d205cf16000981a04fa7,
  0xac03682800c06d0501302801a06d05004415a0a01485012405a0a0160500bc2807c140270a01f0500c02806a1404e,
  0x9a05682804806d05015005a0a02b80b4140280a01584b41403e01682807a02d0500781da0a00101b4140500168280,
  0x824e885891a805921a4c5081a1c50b142840500ac28094140330a0158500c0280220ad0500e005a0a02a8500a0280,
  0x824e20501121402b0a9c488040002b0401d0200400da040158200540da0400301b40800709681001606d02010005a,
  0x9703682007c100050368200b402d0401482008e11388186468b181c51014286091438402481848116140009208034,
  0x806e080350968100a00803e0401c820150100980803d049c40c323458c0e2880a143048a18202007e1000f0368200,
  0x2000004e08037049038914202004e1003f08903891820100]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 1, p = 3, q = 2`. -/
def z6CodeP3Q2 : List ℕ := [
  0x8b8a2aa8f762d08b3838d0a682d18d0e2978a243468c262cb0b143088c203070a1828a8b1e3c08b10202250628308,
  0xab0a01b0500e005a0a02c05011805a0a01d85009c280420ad0501182808c02d05016005a0a02a854e9859b150061d,
  0x87101402a0a01a05009c280821404f036828056140460a01a050118280601404a03682805e140270a01b8500dc280,
  0x40240a012854e0c484000198400cc2003a06d0400d4200701002808a868a2228a0e102c08b]

/-- Packed 7-bit witness stream for `z_0 = 6, z_prev = 1, p = 3, q = 4`. -/
def z6CodeP3Q4 : List ℕ := [
  0xa70401482482048314140270a01485481848810080004e08027049038916202804e140300a903891c201250c34089,
  0x4000]

/-- Spine segment 1 (`18` hops) for `z_0 = 6, z_prev = 1, p = 3, q = 5`. (part A) -/
def z6CodeQ5Seg1A : List ℕ := [
  0x92422928a3438b8c4035c0da6201597630d8a2c2c60e2834e0a4e3930b243498a103438a162850c0c2848a0230188,
  0x81b41003a080288401400da0800001b41003a0802d00b4100360801c80b411380026630c1c04cc5187453e16d4524,
  0xc5187453e16d45242484525146871718806b81b4440401600da0802184001c0da0801784006c0da0801001b410004,
  0x940368100a408006056810074080510400301b4080000368100740805a01681006c0803901681270004cc61838099,
  0xda0802a04013c2272028f0c0a04cac166451a18a869f1e5451714c864e10080006806d02010c100b202d0200bc100,
  0x9714c864c101000f03682006006d0400c42004412d04010005a0801301b41003e01682007a06d0401181da0800d82,
  0xda0402202b40803e01681007a06d02014c05a0401f83b40805404027824e4051e1814099582cc8a343150d3e3ca8a,
  0x82b41003803682004e06d044e7c59918ac51016d460d143c54b10080001e06d0200c00da0401882010425a0402000,
  0xd207681007c0802703681273e2cc8c562880b6a3068a1e2a4880802c84b41004901682005e1003f0801b80b41003e,
  0xb0163051e1a4051b14946c010080006c09445101003608a2388040005209681009202d0200bc1007e080370168100,
  0x8c1478690146c5251af8404010805a080210400a02005e1003801682007002d0401242007a02d0401342273a2d50a,
  0x8a222cb8a5031d08040004201681008408028040178200e005a0401c00b4080490401e80b408050049ce8b542980b,
  0xb80168100aa0803004020824e5058c144459714a063810100400802101b4100380168200aa1003008020844e5058c,
  0xc701682004606d0400dc05a0800802b41138c147863b1638530183c517146c59c1e44537100800080080420368100,
  0x8c147863b1638530183c517146c59c1e44535101003c0801c80b410041016820094100380168200a2100520768200,
  0x8d602010000f01007202d02016405a0402502010c05a040200201381008e02d0200a00da0401b80b4080220568127,
  0xda0801884011c2008a100280800901b41000e03682008e113a716c85371a3c59514685c8183051f18b470d1874790,
  0x8a623d80c1e2ca8a342e40c1828f8c5a3868c3a3c80d5c202009c02d04015c2007c1003d07682009e1003a0802400,
  0xa603681008a0ad0201441003006d0200f805a0401e824e80619148462b14880994428301387051819145341a50517,
  0xba0402400b40803104023820138100500802f0402a00b4080380168100a6080540401f0200f41008c080440168100,
  0xa8202908d1a2920a342ce0d182950d3c28c8a3e3518c4c2d40c5820100015c1000c06d0200f81002006d02013c100,
  0xda0800601b41000e0368200521003d0802480b41001403682007e1003601682003e06d0400c82006e1004f0801404,
  0x81363c59616a452516406b91888535243451a14c4695165c5201c78519147c6a318985a818a8404000415a0802800,
  0x82016005a0401382b40805703681007402d0250b87c120907bb165054e163062c146c5371af0591163864216f4581,
  0x808408041040178201501003606d0201081006c0803f040200200dc05a040220200e81005e0800d05681008c0804b,
  0x8200380da040148200f41009202d0201001004a06d02012410056080320401402009c1006e06d0200100da0401702]

/-- Spine segment 1 (`18` hops) for `z_0 = 6, z_prev = 1, p = 3, q = 5`. (part B) -/
def z6CodeQ5Seg1B : List ℕ := [
  0x8e4a28b0b882870f1a2908a483878c323170b642cc0a2234d8a203060a402930804000500768100a002d0200740da,
  0x9e6e2a30a9804e2216d46c916785b31aa46110269d0c6834a8a702cb8c3e04daf1cb05ad16a864517545c018f0592,
  0x809a1003d0800381b41004903682005e06d044e3c1197638081350c5ce027188236746a8169811a3208c87026ec81,
  0xda080240400a425a0801e04007c1da0800382b4100360802c81b4100510368200701002c0800701b4100540801904,
  0x8400d805a0802280b41000903682005810034080268400ac2006c06d0400c42004206d04013c20062100370800a81,
  0xda0802084010015a0801d00b41002a03682004206d0400d02002406d04008c35a0802300b41003c01682008410028,
  0x8d362880c182900a4820200621005501682008e06d04012020084100370801804012c05a0801e8400c40da0801481,
  0xda0402080b40800c0368100660804b01681006c0803c04026824e9c6ad18a878e14dc5301e3c61918b85b21660511,
  0x8d242898b382888c1a2908a302d18804000310402400b408057040210201081006e080300402580b40803f0401881,
  0xd014b47c418c06411b546961518642172c54f1c5450e189068c149451b167462014d069414d852e1edc62216cc510,
  0x806e1000d0568227902d381303c11c582cb8bb230001366411bac36b8132bc0993e3078f642c18136785431adc099,
  0xae0800381b4100260368200741002c0801d8400b02002006d040118200ae02d0400f005a080288400b0200640ad04,
  0xc101682004806d0400240da0801981b41000b03682006c10048080190400f405a0801f04014005a08018040104200,
  0x8400340da08016840140200501003e01682009806d0400c42008c100320801583b41000b05682004c06d0400fc200,
  0x8f14905191878591166c698168440400f020062100490801501b4100360801e040144200aa1004a03682007e10046,
  0x9714744020001e0200c41004a0ed0200f015a0401701b40801203681008e080480401001b40805001681274c2ca11,
  0x807402d0400d020086100280802182b4100550168227102980c1e28c8c182950a5a2d28c4e286911c28a8a383080d,
  0xa514745a7143488e145451c1840697146c40400ac2008a1002f080240400ac20060100420802100b41003e0801d04,
  0xda089c98c2a3438b2828d08040002b040228200bc1006a0802b04018020108100b20ad0201081009a0804504a090d,
  0x80001c0da0402202011005a0401d82002c0da049c98c2a3438b2828c080801b00b4100440802200b41003b0801c82,
  0xaa03682282c34f0a103458a1e2870b223038a182890804000270401f824e2051510100270801c01b411388145c402,
  0x9b142868b1648511181c50c144040400ac2006010028080230401640da0801501b41004d0168200941005a0168200,
  0xa74a2cc81347c099583118b2e2ca0aa830f8a502d88a5a39b0d1e30e8a102908b3231d0b5e2cb0c262c70a303068a,
  0xac0402a00b408008036810092080390401c0200200da0402b00b4080280401b02011c05a040228200200da0402002,
  0xbe040158200e010052080280401d8200d010056080280402100b4080280402100b4080450400984b4080450168100,
  0x804e08034049030914202004e100340890309182010000b41271a202005a1138f1008000560803904014020118100,
  0x2012840098200521002c0801e040140200581002f080208400cc2240c2458d122898a1a3850a102808b0e20100]

/-- Spine segment 1 (`18` hops) for `z_0 = 6, z_prev = 1, p = 3, q = 5`. -/
def z6CodeQ5Seg1 : List ℕ := z6CodeQ5Seg1A ++ z6CodeQ5Seg1B

/-- Spine segment 2 (`8` hops) for `z_0 = 6, z_prev = 1, p = 3, q = 5`. -/
def z6CodeQ5Seg2 : List ℕ := [
  0xda0802302b4113c0184468f171854b2a5c598150c71e15345221ae48220258159482d90e68292902a28e8a1c3c68c,
  0x904004b0400ec2001606d04011415a080190401340da0801d04010c05a0801001b4100270801781b4100560801f80,
  0x80b40802003681004e0802f0368100800803f01681004a0ad024f006111a3c5c6152ca9716605431c7854d14886b9,
  0xc6163809c562db0b8829c0b1204d43146069a1478096040003b0400581b4080450568100640804d03681007408043,
  0x812c1005a0168200a406d04015c0da0800082b4100280801e80b4100500368200501004a0800681b41000c0368227,
  0x80500803d0168100a006d0200a0100940800d03681001806d024f1858e027158b6c2e20a702c481350c5181a6851c,
  0x81326063e173c8ac16405b71ec851e188c5bf156068f14a05170258100016805a0400381b40805703681007206d02,
  0xda0801f0400b015a0802b0400d82008202d0400e805a080230400d8200561003d0801e05b41004e01682272004d29,
  0xda049c80134a40993031f0b9e4560b202db8f6428f0c462df8ab03478a5028a812c100380801483b4100350800481,
  0x8200d41001206d0200f81001a0ad0201581006c0804101681007402d0201181006c0802b0401e8200d815a0402700,
  0x9c8e2cd0b844100a0604f020268c0a1e2e20a5432d0a644198b2228b8b423880a522980b2804b020001c02001c15a,
  0xc70268c0136fc0990804cc91c786af1ac80992a08c1f1aa8099a02cc8c7a29b8a0c08d2e0265694a004e8d0264b81,
  0xc2026630b2208c4d027940a6c3118f8a2d18232c4098863e68b822d70c4804c05027d00136f06a41a3819bb22e78b,
  0xca0802000b4100120568200ae02d044f5411a1410d960666b8b4a10d33046dc0a58324823f100991e08cca14d809c,
  0xc60368200901004f01682002a0ad0400b42008e100530800482b4100360801d04009c0da0801c01b41000f0368200,
  0x84012c2000606d0400fc15a0800e01b410041036820058100300802300b410028080198400e020060100010368200,
  0xda0802982b41001603682005e100560168200881004503682001406d04016805a080160400200da080170400d815a,
  0x805206d04015005a0801a02b41000d03682000e06d0400bc0da0800881b41003f0368200ac12d04000c0da0800801,
  0x8400f8200501004303682006206d0400e82008402d0400f805a0801e00b41003303682000606d04015c200b002d04,
  0x8b2404b04011005a0800e01b41005401682001e06d0400e02009c02d04013005a0801a02b4100450802100b410031,
  0xae0265694a004e8d0264b81391c59a1708820140c09e0404d18143c5c414a865a14c88331644517168471014a4530,
  0x8136f06a41a3819bb22e78b8e04d18026df8132100999238f0d5e3590132541183e35501334059918f4537141811a,
  0x823f100991e08cca14d809c8404cc616441189a04f2814d86231f145a30465881310c7cd17045ae18900980a04fa0,
  0x82009c0da0401c01b40800f036810094080400168100a408047049ea82342821b2c0ccd7169421a6608db814b0649,
  0xa8040198200e0100600800103681008c06d0201201009e02d02005415a0401682011c100a60800905681006c0803a,
  0xda0401602011c05a0401702015815a0402582000c0da0401f82b40801c03681008206d0200b010060080460168100,
  0xd60568100ac12d02000c0da0402c00b40802f05681002c06d0200bc100ac02d0201101008a06d02004c15a0402c80,
  0xb303681000606d02015c100b002d0200a40da0402a00b40802a03681001a06d02008415a0401781b4080110368100,
  0xcc0168100621ad0201141008402d0200c41007c080280402383b40803d0401d02010805a0401f00b40803c0168100,
  0x8a6a30c8a8e2db8a343888a622a50d482c5812c080008802d02003815a0400001b408050036810070080480168100,
  0xb00802000b41000c0368200641004e0801d00b4100350801e80b41005a07682000606d0401142009402d044e80634,
  0xb50401e80b40805a07681000606d0201141009402d024e8063414d4619151c5b7146871114c454a1a905890258200,
  0x80015c100740939914180960802b8400e822732284012c08000600804001681001806d0200c81009c0803a0168100,
  0x8b222a10c1c28c8ab02010000f01005e0805503681273429a0b0604b0400f02005e1004f03682273429a0b0a04b02,
  0xab172859a150c09e6e2e48b2004d9f0268f8c1e3110c7a2ad0c682ca8a2604daf16b85c114c87a316a45901a80521,
  0x81b4100420802780b41000a0368200a202d0400b02287830b8a5e04cd0026d40a5804c181cc0099a63d901330409b,
  0x82b4100400800481b4100280802982b41005003682006c100310800781b41003f0801a01b4100530568200501001f,
  0x806e02d04001415a0800801b4100170368200a006d0400e005a0802001b41002405682007006d0400c0200a410038,
  0x8b222a10c1c28c8aac202005810045080178400e42007e02d04010805a0801c02b410036036820062100440802384,
  0xab172859a150c09e6e2e48b2004d9f0268f8c1e3110c7a2ad0c682ca8a2604daf16b85c114c87a316a45901a80521,
  0x81b4080420402780b40800a0368100a202d0200b01287830b8a5e04cd0026d40a5804c181cc0099a63d901330409b,
  0x80a2080400400481b4080280401101b40805003681006c080310400781b40803f0402102b4080470368100500802b,
  0x82011c1006e02d02001415a0402082b4080160b68100b00803801681006006d02009015a0401c01b4080300402902,
  0x40005808045040178200e41007e02d02010805a0401001b40804507681006208044]

/-- Terminal spine segment 3 for `z_0 = 6, z_prev = 1, p = 3, q = 5`. -/
def z6CodeQ5Seg3 : List ℕ := [
  0x813118a5616a454c267854e168c52222b455914847c516840999434b8c6631e812c093b816c060f1428099a43200d,
  0x809a0ad04013005a080280400000da0801d01b410048080268400741da080258400bc2003e06d0400f02270008c9e,
  0x915a2ac8a423e28b4204cca1a5c63318ec0960800882b41002f0802301b4100570168200a202d0400a02006e06d04,
  0xac1444704046958c8e04d520268102371c52e0268d0a0008e4614d469014800987a04f5616a454c267854e168c522,
  0x950672781309c09e963a081387c5350270f823a000992408cae14f011a1e04e20162c119502978b783e701369009d,
  0x8200c8100a40ad0200d81006e0803309681009a02d020114100900803504017024ee461a0264e8134140996c29b8b,
  0x8201001009806d0200c01008002d02008c0da0402b80b4080500402482011005a0401b02002c1da040148200f805a,
  0xcf0401f8200d8100a802d02004c15a0402c0200e005a0401e80b40800003681005a0803f01681009c06d0200001da,
  0x8201401002806d0200e80da04024020134100180ed02012c1004c06d020118100500803d01681007a080360168100,
  0x9a14dc62016445b90258100004415a040178201180da0402b80b4080550168100500803703681007002d02013005a,
  0xda0801c0400a0200780ad04016015a080140400ac0da0801a0401482006a113ae16ac506026cb8caa2c80a962d08c,
  0x8201481006a093ae16ac506026cb8caa2c80a962d08c3429b8c402c88b6e04b04013005a080140400200da0801f01,
  0xa118a86340258100013005a040140200200da0402481b408038040140200300da0402581b4080280401f00b408034,
  0x84011815a0801a81b41002d03682004a06d0400dc05a080220400900da08024044f68598151c622026540a623a08d,
  0x81b40802503681006e02d0201101004806d020120127b42cc0a8e3110132a05311d046a118a86320258200581002d,
  0x84012c0da089cb8c782ac8ba230d0a2235c8e3c29f0e202800136c4096040002c040168201140da0400e81b408026,
  0x90140009b5e04b0400b4200ac100460801f0400cc2002c0ad04011c05a0801e80b41002903682004e06d04001c15a,
  0xcf03681008e02d0200f405a0401481b40801d09681009e12d02012c0da049cb8c782ac8ba230d0a2235c8e3c29f0e,
  0x8d583478d1a04cd8175c621148c09a0004dae16f05b01c60599148c62d025810000b4100ac080460401f0200cc100,
  0x82325411a7004e2e026548ba63d80132ac119b43228a2e39101368c1195004d9016a05d518bc09b2204c2b210869a,
  0xda080280400180da08024844ee809b4208e02026cf8238446af1a0c099a804c87047080136e8536153411b4004c89,
  0x80b41001805682009202d04010405a0800182b4100480801b00b41003c080140400d02000e0ed04008415a0801f82,
  0x807a06d0400bc200501000e03682007c1000707682007610054016820058100500801a8400fc15a0802a00b410055,
  0xcc0168200801002c0800601b4100570802780b41003d01682001a0ad0400d80da0801c85b41000d05682006206d04,
  0xb01c60599148c62b02582008202d0400e82000e06d04012805a0801b0401302007c06d04012c2007e02d0400a4200,
  0x8a2e39101368c1195004d9016a05d518bc09b2204c2b210869a1ab068f1a34099b02eb8c4229181340009b5c2de0b,
  0x8238446af1a0c099a804c87047080136e8536153411b4004c890464a8234e009c5c04ca9174c7b002655823368645,
  0xc80401b00b40803c040140200d01003e0ad02010805a0401f82b4080500400301b408049049dd01368411c0404d9f,
  0x807608054016810058080500401a8200fc15a0400d01b4080550168100300ad02012405a0402080b4080030568100,
  0xbd01681001a0ad0200d80da0402982b40800d0568100900ad0200f40da040178200a0100aa06d0200f8100560ed02,
  0x82012805a0401b0201301008606d02012c1007e02d0200a4100100ad020100100580800c0368100ae0804f0168100,
  0x8a1204c830269b013c5c64414cc52a1af45ca1c445a116bc61e16b85b618405a80258100010405a0401d02001c0da,
  0xb70266a02394062d180411a6e3288b1008d91047228a5e08f2c1b54588026618a0a04e9a1ac45c10264e813664523,
  0xaa4c08cbb0465e013e0809a1a04d3c1aa0694026d80b3e2cc81346c09b320cda0026ce0238301196a08d34026478a,
  0x81b4100390768200b01003707682005e100470801b8400e405a080170401482004212d0400b42006c100570801404,
  0x82b41004901682001606d0400140da0802084015805a0801d0400e02007a1000303682006c02d0400bc2006a1001d,
  0x8400c0200841003d0168200a006d0401482008206d0400480da0801a0400980da0801a81b41003805682006c1002e,
  0x84011405a0800c81b410041080160400100da080160401000da0801704010c2009a1004901682006c02d04001015a,
  0x990604d360278b8c882998a5435e8b943888b422d78c3c2d70b6c3080b4c04b04005c0da080288400b42008210028,
  0xd4047280c5a3008234dc651162011b2208e4514bc11e5836a8b1004cc3141409d343588b8204c9d026cc8a4628481,
  0x997608cbc027c101343409a783540d2804db0167c5990268d81366419b4004d9c047060232d411a6804c8f14dc099,
  0x80200ed0201601006e0ed0200bc1008e080370401c80b40802e0402902008425a040168200d8100ae0802804a9302,
  0x809202d02002c0da0400281b4080410402b00b40803a0401c0200f41000606d0200d805a040178200d41003a06d02,
  0x8201081007a02d0201680da040290200dc0da0400281b4080340401f07b4080040768100700ad0200d8100080ad02,
  0x808a02d020144100820802c0401f83b40802c0402001b40802e040218201341009202d0200d805a0400202b408030,
  0x40002e06d0201441005a080410401402]

/-- Spine hop counts for segment 1 (`18` hops) of `(z_0 = 6, z_prev = 1, p = 3, q = 5)`. -/
def z6Q5Steps1 : List ℕ := [0, 4, 2, 2, 4, 2, 2, 5, 2, 5, 3, 6, 2, 5, 6, 3, 2, 4]

/-- Spine hop counts for segment 2 (`8` hops) of `(z_0 = 6, z_prev = 1, p = 3, q = 5)`. -/
def z6Q5Steps2 : List ℕ := [4, 7, 2, 2, 8, 2, 6, 3]

/-- Initial `Space1024` states at `m = 7`, `m = 8` (`cur = 5`), and `m = 9` (`p = 3`). -/
def z6Space0 : Space1024 := spaceSet ⟨.empty, .empty⟩ 0 7

lemma z6Space0_mirror (v : ℕ) (hv : v < 1024) :
    spaceGet z6Space0 v =
      match trieGet 10 (trieSet 10 .empty 0 6) v with | none => 0 | some q => q + 1 := by {
  have h0 : 0 < 1024 := by { decide }
  unfold z6Space0
  rw [spaceGet_spaceSet ⟨.empty, .empty⟩ 0 v 7 h0 hv, trieGet_trieSet 10 .empty 0 6 v h0 hv]
  split_ifs
  · rfl
  · rw [spaceGet_empty_zero, trieGet_empty]
}

/-- Post-`m = 7` (`cur = 5`) `Space1024` state for `z_0 = 6, z_prev = 1`. -/
def z6Space1 : Space1024 := spaceSet z6Space0 5 8

/-- Post-`m = 8` (`cur = 4`) `Space1024` state for `z_0 = 6, z_prev = 1, p = 3`. -/
def z6Space2 : Space1024 := spaceSet z6Space1 4 9

/-- Assembled full `CutWitnessTree` for each active `z_prev ∈ {1, 2, 3, 5}` of `z_0 = 6`. -/
def z6FullWitness (zp : ℕ) : CutWitnessTree :=
  if Nat.beq zp 2 then decodeCutWitness z6CodeZp2
  else if Nat.beq zp 3 then decodeCutWitness z6CodeZp3
  else if Nat.beq zp 5 then decodeCutWitness z6CodeZp5
  else if Nat.beq zp 1 then
    let wQ5 := graftSpine (decodeCutWitness z6CodeQ5Seg1)
      (graftSpine (decodeCutWitness z6CodeQ5Seg2) (decodeCutWitness z6CodeQ5Seg3))
    let wP3 := .branch 0 4 (decodeCutWitness z6CodeP3Zero)
      (.freeCons 2 (decodeCutWitness z6CodeP3Q2)
        (.freeCons 4 (decodeCutWitness z6CodeP3Q4) (.freeCons 5 wQ5 .freeNil)))
    .branch 0 5 (.hit 1)
      (.freeCons 2 (decodeCutWitness z6CodeP2)
        (.freeCons 3 wP3 (.freeCons 4 (decodeCutWitness z6CodeP4) (.freeSkip .freeNil))))
  else .freeNil

/-- Total true `.branch` count across all active `z_prev` trees of `z_0 = 6` (`W = 0`). -/
def z6TotalBranches : ℕ :=
  (List.range 6).foldl (fun acc zp =>
    if Nat.ble 1 zp && !Nat.beq (6 - zp) 2 then acc + witnessBranchCount (z6FullWitness zp)
    else acc) 0

/-- Exact Kernel-Checked Branch Count at `z_0 = 6` (`W = 0`): `1,974` true branch nodes
(`74.9x` witness-tree compression vs `147,935` raw `VanEckTrie` steps). -/
theorem rawCutZ0_six_branches_eq_1974 : z6TotalBranches = 1974 := by {
  decide +kernel
}

lemma z6_cert_zp235_and_p24 :
    (let t0 := trieSet 10 .empty 0 6
     let w2 := decodeCutWitness z6CodeZp2
     let w3 := decodeCutWitness z6CodeZp3
     let w5 := decodeCutWitness z6CodeZp5
     let wp2 := decodeCutWitness z6CodeP2
     let wp4 := decodeCutWitness z6CodeP4
     Nat.ble (7 + witnessDepth w2) 984 && verifyCutWitness w2 7 4 t0 (z0FreeList 6 2) &&
     Nat.ble (7 + witnessDepth w3) 984 && verifyCutWitness w3 7 3 t0 (z0FreeList 6 3) &&
     Nat.ble (7 + witnessDepth w5) 984 && verifyCutWitness w5 7 1 t0 (z0FreeList 6 5) &&
     verifyCutNode (.hit 1) 8 0 z6Space1 [2, 3, 4, 5] none &&
     Nat.ble (8 + witnessDepth wp2) 984 && verifyCutNode wp2 8 5 z6Space1 [3, 4, 5] none &&
     Nat.ble (8 + witnessDepth wp4) 984 && verifyCutNode wp4 8 3 z6Space1 [2, 3, 5] none) =
      true := by {
  decide +kernel
}

lemma z6_cert_p3_non_q5 :
    (let wz := decodeCutWitness z6CodeP3Zero
     let wq2 := decodeCutWitness z6CodeP3Q2
     let wq4 := decodeCutWitness z6CodeP3Q4
     Nat.ble (9 + witnessDepth wz) 984 && verifyCutNode wz 9 0 z6Space2 [2, 4, 5] none &&
     Nat.ble (9 + witnessDepth wq2) 984 && verifyCutNode wq2 9 6 z6Space2 [4, 5] none &&
     Nat.ble (9 + witnessDepth wq4) 984 && verifyCutNode wq4 9 4 z6Space2 [2, 5] none) =
      true := by {
  decide +kernel
}

lemma z6_cert_q5_seg1 :
    (let w1 := decodeCutWitness z6CodeQ5Seg1
     Nat.ble (9 + witnessDepth w1) 984 &&
       verifySpineSegment w1 z6Q5Steps1 9 3 z6Space2 [2, 4]) = true := by {
  decide +kernel
}

lemma z6_cert_q5_seg2 :
    (let w2 := decodeCutWitness z6CodeQ5Seg2
     match runZeroSpine z6Q5Steps1 9 3 z6Space2 with
     | none => false
     | some (m1, c1, s1) =>
       Nat.ble (m1 + witnessDepth w2) 984 &&
         verifySpineSegment w2 z6Q5Steps2 m1 c1 s1 [2, 4]) = true := by {
  decide +kernel
}

lemma z6_cert_q5_seg3 :
    (let w3 := decodeCutWitness z6CodeQ5Seg3
     match runZeroSpine z6Q5Steps1 9 3 z6Space2 with
     | none => false
     | some (m1, c1, s1) =>
       match runZeroSpine z6Q5Steps2 m1 c1 s1 with
       | none => false
       | some (m2, c2, s2) =>
         Nat.ble (m2 + witnessDepth w3) 984 &&
           verifyCutNode w3 m2 c2 s2 [2, 4] none) = true := by {
  decide +kernel
}

lemma validTrieBaseState_init_raw_gen (f : ℕ → ℕ) (z_0 z_prev : ℕ) (hz0_ge : 2 ≤ z_0)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (hzp0 : f z_prev = 0)
    (hf_nxt : f (z_0 + 1) = z_0 - z_prev) :
    ValidTrieBaseState f 10 2 z_0 (z_0 + 1) (z_0 - z_prev) .empty
      (trieSet 10 .empty 0 z_0) (z0FreeList z_0 z_prev) := by {
  have h0_lt : 0 < 2 ^ 10 := by { decide }
  refine ⟨hz0_ge, Nat.lt_succ_self z_0, hf_nxt, by { omega },
    ⟨z_0, by { rw [trieGet_trieSet 10 .empty 0 z_0 0 h0_lt h0_lt, if_pos rfl] }⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv q hget
    rw [trieGet_trieSet 10 .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0
    · injection hget with hq
      subst hq
      subst hv0
      exact ⟨Nat.lt_succ_self z_0, by { simp [lastOccBeforeFn, hfz0] }⟩
    · rw [trieGet_empty] at hget
      nomatch hget
  · intro v hv hget j hj1 hj2
    rw [trieGet_trieSet 10 .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0
    have hj : j = z_0 := by { omega }
    rw [hj, hfz0]
    exact Ne.symm hv0
  · intro v _ hv0
    rw [trieGet_empty]
    simp only [lastOccBeforeFn, hf0, hf1, if_neg hv0.symm]
  · intro v _ p hv0 _ hp2 hp_occ
    have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 v p hp_occ
    have hp_ne : p ≠ z_prev := fun heq => hv0 (hp_sp.2.1.symm.trans (heq ▸ hzp0))
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hp_sp.1, ?_⟩
    rw [Bool.and_eq_true, Nat.ble_eq, nat_beq_false_of_ne p z_prev hp_ne]
    exact ⟨hp2, rfl⟩
}

lemma validTrieBaseState_init_raw6 (f : ℕ → ℕ) (z_prev : ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf6 : f 6 = 0) (hzp0 : f z_prev = 0)
    (hf7 : f 7 = 6 - z_prev) :
    ValidTrieBaseState f 10 2 6 7 (6 - z_prev) .empty
      (trieSet 10 .empty 0 6) (z0FreeList 6 z_prev) := by {
  exact validTrieBaseState_init_raw_gen f 6 z_prev (by { decide }) hf0 hf1 hf6 hzp0 hf7
}

lemma validSpaceState_pick_free (f : ℕ → ℕ) (z_0 m bvar p : ℕ) (s : Space1024) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 1024) (hs : ValidSpaceState f z_0 m bvar s free)
    (ho : lastOccBeforeFn f z_0 bvar = some p) (hr : f (m + 1) = m - p) :
    ValidSpaceState f z_0 (m + 1) (m - p) (spaceSet s bvar (m + 1)) (removeFirst p free) := by {
  have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 bvar p ho
  exact validSpaceState_step f z_0 m bvar (m - p) s free (removeFirst p free) h_rec hm_lt hs hr
    (fun t0 hst0 v hv p' hpv hgv hp2' hp' => by {
      have hb_lt : bvar < 1024 := Nat.lt_trans hst0.hcur_lt hm_lt
      rw [trieGet_trieSet 10 t0 bvar m v hb_lt hv] at hgv
      split_ifs at hgv with hvb
      have hp'_sp := lastOccBeforeFn_eq_some_spec f z_0 v p' hp'
      have hne_p : p' ≠ p := fun heq => hvb (hp'_sp.2.1.symm.trans (heq ▸ hp_sp.2.1))
      exact mem_removeFirst_of_ne p p' free (hst0.hfree v hv p' hpv hgv hp2' hp') hne_p
    })
}

lemma z6_q5_spine_refuted (f : ℕ → ℕ) (h_rec : IsVanEckFrom f 6)
    (hs2 : ValidSpaceState f 6 9 3 z6Space2 [2, 4]) :
    ∃ k, 6 < k ∧ k ≤ 984 ∧ f k = 2 := by {
  have hc0 := z6_cert_q5_seg1
  dsimp only at hc0
  rcases Bool.and_eq_true _ _ |>.mp hc0 with ⟨hb1_b, hv1⟩
  have hb1 := Nat.ble_eq.mp hb1_b
  rcases verifySpineSegment_sound f 6 [2, 4] h_rec z6Q5Steps1 _ 9 3 z6Space2
    (by { omega }) hv1 hs2 with ⟨k, hk1, hk2, hk⟩ | ⟨m1, c1, s1, hr1, hm1_ge, _, hs_s1⟩
  · exact ⟨k, by { omega }, by { omega }, hk⟩
  · have hc2 := z6_cert_q5_seg2
    dsimp only at hc2
    rw [hr1] at hc2
    rcases Bool.and_eq_true _ _ |>.mp hc2 with ⟨hb2_b, hv2⟩
    have hb2 : m1 + witnessDepth (decodeCutWitness z6CodeQ5Seg2) ≤ 984 := Nat.ble_eq.mp hb2_b
    rcases verifySpineSegment_sound f 6 [2, 4] h_rec z6Q5Steps2 _ m1 c1 s1
      (by { omega }) hv2 hs_s1 with ⟨k, hk1, hk2, hk⟩ | ⟨m2, c2, s2, hr2, hm2_ge, _, hs_s2⟩
    · exact ⟨k, by { omega }, by { omega }, hk⟩
    · have hc3 := z6_cert_q5_seg3
      dsimp only at hc3
      rw [hr1] at hc3
      dsimp only at hc3
      rw [hr2] at hc3
      rcases Bool.and_eq_true _ _ |>.mp hc3 with ⟨hb3_b, hv3⟩
      have hb3 := Nat.ble_eq.mp hb3_b
      rcases (verifyCutNode_sound f 6 h_rec _).1 m2 c2 s2 [2, 4]
        (by { omega }) hv3 hs_s2 with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma z6_p3_refuted (f : ℕ → ℕ) (h_rec : IsVanEckFrom f 6)
    (hs1 : ValidSpaceState f 6 8 4 z6Space1 [2, 4, 5]) :
    ∃ k, 6 < k ∧ k ≤ 984 ∧ f k = 2 := by {
  have hsz4 : spaceGet z6Space1 4 = 0 := rfl
  have hc := z6_cert_p3_non_q5
  dsimp only at hc
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc12, hvq4⟩
  rcases Bool.and_eq_true _ _ |>.mp hc12 with ⟨hc11, hb_q4⟩
  rcases Bool.and_eq_true _ _ |>.mp hc11 with ⟨hc10, hvq2⟩
  rcases Bool.and_eq_true _ _ |>.mp hc10 with ⟨hc0, hb_q2⟩
  rcases Bool.and_eq_true _ _ |>.mp hc0 with ⟨hb_z, hvz⟩
  rcases space_branch_dichotomy f 6 8 4 z6Space1 [2, 4, 5] h_rec (by { omega }) hs1 hsz4 with
    ⟨q, _, hq_mem, ho, hr⟩ | hs_zero
  · have hb_z' := Nat.ble_eq.mp hb_z
    have hb_q2' := Nat.ble_eq.mp hb_q2
    have hb_q4' := Nat.ble_eq.mp hb_q4
    have hsp := validSpaceState_pick_free f 6 8 4 q z6Space1 [2, 4, 5] h_rec (by { omega }) hs1
      ho hr
    rcases List.mem_cons.mp hq_mem with rfl | htl1
    · rcases (verifyCutNode_sound f 6 h_rec _).1 9 6 z6Space2 [4, 5] (by { omega }) hvq2 hsp
        with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
    · rcases List.mem_cons.mp htl1 with rfl | htl2
      · rcases (verifyCutNode_sound f 6 h_rec _).1 9 4 z6Space2 [2, 5] (by { omega }) hvq4 hsp
          with ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, by { omega }, hk⟩
      · rcases List.mem_singleton.mp htl2 with rfl
        exact z6_q5_spine_refuted f h_rec hsp
  · have hb_z' := Nat.ble_eq.mp hb_z
    rcases (verifyCutNode_sound f 6 h_rec _).1 9 0 z6Space2 [2, 4, 5] (by { omega }) hvz hs_zero
      with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma z6_zp1_refuted (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf6 : f 6 = 0)
    (hf7 : f 7 = 5) (h_rec : IsVanEckFrom f 6) :
    ∃ k, 6 < k ∧ k ≤ 984 ∧ f k = 2 := by {
  have ht0 := validTrieBaseState_init_raw6 f 1 hf0 hf1 hf6 hf1 hf7
  have hf_eq : z0FreeList 6 1 = [2, 3, 4, 5] := by { decide }
  rw [hf_eq] at ht0
  have hs0 : ValidSpaceState f 6 7 5 z6Space0 [2, 3, 4, 5] := ⟨_, ht0, z6Space0_mirror⟩
  have hsz5 : spaceGet z6Space0 5 = 0 := rfl
  have hc := z6_cert_zp235_and_p24
  dsimp only at hc
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc1, hvp4⟩
  rcases Bool.and_eq_true _ _ |>.mp hc1 with ⟨hc2, hbp4⟩
  rcases Bool.and_eq_true _ _ |>.mp hc2 with ⟨hc3, hvp2⟩
  rcases Bool.and_eq_true _ _ |>.mp hc3 with ⟨hc4, hbp2⟩
  rcases Bool.and_eq_true _ _ |>.mp hc4 with ⟨_, hv0⟩
  rcases space_branch_dichotomy f 6 7 5 z6Space0 [2, 3, 4, 5] h_rec (by { omega }) hs0 hsz5 with
    ⟨p, _, hp_mem, ho, hr⟩ | hs_zero
  · have hsp := validSpaceState_pick_free f 6 7 5 p z6Space0 [2, 3, 4, 5] h_rec (by { omega })
      hs0 ho hr
    have _ := Nat.ble_eq.mp hbp2
    have _ := Nat.ble_eq.mp hbp4
    rcases List.mem_cons.mp hp_mem with rfl | htl1
    · rcases (verifyCutNode_sound f 6 h_rec _).1 8 5 z6Space1 [3, 4, 5] (by { omega }) hvp2 hsp
        with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
    · rcases List.mem_cons.mp htl1 with rfl | htl2
      · exact z6_p3_refuted f h_rec hsp
      · rcases List.mem_cons.mp htl2 with rfl | htl3
        · rcases (verifyCutNode_sound f 6 h_rec _).1 8 3 z6Space1 [2, 3, 5] (by { omega }) hvp4
            hsp with ⟨k, hk1, hk2, hk⟩
          exact ⟨k, by { omega }, by { omega }, hk⟩
        · rcases List.mem_singleton.mp htl3 with rfl
          exact ⟨8, by { omega }, by { omega }, hr⟩
  · rcases (verifyCutNode_sound f 6 h_rec (.hit 1)).1 8 0 z6Space1 [2, 3, 4, 5] (by { decide })
      hv0 hs_zero with ⟨k, hk1, hk2, hk⟩
    dsimp only [witnessDepth] at hk2
    exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma z6_zp235_extract :
    let t0 := trieSet 10 .empty 0 6
    (7 + witnessDepth (decodeCutWitness z6CodeZp2) ≤ 984 ∧
      verifyCutWitness (decodeCutWitness z6CodeZp2) 7 4 t0 (z0FreeList 6 2) = true) ∧
    (7 + witnessDepth (decodeCutWitness z6CodeZp3) ≤ 984 ∧
      verifyCutWitness (decodeCutWitness z6CodeZp3) 7 3 t0 (z0FreeList 6 3) = true) ∧
    (7 + witnessDepth (decodeCutWitness z6CodeZp5) ≤ 984 ∧
      verifyCutWitness (decodeCutWitness z6CodeZp5) 7 1 t0 (z0FreeList 6 5) = true) := by {
  have hc := z6_cert_zp235_and_p24
  dsimp only at hc
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc1, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hc1 with ⟨hc2, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hc2 with ⟨hc3, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hc3 with ⟨hc4, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hc4 with ⟨hc5, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hc5 with ⟨hc6, hv5⟩
  rcases Bool.and_eq_true _ _ |>.mp hc6 with ⟨hc7, hb5⟩
  rcases Bool.and_eq_true _ _ |>.mp hc7 with ⟨hc8, hv3⟩
  rcases Bool.and_eq_true _ _ |>.mp hc8 with ⟨hc9, hb3⟩
  rcases Bool.and_eq_true _ _ |>.mp hc9 with ⟨hb2, hv2⟩
  exact ⟨⟨Nat.ble_eq.mp hb2, hv2⟩, ⟨Nat.ble_eq.mp hb3, hv3⟩, ⟨Nat.ble_eq.mp hb5, hv5⟩⟩
}

/-- Sharp Kernel-Checked Raw `W = 0, z_0 = 6` Universal `2`-Free Obstruction:
every `f : ℕ → ℕ` with `f 0 = 0`, `f 1 = 0`, `f 6 = 0` obeying `IsVanEckFrom f 6` — with
completely arbitrary unbounded `f 2, f 3, f 4, f 5 ∈ ℕ` — emits `f k = 2` at `6 < k ≤ 984`. -/
theorem z0_six_raw_w0_universal_obstruction (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf6 : f 6 = 0) (h_rec : IsVanEckFrom f 6) :
    ∃ k, 6 < k ∧ k ≤ 984 ∧ f k = 2 := by {
  cases hocc0 : lastOccBeforeFn f 6 0 with
  | none =>
    exact False.elim (((lastOccBeforeFn_eq_none_iff f 6 0).mp hocc0) 1 (by { omega }) hf1)
  | some z_prev =>
    have hzp_sp := lastOccBeforeFn_eq_some_spec f 6 0 z_prev hocc0
    have hzp_ge1 : 1 ≤ z_prev := by {
      by_contra hc
      exact hzp_sp.2.2 1 (by { omega }) (by { omega }) hf1
    }
    have hf7 := h_rec 6 le_rfl
    rw [hf6, hocc0] at hf7
    change f 7 = 6 - z_prev at hf7
    have hzp_lt6 : z_prev < 6 := hzp_sp.1
    have hex := z6_zp235_extract
    interval_cases z_prev
    · exact z6_zp1_refuted f hf0 hf1 hf6 hf7 h_rec
    · have hs := validTrieBaseState_init_raw6 f 2 hf0 hf1 hf6 hzp_sp.2.1 hf7
      have _ := hex.1.1
      rcases verifyCutWitness_sound f 6 _ 7 4 _ _ h_rec (by { omega }) hex.1.2 hs with
        ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
    · have hs := validTrieBaseState_init_raw6 f 3 hf0 hf1 hf6 hzp_sp.2.1 hf7
      have _ := hex.2.1.1
      rcases verifyCutWitness_sound f 6 _ 7 3 _ _ h_rec (by { omega }) hex.2.1.2 hs with
        ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
    · exact ⟨7, by { omega }, by { omega }, hf7⟩
    · have hs := validTrieBaseState_init_raw6 f 5 hf0 hf1 hf6 hzp_sp.2.1 hf7
      have _ := hex.2.2.1
      rcases verifyCutWitness_sound f 6 _ 7 1 _ _ h_rec (by { omega }) hex.2.2.2 hs with
        ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
}

/-- Soundness Corollary: no post-cut `2`-free `IsVanEckFrom f 6` exists with
`f 0 = 0`, `f 1 = 0`, `f 6 = 0`. -/
theorem z0_six_no_two_free_isVanEckFrom (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf6 : f 6 = 0)
    (h_no2 : ∀ m > 6, f m ≠ 2) (h_rec : IsVanEckFrom f 6) : False := by {
  rcases z0_six_raw_w0_universal_obstruction f hf0 hf1 hf6 h_rec with ⟨k, hk_gt, _, hk2⟩
  exact h_no2 k hk_gt hk2
}

/-- Unified Raw `W = 0` Universal Zero-Cut Obstruction for All `3 ≤ z_0 ≤ 6`:
upgrades `InfiniteEvens` (`3 ≤ z_0 ≤ 5`) to include `z_0 = 6` (`k ≤ 984`). -/
theorem raw_w0_universal_obstruction_three_to_six (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 3 ≤ z_0) (hle : z_0 ≤ 6)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f z_0) :
    ∃ k, z_0 < k ∧ k ≤ 984 ∧ f k = 2 := by {
  by_cases hz5 : z_0 ≤ 5
  · interval_cases z_0
    · rcases refuteNoTwosZ0Fast_sound f 3 2 (by { omega }) hf0 hf1 hfz0 h_rec
        refuteNoTwosZ0Fast_three_cert with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, hk1, by { omega }, hk⟩
    · rcases refuteNoTwosZ0Fast_sound f 4 10 (by { omega }) hf0 hf1 hfz0 h_rec
        refuteNoTwosZ0Fast_four_cert with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, hk1, by { omega }, hk⟩
    · rcases refuteNoTwosZ0Fast_sound f 5 148 (by { omega }) hf0 hf1 hfz0 h_rec
        refuteNoTwosZ0Fast_five_cert with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, hk1, by { omega }, hk⟩
  · have hz6 : z_0 = 6 := by { omega }
    subst hz6
    exact z0_six_raw_w0_universal_obstruction f hf0 hf1 hfz0 h_rec
}

/-- Raw `W = 0` Witness-Tree Bridge to `InfiniteTwos` (`z_0 ≥ 7`): since `3 ≤ z_0 ≤ 6` are now
all kernel-certified at `W = 0`, refuting raw cuts `z_0 ≥ 7` via `verifyCutWitness` across all
`1 ≤ z_prev < z_0` (`z_0 - z_prev ≠ 2`) implies `InfiniteTwos`. -/
theorem infinite_twos_of_cut_witness_ge_seven
    (h_cut : ∀ z_0 ≥ 7, ∀ z_prev, 1 ≤ z_prev → z_prev < z_0 → z_0 - z_prev ≠ 2 →
      ∃ w : CutWitnessTree, (z_0 + 1) + witnessDepth w ≤ 1024 ∧
        verifyCutWitness w (z_0 + 1) (z_0 - z_prev)
          (trieSet 10 .empty 0 z_0) (z0FreeList z_0 z_prev) = true) :
    InfiniteTwos := by {
  intro N
  rcases infinite_zeros_vanEck (max N 6) with ⟨z_0, hz0_gt, hz0_zero⟩
  cases hocc0 : lastOccBeforeFn vanEckNthTerm z_0 0 with
  | none =>
    exact False.elim (((lastOccBeforeFn_eq_none_iff vanEckNthTerm z_0 0).mp hocc0) 1
      (by { omega }) rfl)
  | some z_prev =>
    have hzp_sp := lastOccBeforeFn_eq_some_spec vanEckNthTerm z_0 0 z_prev hocc0
    have hzp1 : 1 ≤ z_prev := by {
      by_contra hc
      exact hzp_sp.2.2 1 (by { omega }) (by { omega }) rfl
    }
    have hrec := vanEckNthTerm_isVanEckFrom z_0
    have hf1 := hrec z_0 le_rfl
    rw [hz0_zero, hocc0] at hf1
    change vanEckNthTerm (z_0 + 1) = z_0 - z_prev at hf1
    by_cases heq2 : z_0 - z_prev = 2
    · exact ⟨z_0 + 1, by { omega }, hf1.trans heq2⟩
    · rcases h_cut z_0 (by { omega }) z_prev hzp1 hzp_sp.1 heq2 with ⟨w, hbnd, hver⟩
      have hs0 := validTrieBaseState_init_raw_gen vanEckNthTerm z_0 z_prev (by { omega })
        rfl rfl hz0_zero hzp_sp.2.1 hf1
      rcases verifyCutWitness_sound vanEckNthTerm z_0 w (z_0 + 1) (z_0 - z_prev) _ _ hrec hbnd
        hver hs0 with ⟨k, hk1, _, hk2⟩
      exact ⟨k, by { omega }, hk2⟩
}

end R01Sub07
