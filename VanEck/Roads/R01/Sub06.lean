import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.06 — General `+k` Translation-Invariance & Free-Pool Permutation Algebra

Establishes free-pool permutation/sublist/subperm algebra (`refuteNoTwosFast_perm_free`,
`refuteNoTwosFast_sublist_free`), general `+k` diagonal shift-clones (`k ≥ 0`), raw diagonal
monotonicity, and exact fuel equality across `(z_0 + k, 1 + k)` for `z_0 = 3..7`.
-/

namespace R01Sub06

lemma removeFirst_self_sublist (x : ℕ) (ys : List ℕ) : List.Sublist (removeFirst x ys) ys := by {
  induction ys with
  | nil => exact List.Sublist.slnil
  | cons y tl ih =>
    simp only [removeFirst]
    cases Nat.beq x y with
    | true => exact List.Sublist.cons y (List.Sublist.refl tl)
    | false => exact List.Sublist.cons₂ y ih
}

lemma removeFirst_sublist (x : ℕ) {f1 f2 : List ℕ} (h : List.Sublist f1 f2) :
    List.Sublist (removeFirst x f1) (removeFirst x f2) := by {
  induction h with
  | slnil => exact List.Sublist.slnil
  | @cons l1 _ a hsub ih =>
    simp only [removeFirst]
    cases Nat.beq x a with
    | true => exact (removeFirst_self_sublist x l1).trans hsub
    | false => exact List.Sublist.cons a ih
  | @cons₂ _ _ a hsub ih =>
    simp only [removeFirst]
    cases Nat.beq x a with
    | true => exact hsub
    | false => exact List.Sublist.cons₂ a ih
}

lemma removeFirst_perm (x : ℕ) {f1 f2 : List ℕ} (h : f1.Perm f2) :
    (removeFirst x f1).Perm (removeFirst x f2) := by {
  induction h with
  | nil => exact List.Perm.nil
  | @cons y _ _ hperm ih =>
    simp only [removeFirst]
    cases Nat.beq x y with
    | true => exact hperm
    | false => exact List.Perm.cons y ih
  | @swap a b l =>
    simp only [removeFirst]
    cases hba : Nat.beq x b with
    | true =>
      cases haa : Nat.beq x a with
      | true => exact (Nat.beq_eq.mp haa).symm.trans (Nat.beq_eq.mp hba) ▸ List.Perm.refl (a :: l)
      | false => exact List.Perm.refl (a :: l)
    | false =>
      cases Nat.beq x a with
      | true => exact List.Perm.refl (b :: l)
      | false => exact List.Perm.swap a b (removeFirst x l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
}

lemma allFreeNeTwo_perm_self (g : ℕ → Bool) (m : ℕ) {f1 f2 : List ℕ} (hp : f1.Perm f2) :
    allFreeNeTwo g m f1 = allFreeNeTwo g m f2 := by {
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [allFreeNeTwo, ih]
  | swap _ _ _ => simp only [allFreeNeTwo, Bool.and_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
}

/-- Unconditional Free-Pool Permutation Invariance of `refuteNoTwosFast` (without `Nodup`). -/
theorem refuteNoTwosFast_perm_free (fuel m cur : ℕ) (tm : List (ℕ × ℕ)) {f1 f2 : List ℕ}
    (hp : f1.Perm f2) :
    refuteNoTwosFast fuel m cur tm f1 = refuteNoTwosFast fuel m cur tm f2 := by {
  induction fuel generalizing m cur tm f1 f2 with
  | zero => rfl
  | succ fl ih =>
    simp only [refuteNoTwosFast]
    cases lookupHead cur tm with
    | some q =>
      dsimp only
      cases Nat.beq (m - q) 2 with
      | true => rfl
      | false => exact ih (m + 1) (m - q) ((cur, m) :: tm) hp
    | none =>
      dsimp only
      congr 1
      · exact ih (m + 1) 0 ((cur, m) :: tm) hp
      · have hcg := allFreeNeTwo_congr
          (fun p => refuteNoTwosFast fl (m + 1) (m - p) ((cur, m) :: tm) (removeFirst p f1))
          (fun p => refuteNoTwosFast fl (m + 1) (m - p) ((cur, m) :: tm) (removeFirst p f2))
          m f1 (fun p _ _ => ih (m + 1) (m - p) ((cur, m) :: tm) (removeFirst_perm p hp))
        exact hcg.trans (allFreeNeTwo_perm_self _ m hp)
}

/-- Unconditional Free-Pool Sublist Monotonicity of `refuteNoTwosFast` (without `Nodup`). -/
theorem refuteNoTwosFast_sublist_free (fuel m cur : ℕ) (tm : List (ℕ × ℕ)) {f1 f2 : List ℕ}
    (hsub : List.Sublist f1 f2) (h : refuteNoTwosFast fuel m cur tm f2 = true) :
    refuteNoTwosFast fuel m cur tm f1 = true := by {
  induction fuel generalizing m cur tm f1 f2 with
  | zero => simp [refuteNoTwosFast] at h
  | succ fl ih =>
    simp only [refuteNoTwosFast] at h ⊢
    cases hlk : lookupHead cur tm with
    | some q =>
      rw [hlk] at h
      dsimp only at h ⊢
      cases hb : Nat.beq (m - q) 2 with
      | true => rfl
      | false =>
        rw [hb] at h
        exact ih (m + 1) (m - q) ((cur, m) :: tm) hsub h
    | none =>
      rw [hlk] at h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨ih (m + 1) 0 ((cur, m) :: tm) hsub h.1, ?_⟩
      have hf1 := allFreeNeTwo_subset _ m f1 f2 (fun p hp => hsub.subset hp) h.2
      exact allFreeNeTwo_mono _ _ m f1
        (fun p _ _ hr => ih (m + 1) (m - p) ((cur, m) :: tm) (removeFirst_sublist p hsub) hr) hf1
}

/-- Free-Pool Subpermutation Monotonicity of `refuteNoTwosFast` (`List.Subperm f1 f2`). -/
theorem refuteNoTwosFast_subperm_free (fuel m cur : ℕ) (tm : List (ℕ × ℕ)) {f1 f2 : List ℕ}
    (hsp : List.Subperm f1 f2) (h : refuteNoTwosFast fuel m cur tm f2 = true) :
    refuteNoTwosFast fuel m cur tm f1 = true := by {
  rcases hsp with ⟨l, hp, hsub⟩
  rw [← refuteNoTwosFast_perm_free fuel m cur tm hp]
  exact refuteNoTwosFast_sublist_free fuel m cur tm hsub h
}

/-- Cutoff-parameterized free-anchor pool `[c, z_0) \ {z_prev}` (`c = 2` is `z0FreeList`). -/
def cutFreeList (c z_0 z_prev : ℕ) : List ℕ :=
  (List.range z_0).filter (fun p => Nat.ble c p && !Nat.beq p z_prev)

lemma cutFreeList_shift_eq_map (c z_0 z_prev k : ℕ) :
    cutFreeList (c + k) (z_0 + k) (z_prev + k) = (cutFreeList c z_0 z_prev).map (· + k) := by {
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    exact (List.map_id (cutFreeList c z_0 z_prev)).symm
  | succ k ih =>
    have h1 : ∀ a b w : ℕ, cutFreeList (a + 1) (b + 1) (w + 1) =
        (cutFreeList a b w).map (· + 1) := fun a b w => by {
      unfold cutFreeList
      rw [List.range_succ_eq_map, List.filter_cons]
      change (if false && !Nat.beq 0 (w + 1) then _ else _) = _
      rw [Bool.false_and, if_neg (by { decide }), filter_map_bool]
      rfl
    }
    rw [← Nat.add_assoc c k 1, ← Nat.add_assoc z_0 k 1, ← Nat.add_assoc z_prev k 1,
      h1, ih, List.map_map]
    rfl
}

/-- General `+k` Diagonal Isomorphism (`k ≥ 0`): shifting `(c, z_0, z_prev)` by `+ k` leaves
`refuteNoTwosFast` identically equal at every `fuel`. -/
theorem refuteNoTwosFast_diag_shift_clone (c z_0 z_prev k fuel : ℕ) :
    refuteNoTwosFast fuel (z_0 + k + 1) ((z_0 + k) - (z_prev + k)) [(0, z_0 + k)]
        (cutFreeList (c + k) (z_0 + k) (z_prev + k)) =
      refuteNoTwosFast fuel (z_0 + 1) (z_0 - z_prev) [(0, z_0)]
        (cutFreeList c z_0 z_prev) := by {
  have htm : [(0, z_0 + k)] = [(0, z_0)].map (fun kv => (kv.1, kv.2 + k)) := rfl
  rw [Nat.add_right_comm z_0 k 1, Nat.add_sub_add_right z_0 k z_prev, htm, cutFreeList_shift_eq_map]
  exact refuteNoTwosFast_shift k fuel (z_0 + 1) (z_0 - z_prev) [(0, z_0)]
    (cutFreeList c z_0 z_prev)
}

lemma filter_sublist_of_imp (p1 p2 : ℕ → Bool) (xs : List ℕ)
    (himp : ∀ x, p1 x = true → p2 x = true) :
    List.Sublist (xs.filter p1) (xs.filter p2) := by {
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x tl ih =>
    simp only [List.filter_cons]
    cases hp1 : p1 x with
    | true =>
      rw [himp x hp1]
      exact List.Sublist.cons₂ x ih
    | false =>
      cases p2 x with
      | true => exact List.Sublist.cons x ih
      | false => exact ih
}

lemma z0FreeList_map_add_sublist (z_0 z_prev k : ℕ) :
    List.Sublist ((z0FreeList z_0 z_prev).map (· + k)) (z0FreeList (z_0 + k) (z_prev + k)) := by {
  change List.Sublist ((cutFreeList 2 z_0 z_prev).map (· + k))
    (cutFreeList 2 (z_0 + k) (z_prev + k))
  rw [← cutFreeList_shift_eq_map]
  refine filter_sublist_of_imp _ _ (List.range (z_0 + k)) (fun x hx => ?_)
  rw [Bool.and_eq_true, Nat.ble_eq] at hx ⊢
  exact ⟨by { omega }, hx.2⟩
}

/-- Unshifted-Cutoff Raw Diagonal Monotonicity along `(z_0 + k, z_prev + k)` on `z0FreeList`. -/
theorem refuteNoTwosFast_raw_diag_mono (z_0 z_prev k fuel : ℕ)
    (h : refuteNoTwosFast fuel (z_0 + k + 1) ((z_0 + k) - (z_prev + k)) [(0, z_0 + k)]
      (z0FreeList (z_0 + k) (z_prev + k)) = true) :
    refuteNoTwosFast fuel (z_0 + 1) (z_0 - z_prev) [(0, z_0)] (z0FreeList z_0 z_prev) = true := by {
  have hsub := refuteNoTwosFast_sublist_free fuel (z_0 + k + 1) ((z_0 + k) - (z_prev + k))
    [(0, z_0 + k)] (z0FreeList_map_add_sublist z_0 z_prev k) h
  have htm : [(0, z_0 + k)] = [(0, z_0)].map (fun kv => (kv.1, kv.2 + k)) := rfl
  rw [Nat.add_right_comm z_0 k 1, Nat.add_sub_add_right z_0 k z_prev, htm,
    refuteNoTwosFast_shift k] at hsub
  exact hsub
}

/-- `W = 2` diagonal zero-cut refutation checker built directly on `refuteNoTwosFast`. -/
def refuteW2DiagFast (c z_0 z_prev fuel : ℕ) : Bool :=
  if Nat.beq (z_0 - z_prev) 2 then true
  else
    (cutFreeList c (z_0 - 2) z_prev).all (fun pGen =>
      if Nat.beq (z_0 - 2 - pGen) 2 || Nat.beq (z_0 - 2 - pGen) 0 then true
      else
        refuteNoTwosFast fuel (z_0 + 1) (z_0 - z_prev) [(z_0 - 2 - pGen, z_0 - 1), (0, z_0)]
          (removeFirst pGen (cutFreeList c (z_0 - 1) z_prev)))

/-- General `+k` `W = 2` Diagonal Shift-Clone (`2 ≤ z_0`, `k ≥ 0`). -/
theorem refuteW2DiagFast_diag_shift_clone (c z_0 z_prev k fuel : ℕ) (hz : 2 ≤ z_0) :
    refuteW2DiagFast (c + k) (z_0 + k) (z_prev + k) fuel =
      refuteW2DiagFast c z_0 z_prev fuel := by {
  unfold refuteW2DiagFast
  have hz2 : (z_0 + k) - 2 = (z_0 - 2) + k := by { omega }
  have hz1 : (z_0 + k) - 1 = (z_0 - 1) + k := by { omega }
  rw [Nat.add_sub_add_right z_0 k z_prev, hz2, hz1, Nat.add_right_comm z_0 k 1]
  cases Nat.beq (z_0 - z_prev) 2 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, cutFreeList_shift_eq_map, List.all_map]
    congr 1
    funext pGen
    dsimp only [Function.comp_def]
    rw [Nat.add_sub_add_right (z_0 - 2) k pGen]
    cases Nat.beq (z_0 - 2 - pGen) 2 || Nat.beq (z_0 - 2 - pGen) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, removeFirst_map_add]
      exact refuteNoTwosFast_shift k fuel (z_0 + 1) (z_0 - z_prev)
        [(z_0 - 2 - pGen, z_0 - 1), (0, z_0)] (removeFirst pGen (cutFreeList c (z_0 - 1) z_prev))
}

lemma refuteW2DiagFast_mono (c z_0 z_prev fuel1 fuel2 : ℕ) (hle : fuel1 ≤ fuel2)
    (h1 : refuteW2DiagFast c z_0 z_prev fuel1 = true) :
    refuteW2DiagFast c z_0 z_prev fuel2 = true := by {
  unfold refuteW2DiagFast at h1 ⊢
  cases hb : Nat.beq (z_0 - z_prev) 2 with
  | true => rfl
  | false =>
    rw [hb] at h1
    refine List.all_eq_true.mpr (fun pGen hp => ?_)
    have hall := (List.all_eq_true.mp h1) pGen hp
    cases hb2 : Nat.beq (z_0 - 2 - pGen) 2 || Nat.beq (z_0 - 2 - pGen) 0 with
    | true => rfl
    | false =>
      rw [hb2] at hall
      exact refuteNoTwosFast_mono fuel1 fuel2 _ _ _ _ hle hall
}

lemma mono_sharp_fuel_iff (F : ℕ → Bool) (s fuel : ℕ)
    (hm : ∀ f1 f2, f1 ≤ f2 → F f1 = true → F f2 = true)
    (ht : F s = true) (hp : 0 < s → F (s - 1) = false) : F fuel = true ↔ s ≤ fuel := by {
  refine ⟨fun hf => ?_, fun hle => hm s fuel hle ht⟩
  by_contra hlt
  exact Bool.noConfusion ((hm fuel (s - 1) (by { omega }) hf).symm.trans (hp (by { omega })))
}

/-- Sharp minimal `W = 2` refutation fuels `{0, 0, 4, 33, 377}` for `z_0 = 3..7`. -/
def w2DiagSharpFuel (z : ℕ) : ℕ :=
  if z = 5 then 4 else if z = 6 then 33 else if z = 7 then 377 else 0

/-- Exact Fuel Equality & Sharp Thresholds Across Infinite Diagonal Families `(z_0 + k, 1 + k)`
for `z_0 = 3..7`: both `refuteNoTwosFast` (`W = 0`) and `refuteW2DiagFast` (`W = 2`) are
invariant in `k`, with exact biconditional `w2DiagSharpFuel z_0 ≤ fuel`. -/
theorem diag_families_exact_fuel_equality_three_to_seven (z_0 k fuel : ℕ)
    (hge : 3 ≤ z_0) (hle : z_0 ≤ 7) :
    refuteNoTwosFast fuel (z_0 + k + 1) ((z_0 + k) - (1 + k)) [(0, z_0 + k)]
        (cutFreeList (2 + k) (z_0 + k) (1 + k)) =
      refuteNoTwosFast fuel (z_0 + 1) (z_0 - 1) [(0, z_0)] (z0FreeList z_0 1) ∧
      refuteW2DiagFast (2 + k) (z_0 + k) (1 + k) fuel = refuteW2DiagFast 2 z_0 1 fuel ∧
      (refuteW2DiagFast (2 + k) (z_0 + k) (1 + k) fuel = true ↔ w2DiagSharpFuel z_0 ≤ fuel) := by {
  have hd0 := refuteNoTwosFast_diag_shift_clone 2 z_0 1 k fuel
  have hw2 := refuteW2DiagFast_diag_shift_clone 2 z_0 1 k fuel (by { omega })
  refine ⟨hd0, hw2, ?_⟩
  rw [hw2]
  have hc : refuteW2DiagFast 2 3 1 0 = true ∧ refuteW2DiagFast 2 4 1 0 = true ∧
      refuteW2DiagFast 2 5 1 4 = true ∧ refuteW2DiagFast 2 5 1 3 = false ∧
      refuteW2DiagFast 2 6 1 33 = true ∧ refuteW2DiagFast 2 6 1 32 = false ∧
      refuteW2DiagFast 2 7 1 377 = true ∧ refuteW2DiagFast 2 7 1 376 = false := by {
    decide +kernel
  }
  have hm := fun f1 f2 => refuteW2DiagFast_mono 2 z_0 1 f1 f2
  interval_cases z_0
  · exact mono_sharp_fuel_iff _ 0 fuel hm hc.1 (fun h => by { omega })
  · exact mono_sharp_fuel_iff _ 0 fuel hm hc.2.1 (fun h => by { omega })
  · exact mono_sharp_fuel_iff _ 4 fuel hm hc.2.2.1 (fun _ => hc.2.2.2.1)
  · exact mono_sharp_fuel_iff _ 33 fuel hm hc.2.2.2.2.1 (fun _ => hc.2.2.2.2.2.1)
  · exact mono_sharp_fuel_iff _ 377 fuel hm hc.2.2.2.2.2.2.1 (fun _ => hc.2.2.2.2.2.2.2)
}

end R01Sub06
