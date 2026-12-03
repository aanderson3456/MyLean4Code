import InfiniteTwos
import CollisionLemma
import ReturnForestFrom

/-!
# Road 01 — Kernel-Verified Zero-Cut DFS Refutation, Symbolic Pruning & MUCs

Advances the finite-horizon zero-cut refutation frontier toward `infinite_twos_vanEck`:
1. **Symbolic Minimal Unsatisfiable Cores (MUCs) & Pre-Cut Window `W = 2` Pruning**:
   - Universal 1-step `(prev, cur, prev) → 2` and 2-hop forced lookback collision MUCs.
   - Pre-Zero Birth-Gap MUC `(V, 0, V) → 2` and `W = 2` Double-Anchor Elimination
     (`isVanEckFrom_pre_cut_w2_pruning`), collapsing search trees by `309x–2,275x`.
2. **Exact Translation Invariance, Shift-Clones & Anchor-Subset Monotonicity**:
   - `refuteNoTwosFast_shift`, `refuteNoTwosZ0Fast_shift_clone`, `refuteNoTwosFast_subset_free`.
3. **Unified `VanEckTrie` Base-Oracle Engine (`trieRefuteBase_sound`) & `z_0 ≤ 31` Frontier**:
   - Certifies `W = 2` universal cuts for `z_0 ≤ 7` (`z0_seven_w2_universal_no_twos_obstruction`,
     `infinite_twos_of_w2_zero_cut_refuted`) and `K`-Prefix-Anchored universal wildcard-suffix
     zero cuts through `z_0 = 31` (`anchored_k28_z29_to_z31_universal_obstruction`).
4. **Symbolic Pre-Cut `M_0` Tail Refutations (`no_post_cut_two_free_tail_le_three`)**:
   - Symmetry-breaks all infinitely many `g M_0 ∈ ℕ` into one lazy symbolic slot, refuting all
     `2`-free `(1, 1)`-free `IsVanEckFrom g M_0` tails for `M_0 ≤ 3` (`4 ≤ M_0` forced).
5. **Actual-Sequence `N = 10,000` Exact `2`-Count (`105`) & Sharp Max `2`-Free Gap (`519`)**:
   - `vanEck_twos_and_max_gap_lt_10000` and `no_twos_after_implies_ge_9857`.
-/

/-!
## 1. Symbolic Minimal Unsatisfiable Cores (MUCs) & Pre-Cut Window `W = 2` Pruning
-/

/-- Universal 1-Step Resonance MUC (`(prev, cur, prev) → 2`):
if `1 ≤ m`, `M_0 ≤ m + 1`, `g (m - 1) ≠ g m`, and `g (m + 1) = g (m - 1)`, then `g (m + 2) = 2`. -/
theorem isVanEckFrom_muc_step_one_resonance (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1 : 1 ≤ m) (hm_M : M_0 ≤ m + 1)
    (hne : g (m - 1) ≠ g m) (heq : g (m + 1) = g (m - 1)) :
    g (m + 2) = 2 := by {
  have hocc : lastOccBeforeFn g (m + 1) (g (m + 1)) = some (m - 1) :=
    lastOccBeforeFn_eq_some_of_prev g (m + 1) (m - 1) (g (m + 1)) (by { omega }) heq.symm
      (fun k hk1 hk2 => by {
        have hkm : k = m := by { omega }
        rw [hkm, heq]
        exact Ne.symm hne
      })
  have hr := h_rec (m + 1) hm_M
  rw [hocc] at hr
  change g (m + 2) = m + 1 - (m - 1) at hr
  omega
}

/-- Universal 2-Hop Forced Collision MUC:
if `M_0 ≤ m + 1`, `g m ≠ g (m + 1)`, `lastOccBeforeFn g (m + 1) (g (m + 1)) = some q`, and
`m + 1 - q = g m`, then `g (m + 2) = g m` and `g (m + 3) = 2`. -/
theorem isVanEckFrom_muc_two_hop_resonance (g : ℕ → ℕ) (M_0 m q : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_M : M_0 ≤ m + 1) (hne : g m ≠ g (m + 1))
    (hocc : lastOccBeforeFn g (m + 1) (g (m + 1)) = some q) (hgap : m + 1 - q = g m) :
    g (m + 2) = g m ∧ g (m + 3) = 2 := by {
  have hr1 := h_rec (m + 1) hm_M
  rw [hocc] at hr1
  change g (m + 2) = m + 1 - q at hr1
  have hm2 : g (m + 2) = g m := hr1.trans hgap
  have h2 := isVanEckFrom_muc_step_one_resonance g M_0 (m + 1) h_rec
    (by { omega }) (by { omega }) hne hm2
  exact ⟨hm2, h2⟩
}

/-- Pre-Zero Birth-Gap Resonance MUC (`(V, 0, V) → 2`):
if `1 ≤ z_0`, `M_0 ≤ z_0`, `g z_0 = 0`, `lastOccBeforeFn g z_0 0 = some z_prev`, and
`g (z_0 - 1) = z_0 - z_prev`, then `g (z_0 + 1) = z_0 - z_prev` and `g (z_0 + 2) = 2`. -/
theorem isVanEckFrom_muc_birth_eq_zero_gap (g : ℕ → ℕ) (M_0 z_prev z_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hz0_pos : 1 ≤ z_0) (hz0_M : M_0 ≤ z_0)
    (hz0 : g z_0 = 0) (hocc0 : lastOccBeforeFn g z_0 0 = some z_prev)
    (hbirth : g (z_0 - 1) = z_0 - z_prev) :
    g (z_0 + 1) = z_0 - z_prev ∧ g (z_0 + 2) = 2 := by {
  have hzp_lt := (lastOccBeforeFn_eq_some_spec g z_0 0 z_prev hocc0).1
  have hr0 := h_rec z_0 hz0_M
  rw [hz0, hocc0] at hr0
  change g (z_0 + 1) = z_0 - z_prev at hr0
  have hne : g (z_0 - 1) ≠ g z_0 := by {
    rw [hbirth, hz0]
    omega
  }
  have h2 := isVanEckFrom_muc_step_one_resonance g M_0 z_0 h_rec
    hz0_pos (by { omega }) hne (hr0.trans hbirth.symm)
  exact ⟨hr0, h2⟩
}

/-- Pre-Cut Window `W = 2` Birth & Generator Extraction:
when `f 0 = 0`, `f z_0 = 0` (`3 ≤ z_0`), and `IsVanEckFrom f (z_0 - 2)`, `f (z_0 - 1) > 0`
never appeared before `z_0 - 1`, and `f (z_0 - 2)` last appeared at `z_0 - 2 - f (z_0 - 1)`. -/
lemma isVanEckFrom_w2_birth_and_gen (f : ℕ → ℕ) (z_0 : ℕ)
    (hz0 : 3 ≤ z_0) (hf0 : f 0 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) :
    0 < f (z_0 - 1) ∧ f (z_0 - 1) ≤ z_0 - 2 ∧
      lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1) ∧
      lastOccBeforeFn f (z_0 - 2) (f (z_0 - 2)) = some (z_0 - 2 - f (z_0 - 1)) := by {
  have h_first := (isVanEckFrom_zero_iff_first_occ f (z_0 - 2) (z_0 - 1) h_rec (by { omega })).mp
    (by {
      have hidx : z_0 - 1 + 1 = z_0 := by { omega }
      rw [hidx]
      exact hfz0
    })
  have hpos : 0 < f (z_0 - 1) := by {
    by_contra hle
    have hz : f (z_0 - 1) = 0 := by { omega }
    exact h_first 0 (by { omega }) (hf0.trans hz.symm)
  }
  have hocc_V : lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1) :=
    lastOccBeforeFn_eq_some_of_prev f z_0 (z_0 - 1) (f (z_0 - 1)) (by { omega }) rfl
      (fun k hk1 hk2 => by { omega })
  have hr2 := h_rec (z_0 - 2) le_rfl
  have hidx2 : z_0 - 2 + 1 = z_0 - 1 := by { omega }
  rw [hidx2] at hr2
  cases hg : lastOccBeforeFn f (z_0 - 2) (f (z_0 - 2)) with
  | none =>
    rw [hg] at hr2
    change f (z_0 - 1) = 0 at hr2
    omega
  | some p =>
    rw [hg] at hr2
    change f (z_0 - 1) = z_0 - 2 - p at hr2
    have hp_lt := (lastOccBeforeFn_eq_some_spec f (z_0 - 2) (f (z_0 - 2)) p hg).1
    have hp_eq : z_0 - 2 - f (z_0 - 1) = p := by { omega }
    rw [hp_eq]
    exact ⟨hpos, by { omega }, hocc_V, rfl⟩
}

/-- Pre-Cut Window `W = 2` Double-Anchor Elimination Theorem:
under `f 0 = 0`, `f 1 = 0`, `f z_0 = 0` (`3 ≤ z_0`), `IsVanEckFrom f (z_0 - 2)`, and
`lastOccBeforeFn f z_0 0 = some z_prev` with `z_0 - z_prev ≠ 2`, both `z_0 - 1` (fixed to
`f (z_0 - 1)`) and `p_gen = z_0 - 2 - f (z_0 - 1)` (shadowed by `z_0 - 2`) vanish from `free`. -/
theorem isVanEckFrom_pre_cut_w2_pruning (f : ℕ → ℕ) (z_0 z_prev : ℕ)
    (hz0 : 3 ≤ z_0) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hne2 : z_0 - z_prev ≠ 2) :
    let p_gen := z_0 - 2 - f (z_0 - 1)
    z_prev ≤ z_0 - 3 ∧
      lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1) ∧
      2 ≤ p_gen ∧ p_gen < z_0 - 2 ∧ p_gen ≠ z_prev ∧
      ∀ w, lastOccBeforeFn f z_0 w ≠ some p_gen := by {
  intro p_gen
  have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hz0 hf0 hfz0 h_rec
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hzp_ne1 : z_prev ≠ z_0 - 1 := fun heq => by {
    have h0 := hzp_sp.2.1
    rw [heq] at h0
    omega
  }
  have hzp_le : z_prev ≤ z_0 - 3 := by { omega }
  have hz2_nz : f (z_0 - 2) ≠ 0 := hzp_sp.2.2 (z_0 - 2) (by { omega }) (by { omega })
  have hp_sp := lastOccBeforeFn_eq_some_spec f (z_0 - 2) (f (z_0 - 2)) p_gen hbg.2.2.2
  have hp_nz : f p_gen ≠ 0 := fun h0 => hz2_nz (hp_sp.2.1.symm.trans h0)
  have hp_ge2 : 2 ≤ p_gen := by {
    by_contra hlt
    interval_cases p_gen
    · exact hp_nz hf0
    · exact hp_nz hf1
  }
  have hp_nezp : p_gen ≠ z_prev := fun heq => hp_nz (heq ▸ hzp_sp.2.1)
  refine ⟨hzp_le, hbg.2.2.1, hp_ge2, hp_sp.1, hp_nezp, fun w hw => ?_⟩
  have hw_sp := lastOccBeforeFn_eq_some_spec f z_0 w p_gen hw
  exact hw_sp.2.2 (z_0 - 2) hp_sp.1 (by { omega }) (hp_sp.2.1.symm.trans hw_sp.2.1)
}

/-!
## 2. Exact Shift-Invariance, Shift-Clones & Anchor-Subset Monotonicity
-/

lemma lookupHead_map_add (k d : ℕ) (tm : List (ℕ × ℕ)) :
    lookupHead k (tm.map (fun kv => (kv.1, kv.2 + d))) = (lookupHead k tm).map (· + d) := by {
  induction tm with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.map_cons, lookupHead]
    split_ifs with h
    · rfl
    · exact ih
}

lemma removeFirst_map_add (p d : ℕ) (xs : List ℕ) :
    removeFirst (p + d) (xs.map (· + d)) = (removeFirst p xs).map (· + d) := by {
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, removeFirst]
    have hbeq : Nat.beq (p + d) (y + d) = Nat.beq p y := by {
      cases hb : Nat.beq p y with
      | true =>
        rw [Nat.beq_eq.mp hb]
        exact Nat.beq_eq.mpr rfl
      | false =>
        cases hb2 : Nat.beq (p + d) (y + d) with
        | false => rfl
        | true =>
          have hpy : p = y := Nat.add_right_cancel (Nat.beq_eq.mp hb2)
          exact Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr hpy))
    }
    rw [hbeq]
    cases Nat.beq p y with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [ih]
}

lemma allFreeNeTwo_map_add (g : ℕ → Bool) (m d : ℕ) (free : List ℕ) :
    allFreeNeTwo g (m + d) (free.map (· + d)) =
      allFreeNeTwo (fun p => g (p + d)) m free := by {
  induction free with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, allFreeNeTwo]
    rw [Nat.add_sub_add_right m d p, ih]
}

lemma allFreeNeTwo_congr (g1 g2 : ℕ → Bool) (m : ℕ) (xs : List ℕ)
    (heq : ∀ p ∈ xs, m - p ≠ 2 → g1 p = g2 p) :
    allFreeNeTwo g1 m xs = allFreeNeTwo g2 m xs := by {
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [allFreeNeTwo]
    congr 1
    · cases hb : Nat.beq (m - p) 2 with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : m - p ≠ 2 := fun h => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr h))
        exact heq p (List.mem_cons.mpr (Or.inl rfl)) hne
    · exact ih (fun q hq => heq q (List.mem_cons.mpr (Or.inr hq)))
}

/-- Exact Translation Invariance of `refuteNoTwosFast` under any index shift `+ d`. -/
theorem refuteNoTwosFast_shift (d : ℕ) :
    ∀ (fuel m cur : ℕ) (tm : List (ℕ × ℕ)) (free : List ℕ),
      refuteNoTwosFast fuel (m + d) cur (tm.map (fun kv => (kv.1, kv.2 + d))) (free.map (· + d)) =
        refuteNoTwosFast fuel m cur tm free := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur tm free
    rfl
  | succ f ih =>
    intro m cur tm free
    simp only [refuteNoTwosFast, lookupHead_map_add]
    cases hlk : lookupHead cur tm with
    | some q =>
      dsimp only [Option.map]
      rw [Nat.add_sub_add_right m d q]
      cases Nat.beq (m - q) 2 with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : m + d + 1 = (m + 1) + d := by { omega }
        rw [hstep]
        exact ih (m + 1) (m - q) ((cur, m) :: tm) free
    | none =>
      dsimp only [Option.map]
      have hstep : m + d + 1 = (m + 1) + d := by { omega }
      have h0 := ih (m + 1) 0 ((cur, m) :: tm) free
      dsimp only [List.map_cons] at h0
      rw [hstep, h0, allFreeNeTwo_map_add]
      congr 1
      refine allFreeNeTwo_congr _ _ m free (fun p _hp _hne => ?_)
      rw [Nat.add_sub_add_right m d p, removeFirst_map_add]
      exact ih (m + 1) (m - p) ((cur, m) :: tm) (removeFirst p free)
}

/-- Initial free-anchor list at `(z_0, z_prev)` in `refuteNoTwosZ0Fast`. -/
def z0FreeList (z_0 z_prev : ℕ) : List ℕ :=
  (List.range z_0).filter (fun p => Nat.ble 2 p && !Nat.beq p z_prev)

lemma filter_map_bool (p : ℕ → Bool) (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f := by {
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) with
    | true =>
      simp only [↓reduceIte, List.map_cons]
      rw [ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
}

lemma z0FreeList_succ_two_eq_map (z_0 : ℕ) :
    z0FreeList (z_0 + 1) 2 = (z0FreeList z_0 1).map (· + 1) := by {
  unfold z0FreeList
  rw [List.range_succ_eq_map, List.filter_cons]
  have h0 : (Nat.ble 2 0 && !Nat.beq 0 2) = false := rfl
  rw [h0, if_neg (by { decide }), filter_map_bool]
  congr 1
  congr 1
  funext x
  cases x with
  | zero => rfl
  | succ y =>
    cases y with
    | zero => rfl
    | succ w =>
      have h1 : Nat.ble 2 (w + 1 + 1 + 1) = true := Nat.ble_eq.mpr (by { omega })
      have h2 : Nat.beq (w + 1 + 1 + 1) 2 = false := by {
        cases hb : Nat.beq (w + 1 + 1 + 1) 2 with
        | false => rfl
        | true =>
          have heq := Nat.beq_eq.mp hb
          omega
      }
      have h3 : Nat.ble 2 (w + 1 + 1) = true := Nat.ble_eq.mpr (by { omega })
      have h4 : Nat.beq (w + 1 + 1) 1 = false := by {
        cases hb : Nat.beq (w + 1 + 1) 1 with
        | false => rfl
        | true =>
          have heq := Nat.beq_eq.mp hb
          omega
      }
      rw [h1, h2, h3, h4]
}

/-- Exact Shift-Clone Theorem: for every `z_0`, the `(z_0 + 1, z_prev = 2)` sub-problem of
`refuteNoTwosZ0Fast` is identically equal to the `(z_0, z_prev = 1)` sub-problem. -/
theorem refuteNoTwosZ0Fast_shift_clone (z_0 fuel : ℕ) :
    refuteNoTwosFast fuel ((z_0 + 1) + 1) ((z_0 + 1) - 2) [(0, z_0 + 1)]
        (z0FreeList (z_0 + 1) 2) =
      refuteNoTwosFast fuel (z_0 + 1) (z_0 - 1) [(0, z_0)] (z0FreeList z_0 1) := by {
  have hgap : (z_0 + 1) - 2 = z_0 - 1 := by { omega }
  have htm : [(0, z_0 + 1)] = [(0, z_0)].map (fun kv => (kv.1, kv.2 + 1)) := rfl
  rw [hgap, htm, z0FreeList_succ_two_eq_map]
  exact refuteNoTwosFast_shift 1 fuel (z_0 + 1) (z_0 - 1) [(0, z_0)] (z0FreeList z_0 1)
}

lemma allFreeNeTwo_subset (g : ℕ → Bool) (m : ℕ) (f1 f2 : List ℕ)
    (hsub : ∀ p ∈ f1, p ∈ f2) (h2 : allFreeNeTwo g m f2 = true) :
    allFreeNeTwo g m f1 = true := by {
  induction f1 with
  | nil => rfl
  | cons p ps ih =>
    simp only [allFreeNeTwo, Bool.and_eq_true]
    refine ⟨?_, ih (fun q hq => hsub q (List.mem_cons.mpr (Or.inr hq)))⟩
    cases hb : Nat.beq (m - p) 2 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne2 : m - p ≠ 2 := fun heq => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr heq))
      exact allFreeNeTwo_spec g m f2 h2 p (hsub p (List.mem_cons.mpr (Or.inl rfl))) hne2
}

/-- Anchor-Subset Monotonicity of `refuteNoTwosFast` on `Nodup` anchor lists. -/
theorem refuteNoTwosFast_subset_free :
    ∀ (fuel m cur : ℕ) (tm : List (ℕ × ℕ)) (f1 f2 : List ℕ),
      f1.Nodup → (∀ p ∈ f1, p ∈ f2) →
      refuteNoTwosFast fuel m cur tm f2 = true →
      refuteNoTwosFast fuel m cur tm f1 = true := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur tm f1 f2 _ _ h
    simp [refuteNoTwosFast] at h
  | succ fl ih =>
    intro m cur tm f1 f2 hnd hsub h
    simp only [refuteNoTwosFast] at h ⊢
    cases hlk : lookupHead cur tm with
    | some q =>
      rw [hlk] at h
      dsimp only at h ⊢
      cases hb : Nat.beq (m - q) 2 with
      | true => rfl
      | false =>
        rw [hb, if_neg (by { decide })] at h
        rw [if_neg (by { decide })]
        exact ih (m + 1) (m - q) ((cur, m) :: tm) f1 f2 hnd hsub h
    | none =>
      rw [hlk] at h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨ih (m + 1) 0 ((cur, m) :: tm) f1 f2 hnd hsub h.1, ?_⟩
      have h_f1 : allFreeNeTwo
          (fun p => refuteNoTwosFast fl (m + 1) (m - p) ((cur, m) :: tm) (removeFirst p f2))
          m f1 = true := allFreeNeTwo_subset _ m f1 f2 hsub h.2
      refine allFreeNeTwo_mono _ _ m f1 (fun p _hp _hne hr => ?_) h_f1
      have hnd' : (removeFirst p f1).Nodup := nodup_removeFirst p f1 hnd
      have hnot : p ∉ removeFirst p f1 := not_mem_removeFirst_of_nodup p f1 hnd
      refine ih (m + 1) (m - p) ((cur, m) :: tm) (removeFirst p f1) (removeFirst p f2)
        hnd' (fun y hy => ?_) hr
      have hy1 : y ∈ f1 := mem_of_mem_removeFirst p y f1 hy
      have hy_ne : y ≠ p := fun heq => hnot (heq ▸ hy)
      exact mem_removeFirst_of_ne p y f2 (hsub y hy1) hy_ne
}

/-!
## 3. Unified `VanEckTrie` Base-Oracle Zero-Cut Certificate Engine
-/

/-- Zero-branching deterministic `2`-hit loop when `free = []`, with `base` fallback. -/
def trieDetBase (d : ℕ) (base : VanEckTrie) : ℕ → ℕ → ℕ → VanEckTrie → Bool
  | 0, _, _, _ => false
  | fuel + 1, m, cur, t =>
    let hit := match trieGet d t cur with
      | some q => some q
      | none => trieGet d base cur
    match hit with
    | some q =>
      let nxt := m - q
      if Nat.beq nxt 2 then true
      else trieDetBase d base fuel (m + 1) nxt (trieSet d t cur m)
    | none =>
      trieDetBase d base fuel (m + 1) 0 (trieSet d t cur m)

/-- Unified `VanEckTrie` `2`-free DFS refutation checker (`Nat.rec` on `fuel`), switching to
`trieDetBase` once `free = []`. Covers Raw `z_0`, `W = 2` `z_0`, and `K`-Anchored `z_0`. -/
def trieRefuteBase (d : ℕ) (base : VanEckTrie) : ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, cur, t, free =>
    match free with
    | [] => trieDetBase d base (fuel + 1) m cur t
    | _ :: _ =>
      match trieGet d t cur with
      | some q =>
        let nxt := m - q
        if Nat.beq nxt 2 then true
        else trieRefuteBase d base fuel (m + 1) nxt (trieSet d t cur m) free
      | none =>
        let t' := trieSet d t cur m
        let fb := match trieGet d base cur with
          | none => 0
          | some p => m - p
        let okFb := if Nat.beq fb 2 then true else trieRefuteBase d base fuel (m + 1) fb t' free
        okFb &&
          allFreeNeTwo (fun p =>
            trieRefuteBase d base fuel (m + 1) (m - p) t' (removeFirst p free)) m free

/-- Unified abstraction invariant for `trieRefuteBase` at trie bit-depth `d`. -/
structure ValidTrieBaseState (f : ℕ → ℕ) (d K z_0 m cur : ℕ)
    (base t : VanEckTrie) (free : List ℕ) : Prop where
  hk_le : K ≤ z_0
  hm : z_0 < m
  hcur : f m = cur
  hcur_lt : cur < m
  hzero : ∃ qz, trieGet d t 0 = some qz
  ht_some : ∀ v < 2 ^ d, ∀ q, trieGet d t v = some q →
    q < m ∧ lastOccBeforeFn f m v = some q
  ht_none : ∀ v < 2 ^ d, trieGet d t v = none →
    ∀ j, z_0 ≤ j → j < m → f j ≠ v
  hbase : ∀ v < 2 ^ d, v ≠ 0 → trieGet d base v = lastOccBeforeFn f K v
  hfree : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → trieGet d t v = none → K ≤ p →
    lastOccBeforeFn f z_0 v = some p → p ∈ free

lemma lastOccBeforeFn_split_cut (f : ℕ → ℕ) (a b v : ℕ) (hab : a ≤ b)
    (hno : ∀ j, a ≤ j → j < b → f j ≠ v) :
    lastOccBeforeFn f b v = lastOccBeforeFn f a v := by {
  induction b with
  | zero =>
    have ha0 : a = 0 := by { omega }
    subst ha0
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hfk : f k ≠ v := hno k (by { omega }) (Nat.lt_succ_self k)
      simp only [lastOccBeforeFn, if_neg hfk]
      exact ih (by { omega }) (fun j hj1 hj2 => hno j hj1 (Nat.lt_succ_of_lt hj2))
}

lemma validTrieBaseState_step (f : ℕ → ℕ) (d K z_0 m cur nxt : ℕ)
    (base t : VanEckTrie) (free free' : List ℕ) (h_rec : IsVanEckFrom f z_0)
    (hm_lt : m < 2 ^ d) (hs : ValidTrieBaseState f d K z_0 m cur base t free)
    (hnxt : f (m + 1) = nxt)
    (hfree' : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → trieGet d (trieSet d t cur m) v = none → K ≤ p →
      lastOccBeforeFn f z_0 v = some p → p ∈ free') :
    ValidTrieBaseState f d K z_0 (m + 1) nxt base (trieSet d t cur m) free' := by {
  have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
  have h0_lt : 0 < 2 ^ d := Nat.pos_of_ne_zero (pow_ne_zero d (by { decide }))
  have hnxt_le : f (m + 1) ≤ m := isVanEckFrom_succ_le f z_0 m h_rec (Nat.le_of_lt hs.hm)
  refine ⟨hs.hk_le, Nat.lt_succ_of_lt hs.hm, hnxt, by { omega }, ?_, ?_, ?_, hs.hbase, hfree'⟩
  · rw [trieGet_trieSet d t cur m 0 hc_lt h0_lt]
    split_ifs
    · exact ⟨m, rfl⟩
    · exact hs.hzero
  · intro v hv_lt q hget
    rw [trieGet_trieSet d t cur m v hc_lt hv_lt] at hget
    split_ifs at hget with hvc
    · injection hget with hqm
      subst hqm
      have hfm : f m = v := hs.hcur.trans hvc.symm
      exact ⟨Nat.lt_succ_self m, by { simp [lastOccBeforeFn, hfm] }⟩
    · have hprev := hs.ht_some v hv_lt q hget
      have hfm : f m ≠ v := fun heq => hvc (heq.symm.trans hs.hcur)
      exact ⟨Nat.lt_succ_of_lt hprev.1, by { simp [lastOccBeforeFn, if_neg hfm, hprev.2] }⟩
  · intro v hv_lt hget j hj1 hj2
    rw [trieGet_trieSet d t cur m v hc_lt hv_lt] at hget
    split_ifs at hget with hvc
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hlt | rfl
    · exact hs.ht_none v hv_lt hget j hj1 hlt
    · exact fun heq => hvc (heq.symm.trans hs.hcur)
}

lemma lastOccBeforeFn_eq_of_lt_bound (f : ℕ → ℕ) (K z_0 v : ℕ) (hle : K ≤ z_0)
    (h_lt : ∀ p, lastOccBeforeFn f z_0 v = some p → p < K) :
    lastOccBeforeFn f z_0 v = lastOccBeforeFn f K v := by {
  refine lastOccBeforeFn_split_cut f K z_0 v hle (fun j hj1 hj2 hfj => ?_)
  cases ho : lastOccBeforeFn f z_0 v with
  | none =>
    exact ((lastOccBeforeFn_eq_none_iff f z_0 v).mp ho) j hj2 hfj
  | some p =>
    have hp_lt : p < K := h_lt p ho
    have hsp := lastOccBeforeFn_eq_some_spec f z_0 v p ho
    exact hsp.2.2 j (by { omega }) hj2 hfj
}

lemma trieBase_preserve_free (f : ℕ → ℕ) (d K z_0 m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (hc_lt : cur < 2 ^ d)
    (hfr : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → trieGet d t v = none → K ≤ p →
      lastOccBeforeFn f z_0 v = some p → p ∈ free) :
    ∀ v < 2 ^ d, ∀ p, v ≠ 0 → trieGet d (trieSet d t cur m) v = none → K ≤ p →
      lastOccBeforeFn f z_0 v = some p → p ∈ free := by {
  intro v hv p hpv hgv hkp hpz
  refine hfr v hv p hpv ?_ hkp hpz
  rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
  split_ifs at hgv
  exact hgv
}

lemma trieDetBase_none_branch (f : ℕ → ℕ) (d K z_0 fl m cur : ℕ) (base t : VanEckTrie)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d)
    (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' cur' t', m' + fl ≤ 2 ^ d → trieDetBase d base fl m' cur' t' = true →
      ValidTrieBaseState f d K z_0 m' cur' base t' [] → ∃ k, m' < k ∧ k ≤ m' + fl ∧ f k = 2)
    (hs : ValidTrieBaseState f d K z_0 m cur base t []) (hgt : trieGet d t cur = none)
    (h : (match trieGet d base cur with
      | some q => if Nat.beq (m - q) 2 then true else trieDetBase d base fl (m + 1) (m - q)
          (trieSet d t cur m)
      | none => trieDetBase d base fl (m + 1) 0 (trieSet d t cur m)) = true) :
    ∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ f k = 2 := by {
  have hcur_nz : cur ≠ 0 := fun hc0 => by {
    rcases hs.hzero with ⟨qz, hqz⟩
    rw [← hc0, hgt] at hqz
    nomatch hqz
  }
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
    (hs.ht_none cur hc_lt hgt)
  have hocc_k := lastOccBeforeFn_eq_of_lt_bound f K z_0 cur hs.hk_le (fun p hp => by {
    by_contra hge
    nomatch hs.hfree cur hc_lt p hcur_nz hgt (by { omega }) hp
  })
  rw [hs.hcur, hocc_m, hocc_k, ← hs.hbase cur hc_lt hcur_nz] at hr
  have hfr := trieBase_preserve_free f d K z_0 m cur t [] hc_lt hs.hfree
  cases hgb : trieGet d base cur with
  | some q =>
    rw [hgb] at h hr
    dsimp only at h
    change f (m + 1) = m - q at hr
    cases hb : Nat.beq (m - q) 2 with
    | true => exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hr.trans (Nat.beq_eq.mp hb)⟩
    | false =>
      rw [hb, if_neg (by { decide })] at h
      rcases ih (m + 1) (m - q) (trieSet d t cur m) (by { omega }) h
        (validTrieBaseState_step f d K z_0 m cur (m - q) base t [] [] h_rec hm_lt hs hr hfr) with
        ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
  | none =>
    rw [hgb] at h hr
    dsimp only at h
    change f (m + 1) = 0 at hr
    rcases ih (m + 1) 0 (trieSet d t cur m) (by { omega }) h
      (validTrieBaseState_step f d K z_0 m cur 0 base t [] [] h_rec hm_lt hs hr hfr) with
      ⟨k, hk1, hk2, hk⟩
    exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma trieDetBase_sound (f : ℕ → ℕ) (d K z_0 : ℕ) (base : VanEckTrie)
    (h_rec : IsVanEckFrom f z_0) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie),
      m + fuel ≤ 2 ^ d →
      trieDetBase d base fuel m cur t = true →
      ValidTrieBaseState f d K z_0 m cur base t [] →
      ∃ k, m < k ∧ k ≤ m + fuel ∧ f k = 2 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t _ h
    simp [trieDetBase] at h
  | succ fl ih =>
    intro m cur t h_bnd h hs
    have hm_lt : m < 2 ^ d := by { omega }
    have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
    simp only [trieDetBase] at h
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hgt] at h
      dsimp only at h
      have hr := h_rec m (Nat.le_of_lt hs.hm)
      rw [hs.hcur, (hs.ht_some cur hc_lt q hgt).2] at hr
      change f (m + 1) = m - q at hr
      cases hb : Nat.beq (m - q) 2 with
      | true => exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hr.trans (Nat.beq_eq.mp hb)⟩
      | false =>
        rw [hb, if_neg (by { decide })] at h
        have hs' := validTrieBaseState_step f d K z_0 m cur (m - q) base t [] [] h_rec hm_lt hs hr
          (fun v hv p hpv hgv hkp hpz => hs.hfree v hv p hpv
            (by {
              rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
              split_ifs at hgv
              exact hgv
            }) hkp hpz)
        rcases ih (m + 1) (m - q) (trieSet d t cur m) (by { omega }) h hs' with
          ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, by { omega }, hk⟩
    | none =>
      rw [hgt] at h
      dsimp only at h
      exact trieDetBase_none_branch f d K z_0 fl m cur base t h_rec hm_lt hc_lt h_bnd ih hs hgt h
}

lemma trieRefuteBase_fb_branch (f : ℕ → ℕ) (d K z_0 fl m cur : ℕ)
    (base t : VanEckTrie) (free : List ℕ) (h_rec : IsVanEckFrom f z_0)
    (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d) (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' cur' t' free', m' + fl ≤ 2 ^ d → trieRefuteBase d base fl m' cur' t' free' = true →
      ValidTrieBaseState f d K z_0 m' cur' base t' free' → ∃ k, m' < k ∧ k ≤ m' + fl ∧ f k = 2)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free)
    (h_occ_fb : lastOccBeforeFn f m cur = trieGet d base cur)
    (h_fb : (let fb := match trieGet d base cur with | none => 0 | some p => m - p
      if Nat.beq fb 2 then true
      else trieRefuteBase d base fl (m + 1) fb (trieSet d t cur m) free) = true) :
    ∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ f k = 2 := by {
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  rw [hs.hcur, h_occ_fb] at hr
  have hfr : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → trieGet d (trieSet d t cur m) v = none → K ≤ p →
      lastOccBeforeFn f z_0 v = some p → p ∈ free := fun v hv p hpv hgv hkp hpz =>
    hs.hfree v hv p hpv (by {
      rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
      split_ifs at hgv
      exact hgv
    }) hkp hpz
  dsimp only at h_fb
  cases hgb : trieGet d base cur with
  | none =>
    rw [hgb] at hr h_fb
    change f (m + 1) = 0 at hr
    dsimp only at h_fb
    rw [if_neg (by { decide })] at h_fb
    rcases ih (m + 1) 0 (trieSet d t cur m) free (by { omega }) h_fb
      (validTrieBaseState_step f d K z_0 m cur 0 base t free free h_rec hm_lt hs hr hfr) with
      ⟨k, hk1, hk2, hk⟩
    exact ⟨k, by { omega }, by { omega }, hk⟩
  | some p =>
    rw [hgb] at hr h_fb
    change f (m + 1) = m - p at hr
    dsimp only at h_fb
    cases hb : Nat.beq (m - p) 2 with
    | true => exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hr.trans (Nat.beq_eq.mp hb)⟩
    | false =>
      rw [hb, if_neg (by { decide })] at h_fb
      rcases ih (m + 1) (m - p) (trieSet d t cur m) free (by { omega }) h_fb
        (validTrieBaseState_step f d K z_0 m cur (m - p) base t free free h_rec hm_lt hs hr
          hfr) with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
}

lemma trieRefuteBase_none_branch (f : ℕ → ℕ) (d K z_0 fl m cur : ℕ)
    (base t : VanEckTrie) (free : List ℕ) (h_rec : IsVanEckFrom f z_0)
    (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d) (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' cur' t' free', m' + fl ≤ 2 ^ d → trieRefuteBase d base fl m' cur' t' free' = true →
      ValidTrieBaseState f d K z_0 m' cur' base t' free' → ∃ k, m' < k ∧ k ≤ m' + fl ∧ f k = 2)
    (hs : ValidTrieBaseState f d K z_0 m cur base t free) (hgt : trieGet d t cur = none)
    (h_fb : (let fb := match trieGet d base cur with | none => 0 | some p => m - p
      if Nat.beq fb 2 then true
      else trieRefuteBase d base fl (m + 1) fb (trieSet d t cur m) free) = true)
    (h_fr : allFreeNeTwo (fun p =>
      trieRefuteBase d base fl (m + 1) (m - p) (trieSet d t cur m) (removeFirst p free))
      m free = true) :
    ∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ f k = 2 := by {
  have hcur_nz : cur ≠ 0 := fun hc0 => by {
    rcases hs.hzero with ⟨qz, hqz⟩
    rw [← hc0, hgt] at hqz
    nomatch hqz
  }
  have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
    (hs.ht_none cur hc_lt hgt)
  by_cases hex : ∃ p, K ≤ p ∧ lastOccBeforeFn f z_0 cur = some p
  · rcases hex with ⟨p, hkp, ho⟩
    have hr := h_rec m (Nat.le_of_lt hs.hm)
    rw [hs.hcur, hocc_m, ho] at hr
    change f (m + 1) = m - p at hr
    have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 cur p ho
    by_cases heq2 : m - p = 2
    · exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hr.trans heq2⟩
    · have href' := allFreeNeTwo_spec _ m free h_fr p (hs.hfree cur hc_lt p hcur_nz hgt hkp ho)
        heq2
      rcases ih (m + 1) (m - p) (trieSet d t cur m) (removeFirst p free) (by { omega }) href'
        (validTrieBaseState_step f d K z_0 m cur (m - p) base t free (removeFirst p free)
          h_rec hm_lt hs hr (fun v hv p' hpv hgv hkp' hp' => by {
            rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
            split_ifs at hgv with hvc
            have hp'_sp := lastOccBeforeFn_eq_some_spec f z_0 v p' hp'
            have hne_p : p' ≠ p := fun heq => hvc (hp'_sp.2.1.symm.trans (heq ▸ hp_sp.2.1))
            exact mem_removeFirst_of_ne p p' free (hs.hfree v hv p' hpv hgv hkp' hp') hne_p
          })) with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, by { omega }, by { omega }, hk⟩
  · have hocc_k := lastOccBeforeFn_eq_of_lt_bound f K z_0 cur hs.hk_le (fun p hp => by {
      by_contra hge
      exact hex ⟨p, by { omega }, hp⟩
    })
    exact trieRefuteBase_fb_branch f d K z_0 fl m cur base t free h_rec hm_lt hc_lt h_bnd ih hs
      (hocc_m.trans (hocc_k.trans (hs.hbase cur hc_lt hcur_nz).symm)) h_fb
}

/-- Unified Soundness of `trieRefuteBase`: if `trieRefuteBase d base fuel m cur t free = true`
on a valid state with `m + fuel ≤ 2 ^ d`, then `f` emits `2` at some `m < k ≤ m + fuel`. -/
theorem trieRefuteBase_sound (f : ℕ → ℕ) (d K z_0 : ℕ) (base : VanEckTrie)
    (h_rec : IsVanEckFrom f z_0) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie) (free : List ℕ),
      m + fuel ≤ 2 ^ d →
      trieRefuteBase d base fuel m cur t free = true →
      ValidTrieBaseState f d K z_0 m cur base t free →
      ∃ k, m < k ∧ k ≤ m + fuel ∧ f k = 2 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t free _ h
    simp [trieRefuteBase] at h
  | succ fl ih =>
    intro m cur t free h_bnd h hs
    cases free with
    | nil =>
      exact trieDetBase_sound f d K z_0 base h_rec (fl + 1) m cur t h_bnd h hs
    | cons pf pfs =>
      have hm_lt : m < 2 ^ d := by { omega }
      have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
      simp only [trieRefuteBase] at h
      cases hgt : trieGet d t cur with
      | some q =>
        rw [hgt] at h
        dsimp only at h
        have hr := h_rec m (Nat.le_of_lt hs.hm)
        rw [hs.hcur, (hs.ht_some cur hc_lt q hgt).2] at hr
        change f (m + 1) = m - q at hr
        cases hb : Nat.beq (m - q) 2 with
        | true => exact ⟨m + 1, Nat.lt_succ_self m, by { omega }, hr.trans (Nat.beq_eq.mp hb)⟩
        | false =>
          rw [hb, if_neg (by { decide })] at h
          have hs' := validTrieBaseState_step f d K z_0 m cur (m - q) base t (pf :: pfs)
            (pf :: pfs) h_rec hm_lt hs hr (fun v hv p hpv hgv hkp hpz => hs.hfree v hv p hpv
              (by {
                rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
                split_ifs at hgv
                exact hgv
              }) hkp hpz)
          rcases ih (m + 1) (m - q) (trieSet d t cur m) (pf :: pfs) (by { omega }) h hs' with
            ⟨k, hk1, hk2, hk⟩
          exact ⟨k, by { omega }, by { omega }, hk⟩
      | none =>
        rw [hgt] at h
        simp only [Bool.and_eq_true] at h
        exact trieRefuteBase_none_branch f d K z_0 fl m cur base t (pf :: pfs) h_rec hm_lt hc_lt
          h_bnd ih hs hgt h.1 h.2
}


/-!
## 4. Pre-Cut Window `W = 2` & `K`-Prefix-Anchored Zero-Cut Certificates (`z_0 ≤ 31`)
-/

/-- Pre-Cut Window `W = 2` Zero-Cut Certificate Checker (`IsVanEckFrom f (z_0 - 2)`). -/
def trieRefuteW2Z0 (d z_0 fuel : ℕ) : Bool :=
  (List.range (z_0 - 2)).all (fun zPrev =>
    if Nat.ble 1 zPrev && !Nat.beq (z_0 - zPrev) 2 then
      (List.range (z_0 - 2)).all (fun pGen =>
        if Nat.ble 2 pGen && !Nat.beq pGen zPrev then
          let vBirth := (z_0 - 2) - pGen
          if Nat.beq vBirth 2 || Nat.beq vBirth 0 then true
          else
            let t0 := trieSet d (trieSet d .empty 0 z_0) vBirth (z_0 - 1)
            let free := (List.range (z_0 - 1)).filter (fun p =>
              Nat.ble 2 p && !Nat.beq p zPrev && !Nat.beq p pGen)
            trieRefuteBase d .empty fuel (z_0 + 1) (z_0 - zPrev) t0 free
        else true)
    else true)

lemma w2_free_mem_spec (f : ℕ → ℕ) (z_0 z_prev v p : ℕ)
    (hz0 : 3 ≤ z_0) (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hne2 : z_0 - z_prev ≠ 2)
    (hv0 : v ≠ 0) (hvvB : v ≠ f (z_0 - 1)) (hp2 : 2 ≤ p)
    (hp_occ : lastOccBeforeFn f z_0 v = some p) :
    let pG := z_0 - 2 - f (z_0 - 1)
    p ∈ (List.range (z_0 - 1)).filter (fun q =>
      Nat.ble 2 q && !Nat.beq q z_prev && !Nat.beq q pG) := by {
  intro pG
  have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hz0 hf0 hf1 hfz0 h_rec hocc0 hne2
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 v p hp_occ
  have hp_ne_z1 : p ≠ z_0 - 1 := fun heq => hvvB (hp_sp.2.1.symm.trans (heq ▸ rfl))
  have hp_ne_zp : Nat.beq p z_prev = false := by {
    cases hb : Nat.beq p z_prev with
    | false => rfl
    | true => exact False.elim (hv0 (hp_sp.2.1.symm.trans (Nat.beq_eq.mp hb ▸ hzp_sp.2.1)))
  }
  have hp_ne_pg : Nat.beq p pG = false := by {
    cases hb : Nat.beq p pG with
    | false => rfl
    | true =>
      have hpg : p = z_0 - 2 - f (z_0 - 1) := Nat.beq_eq.mp hb
      rw [hpg] at hp_occ
      exact False.elim (hpr.2.2.2.2.2 v hp_occ)
  }
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by { omega }), ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, hp_ne_zp, hp_ne_pg]
  exact ⟨⟨hp2, rfl⟩, rfl⟩
}

lemma w2_t0_some_spec (f : ℕ → ℕ) (d z_0 v q : ℕ) (hvB_lt : f (z_0 - 1) < 2 ^ d)
    (h0_lt : 0 < 2 ^ d) (hv : v < 2 ^ d) (hz0 : 3 ≤ z_0) (hfz0 : f z_0 = 0)
    (hpos : 0 < f (z_0 - 1)) (hoccV : lastOccBeforeFn f z_0 (f (z_0 - 1)) = some (z_0 - 1))
    (hget : trieGet d (trieSet d (trieSet d .empty 0 z_0) (f (z_0 - 1)) (z_0 - 1)) v = some q) :
    q < z_0 + 1 ∧ lastOccBeforeFn f (z_0 + 1) v = some q := by {
  rw [trieGet_trieSet d _ (f (z_0 - 1)) (z_0 - 1) v hvB_lt hv] at hget
  split_ifs at hget with hvvB
  · injection hget with hq
    subst hq
    subst hvvB
    have hz0_ne : f z_0 ≠ f (z_0 - 1) := by { omega }
    exact ⟨by { omega }, by { simp [lastOccBeforeFn, if_neg hz0_ne, hoccV] }⟩
  · rw [trieGet_trieSet d .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0
    · injection hget with hq
      subst hq
      subst hv0
      exact ⟨Nat.lt_succ_self z_0, by { simp [lastOccBeforeFn, hfz0] }⟩
    · rw [trieGet_empty] at hget
      nomatch hget
}

lemma validTrieBaseState_init_w2 (f : ℕ → ℕ) (d z_0 z_prev : ℕ)
    (hz0 : 3 ≤ z_0) (hz0_lt : z_0 < 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2))
    (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev) (hne2 : z_0 - z_prev ≠ 2)
    (hf1_z0 : f (z_0 + 1) = z_0 - z_prev) :
    let vB := f (z_0 - 1)
    let pG := z_0 - 2 - vB
    let t0 := trieSet d (trieSet d .empty 0 z_0) vB (z_0 - 1)
    let free := (List.range (z_0 - 1)).filter (fun p =>
      Nat.ble 2 p && !Nat.beq p z_prev && !Nat.beq p pG)
    ValidTrieBaseState f d 2 z_0 (z_0 + 1) (z_0 - z_prev) .empty t0 free := by {
  intro vB pG t0 free
  have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hz0 hf0 hfz0 h_rec
  have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hz0 hf0 hf1 hfz0 h_rec hocc0 hne2
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hvB_lt : vB < 2 ^ d := by { omega }
  have h0_lt : 0 < 2 ^ d := by { omega }
  refine ⟨by { omega }, Nat.lt_succ_self z_0, hf1_z0, by { omega }, ?_,
    fun v hv q hg => w2_t0_some_spec f d z_0 v q hvB_lt h0_lt hv hz0 hfz0 hbg.1 hpr.2.1 hg,
    ?_, ?_, ?_⟩
  · refine ⟨z_0, ?_⟩
    rw [trieGet_trieSet d _ vB (z_0 - 1) 0 hvB_lt h0_lt, if_neg (by { omega }),
      trieGet_trieSet d .empty 0 z_0 0 h0_lt h0_lt, if_pos rfl]
  · intro v hv hget j hj1 hj2
    rw [trieGet_trieSet d _ vB (z_0 - 1) v hvB_lt hv] at hget
    split_ifs at hget with hvvB
    rw [trieGet_trieSet d .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0
    have hj : j = z_0 := by { omega }
    rw [hj, hfz0]
    exact Ne.symm hv0
  · intro v _ hv0
    rw [trieGet_empty]
    simp only [lastOccBeforeFn, hf0, hf1, if_neg hv0.symm]
  · intro v hv p hv0 hget hp2 hp_occ
    rw [trieGet_trieSet d _ vB (z_0 - 1) v hvB_lt hv] at hget
    split_ifs at hget with hvvB
    exact w2_free_mem_spec f z_0 z_prev v p hz0 hf0 hf1 hfz0 h_rec hocc0 hne2 hv0 hvvB hp2 hp_occ
}

lemma nat_beq_false_of_ne (a b : ℕ) (hne : a ≠ b) : Nat.beq a b = false := by {
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hne (Nat.beq_eq.mp hb))
}

lemma trieRefuteW2Z0_extract (d z_0 fuel z_prev vB : ℕ)
    (h_cert : trieRefuteW2Z0 d z_0 fuel = true)
    (hzp1 : 1 ≤ z_prev) (hzp_le : z_prev ≤ z_0 - 3) (hne2 : z_0 - z_prev ≠ 2)
    (hvB_pos : 0 < vB) (hvB_ne2 : vB ≠ 2)
    (hpG2 : 2 ≤ z_0 - 2 - vB) (hpG_lt : z_0 - 2 - vB < z_0 - 2)
    (hpG_ne : z_0 - 2 - vB ≠ z_prev) :
    let pG := z_0 - 2 - vB
    let t0 := trieSet d (trieSet d .empty 0 z_0) vB (z_0 - 1)
    let free := (List.range (z_0 - 1)).filter (fun p =>
      Nat.ble 2 p && !Nat.beq p z_prev && !Nat.beq p pG)
    trieRefuteBase d .empty fuel (z_0 + 1) (z_0 - z_prev) t0 free = true := by {
  intro pG t0 free
  have hz1 := (List.all_eq_true.mp h_cert) z_prev (List.mem_range.mpr (by { omega }))
  have hc1 : (Nat.ble 1 z_prev && !Nat.beq (z_0 - z_prev) 2) = true := by {
    rw [Bool.and_eq_true, Nat.ble_eq, nat_beq_false_of_ne _ _ hne2]
    exact ⟨hzp1, rfl⟩
  }
  rw [hc1, if_pos rfl] at hz1
  have hz2 := (List.all_eq_true.mp hz1) pG (List.mem_range.mpr hpG_lt)
  have hc2 : (Nat.ble 2 pG && !Nat.beq pG z_prev) = true := by {
    rw [Bool.and_eq_true, Nat.ble_eq, nat_beq_false_of_ne _ _ hpG_ne]
    exact ⟨hpG2, rfl⟩
  }
  rw [hc2, if_pos rfl] at hz2
  have hv_eq : (z_0 - 2) - pG = vB := by { omega }
  dsimp only at hz2
  rw [hv_eq, nat_beq_false_of_ne vB 2 hvB_ne2, nat_beq_false_of_ne vB 0 (by { omega }),
    if_neg (by { decide })] at hz2
  exact hz2
}

/-- Soundness of `trieRefuteW2Z0` (with NO `2`-free assumption): any `f` with `f 0 = 0`,
`f 1 = 0`, `f z_0 = 0`, and `IsVanEckFrom f (z_0 - 2)` emits `2` in `(z_0 - 2, z_0 + 1 + fuel]`. -/
theorem trieRefuteW2Z0_sound (f : ℕ → ℕ) (d z_0 fuel : ℕ)
    (hz0 : 3 ≤ z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - 2)) (h_cert : trieRefuteW2Z0 d z_0 fuel = true) :
    ∃ k, z_0 - 2 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  by_cases hfb2 : f (z_0 - 1) = 2
  · exact ⟨z_0 - 1, by { omega }, by { omega }, hfb2⟩
  · cases hocc0 : lastOccBeforeFn f z_0 0 with
    | none =>
      exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
    | some z_prev =>
      have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
      have hzp_ge1 : 1 ≤ z_prev := by {
        by_contra hc
        exact hzp_sp.2.2 1 (by { omega }) (by { omega }) hf1
      }
      have hrec_z0 : IsVanEckFrom f z_0 := fun m hm => h_rec m (by { omega })
      have hf1_z0 := hrec_z0 z_0 le_rfl
      rw [hfz0, hocc0] at hf1_z0
      change f (z_0 + 1) = z_0 - z_prev at hf1_z0
      by_cases heq2 : z_0 - z_prev = 2
      · exact ⟨z_0 + 1, by { omega }, by { omega }, hf1_z0.trans heq2⟩
      · have hbg := isVanEckFrom_w2_birth_and_gen f z_0 hz0 hf0 hfz0 h_rec
        have hpr := isVanEckFrom_pre_cut_w2_pruning f z_0 z_prev hz0 hf0 hf1 hfz0 h_rec hocc0 heq2
        have hz2 := trieRefuteW2Z0_extract d z_0 fuel z_prev (f (z_0 - 1)) h_cert
          hzp_ge1 hpr.1 heq2 hbg.1 hfb2 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1
        have hs0 := validTrieBaseState_init_w2 f d z_0 z_prev hz0 (by { omega })
          hf0 hf1 hfz0 h_rec hocc0 heq2 hf1_z0
        rcases trieRefuteBase_sound f d 2 z_0 .empty hrec_z0 fuel (z_0 + 1) (z_0 - z_prev)
          _ _ hbnd hz2 hs0 with ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, hk2, hk⟩
}

/-- Pre-Cut Window `W = 2` Bridge to `InfiniteTwos`: refuting `trieRefuteW2Z0` for all `z_0 ≥ 5`
immediately implies `InfiniteTwos`. -/
theorem infinite_twos_of_w2_zero_cut_refuted
    (h_cut : ∀ z_0 ≥ 5, ∃ d fuel, z_0 + 1 + fuel ≤ 2 ^ d ∧ trieRefuteW2Z0 d z_0 fuel = true) :
    InfiniteTwos := by {
  intro N
  rcases infinite_zeros_vanEck (max (N + 2) 4) with ⟨z_0, hz0_gt, hz0_zero⟩
  rcases h_cut z_0 (by { omega }) with ⟨d, fuel, hbnd, h_cert⟩
  rcases trieRefuteW2Z0_sound vanEckNthTerm d z_0 fuel (by { omega }) hbnd rfl rfl hz0_zero
    (vanEckNthTerm_isVanEckFrom (z_0 - 2)) h_cert with ⟨k, hk_gt, _, hk2⟩
  exact ⟨k, by { omega }, hk2⟩
}

lemma trieRefuteW2Z0_three_cert : trieRefuteW2Z0 9 3 1 = true := by {
  decide +kernel
}

lemma trieRefuteW2Z0_four_cert : trieRefuteW2Z0 9 4 1 = true := by {
  decide +kernel
}

lemma trieRefuteW2Z0_five_cert : trieRefuteW2Z0 9 5 4 = true := by {
  decide +kernel
}

lemma trieRefuteW2Z0_six_cert : trieRefuteW2Z0 9 6 33 = true := by {
  decide +kernel
}

lemma trieRefuteW2Z0_seven_cert : trieRefuteW2Z0 9 7 377 = true := by {
  decide +kernel
}

/-- Uniform Kernel-Checked `W = 2` Zero-Cut Certificates (`3 ≤ z_0 ≤ 7`). -/
theorem no_twos_w2_zero_cut_refuted_le_seven (z_0 : ℕ) (hge : 3 ≤ z_0) (hle : z_0 ≤ 7) :
    ∃ fuel, z_0 + 1 + fuel ≤ 2 ^ 9 ∧ trieRefuteW2Z0 9 z_0 fuel = true := by {
  interval_cases z_0
  · exact ⟨1, by { decide }, trieRefuteW2Z0_three_cert⟩
  · exact ⟨1, by { decide }, trieRefuteW2Z0_four_cert⟩
  · exact ⟨4, by { decide }, trieRefuteW2Z0_five_cert⟩
  · exact ⟨33, by { decide }, trieRefuteW2Z0_six_cert⟩
  · exact ⟨377, by { decide }, trieRefuteW2Z0_seven_cert⟩
}

/-- Sharp Kernel-Checked `z_0 = 7` Universal `W = 2` Zero-Cut Obstruction (`7,133` steps vs
`2,204,352` raw): every `f` with `f 0 = 0`, `f 1 = 0`, `f 7 = 0`, and `IsVanEckFrom f 5`
emits `f k = 2` at some `5 < k ≤ 385`. -/
theorem z0_seven_w2_universal_no_twos_obstruction (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf7 : f 7 = 0) (h_rec : IsVanEckFrom f 5) :
    ∃ k, 5 < k ∧ k ≤ 385 ∧ f k = 2 := by {
  exact trieRefuteW2Z0_sound f 9 7 377 (by { omega }) (by { decide }) hf0 hf1 hf7 h_rec
    trieRefuteW2Z0_seven_cert
}

/-- Prefix-Anchored Universal Zero-Cut Certificate Checker (`f` agrees with `vanEckNthTerm` on
`[0, K]`, carries arbitrary wildcards on `(K, z_0)`, `f z_0 = 0`, `IsVanEckFrom f z_0`). -/
def trieRefuteAnchoredZ0 (d K z_0 fuel : ℕ) : Bool :=
  let base := (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1
  let okBase0 := match trieGet d base 0 with
    | none => false
    | some zp0 =>
      if Nat.beq (z_0 - zp0) 2 then true
      else
        let free0 := (List.range z_0).filter (fun p => Nat.ble (K + 1) p)
        trieRefuteBase d base fuel (z_0 + 1) (z_0 - zp0) (trieSet d .empty 0 z_0) free0
  okBase0 &&
    (List.range z_0).all (fun zPrev =>
      if Nat.ble (K + 1) zPrev && !Nat.beq (z_0 - zPrev) 2 then
        let free := (List.range z_0).filter (fun p =>
          Nat.ble (K + 1) p && !Nat.beq p zPrev)
        trieRefuteBase d base fuel (z_0 + 1) (z_0 - zPrev) (trieSet d .empty 0 z_0) free
      else true)

lemma lastOccBeforeFn_eq_lastOccBefore (f : ℕ → ℕ) (n v : ℕ)
    (heq : ∀ i < n, f i = vanEckNthTerm i) :
    lastOccBeforeFn f n v = lastOccBefore n v := by {
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [lastOccBeforeFn, lastOccBefore, heq k (Nat.lt_succ_self k)]
    rw [ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))]
}

lemma validTrieBaseState_init_anchored (f : ℕ → ℕ) (d K z_0 z_prev : ℕ) (free : List ℕ)
    (hK_lt : K < z_0) (hz0_lt : z_0 < 2 ^ d)
    (h_ag : ∀ i ≤ K, f i = vanEckNthTerm i) (hfz0 : f z_0 = 0)
    (hzp_lt : z_prev < z_0) (hzp0 : f z_prev = 0)
    (hf1_z0 : f (z_0 + 1) = z_0 - z_prev)
    (hfree_mem : ∀ p, K + 1 ≤ p → p < z_0 → p ≠ z_prev → p ∈ free) :
    let base := (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1
    ValidTrieBaseState f d (K + 1) z_0 (z_0 + 1) (z_0 - z_prev)
      base (trieSet d .empty 0 z_0) free := by {
  intro base
  have h0_lt : 0 < 2 ^ d := by { omega }
  have hv0 : ValidTwosState d (0, 0, .empty, 0) := ⟨rfl, fun v _ => trieGet_empty d v, rfl⟩
  have hrun := fastTwosRun_valid d (K + 1) (0, 0, .empty, 0) (by { omega }) hv0
  have hbase_eq := hrun.2.2.1
  rw [hrun.1, Nat.zero_add] at hbase_eq
  refine ⟨by { omega }, Nat.lt_succ_self z_0, hf1_z0, by { omega }, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨z_0, ?_⟩
    rw [trieGet_trieSet d .empty 0 z_0 0 h0_lt h0_lt, if_pos rfl]
  · intro v hv q hget
    rw [trieGet_trieSet d .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0_eq
    · injection hget with hq
      subst hq
      subst hv0_eq
      exact ⟨Nat.lt_succ_self z_0, by { simp [lastOccBeforeFn, hfz0] }⟩
    · rw [trieGet_empty] at hget
      nomatch hget
  · intro v hv hget j hj1 hj2
    rw [trieGet_trieSet d .empty 0 z_0 v h0_lt hv] at hget
    split_ifs at hget with hv0_eq
    have hj : j = z_0 := by { omega }
    rw [hj, hfz0]
    exact Ne.symm hv0_eq
  · intro v hv _hv0
    rw [hbase_eq v hv]
    exact (lastOccBeforeFn_eq_lastOccBefore f (K + 1) v (fun i hi => h_ag i (by { omega }))).symm
  · intro v _hv p hv0 _hget hkp hp_occ
    have hp_sp := lastOccBeforeFn_eq_some_spec f z_0 v p hp_occ
    have hp_ne : p ≠ z_prev := fun heq => hv0 (hp_sp.2.1.symm.trans (heq ▸ hzp0))
    exact hfree_mem p hkp hp_sp.1 hp_ne
}

lemma trieRefuteAnchoredZ0_pre_case (f : ℕ → ℕ) (d K z_0 fuel z_prev : ℕ)
    (hK_lt : K < z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (h_ag : ∀ i ≤ K, f i = vanEckNthTerm i) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f z_0) (hocc0 : lastOccBeforeFn f z_0 0 = some z_prev)
    (hzp_lt_K : z_prev < K + 1) (hf1_z0 : f (z_0 + 1) = z_0 - z_prev)
    (hne2 : z_0 - z_prev ≠ 2) (h_cert : trieRefuteAnchoredZ0 d K z_0 fuel = true) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
  have hv0 : ValidTwosState d (0, 0, .empty, 0) := ⟨rfl, fun v _ => trieGet_empty d v, rfl⟩
  have hrun := fastTwosRun_valid d (K + 1) (0, 0, .empty, 0) (by { omega }) hv0
  have hb0 := hrun.2.2.1 0 (by { omega })
  rw [hrun.1, Nat.zero_add] at hb0
  have hsplit := lastOccBeforeFn_split_cut f (K + 1) z_0 0 (by { omega })
    (fun j hj1 hj2 => hzp_sp.2.2 j (by { omega }) hj2)
  have hlob := lastOccBeforeFn_eq_lastOccBefore f (K + 1) 0 (fun i hi => h_ag i (by { omega }))
  have hb0_eq : trieGet d (fastTwosRun d (K + 1) (0, 0, .empty, 0)).2.2.1 0 = some z_prev :=
    hb0.trans (hlob.symm.trans (hsplit.symm.trans hocc0))
  have hc1 := (Bool.and_eq_true _ _).mp h_cert
  dsimp only [trieRefuteAnchoredZ0] at hc1
  have hok0 := hc1.1
  rw [hb0_eq] at hok0
  dsimp only at hok0
  have hb2 : Nat.beq (z_0 - z_prev) 2 = false := by {
    cases hb : Nat.beq (z_0 - z_prev) 2 with
    | false => rfl
    | true => exact False.elim (hne2 (Nat.beq_eq.mp hb))
  }
  rw [hb2, if_neg (by { decide })] at hok0
  let free0 := (List.range z_0).filter (fun p => Nat.ble (K + 1) p)
  have hs0 := validTrieBaseState_init_anchored f d K z_0 z_prev free0 hK_lt (by { omega })
    h_ag hfz0 hzp_sp.1 hzp_sp.2.1 hf1_z0 (fun p hp1 hp2 _ =>
      List.mem_filter.mpr ⟨List.mem_range.mpr hp2, Nat.ble_eq.mpr hp1⟩)
  rcases trieRefuteBase_sound f d (K + 1) z_0 _ h_rec fuel (z_0 + 1) (z_0 - z_prev)
    _ free0 hbnd hok0 hs0 with ⟨k, hk1, hk2, hk⟩
  exact ⟨k, by { omega }, hk2, hk⟩
}

/-- Soundness of `trieRefuteAnchoredZ0`: any `f` agreeing with `vanEckNthTerm` on `[0, K]`
(`1 ≤ K`), with arbitrary unbounded values on `(K, z_0)`, `f z_0 = 0`, and `IsVanEckFrom f z_0`,
emits `2` at some `z_0 < k ≤ z_0 + 1 + fuel`. -/
theorem trieRefuteAnchoredZ0_sound (f : ℕ → ℕ) (d K z_0 fuel : ℕ)
    (hK1 : 1 ≤ K) (hK_lt : K < z_0) (hbnd : z_0 + 1 + fuel ≤ 2 ^ d)
    (h_ag : ∀ i ≤ K, f i = vanEckNthTerm i) (hfz0 : f z_0 = 0)
    (h_rec : IsVanEckFrom f z_0) (h_cert : trieRefuteAnchoredZ0 d K z_0 fuel = true) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 1 + fuel ∧ f k = 2 := by {
  have hf1 : f 1 = 0 := h_ag 1 hK1
  cases hocc0 : lastOccBeforeFn f z_0 0 with
  | none =>
    exact False.elim (((lastOccBeforeFn_eq_none_iff f z_0 0).mp hocc0) 1 (by { omega }) hf1)
  | some z_prev =>
    have hzp_sp := lastOccBeforeFn_eq_some_spec f z_0 0 z_prev hocc0
    have hf1_z0 := h_rec z_0 le_rfl
    rw [hfz0, hocc0] at hf1_z0
    change f (z_0 + 1) = z_0 - z_prev at hf1_z0
    by_cases heq2 : z_0 - z_prev = 2
    · exact ⟨z_0 + 1, Nat.lt_succ_self z_0, by { omega }, hf1_z0.trans heq2⟩
    · by_cases hzp_K : K + 1 ≤ z_prev
      · have hc2 := ((Bool.and_eq_true _ _).mp h_cert).2
        have hall := (List.all_eq_true.mp hc2) z_prev (List.mem_range.mpr hzp_sp.1)
        have hb2 : Nat.beq (z_0 - z_prev) 2 = false := by {
          cases hb : Nat.beq (z_0 - z_prev) 2 with
          | false => rfl
          | true => exact False.elim (heq2 (Nat.beq_eq.mp hb))
        }
        have hcond : (Nat.ble (K + 1) z_prev && !Nat.beq (z_0 - z_prev) 2) = true := by {
          rw [Bool.and_eq_true, Nat.ble_eq, hb2]
          exact ⟨hzp_K, rfl⟩
        }
        rw [hcond, if_pos rfl] at hall
        let freeZp := (List.range z_0).filter (fun p => Nat.ble (K + 1) p && !Nat.beq p z_prev)
        have hs0 := validTrieBaseState_init_anchored f d K z_0 z_prev freeZp hK_lt (by { omega })
          h_ag hfz0 hzp_sp.1 hzp_sp.2.1 hf1_z0 (fun p hp1 hp2 hpne => by {
            have hbne : Nat.beq p z_prev = false := by {
              cases hb : Nat.beq p z_prev with
              | false => rfl
              | true => exact False.elim (hpne (Nat.beq_eq.mp hb))
            }
            refine List.mem_filter.mpr ⟨List.mem_range.mpr hp2, ?_⟩
            rw [Bool.and_eq_true, Nat.ble_eq, hbne]
            exact ⟨hp1, rfl⟩
          })
        rcases trieRefuteBase_sound f d (K + 1) z_0 _ h_rec fuel (z_0 + 1) (z_0 - z_prev)
          _ freeZp hbnd hall hs0 with ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by { omega }, hk2, hk⟩
      · exact trieRefuteAnchoredZ0_pre_case f d K z_0 fuel z_prev hK_lt hbnd h_ag hfz0 h_rec
          hocc0 (by { omega }) hf1_z0 heq2 h_cert
}

lemma anchored_k12_z13_cert : trieRefuteAnchoredZ0 9 12 13 60 = true := by {
  decide +kernel
}

lemma anchored_k12_z14_cert : trieRefuteAnchoredZ0 9 12 14 5 = true := by {
  decide +kernel
}

lemma anchored_k12_z15_cert : trieRefuteAnchoredZ0 9 12 15 61 = true := by {
  decide +kernel
}

lemma anchored_k12_z16_cert : trieRefuteAnchoredZ0 9 12 16 355 = true := by {
  decide +kernel
}

lemma anchored_k28_z29_cert : trieRefuteAnchoredZ0 9 28 29 34 = true := by {
  decide +kernel
}

lemma anchored_k28_z30_cert : trieRefuteAnchoredZ0 9 28 30 149 = true := by {
  decide +kernel
}

lemma anchored_k28_z31_cert : trieRefuteAnchoredZ0 9 28 31 346 = true := by {
  decide +kernel
}

/-- Kernel-Checked `K = 12` Prefix-Anchored Universal Zero-Cut Obstruction (`13 ≤ z_0 ≤ 16`):
every `f` agreeing with `vanEckNthTerm` on `[0, 12]`, with arbitrary unbounded values on
`(12, z_0)`, `f z_0 = 0`, and `IsVanEckFrom f z_0`, emits `2` at `z_0 < k ≤ z_0 + 356`. -/
theorem anchored_k12_universal_obstruction (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 13 ≤ z_0) (hle : z_0 ≤ 16) (h_ag : ∀ i ≤ 12, f i = vanEckNthTerm i)
    (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f z_0) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 356 ∧ f k = 2 := by {
  interval_cases z_0
  · rcases trieRefuteAnchoredZ0_sound f 9 12 13 60 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k12_z13_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · rcases trieRefuteAnchoredZ0_sound f 9 12 14 5 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k12_z14_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · rcases trieRefuteAnchoredZ0_sound f 9 12 15 61 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k12_z15_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · rcases trieRefuteAnchoredZ0_sound f 9 12 16 355 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k12_z16_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
}

/-- Kernel-Checked `K = 28` Prefix-Anchored Universal Zero-Cut Obstruction (`29 ≤ z_0 ≤ 31`):
pushes universal wildcard-suffix zero-cut refutations past `z_0 = 30` (`z_0 = 31`, sharp
`fuel = 346`), proving `f k = 2` for some `z_0 < k ≤ z_0 + 347`. -/
theorem anchored_k28_z29_to_z31_universal_obstruction (f : ℕ → ℕ) (z_0 : ℕ)
    (hge : 29 ≤ z_0) (hle : z_0 ≤ 31) (h_ag : ∀ i ≤ 28, f i = vanEckNthTerm i)
    (hfz0 : f z_0 = 0) (h_rec : IsVanEckFrom f z_0) :
    ∃ k, z_0 < k ∧ k ≤ z_0 + 347 ∧ f k = 2 := by {
  interval_cases z_0
  · rcases trieRefuteAnchoredZ0_sound f 9 28 29 34 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k28_z29_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · rcases trieRefuteAnchoredZ0_sound f 9 28 30 149 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k28_z30_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
  · rcases trieRefuteAnchoredZ0_sound f 9 28 31 346 (by { omega }) (by { omega }) (by { decide })
      h_ag hfz0 h_rec anchored_k28_z31_cert with ⟨k, hk1, hk2, hk⟩
    exact ⟨k, hk1, by { omega }, hk⟩
}


/-!
## 5. Symbolic Pre-Cut `M_0` Tail Refutations (`M_0 ≤ 3`, Symmetry-Broken `g M_0`)
-/

/-- Symbolic lazy-binding DFS refutation checker for `IsVanEckFrom g M_0` (`g 0 = 0`, `2`-free
from `1`, no `(1, 1)`), symmetry-breaking all fresh `g M_0 ∈ ℕ` into one `symOpen` slot. -/
def symTrieRefute (d M_0 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, m, prev, cur, t, free, symOpen, neqSym =>
    if Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1) then true
    else
      match trieGet d t cur with
      | some q =>
        symTrieRefute d M_0 fuel (m + 1) cur (m - q) (trieSet d t cur m) free symOpen neqSym
      | none =>
        let t' := trieSet d t cur m
        let okSym :=
          if symOpen && !(neqSym.any (Nat.beq cur)) && !Nat.beq cur 0 then
            symTrieRefute d M_0 fuel (m + 1) cur (m - M_0) t' free false neqSym
          else true
        let neq' := if symOpen then cur :: neqSym else neqSym
        let okZero := symTrieRefute d M_0 fuel (m + 1) cur 0 t' free symOpen neq'
        let okFree := allFreeNeTwo (fun p =>
          symTrieRefute d M_0 fuel (m + 1) cur (m - p) t' (removeFirst p free) symOpen neq') m free
        okSym && okZero && okFree

/-- Root `M_0`-tail refutation checker across Case A (`g M_0 = 0`) and Case B (`g M_0 > 0`). -/
def symRefuteM0 (d M_0 fuel : ℕ) : Bool :=
  let okCaseA := (List.range M_0).all (fun zPrev =>
    if Nat.beq (M_0 - zPrev) 2 then true
    else
      let free := (List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zPrev)
      symTrieRefute d M_0 fuel (M_0 + 1) 0 (M_0 - zPrev) (trieSet d .empty 0 M_0) free false [])
  let okCaseB := (List.range M_0).all (fun zLast =>
    let free := (List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zLast)
    let t0 := trieSet d .empty 0 zLast
    let okB1 := symTrieRefute d M_0 fuel (M_0 + 1) 0 0 t0 free true []
    let okB2 := allFreeNeTwo (fun p0 =>
      let initNeq := if Nat.beq p0 (M_0 - 1) then [1] else []
      symTrieRefute d M_0 fuel (M_0 + 1) 0 (M_0 - p0) t0 (removeFirst p0 free) true initNeq)
      M_0 free
    okB1 && okB2)
  okCaseA && okCaseB

/-- Abstraction invariant for symbolic `M_0`-tail refutation (`symTrieRefute`). -/
structure ValidSymTrieState (g : ℕ → ℕ) (d M_0 m prev cur : ℕ)
    (t : VanEckTrie) (free : List ℕ) (symOpen : Bool) (neqSym : List ℕ) : Prop where
  hm : M_0 < m
  hprev : prev = 1 → g (m - 1) = 1
  hcur : g m = cur
  hcur_lt : cur < m
  hzero : ∃ qz, trieGet d t 0 = some qz
  ht_some : ∀ v < 2 ^ d, ∀ q, trieGet d t v = some q →
    q < m ∧ lastOccBeforeFn g m v = some q
  ht_post : ∀ j, M_0 < j → j < m → g j < 2 ^ d ∧ ∃ q, trieGet d t (g j) = some q
  hsym_false : symOpen = false → g M_0 < 2 ^ d ∧ ∃ q, trieGet d t (g M_0) = some q
  hsym_true : symOpen = true → g M_0 ≠ 0 ∧ ∀ w ∈ neqSym, w ≠ g M_0
  hfree : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → v ≠ g M_0 → trieGet d t v = none →
    lastOccBeforeFn g M_0 v = some p → p ∈ free

lemma validSymTrieState_step (g : ℕ → ℕ) (d M_0 m prev cur nxt : ℕ)
    (t : VanEckTrie) (free free' : List ℕ) (symOpen symOpen' : Bool) (neqSym neqSym' : List ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_lt : m < 2 ^ d)
    (hs : ValidSymTrieState g d M_0 m prev cur t free symOpen neqSym)
    (hnxt : g (m + 1) = nxt)
    (hsf' : symOpen' = false → g M_0 < 2 ^ d ∧ ∃ q, trieGet d (trieSet d t cur m) (g M_0) = some q)
    (hst' : symOpen' = true → g M_0 ≠ 0 ∧ ∀ w ∈ neqSym', w ≠ g M_0)
    (hfr' : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → v ≠ g M_0 → trieGet d (trieSet d t cur m) v = none →
      lastOccBeforeFn g M_0 v = some p → p ∈ free') :
    ValidSymTrieState g d M_0 (m + 1) cur nxt (trieSet d t cur m) free' symOpen' neqSym' := by {
  have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
  have h0_lt : 0 < 2 ^ d := Nat.pos_of_ne_zero (pow_ne_zero d (by { decide }))
  have hnxt_le : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec (Nat.le_of_lt hs.hm)
  refine ⟨Nat.lt_succ_of_lt hs.hm, fun hc1 => hs.hcur.trans hc1, hnxt, by { omega },
    ?_, ?_, ?_, hsf', hst', hfr'⟩
  · rw [trieGet_trieSet d t cur m 0 hc_lt h0_lt]
    split_ifs
    · exact ⟨m, rfl⟩
    · exact hs.hzero
  · intro v hv q hget
    rw [trieGet_trieSet d t cur m v hc_lt hv] at hget
    split_ifs at hget with hvc
    · injection hget with hqm
      subst hqm
      have hgm : g m = v := hs.hcur.trans hvc.symm
      exact ⟨Nat.lt_succ_self m, by { simp [lastOccBeforeFn, hgm] }⟩
    · have hpr := hs.ht_some v hv q hget
      have hgm : g m ≠ v := fun heq => hvc (heq.symm.trans hs.hcur)
      exact ⟨Nat.lt_succ_of_lt hpr.1, by { simp [lastOccBeforeFn, if_neg hgm, hpr.2] }⟩
  · intro j hj1 hj2
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hlt | hjm
    · rcases hs.ht_post j hj1 hlt with ⟨hgj_lt, q, hq⟩
      refine ⟨hgj_lt, ?_⟩
      rw [trieGet_trieSet d t cur m (g j) hc_lt hgj_lt]
      split_ifs
      · exact ⟨m, rfl⟩
      · exact ⟨q, hq⟩
    · subst hjm
      refine ⟨hs.hcur ▸ hc_lt, j, ?_⟩
      rw [trieGet_trieSet d t cur j (g j) hc_lt (hs.hcur ▸ hc_lt), if_pos hs.hcur]
}

lemma symTrie_preserve_free (g : ℕ → ℕ) (d M_0 m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (hc_lt : cur < 2 ^ d)
    (hfr : ∀ v < 2 ^ d, ∀ p, v ≠ 0 → v ≠ g M_0 → trieGet d t v = none →
      lastOccBeforeFn g M_0 v = some p → p ∈ free) :
    ∀ v < 2 ^ d, ∀ p, v ≠ 0 → v ≠ g M_0 → trieGet d (trieSet d t cur m) v = none →
      lastOccBeforeFn g M_0 v = some p → p ∈ free := by {
  intro v hv p hpv hvm hgv hpM
  refine hfr v hv p hpv hvm ?_ hpM
  rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
  split_ifs at hgv
  exact hgv
}

lemma symTrie_preserve_sym_false (g : ℕ → ℕ) (d M_0 m cur : ℕ) (t : VanEckTrie) (symOpen : Bool)
    (hc_lt : cur < 2 ^ d)
    (hsf : symOpen = false → g M_0 < 2 ^ d ∧ ∃ q, trieGet d t (g M_0) = some q) :
    symOpen = false → g M_0 < 2 ^ d ∧ ∃ q, trieGet d (trieSet d t cur m) (g M_0) = some q := by {
  intro h
  rcases hsf h with ⟨hgm_lt, q, hq⟩
  refine ⟨hgm_lt, ?_⟩
  rw [trieGet_trieSet d t cur m (g M_0) hc_lt hgm_lt]
  split_ifs
  · exact ⟨m, rfl⟩
  · exact ⟨q, hq⟩
}

lemma symTrieRefute_sym_hit (g : ℕ → ℕ) (d M_0 fl m prev cur : ℕ)
    (t : VanEckTrie) (free : List ℕ) (symOpen : Bool) (neqSym : List ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d)
    (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' pr' c' t' fr' so' nq', m' + fl ≤ 2 ^ d →
      symTrieRefute d M_0 fl m' pr' c' t' fr' so' nq' = true →
      ValidSymTrieState g d M_0 m' pr' c' t' fr' so' nq' → False)
    (hs : ValidSymTrieState g d M_0 m prev cur t free symOpen neqSym)
    (hgt : trieGet d t cur = none) (hcur_nz : cur ≠ 0) (heq_sym : cur = g M_0)
    (hok : (if symOpen && !(neqSym.any (Nat.beq cur)) && !Nat.beq cur 0 then
      symTrieRefute d M_0 fl (m + 1) cur (m - M_0) (trieSet d t cur m) free false neqSym
      else true) = true) : False := by {
  have hso : symOpen = true := by {
    cases hsb : symOpen with
    | true => rfl
    | false =>
      rcases (hs.hsym_false hsb).2 with ⟨q, hq⟩
      rw [← heq_sym, hgt] at hq
      nomatch hq
  }
  have hany : neqSym.any (Nat.beq cur) = false := by {
    cases ha : neqSym.any (Nat.beq cur) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp ha with ⟨w, hw, hbw⟩
      exact False.elim ((hs.hsym_true hso).2 w hw ((Nat.beq_eq.mp hbw).symm.trans heq_sym))
  }
  rw [hso, hany, nat_beq_false_of_ne cur 0 hcur_nz] at hok
  change symTrieRefute d M_0 fl (m + 1) cur (m - M_0) (trieSet d t cur m) free false neqSym =
    true at hok
  have hocc : lastOccBeforeFn g m cur = some M_0 :=
    lastOccBeforeFn_eq_some_of_prev g m M_0 cur hs.hm heq_sym.symm (fun j hj1 hj2 hgj => by {
      rcases (hs.ht_post j hj1 hj2).2 with ⟨q, hq⟩
      rw [hgj, hgt] at hq
      nomatch hq
    })
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  rw [hs.hcur, hocc] at hr
  change g (m + 1) = m - M_0 at hr
  exact ih (m + 1) cur (m - M_0) (trieSet d t cur m) free false neqSym (by { omega }) hok
    (validSymTrieState_step g d M_0 m prev cur (m - M_0) t free free symOpen false neqSym neqSym
      h_rec hm_lt hs hr
      (fun _ => ⟨heq_sym ▸ hc_lt, m, by {
        rw [trieGet_trieSet d t cur m (g M_0) hc_lt (heq_sym ▸ hc_lt), if_pos heq_sym.symm]
      }⟩)
      (fun h => Bool.noConfusion h) (symTrie_preserve_free g d M_0 m cur t free hc_lt hs.hfree))
}

lemma sym_miss_remove_free (g : ℕ → ℕ) (d M_0 m cur p : ℕ) (t : VanEckTrie) (free : List ℕ)
    (hc_lt : cur < 2 ^ d) (ho : lastOccBeforeFn g M_0 cur = some p)
    (hfr : ∀ v < 2 ^ d, ∀ p', v ≠ 0 → v ≠ g M_0 → trieGet d t v = none →
      lastOccBeforeFn g M_0 v = some p' → p' ∈ free) :
    ∀ v < 2 ^ d, ∀ p', v ≠ 0 → v ≠ g M_0 → trieGet d (trieSet d t cur m) v = none →
      lastOccBeforeFn g M_0 v = some p' → p' ∈ removeFirst p free := by {
  intro v hv p' hpv hvm hgv hp'
  rw [trieGet_trieSet d t cur m v hc_lt hv] at hgv
  split_ifs at hgv with hvc
  have hp_sp := lastOccBeforeFn_eq_some_spec g M_0 cur p ho
  have hp'_sp := lastOccBeforeFn_eq_some_spec g M_0 v p' hp'
  have hne_p : p' ≠ p := fun heq => hvc (hp'_sp.2.1.symm.trans (heq ▸ hp_sp.2.1))
  exact mem_removeFirst_of_ne p p' free (hfr v hv p' hpv hvm hgv hp') hne_p
}

lemma sym_miss_neq_list (g : ℕ → ℕ) (M_0 cur : ℕ) (symOpen : Bool) (neqSym : List ℕ)
    (hne_sym : cur ≠ g M_0) (hst : symOpen = true → g M_0 ≠ 0 ∧ ∀ w ∈ neqSym, w ≠ g M_0) :
    symOpen = true → g M_0 ≠ 0 ∧
      ∀ w ∈ (if symOpen then cur :: neqSym else neqSym), w ≠ g M_0 := by {
  intro hs_true
  rw [hs_true, if_pos rfl]
  refine ⟨(hst hs_true).1, fun w hw => ?_⟩
  rcases List.mem_cons.mp hw with rfl | htl
  · exact hne_sym
  · exact (hst hs_true).2 w htl
}

lemma symTrieRefute_sym_miss (g : ℕ → ℕ) (d M_0 fl m prev cur : ℕ)
    (t : VanEckTrie) (free : List ℕ) (symOpen : Bool) (neqSym : List ℕ)
    (hno2 : ∀ j ≥ 1, g j ≠ 2) (h_rec : IsVanEckFrom g M_0)
    (hm_lt : m < 2 ^ d) (hc_lt : cur < 2 ^ d) (h_bnd : m + (fl + 1) ≤ 2 ^ d)
    (ih : ∀ m' pr' c' t' fr' so' nq', m' + fl ≤ 2 ^ d →
      symTrieRefute d M_0 fl m' pr' c' t' fr' so' nq' = true →
      ValidSymTrieState g d M_0 m' pr' c' t' fr' so' nq' → False)
    (hs : ValidSymTrieState g d M_0 m prev cur t free symOpen neqSym)
    (hgt : trieGet d t cur = none) (hcur_nz : cur ≠ 0) (hne_sym : cur ≠ g M_0)
    (hok0 : symTrieRefute d M_0 fl (m + 1) cur 0 (trieSet d t cur m) free symOpen
      (if symOpen then cur :: neqSym else neqSym) = true)
    (hokF : allFreeNeTwo (fun p => symTrieRefute d M_0 fl (m + 1) cur (m - p) (trieSet d t cur m)
      (removeFirst p free) symOpen (if symOpen then cur :: neqSym else neqSym)) m free = true) :
    False := by {
  have hocc_m : lastOccBeforeFn g m cur = lastOccBeforeFn g M_0 cur :=
    lastOccBeforeFn_split_cut g M_0 m cur (Nat.le_of_lt hs.hm) (fun j hj1 hj2 hgj => by {
      rcases lt_or_eq_of_le hj1 with hgt_M | rfl
      · rcases (hs.ht_post j hgt_M hj2).2 with ⟨q, hq⟩
        rw [hgj, hgt] at hq
        nomatch hq
      · exact hne_sym hgj.symm
    })
  have hsf' := symTrie_preserve_sym_false g d M_0 m cur t symOpen hc_lt hs.hsym_false
  have hst' := sym_miss_neq_list g M_0 cur symOpen neqSym hne_sym hs.hsym_true
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  rw [hs.hcur, hocc_m] at hr
  cases ho : lastOccBeforeFn g M_0 cur with
  | none =>
    rw [ho] at hr
    change g (m + 1) = 0 at hr
    exact ih (m + 1) cur 0 (trieSet d t cur m) free symOpen _ (by { omega }) hok0
      (validSymTrieState_step g d M_0 m prev cur 0 t free free symOpen symOpen neqSym _
        h_rec hm_lt hs hr hsf' hst' (symTrie_preserve_free g d M_0 m cur t free hc_lt hs.hfree))
  | some p =>
    rw [ho] at hr
    change g (m + 1) = m - p at hr
    have hne2 : m - p ≠ 2 := fun heq2 => hno2 (m + 1) (by { omega }) (hr.trans heq2)
    have href' := allFreeNeTwo_spec _ m free hokF p (hs.hfree cur hc_lt p hcur_nz hne_sym hgt ho)
      hne2
    exact ih (m + 1) cur (m - p) (trieSet d t cur m) (removeFirst p free) symOpen _
      (by { omega }) href' (validSymTrieState_step g d M_0 m prev cur (m - p) t free
        (removeFirst p free) symOpen symOpen neqSym _ h_rec hm_lt hs hr hsf' hst'
        (sym_miss_remove_free g d M_0 m cur p t free hc_lt ho hs.hfree))
}

lemma sym_not_bad_check (g : ℕ → ℕ) (M_0 m prev cur : ℕ)
    (hno2 : ∀ j ≥ 1, g j ≠ 2) (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hm : M_0 < m) (hprev : prev = 1 → g (m - 1) = 1) (hcur : g m = cur) :
    (Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1)) = false := by {
  cases hb : Nat.beq cur 2 || (Nat.beq prev 1 && Nat.beq cur 1) with
  | false => rfl
  | true =>
    rcases Bool.or_eq_true_iff.mp hb with hc2 | h11
    · exact False.elim (hno2 m (by { omega }) (hcur.trans (Nat.beq_eq.mp hc2)))
    · have hp1 := hprev (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp h11).1)
      have hc1 := hcur.trans (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp h11).2)
      have hidx : m - 1 + 1 = m := by { omega }
      exact False.elim (hno11 (m - 1) ⟨hp1, hidx.symm ▸ hc1⟩)
}

lemma symTrieRefute_sound (g : ℕ → ℕ) (d M_0 : ℕ)
    (hno2 : ∀ j ≥ 1, g j ≠ 2) (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1))
    (h_rec : IsVanEckFrom g M_0) :
    ∀ (fuel m prev cur : ℕ) (t : VanEckTrie) (free : List ℕ) (symOpen : Bool) (neqSym : List ℕ),
      m + fuel ≤ 2 ^ d →
      symTrieRefute d M_0 fuel m prev cur t free symOpen neqSym = true →
      ValidSymTrieState g d M_0 m prev cur t free symOpen neqSym → False := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m prev cur t free symOpen neqSym _ h
    simp [symTrieRefute] at h
  | succ fl ih =>
    intro m prev cur t free symOpen neqSym h_bnd h hs
    have hm_lt : m < 2 ^ d := by { omega }
    have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
    simp only [symTrieRefute] at h
    rw [sym_not_bad_check g M_0 m prev cur hno2 hno11 hs.hm hs.hprev hs.hcur,
      if_neg (by { decide })] at h
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hgt] at h
      have hr := h_rec m (Nat.le_of_lt hs.hm)
      rw [hs.hcur, (hs.ht_some cur hc_lt q hgt).2] at hr
      change g (m + 1) = m - q at hr
      exact ih (m + 1) cur (m - q) (trieSet d t cur m) free symOpen neqSym (by { omega }) h
        (validSymTrieState_step g d M_0 m prev cur (m - q) t free free symOpen symOpen neqSym
          neqSym h_rec hm_lt hs hr (symTrie_preserve_sym_false g d M_0 m cur t symOpen hc_lt
            hs.hsym_false) hs.hsym_true (symTrie_preserve_free g d M_0 m cur t free hc_lt
            hs.hfree))
    | none =>
      rw [hgt] at h
      dsimp only at h
      have h12 := (Bool.and_eq_true _ _).mp h
      have h11 := (Bool.and_eq_true _ _).mp h12.1
      have hcur_nz : cur ≠ 0 := fun hc0 => by {
        rcases hs.hzero with ⟨qz, hqz⟩
        rw [← hc0, hgt] at hqz
        nomatch hqz
      }
      by_cases heq_sym : cur = g M_0
      · exact symTrieRefute_sym_hit g d M_0 fl m prev cur t free symOpen neqSym h_rec hm_lt hc_lt
          h_bnd ih hs hgt hcur_nz heq_sym h11.1
      · exact symTrieRefute_sym_miss g d M_0 fl m prev cur t free symOpen neqSym hno2 h_rec hm_lt
          hc_lt h_bnd ih hs hgt hcur_nz heq_sym h11.2 h12.2
}

lemma sym_free_mem_init (g : ℕ → ℕ) (M_0 z0 v p : ℕ) (hg0 : g 0 = 0) (hz0 : g z0 = 0)
    (hv0 : v ≠ 0) (hp_occ : lastOccBeforeFn g M_0 v = some p) :
    p ∈ (List.range M_0).filter (fun q => Nat.ble 1 q && !Nat.beq q z0) := by {
  have hp_sp := lastOccBeforeFn_eq_some_spec g M_0 v p hp_occ
  have hp1 : 1 ≤ p := by {
    by_contra hc
    have hp0 : p = 0 := by { omega }
    exact hv0 (hp_sp.2.1.symm.trans (hp0 ▸ hg0))
  }
  have hbne : Nat.beq p z0 = false := by {
    cases hb : Nat.beq p z0 with
    | false => rfl
    | true => exact False.elim (hv0 (hp_sp.2.1.symm.trans (Nat.beq_eq.mp hb ▸ hz0)))
  }
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hp_sp.1, ?_⟩
  rw [Bool.and_eq_true, Nat.ble_eq, hbne]
  exact ⟨hp1, rfl⟩
}

lemma symRefuteM0_caseA (g : ℕ → ℕ) (d M_0 fuel z_prev : ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g M_0)
    (hbnd : M_0 + 1 + fuel ≤ 2 ^ d) (hgM0 : g M_0 = 0)
    (hocc0 : lastOccBeforeFn g M_0 0 = some z_prev)
    (hokA : (List.range M_0).all (fun zp =>
      if Nat.beq (M_0 - zp) 2 then true
      else symTrieRefute d M_0 fuel (M_0 + 1) 0 (M_0 - zp) (trieSet d .empty 0 M_0)
        ((List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zp)) false []) = true) :
    False := by {
  have hzp_sp := lastOccBeforeFn_eq_some_spec g M_0 0 z_prev hocc0
  have hr0 := h_rec M_0 le_rfl
  rw [hgM0, hocc0] at hr0
  change g (M_0 + 1) = M_0 - z_prev at hr0
  have hne2 : M_0 - z_prev ≠ 2 := fun heq2 => hno2 (M_0 + 1) (by { omega }) (hr0.trans heq2)
  have hall := (List.all_eq_true.mp hokA) z_prev (List.mem_range.mpr hzp_sp.1)
  have hb2 : Nat.beq (M_0 - z_prev) 2 = false := by {
    cases hb : Nat.beq (M_0 - z_prev) 2 with
    | false => rfl
    | true => exact False.elim (hne2 (Nat.beq_eq.mp hb))
  }
  rw [hb2, if_neg (by { decide })] at hall
  have h0_lt : 0 < 2 ^ d := by { omega }
  have hs0 : ValidSymTrieState g d M_0 (M_0 + 1) 0 (M_0 - z_prev) (trieSet d .empty 0 M_0)
      ((List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p z_prev)) false [] := by {
    refine ⟨Nat.lt_succ_self M_0, fun h => by { nomatch h }, hr0, by { omega },
      ⟨M_0, by { rw [trieGet_trieSet d .empty 0 M_0 0 h0_lt h0_lt, if_pos rfl] }⟩, ?_,
      fun j hj1 hj2 => by { omega },
      fun _ => ⟨hgM0 ▸ h0_lt, M_0, by {
        rw [hgM0, trieGet_trieSet d .empty 0 M_0 0 h0_lt h0_lt, if_pos rfl]
      }⟩,
      fun h => Bool.noConfusion h,
      fun v _ p hv0 _ _ hp_occ => sym_free_mem_init g M_0 z_prev v p hg0 hzp_sp.2.1 hv0 hp_occ⟩
    intro v hv q hget
    rw [trieGet_trieSet d .empty 0 M_0 v h0_lt hv] at hget
    split_ifs at hget with hv0
    · injection hget with hq
      subst hq
      subst hv0
      exact ⟨Nat.lt_succ_self M_0, by { simp [lastOccBeforeFn, hgM0] }⟩
    · rw [trieGet_empty] at hget
      nomatch hget
  }
  exact symTrieRefute_sound g d M_0 hno2 hno11 h_rec fuel (M_0 + 1) 0 (M_0 - z_prev) _ _ false []
    hbnd hall hs0
}

lemma sym_init_t0_some (g : ℕ → ℕ) (d M_0 z0 v q : ℕ) (hz0_lt : z0 < M_0) (h0_lt : 0 < 2 ^ d)
    (hv_lt : v < 2 ^ d) (hocc0 : lastOccBeforeFn g M_0 0 = some z0) (hgM0_nz : g M_0 ≠ 0)
    (hget : trieGet d (trieSet d .empty 0 z0) v = some q) :
    q < M_0 + 1 ∧ lastOccBeforeFn g (M_0 + 1) v = some q := by {
  rw [trieGet_trieSet d .empty 0 z0 v h0_lt hv_lt] at hget
  split_ifs at hget with hv0
  · injection hget with hq
    subst hq
    subst hv0
    exact ⟨by { omega }, by { simp [lastOccBeforeFn, if_neg hgM0_nz, hocc0] }⟩
  · rw [trieGet_empty] at hget
    nomatch hget
}

lemma symRefuteM0_caseB_some (g : ℕ → ℕ) (d M_0 fuel zLast p0 : ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g M_0)
    (hbnd : M_0 + 1 + fuel ≤ 2 ^ d) (hgM0_nz : g M_0 ≠ 0)
    (hocc0 : lastOccBeforeFn g M_0 0 = some zLast)
    (ho : lastOccBeforeFn g M_0 (g M_0) = some p0)
    (hr0 : g (M_0 + 1) = M_0 - p0)
    (hok2 : allFreeNeTwo (fun p =>
      let free := (List.range M_0).filter (fun q => Nat.ble 1 q && !Nat.beq q zLast)
      let initNeq := if Nat.beq p (M_0 - 1) then [1] else []
      symTrieRefute d M_0 fuel (M_0 + 1) 0 (M_0 - p) (trieSet d .empty 0 zLast)
        (removeFirst p free) true initNeq) M_0
        ((List.range M_0).filter (fun q => Nat.ble 1 q && !Nat.beq q zLast)) = true) :
    False := by {
  have hzl_sp := lastOccBeforeFn_eq_some_spec g M_0 0 zLast hocc0
  have hp0_sp := lastOccBeforeFn_eq_some_spec g M_0 (g M_0) p0 ho
  have h0_lt : 0 < 2 ^ d := by { omega }
  let free0 := (List.range M_0).filter (fun q => Nat.ble 1 q && !Nat.beq q zLast)
  have hne2 : M_0 - p0 ≠ 2 := fun heq => hno2 (M_0 + 1) (by { omega }) (hr0.trans heq)
  have href2 := allFreeNeTwo_spec _ M_0 free0 hok2 p0
    (sym_free_mem_init g M_0 zLast (g M_0) p0 hg0 hzl_sp.2.1 hgM0_nz ho) hne2
  let initNeq := if Nat.beq p0 (M_0 - 1) then [1] else []
  have hs2 : ValidSymTrieState g d M_0 (M_0 + 1) 0 (M_0 - p0) (trieSet d .empty 0 zLast)
      (removeFirst p0 free0) true initNeq :=
    ⟨Nat.lt_succ_self M_0, fun h => by { nomatch h }, hr0, by { omega },
      ⟨zLast, by { rw [trieGet_trieSet d .empty 0 zLast 0 h0_lt h0_lt, if_pos rfl] }⟩,
      fun v hv q hg => sym_init_t0_some g d M_0 zLast v q hzl_sp.1 h0_lt hv hocc0 hgM0_nz hg,
      fun _ hj1 hj2 => by { omega }, fun h => Bool.noConfusion h,
      fun _ => ⟨hgM0_nz, fun w hw => by {
        dsimp only [initNeq] at hw
        split_ifs at hw with hbp
        · rcases List.mem_singleton.mp hw with rfl
          have hp_eq : p0 = M_0 - 1 := Nat.beq_eq.mp hbp
          have hidx : p0 + 1 = M_0 := by { omega }
          exact fun h1 => hno11 p0 ⟨hp0_sp.2.1.trans h1.symm, hidx ▸ h1.symm⟩
        · nomatch hw
      }⟩,
      fun v _ p hv0 hvm _ hp => by {
        have hp_sp := lastOccBeforeFn_eq_some_spec g M_0 v p hp
        have hnep : p ≠ p0 := fun heq => hvm (hp_sp.2.1.symm.trans (heq ▸ hp0_sp.2.1))
        exact mem_removeFirst_of_ne p0 p free0
          (sym_free_mem_init g M_0 zLast v p hg0 hzl_sp.2.1 hv0 hp) hnep
      }⟩
  exact symTrieRefute_sound g d M_0 hno2 hno11 h_rec fuel (M_0 + 1) 0 (M_0 - p0) _ _ true initNeq
    hbnd href2 hs2
}

lemma symRefuteM0_caseB (g : ℕ → ℕ) (d M_0 fuel zLast : ℕ)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g M_0)
    (hbnd : M_0 + 1 + fuel ≤ 2 ^ d) (hgM0_nz : g M_0 ≠ 0)
    (hocc0 : lastOccBeforeFn g M_0 0 = some zLast)
    (hokB : (List.range M_0).all (fun zL =>
      let free := (List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zL)
      let t0 := trieSet d .empty 0 zL
      symTrieRefute d M_0 fuel (M_0 + 1) 0 0 t0 free true [] &&
        allFreeNeTwo (fun p0 =>
          let initNeq := if Nat.beq p0 (M_0 - 1) then [1] else []
          symTrieRefute d M_0 fuel (M_0 + 1) 0 (M_0 - p0) t0 (removeFirst p0 free) true initNeq)
          M_0 free) = true) : False := by {
  have hzl_sp := lastOccBeforeFn_eq_some_spec g M_0 0 zLast hocc0
  have h0_lt : 0 < 2 ^ d := by { omega }
  have hpair := Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hokB) zLast
    (List.mem_range.mpr hzl_sp.1))
  have hr0 := h_rec M_0 le_rfl
  let free0 := (List.range M_0).filter (fun p => Nat.ble 1 p && !Nat.beq p zLast)
  cases ho : lastOccBeforeFn g M_0 (g M_0) with
  | none =>
    rw [ho] at hr0
    change g (M_0 + 1) = 0 at hr0
    have hs1 : ValidSymTrieState g d M_0 (M_0 + 1) 0 0 (trieSet d .empty 0 zLast) free0 true [] :=
      ⟨Nat.lt_succ_self M_0, fun h => by { nomatch h }, hr0, by { omega },
        ⟨zLast, by { rw [trieGet_trieSet d .empty 0 zLast 0 h0_lt h0_lt, if_pos rfl] }⟩,
        fun v hv q hg => sym_init_t0_some g d M_0 zLast v q hzl_sp.1 h0_lt hv hocc0 hgM0_nz hg,
        fun _ hj1 hj2 => by { omega }, fun h => Bool.noConfusion h,
        fun _ => ⟨hgM0_nz, fun _ hw => by { nomatch hw }⟩,
        fun v _ p hv0 _ _ hp => sym_free_mem_init g M_0 zLast v p hg0 hzl_sp.2.1 hv0 hp⟩
    exact symTrieRefute_sound g d M_0 hno2 hno11 h_rec fuel (M_0 + 1) 0 0 _ free0 true []
      hbnd hpair.1 hs1
  | some p0 =>
    rw [ho] at hr0
    change g (M_0 + 1) = M_0 - p0 at hr0
    exact symRefuteM0_caseB_some g d M_0 fuel zLast p0 hg0 hno2 hno11 h_rec hbnd hgM0_nz
      hocc0 ho hr0 hpair.2
}

/-- Soundness of `symRefuteM0`: for `1 ≤ M_0`, if `symRefuteM0 d M_0 fuel = true` with
`M_0 + 1 + fuel ≤ 2 ^ d`, no `2`-free, `(1, 1)`-free `g` (`g 0 = 0`) obeys `IsVanEckFrom g M_0`. -/
theorem symRefuteM0_sound (g : ℕ → ℕ) (d M_0 fuel : ℕ)
    (hM1 : 1 ≤ M_0) (hbnd : M_0 + 1 + fuel ≤ 2 ^ d)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g M_0)
    (h_cert : symRefuteM0 d M_0 fuel = true) : False := by {
  have hc := (Bool.and_eq_true _ _).mp h_cert
  cases hocc0 : lastOccBeforeFn g M_0 0 with
  | none =>
    exact ((lastOccBeforeFn_eq_none_iff g M_0 0).mp hocc0) 0 hM1 hg0
  | some z0 =>
    by_cases hgM0 : g M_0 = 0
    · exact symRefuteM0_caseA g d M_0 fuel z0 hg0 hno2 hno11 h_rec hbnd hgM0 hocc0 hc.1
    · exact symRefuteM0_caseB g d M_0 fuel z0 hg0 hno2 hno11 h_rec hbnd hgM0 hocc0 hc.2
}

lemma no_post_cut_tail_m0_zero (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hno2 : ∀ j ≥ 1, g j ≠ 2) (h_rec : IsVanEckFrom g 0) : False := by {
  have hg1 : g 1 = 0 := by {
    have hr := h_rec 0 le_rfl
    rw [hg0] at hr
    exact hr
  }
  have hg2 : g 2 = 1 := by {
    have hr := h_rec 1 (Nat.zero_le 1)
    simp only [lastOccBeforeFn, hg1, hg0, ↓reduceIte] at hr
    exact hr
  }
  have hg3 : g 3 = 0 := by {
    have hr := h_rec 2 (Nat.zero_le 2)
    simp only [lastOccBeforeFn, hg2, hg1, hg0] at hr
    exact hr
  }
  have hg4 : g 4 = 2 := by {
    have hr := h_rec 3 (Nat.zero_le 3)
    simp only [lastOccBeforeFn, hg3, hg2, hg1, ↓reduceIte] at hr
    exact hr
  }
  exact hno2 4 (by { omega }) hg4
}

lemma symRefuteM0_one_cert : symRefuteM0 8 1 3 = true := by {
  decide +kernel
}

lemma symRefuteM0_two_cert : symRefuteM0 8 2 12 = true := by {
  decide +kernel
}

lemma symRefuteM0_three_cert : symRefuteM0 8 3 150 = true := by {
  decide +kernel
}

/-- Complete Elimination of Post-Cut `2`-Free `(1, 1)`-Free Tails for All `M_0 ≤ 3`:
across all infinitely many `g(1..M_0) ∈ (ℕ \ {2})^{M_0}`, every `IsVanEckFrom g M_0` sequence
with `g 0 = 0` emits either `2` or `(1, 1)` at or before index `154`. -/
theorem no_post_cut_two_free_tail_le_three (g : ℕ → ℕ) (M_0 : ℕ) (hle : M_0 ≤ 3)
    (hg0 : g 0 = 0) (hno2 : ∀ j ≥ 1, g j ≠ 2)
    (hno11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) (h_rec : IsVanEckFrom g M_0) : False := by {
  interval_cases M_0
  · exact no_post_cut_tail_m0_zero g hg0 hno2 h_rec
  · exact symRefuteM0_sound g 8 1 3 le_rfl (by { decide }) hg0 hno2 hno11 h_rec
      symRefuteM0_one_cert
  · exact symRefuteM0_sound g 8 2 12 (by { omega }) (by { decide }) hg0 hno2 hno11 h_rec
      symRefuteM0_two_cert
  · exact symRefuteM0_sound g 8 3 150 (by { omega }) (by { decide }) hg0 hno2 hno11 h_rec
      symRefuteM0_three_cert
}

/-- Strengthened Kőnig Reduction of `InfiniteTwos`: upgrades
`infinite_twos_of_no_post_cut_two_free_tail` so any counterexample `(g, M_0)` has `4 ≤ M_0`. -/
theorem infinite_twos_of_no_post_cut_two_free_tail_ge_four
    (h_no_tail : ∀ (g : ℕ → ℕ) (M_0 : ℕ),
      4 ≤ M_0 →
      g 0 = 0 →
      (∀ j ≥ 1, g j ≠ 2) →
      (∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) →
      (∀ K, ∃ z > K, g z = 0) →
      (∀ B, ∃ j, B < g j) →
      IsVanEckFrom g M_0 →
      False) :
    (∀ z_0 ≥ 3, ∃ fuel, refuteNoTwosZ0Fast z_0 fuel = true) ∧ InfiniteTwos := by {
  refine infinite_twos_of_no_post_cut_two_free_tail (fun g M_0 hg0 hno2 hno11 hz hunb hrec => ?_)
  by_cases hge4 : 4 ≤ M_0
  · exact h_no_tail g M_0 hge4 hg0 hno2 hno11 hz hunb hrec
  · exact no_post_cut_two_free_tail_le_three g M_0 (by { omega }) hg0 hno2 hno11 hrec
}

/-!
## 6. Actual-Sequence `N = 10,000` Exact `2`-Count (`105`) & Sharp Max `2`-Free Gap (`519`)
-/

/-- Force a `Nat` to a height-1 GMP literal expression at chunk boundaries. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | .zero => k 0
  | .succ p => k (p + 1)

lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by {
  cases n with
  | zero => rfl
  | succ _ => rfl
}

/-- Force an entire `VanEckTrie` spine strictly at chunk boundaries to prevent stack buildup. -/
def forceTrie : ℕ → VanEckTrie → VanEckTrie
  | 0, .leaf (some v) => forceNat v (fun v' => .leaf (some v'))
  | 0, _ => .leaf none
  | d + 1, .branch l r =>
    match forceTrie d l, forceTrie d r with
    | .empty, .empty => .empty
    | l', r' => .branch l' r'
  | _ + 1, _ => .empty

lemma trieGet_merge_branch (d q : ℕ) (l' r' : VanEckTrie) :
    trieGet (d + 1) (match l', r' with | .empty, .empty => .empty | a, b => .branch a b) q =
      if q % 2 = 0 then trieGet d l' (q / 2) else trieGet d r' (q / 2) := by {
  cases l' with
  | empty =>
    cases r' with
    | empty =>
      rw [trieGet_empty]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | leaf _ => rfl
    | branch _ _ => rfl
  | leaf _ => rfl
  | branch _ _ => rfl
}

lemma trieGet_forceTrie (d : ℕ) :
    ∀ (t : VanEckTrie) (q : ℕ), trieGet d (forceTrie d t) q = trieGet d t q := by {
  induction d with
  | zero =>
    intro t q
    cases t with
    | empty => rfl
    | branch _ _ => rfl
    | leaf opt =>
      cases opt with
      | none => rfl
      | some v =>
        dsimp only [forceTrie]
        rw [forceNat_eq]
  | succ d ih =>
    intro t q
    cases t with
    | empty => rfl
    | leaf _ =>
      dsimp only [forceTrie]
      rw [trieGet_empty, trieGet_succ]
      dsimp only [trieLeft, trieRight]
      split_ifs
      · exact (trieGet_empty d (q / 2)).symm
      · exact (trieGet_empty d (q / 2)).symm
    | branch l r =>
      dsimp only [forceTrie]
      rw [trieGet_merge_branch, trieGet_succ]
      dsimp only [trieLeft, trieRight]
      split_ifs
      · exact ih l (q / 2)
      · exact ih r (q / 2)
}

/-- Extended counter & `2`-free run tracker `(m, cur, t, acc, curRun, maxRun)`. -/
def fastGapStep (d : ℕ)
    (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ :=
  let (m, cur, t, acc, curRun, maxRun) := st
  let acc' := if Nat.beq cur 2 then acc + 1 else acc
  let curRun' := if Nat.beq cur 2 then 0 else curRun + 1
  let maxRun' := max maxRun curRun'
  let nxt := match trieGet d t cur with
    | none => 0
    | some p => m - p
  (m + 1, nxt, trieSet d t cur m, acc', curRun', maxRun')

/-- Run `steps` iterations of `fastGapStep d`. -/
def fastGapRun (d : ℕ) :
    ℕ → (ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) → ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ
  | 0, st => st
  | steps + 1, st => fastGapRun d steps (fastGapStep d st)

/-- Chunk-forced block runner (`blocks * chunk` steps) preventing thunk buildup. -/
def strictGapBlocks (d : ℕ) :
    ℕ → ℕ → (ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) → ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ
  | 0, _, st => st
  | blocks + 1, chunk, st =>
    let s := fastGapRun d chunk st
    forceNat s.1 (fun m' =>
      forceNat s.2.1 (fun cur' =>
        forceNat s.2.2.2.1 (fun acc' =>
          forceNat s.2.2.2.2.1 (fun cr' =>
            forceNat s.2.2.2.2.2 (fun mr' =>
              match forceTrie d s.2.2.1 with
              | .empty => strictGapBlocks d blocks chunk (m', cur', .empty, acc', cr', mr')
              | t' => strictGapBlocks d blocks chunk (m', cur', t', acc', cr', mr'))))))

/-- Invariant for `fastGapRun` / `strictGapBlocks` tracking `2`-count, trailing run, and max run. -/
def ValidGapState (d : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) : Prop :=
  ValidTwosState d (st.1, st.2.1, st.2.2.1, st.2.2.2.1) ∧
    st.2.2.2.2.1 ≤ st.1 ∧
    st.2.2.2.2.1 ≤ st.2.2.2.2.2 ∧
    (st.2.2.2.2.1 < st.1 → vanEckNthTerm (st.1 - 1 - st.2.2.2.2.1) = 2) ∧
    ∀ a, a + (st.2.2.2.2.2 + 1) ≤ st.1 →
      ∃ k, a ≤ k ∧ k < a + (st.2.2.2.2.2 + 1) ∧ vanEckNthTerm k = 2

lemma fastGapStep_valid (d : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (h_lt : st.1 < 2 ^ d) (hv : ValidGapState d st) :
    (fastGapStep d st).1 = st.1 + 1 ∧ ValidGapState d (fastGapStep d st) := by {
  rcases st with ⟨m, cur, t, acc, cr, mr⟩
  rcases hv with ⟨hvt, hcr_m, hcr_mr, hprev2, hwin⟩
  have hst_twos := fastTwosStep_valid d (m, cur, t, acc) h_lt hvt
  have hcur_eq : cur = vanEckNthTerm m := hvt.1
  dsimp only [fastGapStep, ValidGapState] at hcr_m hcr_mr hprev2 hwin ⊢
  have hb_iff : Nat.beq cur 2 = true ↔ vanEckNthTerm m = 2 := by {
    rw [hcur_eq]
    exact Iff.of_eq Nat.beq_eq
  }
  have hacc_eq : (if Nat.beq cur 2 then acc + 1 else acc) =
      (if cur = 2 then acc + 1 else acc) := by {
    by_cases hc2 : cur = 2
    · rw [if_pos hc2, if_pos (Nat.beq_eq.mpr hc2)]
    · have hbf : Nat.beq cur 2 = false := by {
        cases hb : Nat.beq cur 2 with
        | false => rfl
        | true => exact False.elim (hc2 (Nat.beq_eq.mp hb))
      }
      rw [if_neg hc2, hbf, if_neg (by { decide })]
  }
  rw [hacc_eq]
  refine ⟨rfl, hst_twos.2, ?_, le_max_right _ _, ?_, ?_⟩
  · split_ifs
    · omega
    · omega
  · split_ifs with hb2
    · intro _
      have hm_eq : m + 1 - 1 - 0 = m := by { omega }
      rw [hm_eq]
      exact hb_iff.mp hb2
    · intro hlt'
      have hidx : m + 1 - 1 - (cr + 1) = m - 1 - cr := by { omega }
      rw [hidx]
      exact hprev2 (by { omega })
  · intro a ha
    by_cases ha_m : a + (mr + 1) ≤ m
    · rcases hwin a ha_m with ⟨k, hk1, hk2, hk⟩
      exact ⟨k, hk1, lt_of_lt_of_le hk2 (by { omega }), hk⟩
    · split_ifs at ha ⊢ with hb2
      · exact ⟨m, by { omega }, by { omega }, hb_iff.mp hb2⟩
      · have hmr_eq : max mr (cr + 1) = mr := max_eq_left (by { omega })
        rw [hmr_eq] at ha ⊢
        exact ⟨m - 1 - cr, by { omega }, by { omega }, hprev2 (by { omega })⟩
}

lemma fastGapRun_valid (d steps : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (h_le : st.1 + steps ≤ 2 ^ d) (hv : ValidGapState d st) :
    (fastGapRun d steps st).1 = st.1 + steps ∧ ValidGapState d (fastGapRun d steps st) := by {
  induction steps generalizing st with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨rfl, hv⟩
  | succ s ih =>
    have h1 := fastGapStep_valid d st (by { omega }) hv
    have h2 := ih (fastGapStep d st) (by { omega }) h1.2
    rw [fastGapRun, h2.1, h1.1]
    exact ⟨by { omega }, h2.2⟩
}

lemma strictGapBlocks_valid (d blocks chunk : ℕ) (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (h_le : st.1 + blocks * chunk ≤ 2 ^ d) (hv : ValidGapState d st) :
    (strictGapBlocks d blocks chunk st).1 = st.1 + blocks * chunk ∧
      ValidGapState d (strictGapBlocks d blocks chunk st) := by {
  induction blocks generalizing st with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨rfl, hv⟩
  | succ b ih =>
    have hmul : (b + 1) * chunk = chunk + b * chunk := by { ring }
    have hr := fastGapRun_valid d chunk st (by { omega }) hv
    unfold strictGapBlocks
    dsimp only
    rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
    have hv_ft : ValidGapState d (
        (fastGapRun d chunk st).1, (fastGapRun d chunk st).2.1,
        forceTrie d (fastGapRun d chunk st).2.2.1, (fastGapRun d chunk st).2.2.2.1,
        (fastGapRun d chunk st).2.2.2.2.1, (fastGapRun d chunk st).2.2.2.2.2) :=
      ⟨⟨hr.2.1.1, fun v hv_lt => (trieGet_forceTrie d _ v).trans (hr.2.1.2.1 v hv_lt),
        hr.2.1.2.2⟩, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
    have h_eq_match : (match forceTrie d (fastGapRun d chunk st).2.2.1 with
        | .empty => strictGapBlocks d b chunk ((fastGapRun d chunk st).1,
            (fastGapRun d chunk st).2.1, .empty, (fastGapRun d chunk st).2.2.2.1,
            (fastGapRun d chunk st).2.2.2.2.1, (fastGapRun d chunk st).2.2.2.2.2)
        | t' => strictGapBlocks d b chunk ((fastGapRun d chunk st).1,
            (fastGapRun d chunk st).2.1, t', (fastGapRun d chunk st).2.2.2.1,
            (fastGapRun d chunk st).2.2.2.2.1, (fastGapRun d chunk st).2.2.2.2.2)) =
        strictGapBlocks d b chunk ((fastGapRun d chunk st).1,
          (fastGapRun d chunk st).2.1, forceTrie d (fastGapRun d chunk st).2.2.1,
          (fastGapRun d chunk st).2.2.2.1, (fastGapRun d chunk st).2.2.2.2.1,
          (fastGapRun d chunk st).2.2.2.2.2) := by {
      cases forceTrie d (fastGapRun d chunk st).2.2.1 with
      | empty => rfl
      | leaf _ => rfl
      | branch _ _ => rfl
    }
    rw [h_eq_match]
    have h_ih := ih _ (by { omega }) hv_ft
    have h1_eq : (strictGapBlocks d b chunk ((fastGapRun d chunk st).1,
        (fastGapRun d chunk st).2.1, forceTrie d (fastGapRun d chunk st).2.2.1,
        (fastGapRun d chunk st).2.2.2.1, (fastGapRun d chunk st).2.2.2.2.1,
        (fastGapRun d chunk st).2.2.2.2.2)).1 = st.1 + (b + 1) * chunk := by {
      rw [h_ih.1, hr.1]
      omega
    }
    exact ⟨h1_eq, h_ih.2⟩
}

/-- Summary triple `(acc, curRun, maxRun)` extracted from a `strictGapBlocks` state. -/
def gapSummary (st : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)

/-- Initial state `(0, 0, .empty, 0, 0, 0)` for `strictGapBlocks`. -/
def initGapState : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ :=
  (0, 0, .empty, 0, 0, 0)

lemma strictGapBlocks_10000_eval :
    gapSummary (strictGapBlocks 14 10 1000 initGapState) = (105, 142, 518) := by {
  decide +kernel
}

lemma vanEck_twos_of_valid_gap_state (res : ℕ × ℕ × VanEckTrie × ℕ × ℕ × ℕ)
    (hm : res.1 = 0 + 10 * 1000) (hv : ValidGapState 14 res)
    (hev : gapSummary res = (105, 142, 518)) :
    ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 ∧
      vanEckNthTerm 9857 = 2 ∧
      ∀ a, a + 519 ≤ 10000 → ∃ k, a ≤ k ∧ k < a + 519 ∧ vanEckNthTerm k = 2 := by {
  rcases res with ⟨mF, curF, tF, accF, crF, mrF⟩
  have hmF : mF = 10000 := by {
    dsimp only at hm
    omega
  }
  have hacc : accF = 105 := congrArg Prod.fst hev
  have hcr : crF = 142 := congrArg (fun p => p.2.1) hev
  have hmr : mrF = 518 := congrArg (fun p => p.2.2) hev
  subst hmF
  subst hacc
  subst hcr
  subst hmr
  dsimp only [ValidGapState, ValidTwosState] at hv
  have h2 := hv.2.2.2.1 (by { omega })
  have hidx : 10000 - 1 - 142 = 9857 := by { omega }
  rw [hidx] at h2
  exact ⟨hv.1.2.2.symm, h2, hv.2.2.2.2⟩
}

/-- Kernel-Checked (`decide +kernel`) Exact `N = 10,000` Certificate:
(1) Among `n < 10,000`, `vanEckNthTerm n = 2` holds `105` times,
(2) `vanEckNthTerm 9857 = 2`, and
(3) Every window `[a, a + 519)` inside `[0, 10,000)` contains at least one `2`. -/
theorem vanEck_twos_and_max_gap_lt_10000 :
    ((Finset.range 10000).filter (fun n => vanEckNthTerm n = 2)).card = 105 ∧
      vanEckNthTerm 9857 = 2 ∧
      ∀ a, a + 519 ≤ 10000 → ∃ k, a ≤ k ∧ k < a + 519 ∧ vanEckNthTerm k = 2 := by {
  have hv0 : ValidGapState 14 initGapState :=
    ⟨⟨rfl, fun v _ => trieGet_empty 14 v, rfl⟩, le_rfl, le_rfl,
      fun h => by {
        dsimp only [initGapState] at h
        omega
      },
      fun a ha => by {
        dsimp only [initGapState] at ha
        omega
      }⟩
  have hrun := strictGapBlocks_valid 14 10 1000 initGapState (by { decide }) hv0
  exact vanEck_twos_of_valid_gap_state _ hrun.1 hrun.2 strictGapBlocks_10000_eval
}

/-- Unconditional `2`-Free Tail Horizon Lower Bound: any `N_0` with `∀ m > N_0, vanEckNthTerm m ≠ 2`
must satisfy `9857 ≤ N_0`. -/
theorem no_twos_after_implies_ge_9857 (N_0 : ℕ)
    (h_no2 : ∀ m > N_0, vanEckNthTerm m ≠ 2) : 9857 ≤ N_0 := by {
  by_contra hlt
  exact h_no2 9857 (by { omega }) vanEck_twos_and_max_gap_lt_10000.2.1
}
