import Roads.Road01_ZeroCutCertificates
import Roads.R07.Sub01

/-! # Crystal B07 / Facet F2 — Parametric Backward Pre-Cut Unwinder Step Soundness -/

/-- Predicate-parametric backward pre-cut invariant at boundary `rem ≤ z_0` (`z_0 < 2 ^ d`). -/
structure b07_f2_ValidBadPreCut (bad : ℕ → Bool) (f : ℕ → ℕ) (d z_0 rem : ℕ)
    (known : List (ℕ × ℕ)) (noBet : List (ℕ × ℕ × ℕ)) (forbid : List ℕ) : Prop where
  hz0_lt : z_0 < 2 ^ d
  hrem_le : rem ≤ z_0
  hbad : ∀ j, rem ≤ j → j ≤ z_0 + 1 → bad (f j) = false
  hkn : ∀ x ∈ known, f x.1 = x.2
  htail : ∀ j, rem ≤ j → j ≤ z_0 → lookupHead j known = some (f j)
  hnb : ∀ x ∈ noBet, ∀ j, x.1 ≤ j → j < x.2.1 → f j ≠ x.2.2
  hforb : ∀ p ∈ forbid, ∃ j, rem ≤ j ∧ j < z_0 ∧ lastOccBeforeFn f j (f j) = some p

/-- Initializes `b07_f2_ValidBadPreCut` at `rem = z_0` from `f 0 = f 1 = f z_0 = 0` and `zPrev`. -/
theorem b07_f2_validBadPreCut_init {bad f d steps z_0 zPrev} (hz0_lt : z_0 < 2 ^ d)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfz0 : f z_0 = 0) (ho : lastOccBeforeFn f z_0 0 = some zPrev)
    (hbad_win : ∀ k, z_0 - (steps + 1) ≤ k → k ≤ z_0 + 1 → bad (f k) = false) :
    b07_f2_ValidBadPreCut bad f d z_0 z_0
      [(z_0, 0), (zPrev, 0), (1, 0), (0, 0)] [(zPrev + 1, z_0, 0)] [] := by {
  have hzp := lastOccBeforeFn_eq_some_spec f z_0 0 zPrev ho
  exact ⟨hz0_lt, le_rfl, fun j h1 => hbad_win j (Nat.le_trans (Nat.sub_le z_0 (steps + 1)) h1),
    fun x hx => (match x, hx with
      | _, .head _ => hfz0 | _, .tail _ (.head _) => hzp.2.1
      | _, .tail _ (.tail _ (.head _)) => hf1 | _, .tail _ (.tail _ (.tail _ (.head _))) => hf0
      | _, .tail _ (.tail _ (.tail _ (.tail _ h))) => nomatch h),
    fun j h1 h2 => by { rw [le_antisymm h2 h1, lookupHead_cons, if_pos rfl, hfz0] },
    fun x hx => (match x, List.mem_cons.mp hx with
      | _, Or.inl rfl => fun j h1 h2 => hzp.2.2 j (Nat.lt_of_succ_le h1) h2
      | _, Or.inr h => nomatch h), fun _ hp => nomatch hp⟩
}

/-- Zero-branch (`f (m + 1) = 0`) step preservation for `b07_f2_ValidBadPreCut`. -/
theorem b07_f2_validBadPreCut_step_zero {bad f d steps z_0 m known noBet forbid}
    (h_rec : IsVanEckFrom f (z_0 - (steps + 1))) (hm_ge : z_0 - (steps + 1) ≤ m)
    (hbad_win : ∀ k, z_0 - (steps + 1) ≤ k → k ≤ z_0 + 1 → bad (f k) = false)
    (hv : b07_f2_ValidBadPreCut bad f d z_0 (m + 1) known noBet forbid) (hz : f (m + 1) = 0) :
    (∀ j < m, f j ≠ f m) ∧ R07Sub01.okNoBet 0 m (f m) known = true ∧
    b07_f2_ValidBadPreCut bad f d z_0 m ((m, f m) :: known) ((0, m, f m) :: noBet) forbid := by {
  have hfst := (isVanEckFrom_zero_iff_first_occ f (z_0 - (steps + 1)) m h_rec hm_ge).mp hz
  exact ⟨hfst, (R07Sub01.lookupHead_and_guards hv.hkn hv.hnb).2.2 0 m (f m) (fun j _ => hfst j),
    hv.hz0_lt, Nat.le_trans (Nat.le_succ m) hv.hrem_le,
    fun j h1 => (match j, eq_or_lt_of_le h1 with
      | _, Or.inl rfl => hbad_win m hm_ge | _, Or.inr hlt => hv.hbad _ hlt),
    fun x hx => (List.mem_cons.mp hx).elim (· ▸ rfl) (hv.hkn x),
    fun j h1 h2 => (lookupHead_cons j m (f m) known).trans <| if h : j = m then
      (if_pos h).trans (congrArg (some ∘ f) h.symm) else
      (if_neg h).trans (hv.htail j (Nat.lt_of_le_of_ne h1 (Ne.symm h)) h2),
    fun x hx => (match x, List.mem_cons.mp hx with
      | _, Or.inl rfl => fun j _ => hfst j | _, Or.inr htl => hv.hnb _ htl),
    fun p hp => (hv.hforb p hp).imp fun j hj => ⟨Nat.le_trans (Nat.le_succ m) hj.1, hj.2⟩⟩
}

/-- Positive-branch (`f (m + 1) = v > 0`) step preservation shadowing anchor `m - v`. -/
theorem b07_f2_validBadPreCut_step_pos {bad f d steps z_0 m v known noBet forbid}
    (h_rec : IsVanEckFrom f (z_0 - (steps + 1))) (hm_ge : z_0 - (steps + 1) ≤ m)
    (hbad_win : ∀ k, z_0 - (steps + 1) ≤ k → k ≤ z_0 + 1 → bad (f k) = false) (hv_pos : 0 < v)
    (hv : b07_f2_ValidBadPreCut bad f d z_0 (m + 1) known noBet forbid) (hv_eq : f (m + 1) = v) :
    v ≤ m ∧ lastOccBeforeFn f m (f m) = some (m - v) ∧
    R07Sub01.okVal (m - v) (f m) known noBet = true ∧
    R07Sub01.okNoBet (m - v + 1) m (f m) known = true ∧
    b07_f2_ValidBadPreCut bad f d z_0 m ((m, f m) :: (m - v, f m) :: known)
      ((m - v + 1, m, f m) :: noBet) ((m - v) :: forbid) := by {
  have hr := (h_rec m hm_ge).symm.trans hv_eq
  cases ho : lastOccBeforeFn f m (f m) with
  | none =>
    rw [ho] at hr
    exact absurd hr.symm (Nat.ne_of_gt hv_pos)
  | some p =>
    rw [ho] at hr
    have hp := lastOccBeforeFn_eq_some_spec f m (f m) p ho
    have hg := R07Sub01.lookupHead_and_guards hv.hkn hv.hnb
    rw [(hr ▸ Nat.sub_sub_self (Nat.le_of_lt hp.1) : m - v = p)]
    exact ⟨hr ▸ Nat.sub_le m p, rfl, hp.2.1 ▸ hg.2.1 p,
      hg.2.2 (p + 1) m (f m) (fun j h1 h2 => hp.2.2 j (Nat.lt_of_succ_le h1) h2),
      hv.hz0_lt, Nat.le_trans (Nat.le_succ m) hv.hrem_le,
      fun j h1 => (match j, eq_or_lt_of_le h1 with
        | _, Or.inl rfl => hbad_win m hm_ge | _, Or.inr hlt => hv.hbad _ hlt),
      fun x hx => (List.mem_cons.mp hx).elim (· ▸ rfl)
        (fun h1 => (List.mem_cons.mp h1).elim (· ▸ hp.2.1) (hv.hkn x)),
      fun j h1 h2 => (lookupHead_cons j m (f m) _).trans <| if h : j = m then
        (if_pos h).trans (congrArg (some ∘ f) h.symm) else (if_neg h).trans <|
        (lookupHead_cons j p (f m) known).trans <| (if_neg fun (e : j = p) =>
          Nat.not_le_of_gt hp.1 (e ▸ h1)).trans (hv.htail j (Nat.lt_of_le_of_ne h1 (Ne.symm h)) h2),
      fun x hx => (match x, List.mem_cons.mp hx with
        | _, Or.inl rfl => fun j h1 h2 => hp.2.2 j (Nat.lt_of_succ_le h1) h2
        | _, Or.inr htl => hv.hnb _ htl),
      fun p' hp' => (List.mem_cons.mp hp').elim (· ▸ ⟨m, le_rfl, hv.hrem_le, ho⟩)
        (fun t => (hv.hforb p' t).imp fun j hj => ⟨Nat.le_trans (Nat.le_succ m) hj.1, hj.2⟩)⟩
}

/-- Anchor-freshness and minimum-index guards for a positive-branch anchor `p` (`2 ≤ m`). -/
lemma b07_f2_pos_anchor_guards {bad f d z_0 m p known noBet forbid} (hf0 : f 0 = 0)
    (hf1 : f 1 = 0) (hm2 : 2 ≤ m) (ho : lastOccBeforeFn f m (f m) = some p)
    (hv : b07_f2_ValidBadPreCut bad f d z_0 (m + 1) known noBet forbid) :
    forbid.any (Nat.beq p) = false ∧ Nat.ble (if Nat.beq (f m) 0 then 1 else 2) p = true := by {
  have hp := lastOccBeforeFn_eq_some_spec f m (f m) p ho
  refine ⟨Bool.eq_false_iff.mpr fun ha => by {
    rcases List.any_eq_true.mp ha with ⟨p', hp'm, hp'eq⟩
    rcases hv.hforb p' hp'm with ⟨j, hmj, _, hjp⟩
    have hsp := lastOccBeforeFn_eq_some_spec f j (f j) p (Nat.beq_eq.mp hp'eq ▸ hjp)
    exact hsp.2.2 m hp.1 hmj (hp.2.1.symm.trans hsp.2.1) }, Nat.ble_eq.mpr ?_⟩
  match p, hp with
  | 0, h => exact False.elim (if h0 : f m = 0 then
      h.2.2 1 Nat.zero_lt_one hm2 (hf1.trans h0.symm) else h0 (h.2.1.symm.trans hf0))
  | 1, h => exact if h0 : f m = 0 then by { rw [Nat.beq_eq.mpr h0, if_pos rfl] }
      else False.elim (h0 (h.2.1.symm.trans hf1))
  | _ + 2, _ => exact if h0 : Nat.beq (f m) 0 = true then
      (if_pos h0).symm ▸ Nat.succ_le_succ (Nat.zero_le _) else
      (if_neg h0).symm ▸ Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
}

/-- Unified step soundness for `R07Sub01.checkUnwindStep` against `b07_f2_ValidBadPreCut`. -/
theorem b07_f2_checkUnwindStep_sound {bad f d steps z_0 m v known noBet forbid}
    (recStep : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List ℕ → Bool) (hf0 : f 0 = 0)
    (h_rec : IsVanEckFrom f (z_0 - (steps + 1))) (hm_ge : z_0 - (steps + 1) ≤ m) (hm2 : 2 ≤ m)
    (hbad_win : ∀ k, z_0 - (steps + 1) ≤ k → k ≤ z_0 + 1 → bad (f k) = false) (hf1 : f 1 = 0)
    (hv : b07_f2_ValidBadPreCut bad f d z_0 (m + 1) known noBet forbid) (hv_eq : f (m + 1) = v)
    (h_ih : ∀ u' kn' nb' fb', recStep m u' kn' nb' fb' = true →
      b07_f2_ValidBadPreCut bad f d z_0 m kn' nb' fb' → False)
    (h_chk : R07Sub01.checkUnwindStep recStep m v (f m) known noBet forbid = true) : False := by {
  simp only [R07Sub01.checkUnwindStep, forceNat_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (R07Sub01.lookupHead_and_guards hv.hkn hv.hnb).2.1 m] at h_chk
  by_cases hv0 : v = 0
  · have ⟨hfst, hnb0, hv'⟩ := b07_f2_validBadPreCut_step_zero h_rec hm_ge hbad_win hv (hv0 ▸ hv_eq)
    have hnz : f m ≠ 0 := fun h0 => hfst 0 (Nat.lt_trans Nat.zero_lt_one hm2) (hf0.trans h0.symm)
    simp only [Nat.beq_eq.mpr hv0, ↓reduceIte, nat_beq_false_of_ne (f m) 0 hnz, hnb0,
      Bool.not_true, Bool.or_self, Bool.false_eq_true] at h_chk
    exact h_ih (f m) _ _ _ h_chk hv'
  · have ⟨hvm, ho, hokp, hnbp, hv'⟩ :=
      b07_f2_validBadPreCut_step_pos h_rec hm_ge hbad_win (Nat.pos_of_ne_zero hv0) hv hv_eq
    have ⟨hfa, hbl⟩ := b07_f2_pos_anchor_guards hf0 hf1 hm2 ho hv
    simp only [nat_beq_false_of_ne v 0 hv0, Nat.ble_eq.mpr hvm, hfa, hbl, hokp, hnbp,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h_chk
    exact h_ih (f m) _ _ _ h_chk hv'
}

/-- Projects `b07_f2_ValidBadPreCut` onto `R07Sub01.ValidPreCut` for trie handoff. -/
theorem b07_f2_validBadPreCut_to_validPreCut {bad f d z_0 rem zPrev known noBet forbid}
    (hv : b07_f2_ValidBadPreCut bad f d z_0 rem known noBet forbid)
    (hzp : 1 ≤ zPrev ∧ zPrev < z_0 ∧ lastOccBeforeFn f z_0 0 = some zPrev) :
    R07Sub01.ValidPreCut f z_0 rem (f rem) zPrev known noBet forbid :=
  ⟨hv.hrem_le, rfl, hzp, hv.hkn, fun j h1 h2 => hv.htail j h1 (Nat.le_of_lt h2), hv.hnb, hv.hforb⟩
