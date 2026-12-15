import Roads.R10.Sub01
import Roads.R10.Sub02
open R10Sub01 R10Sub02

/-- Partial cyclic assignment invariant for duplicate-free `seenVals` and prefix `P`-count. -/
def b08_f1_ValidPartial (P len : ℕ) (g : ℕ → ℕ) (seenVals : List ℕ) (pCount : ℕ) : Prop :=
  seenVals.Nodup ∧ (∀ v ∈ seenVals, ∃ i < len, g i = v) ∧
    pCount = ((Finset.range len).filter (fun i => g i = P)).card

/-- Zero-thunk step pruner enforcing `2 * pCount ≤ P`, `|seenVals| ≤ P / 2 + 1`, and `propRight`. -/
def b08_f1_pruneStep (P minV idx : ℕ)
    (next : List ℕ → PairList → PairList → List ℕ → List ℕ → ℕ → Bool)
    (sv : List ℕ) (pc : ℕ) : List ℕ → PairList → PairList → List ℕ → Bool
  | [], _, _, _ => true
  | val :: prev, nf, nb, nu => forceNatPrim (cond (Nat.beq val P) (Nat.add pc 1) pc) (fun np =>
      cond (Nat.blt P (Nat.mul 2 np)) true (match propRight P minV idx val nf nb with
        | none => true
        | some nf' => cond (memNatPrim val sv) (next (val :: prev) nf' nb nu sv np)
            (cond (Nat.blt (Nat.add (Nat.div P 2) 1) (Nat.succ sv.length)) true
              (next (val :: prev) nf' nb nu (val :: sv) np))))

/-- Alphabet-cardinality & `P`-multiplicity pruned cyclic CSP searcher (`R10Sub02` + `R10Sub01`). -/
def b08_f1_cspSearchPruned (P minV : ℕ) :
    ℕ → List ℕ → PairList → PairList → List ℕ → List ℕ → ℕ → Bool
  | .zero, rp, _, _, _, _, pc => cond (Nat.beq pc 1) true
      (Bool.not (rp.any (· != 1) && verifyCycleSteps P (rp ++ rp ++ rp)))
  | .succ _, [], _, _, _, _, _ => true
  | .succ rem, w :: prev, f, b, u, sv, pc => forceNatPrim (Nat.sub P (.succ rem)) (fun idx =>
      let rFn := b08_f1_pruneStep P minV idx (b08_f1_cspSearchPruned P minV rem) sv pc
      forceNatPrim (Nat.sub idx 1) (fun iP => let df := findDistPrim w 1 prev
        cond (Nat.beq df 0) (forceNatPrim (cond (Nat.ble minV idx) idx minV) (fun lo =>
          let fv := lookupForcedPrim idx f
          cond (Nat.beq fv 0) (allRangePrim (fun d => tryUnseenCSP rFn P minV idx iP w d
            (w :: prev) f b u) lo (Nat.sub (Nat.add P 1) lo)) (cond (Nat.blt fv lo) true
            (cond (Nat.blt P fv) true (tryUnseenCSP rFn P minV idx iP w fv (w :: prev) f b u)))))
          (trySeenCSP rFn P minV idx iP df (w :: prev) f b u)))

/-- `R10Sub02` partial-assignment bridge (`2*|S| ≤ P+2`, `2*mult(P) ≤ P`, `mult(P) ≠ 1`). -/
theorem b08_f1_periodic_partial_bounds (f : ℕ → ℕ) (M_0 k P len : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 2 ≤ P) (hlen : len ≤ P) (hper : ∀ t, f (k + t) = f (k + P + t))
    (sv : List ℕ) (pc : ℕ) (hv : b08_f1_ValidPartial P len (fun t => f (k + t)) sv pc) :
    2 * sv.length ≤ P + 2 ∧ sv.length ≤ P / 2 + 1 ∧ 2 * pc ≤ P ∧ (len = P → pc ≠ 1) := by {
  have hc := isVanEckFrom_periodic_multiplicity_balance_and_caps f M_0 k P hrec hk
    (Nat.le_trans (Nat.le_succ 1) hP) hper
  have hd := isVanEckFrom_periodic_mult_period_ne_one_and_le_half f M_0 k P hrec hk hP hper
  have hl : sv.length ≤ (periodAlphabet f k P).card := List.toFinset_card_of_nodup hv.1 ▸
    Finset.card_le_card (fun v h => let ⟨i, hi, hg⟩ := hv.2.1 v (List.mem_toFinset.mp h)
      hg ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_of_lt_of_le hi hlen)))
  have hp : pc ≤ periodMult f k P P :=
    hv.2.2 ▸ Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hlen))
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left 2 hl) hc.2.2.1, Nat.le_trans hl hc.2.2.2.1,
    Nat.le_trans (Nat.mul_le_mul_left 2 hp) hd.2.2.2.1, fun e => (e ▸ hv.2.2).symm ▸ hd.1⟩
}

/-- Soundness of `b08_f1_pruneStep` advancing `b08_f1_ValidPartial` and `ValidForced`. -/
lemma b08_f1_pruneStep_sound {next : List ℕ → PairList → PairList → List ℕ → List ℕ → ℕ → Bool}
    (P mV i : ℕ) (g : ℕ → ℕ) (hP : 4 ≤ P) (hm1 : 1 ≤ mV) (hi : i < P)
    (hb0 : ∀ t, mV ≤ g t ∧ g t ≤ P) (hc : ∀ p < P, g ((p + P - g ((p + 1) % P)) % P) = g p)
    (hpart : ∀ sv pc, b08_f1_ValidPartial P (i + 1) g sv pc →
      2 * sv.length ≤ P + 2 ∧ sv.length ≤ P / 2 + 1 ∧ 2 * pc ≤ P ∧ (i + 1 = P → pc ≠ 1))
    {ps u sv : List ℕ} {nf nb : PairList} {pc : ℕ} (hnf : ValidForced P g nf)
    (hnb : ValidBanned P g nb) (hv : b08_f1_ValidPartial P i g sv pc)
    (hok : b08_f1_pruneStep P mV i next sv pc (g i :: ps) nf nb u = true) :
    ∃ nf' ns np, ValidForced P g nf' ∧ b08_f1_ValidPartial P (i + 1) g ns np ∧
      next (g i :: ps) nf' nb u ns np = true := by {
  simp only [b08_f1_pruneStep, forceNatPrim_eq, Nat.add_eq, Nat.mul_eq] at hok
  set np := cond (Nat.beq (g i) P) (pc + 1) pc
  have hnp : np = ((Finset.range (i + 1)).filter (fun j => g j = P)).card := by {
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : g i = P
    · simpa only [if_pos h, Finset.card_insert_of_notMem (fun hm => Nat.lt_irrefl i
        (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)), np, Nat.beq_eq.mpr h, cond_true]
        using congrArg (· + 1) hv.2.2
    · simp only [if_neg h, np, nat_blt_beq_helpers.2.1 (g i) P h, cond_false, hv.2.2]
  }
  have hv_k : b08_f1_ValidPartial P (i + 1) g sv np :=
    ⟨hv.1, fun v h => (hv.2.1 v h).imp (fun _ ⟨h1, hg⟩ => ⟨Nat.lt_succ_of_lt h1, hg⟩), hnp⟩
  rcases (propRight_and_propLeft_sound P mV i (g i) g hP hm1 hb0 hc hi rfl nf nb
    hnf hnb).1 with ⟨nf', hpr, hnf'⟩
  simp only [nat_blt_beq_helpers.1 P (2 * np) (hpart sv np hv_k).2.2.1, cond_false, hpr] at hok
  cases hm : memNatPrim (g i) sv with
  | true => exact ⟨nf', sv, np, hnf', hv_k, by { simpa only [hm, cond_true] using hok }⟩
  | false =>
    have hv_a : b08_f1_ValidPartial P (i + 1) g (g i :: sv) np := ⟨List.nodup_cons.mpr ⟨fun h =>
      Bool.noConfusion (hm.symm.trans ((memNatPrim_and_allRangePrim_spec.1 _ sv).mpr h)), hv.1⟩,
      fun v h => (List.mem_cons.mp h).elim (fun e => ⟨i, Nat.lt_succ_self i, e.symm⟩) (hv_k.2.1 v),
      hnp⟩
    exact ⟨nf', g i :: sv, np, hnf', hv_a, by { simpa only [hm, cond_false, (nat_blt_beq_helpers.1 _
      _ (hpart _ np hv_a).2.1 : (Nat.div P 2 + 1).blt sv.length.succ = false)] using hok }⟩
}

/-- Step-soundness of `b08_f1_cspSearchPruned` from `r + 1` to `r` on a `P`-periodic tail. -/
theorem b08_f1_cspSearchPruned_step (f : ℕ → ℕ) (M_0 k P mV r : ℕ) (hrec : IsVanEckFrom f M_0)
    (hk : M_0 ≤ k) (hP : 4 ≤ P) (hm1 : 1 ≤ mV) (hrem : r + 1 < P)
    (hper0 : ∀ t, f (k + t) = f (k + P + t)) (hmin : ∀ t, mV ≤ f (k + t)) (fc bn : PairList)
    (u sv : List ℕ) (pc : ℕ) (hf : ValidForced P (fun t => f (k + t)) fc)
    (hb : ValidBanned P (fun t => f (k + t)) bn) (hu : ValidUsed P (P - (r + 1) - 1)
      (fun t => f (k + t)) u) (hv : b08_f1_ValidPartial P (P - (r + 1)) (fun t => f (k + t)) sv pc)
    (hok : b08_f1_cspSearchPruned P mV (r + 1) (revInit (P - (r + 1)) (fun t => f (k + t)))
      fc bn u sv pc = true) :
    ∃ nf nb nu ns np, ValidForced P (fun t => f (k + t)) nf ∧ ValidBanned P (fun t => f (k + t)) nb
      ∧ ValidUsed P (P - r - 1) (fun t => f (k + t)) nu ∧ b08_f1_ValidPartial P (P - r)
        (fun t => f (k + t)) ns np ∧ b08_f1_cspSearchPruned P mV r
        (revInit (P - r) (fun t => f (k + t))) nf nb nu ns np = true := by {
  set g : ℕ → ℕ := fun t => f (k + t)
  have hP2 : 2 ≤ P := Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hP)
  have hper : ∀ t, g t = g (P + t) := fun t => (hper0 t).trans (congrArg f (Nat.add_assoc k P t))
  have hg := shifted_periodic_step_spec f M_0 k P 0 hrec hk (Nat.le_trans (Nat.le_succ 1) hP2) hper0
  have hc := periodic_cyclic_neighbor_eq P g hP hper hg
  have hb0 : ∀ t, mV ≤ g t ∧ g t ≤ P := fun t => ⟨hmin t, (hc.1 t).2⟩
  set i := P - (r + 1)
  have hp : 1 ≤ i := Nat.sub_pos_of_lt hrem
  have he : P - r - 1 = i := (Nat.sub_succ P r).symm
  have ha : i + 1 = P - r := he ▸ Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_lt hrem))
  have hlt : i < P := Nat.sub_lt (Nat.lt_trans (Nat.zero_lt_succ r) hrem) (Nat.zero_lt_succ r)
  have hr : revInit i g = g (i - 1) :: revInit (i - 1) g := (Nat.sub_add_cancel hp).symm ▸ rfl
  simp only [hr, b08_f1_cspSearchPruned, forceNatPrim_eq, Nat.add_eq, Nat.sub_eq] at hok
  rcases hg (P + (i - 1)) (Nat.le_add_right P (i - 1)) with ⟨d, hd1, hdP, hgd, hgp, hgn⟩
  have he' : g i = d := (hper i).trans ((congrArg g ((Nat.add_assoc P (i - 1) 1).trans
    (congrArg (P + ·) (Nat.sub_add_cancel hp)))).symm.trans hgd)
  have hst := noCycleSearch_step_findDist P i d g hp hper hd1 hdP hgp hgn
  have hfs := findDistPrim_spec (g (i - 1)) 1 (revInit (i - 1) g) (Nat.le_refl 1)
  have hd0 := shifted_periodic_disp_inj f M_0 k P 0 hrec hk hper0
  suffices h : ∃ a b c, ValidForced P g a ∧ ValidBanned P g b ∧ ValidUsed P i g c ∧ b08_f1_pruneStep
      P mV i (b08_f1_cspSearchPruned P mV r) sv pc (g i :: revInit i g) a b c = true from
    let ⟨nf, nb, nu, hnf, hnb, hnu, hpr⟩ := h
    let ⟨nf', ns, np, hf', hv', h'⟩ := b08_f1_pruneStep_sound P mV i g hP hm1 hlt hb0 hc.2
      (b08_f1_periodic_partial_bounds f M_0 k P (i + 1) hrec hk hP2 hlt hper0) hnf hnb hv hpr
    ⟨nf', nb, nu, ns, np, hf', hnb, he.symm ▸ hnu, ha ▸ hv', congrArg (revInit · g) ha ▸ h'⟩
  by_cases hd_le : d ≤ i - 1
  · rw [(hfs.2 d (hst.1 hd_le)).trans ((Nat.add_sub_cancel d 1).trans he'.symm),
      nat_blt_beq_helpers.2.1 _ 0 (Nat.lt_of_lt_of_le hm1 (hb0 i).1).ne', cond_false, ← hr] at hok
    rcases trySeenCSP_sound _ P mV i g hm1 hp hlt hb0 hd0 fc bn u hf hb hu hok with ⟨a, c, p, q, t⟩
    exact ⟨a, bn, c, p, hb, q, t⟩
  · rcases hst.2 hd_le with ⟨hid, hnone⟩
    rw [hfs.1 hnone, Nat.beq_refl 0, cond_true] at hok
    have hun := extract_tryUnseen_from_branch _ P mV i _ g (Bool.rec (motive := fun b =>
      cond b i mV ≤ g i) (hb0 i).1 (he' ▸ hid) (Nat.ble mV i)) (hb0 i).2 fc bn u hf hok
    exact tryUnseenCSP_sound _ P mV i g hP hm1 hp hlt (he' ▸ hid) hb0 hc.2 hd0 ((congrArg (fun x =>
      g (x - g i)) (Nat.add_comm (i - 1) P)).trans ((he' ▸ hgp).trans (hper (i - 1)).symm)) (fun j
      h1 h2 => (hper (i - 1)).symm ▸ (he' ▸ hgn) j (Nat.add_comm (i - 1) P ▸ h1)
      (Nat.lt_of_lt_of_le h2 (Nat.le_add_right P (i - 1)))) fc bn u hf hb hu (hr.symm ▸ hun)
}
