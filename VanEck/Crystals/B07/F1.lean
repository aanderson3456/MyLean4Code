import Roads.Road01_ZeroCutCertificates
import Roads.R07.Sub01

/-! # Crystal B07 / Facet F1 — Unified Predicate-Filtered `VanEckTrie` Forward Refuter -/

/-- Prunes `bad nxt`, `(1, 1)` stutters (`1 ≤ m`), and `(V, 0, V)` / `(0, V, 0) → 2` MUCs. -/
def b07_f1_pruneStep (bad : ℕ → Bool) (useTwoMUC : Bool) (d fl m cur nxt : ℕ)
    (t : VanEckTrie) : Bool :=
  bad nxt || (Nat.ble 1 m && Nat.beq cur 1 && Nat.beq nxt 1) ||
    (useTwoMUC && bad 2 && Nat.ble 1 fl && (Nat.beq cur 0 || Nat.beq nxt 0) &&
      !Nat.beq cur nxt &&
      match trieGet d t nxt with | some q => Nat.beq (q + 1) m | none => false)

/-- Predicate-filtered `VanEckTrie` forward refuter generalizing `R07Sub01.oddTrieDFS`. -/
def b07_f1_predTrieDFS (bad : ℕ → Bool) (useTwoMUC : Bool) (d : ℕ) :
    ℕ → ℕ → ℕ → VanEckTrie → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, cur, t, free => forceNat (m + 1) (fun m1 => match trieGet d t cur with
    | some q => forceNat (m - q) (fun nxt =>
        if b07_f1_pruneStep bad useTwoMUC d fuel m cur nxt t then true
        else b07_f1_predTrieDFS bad useTwoMUC d fuel m1 nxt (trieSet d t cur m) free)
    | none =>
      let t' := trieSet d t cur m
      let ok0 := if b07_f1_pruneStep bad useTwoMUC d fuel m cur 0 t then true
        else b07_f1_predTrieDFS bad useTwoMUC d fuel m1 0 t' free
      ok0 && free.all (fun p => forceNat (m - p) (fun nxt =>
        if b07_f1_pruneStep bad useTwoMUC d fuel m cur nxt t then true
        else b07_f1_predTrieDFS bad useTwoMUC d fuel m1 nxt t' (removeFirst p free))))

lemma b07_f1_pruneStep_sound {bad : ℕ → Bool} {useTwoMUC : Bool} {f : ℕ → ℕ}
    {d z_0 fl m cur nxt : ℕ} {t : VanEckTrie} {free : List ℕ}
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hnxt_le : nxt ≤ m) (hnxt : f (m + 1) = nxt)
    (hs : R07Sub01.ValidOddTrie f d z_0 m cur t free)
    (hpr : b07_f1_pruneStep bad useTwoMUC d fl m cur nxt t = true) :
    (∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ bad (f k) = true) ∨
      (∃ j, m ≤ j ∧ j < m + (fl + 1) ∧ f j = 1 ∧ f (j + 1) = 1) := by {
  rcases Bool.or_eq_true_iff.mp hpr with h12 | hmuc
  · rcases Bool.or_eq_true_iff.mp h12 with hbad | h11
    · exact Or.inl ⟨m + 1, Nat.lt_succ_self m,
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fl)) m, hnxt.symm ▸ hbad⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h11
      exact Or.inr ⟨m, le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos fl),
        hs.hcur.trans h11.1.2, hnxt.trans h11.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hmuc
    rcases hmuc with ⟨⟨⟨⟨⟨_, hb2⟩, hfl1⟩, _⟩, hcne⟩, hq⟩
    generalize hget : trieGet d t nxt = opt at hq
    cases opt with
    | none => exact Bool.noConfusion hq
    | some q =>
      have hqm : q + 1 = m := Nat.beq_eq.mp hq
      have hfm1 : f (m - 1) = nxt := (hqm ▸ Nat.add_sub_cancel q 1 : m - 1 = q).symm ▸
        (lastOccBeforeFn_eq_some_spec f m nxt q
          (hs.hsome nxt (Nat.lt_of_le_of_lt hnxt_le hm_lt) q hget).2).2.1
      have hf2 := isVanEckFrom_muc_step_one_resonance f z_0 m h_rec
        (hqm ▸ Nat.succ_le_succ (Nat.zero_le q)) (Nat.le_of_lt (Nat.lt_succ_of_lt hs.hm))
        (fun h => Bool.noConfusion (hcne.symm.trans (Nat.beq_eq.mpr
          (hs.hcur.symm.trans (h.symm.trans hfm1))))) (hnxt.trans hfm1.symm)
      exact Or.inl ⟨m + 2, Nat.lt_add_of_pos_right (Nat.succ_pos 1),
        Nat.add_le_add_left (Nat.succ_le_succ hfl1) m, hf2.symm ▸ hb2⟩
}

lemma b07_f1_step_branch {bad : ℕ → Bool} {useTwoMUC b : Bool} {f : ℕ → ℕ}
    {d z_0 fl m cur nxt : ℕ} {t : VanEckTrie} {free free' : List ℕ}
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d) (hnxt_le : nxt ≤ m) (hnxt : f (m + 1) = nxt)
    (h_bnd : m + (fl + 1) ≤ 2 ^ d) (hs : R07Sub01.ValidOddTrie f d z_0 m cur t free)
    (hfr' : ∀ v < 2 ^ d, v ≠ 0 → v ≠ cur → trieGet d t v = none →
      ∀ p, lastOccBeforeFn f m v = some p → p ∈ free')
    (hsub : m + 1 + fl ≤ 2 ^ d → b = true →
      R07Sub01.ValidOddTrie f d z_0 (m + 1) nxt (trieSet d t cur m) free' →
      (∃ k, m + 1 < k ∧ k ≤ m + 1 + fl ∧ bad (f k) = true) ∨
        (∃ j, m + 1 ≤ j ∧ j < m + 1 + fl ∧ f j = 1 ∧ f (j + 1) = 1))
    (hbr : (if b07_f1_pruneStep bad useTwoMUC d fl m cur nxt t then true else b) = true) :
    (∃ k, m < k ∧ k ≤ m + (fl + 1) ∧ bad (f k) = true) ∨
      (∃ j, m ≤ j ∧ j < m + (fl + 1) ∧ f j = 1 ∧ f (j + 1) = 1) := by {
  cases hpr : b07_f1_pruneStep bad useTwoMUC d fl m cur nxt t with
  | true => exact b07_f1_pruneStep_sound h_rec hm_lt hnxt_le hnxt hs hpr
  | false =>
    rw [hpr, if_neg Bool.false_ne_true] at hbr
    have hadd : m + 1 + fl = m + (fl + 1) := (Nat.succ_add m fl).trans (Nat.add_succ m fl).symm
    exact (hsub (hadd.symm ▸ h_bnd) hbr (R07Sub01.validOddTrie_step f d z_0 m cur nxt t free
      free' h_rec hm_lt hs hnxt hfr')).imp
      (fun ⟨k, h1, h2, hb⟩ => ⟨k, Nat.lt_trans (Nat.lt_succ_self m) h1, hadd ▸ h2, hb⟩)
      (fun ⟨j, h1, h2, h11⟩ => ⟨j, Nat.le_of_succ_le h1, hadd ▸ h2, h11⟩)
}

/-- **Full Soundness**: `b07_f1_predTrieDFS = true` forces `bad (f k)` or a `(1, 1)` stutter. -/
theorem b07_f1_predTrieDFS_sound (bad : ℕ → Bool) (useTwoMUC : Bool) (f : ℕ → ℕ)
    (d z_0 : ℕ) (h_rec : IsVanEckFrom f z_0) (fuel : ℕ) :
    ∀ m cur t free, m + fuel ≤ 2 ^ d →
      b07_f1_predTrieDFS bad useTwoMUC d fuel m cur t free = true →
      R07Sub01.ValidOddTrie f d z_0 m cur t free →
      (∃ k, m < k ∧ k ≤ m + fuel ∧ bad (f k) = true) ∨
        (∃ j, m ≤ j ∧ j < m + fuel ∧ f j = 1 ∧ f (j + 1) = 1) := by {
  induction fuel with
  | zero => exact fun _ _ _ _ _ h => Bool.noConfusion h
  | succ fl ih =>
    intro m cur t free h_bnd h hs
    have hm_lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos fl)) h_bnd
    have hc_lt := Nat.lt_trans hs.hclt hm_lt
    have hr := hs.hcur ▸ h_rec m (Nat.le_of_lt hs.hm)
    have hfr0 := fun v hv hv0 (_ : v ≠ cur) hg p hp => hs.hmiss v hv hv0 hg p hp
    simp only [b07_f1_predTrieDFS, forceNat_eq] at h
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hgt] at h
      rw [(hs.hsome cur hc_lt q hgt).2] at hr
      exact b07_f1_step_branch h_rec hm_lt (Nat.sub_le m q) hr h_bnd hs hfr0 (ih _ _ _ _) h
    | none =>
      rw [hgt, Bool.and_eq_true] at h
      have hcnz : cur ≠ 0 := fun h0 => hs.h0.elim fun _ hz => nomatch ((h0 ▸ hgt).symm.trans hz)
      cases ho : lastOccBeforeFn f m cur with
      | none =>
        rw [ho] at hr
        exact b07_f1_step_branch h_rec hm_lt (Nat.zero_le m) hr h_bnd hs hfr0 (ih _ _ _ _) h.1
      | some p =>
        rw [ho] at hr
        exact b07_f1_step_branch h_rec hm_lt (Nat.sub_le m p) hr h_bnd hs
          (fun v hv hv0 hvc hg p' hp' => mem_removeFirst_of_ne p p' free
            (hs.hmiss v hv hv0 hg p' hp') (fun heq => hvc ((lastOccBeforeFn_eq_some_spec f m v
              p' hp').2.1.symm.trans (heq ▸ (lastOccBeforeFn_eq_some_spec f m cur p ho).2.1))))
          (ih _ _ _ _) (List.all_eq_true.mp h.2 p (hs.hmiss cur hc_lt hcnz hgt p ho))
}

/-- Discharges the `(1, 1)` stutter disjunct on any stutter-free sequence `f`. -/
theorem b07_f1_predTrieDFS_sound_no_stutter (bad : ℕ → Bool) (useTwoMUC : Bool)
    (f : ℕ → ℕ) (d z_0 fuel m cur : ℕ) (t : VanEckTrie) (free : List ℕ)
    (h_rec : IsVanEckFrom f z_0) (h_bnd : m + fuel ≤ 2 ^ d)
    (hno11 : ∀ j, m ≤ j → j < m + fuel → ¬ (f j = 1 ∧ f (j + 1) = 1))
    (h_cert : b07_f1_predTrieDFS bad useTwoMUC d fuel m cur t free = true)
    (hs : R07Sub01.ValidOddTrie f d z_0 m cur t free) :
    ∃ k, m < k ∧ k ≤ m + fuel ∧ bad (f k) = true := by {
  exact (b07_f1_predTrieDFS_sound bad useTwoMUC f d z_0 h_rec fuel m cur t free h_bnd h_cert
    hs).resolve_right (fun ⟨j, hj1, hj2, h11⟩ => hno11 j hj1 hj2 h11)
}

/-- Direct `vanEckNthTerm` hub specializing `b07_f1_predTrieDFS_sound_no_stutter`. -/
theorem b07_f1_predTrieDFS_sound_vanEck (bad : ℕ → Bool) (useTwoMUC : Bool)
    (d z_0 fuel m cur : ℕ) (t : VanEckTrie) (free : List ℕ) (h_bnd : m + fuel ≤ 2 ^ d)
    (h_cert : b07_f1_predTrieDFS bad useTwoMUC d fuel m cur t free = true)
    (hs : R07Sub01.ValidOddTrie vanEckNthTerm d z_0 m cur t free) :
    ∃ k, m < k ∧ k ≤ m + fuel ∧ bad (vanEckNthTerm k) = true := by {
  exact b07_f1_predTrieDFS_sound_no_stutter bad useTwoMUC vanEckNthTerm d z_0 fuel m cur t free
    (vanEckNthTerm_isVanEckFrom z_0) h_bnd (fun j _ _ => vanEck_no_stutter_one j) h_cert hs
}
