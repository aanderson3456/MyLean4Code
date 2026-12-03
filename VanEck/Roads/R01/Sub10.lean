import Roads.Road01_ZeroCutCertificates

/-!
# Sub-Road 01.10 — Deterministic Exhausted-Pool Runner (`trieDetBase`) Algebra & Exact Simulation

Structural algebra, exact `IsVanEckFrom` trajectory simulation, survival completeness, and
bounded-horizon `(X, Y, X)` collision forcing for Road 01's exhausted-pool runner `trieDetBase`
(`free = []`, covering `91%–94%` of zero-cut DFS states).
-/

namespace R01Sub10

/-- Deterministic next term emitted at `(m, cur, t)` when `free = []`. -/
def trieDetNext (d : ℕ) (base t : VanEckTrie) (m cur : ℕ) : ℕ :=
  match trieGet d t cur with
  | some q => m - q
  | none =>
    match trieGet d base cur with
    | some q => m - q
    | none => 0

/-- Single deterministic transition `(m, cur, t) ↦ (m + 1, nxt, trieSet d t cur m)`. -/
def trieDetStep (d : ℕ) (base : VanEckTrie) (st : ℕ × ℕ × VanEckTrie) : ℕ × ℕ × VanEckTrie :=
  (st.1 + 1, trieDetNext d base st.2.2 st.1 st.2.1, trieSet d st.2.2 st.2.1 st.1)

/-- Deterministic `steps`-horizon rollout iterating `trieDetStep d base`. -/
def trieDetRun (d : ℕ) (base : VanEckTrie) :
    ℕ → (ℕ × ℕ × VanEckTrie) → ℕ × ℕ × VanEckTrie
  | 0, st => st
  | steps + 1, st => trieDetRun d base steps (trieDetStep d base st)

/-- At `free = []`, `trieRefuteBase` is identically `trieDetBase` for every `fuel`. -/
theorem trieRefuteBase_nil_eq_trieDetBase (d : ℕ) (base : VanEckTrie)
    (fuel m cur : ℕ) (t : VanEckTrie) :
    trieRefuteBase d base fuel m cur t [] = trieDetBase d base fuel m cur t := by {
  cases fuel with
  | zero => rfl
  | succ _ => rfl
}

/-- Branch-free one-step unfolding of `trieDetBase` via `trieDetNext`. -/
lemma trieDetBase_succ_eq (d : ℕ) (base : VanEckTrie) (fuel m cur : ℕ) (t : VanEckTrie) :
    trieDetBase d base (fuel + 1) m cur t =
      if Nat.beq (trieDetNext d base t m cur) 2 then true
      else trieDetBase d base fuel (m + 1) (trieDetNext d base t m cur) (trieSet d t cur m) := by {
  cases hgt : trieGet d t cur with
  | some q =>
    simp only [trieDetBase, trieDetNext, hgt]
  | none =>
    cases hgb : trieGet d base cur with
    | some q =>
      simp only [trieDetBase, trieDetNext, hgt, hgb]
    | none =>
      simp only [trieDetBase, trieDetNext, hgt, hgb]
      rw [if_neg (by { decide })]
}

/-- Semigroup composition of the deterministic rollout `trieDetRun`. -/
theorem trieDetRun_add (d : ℕ) (base : VanEckTrie) (a b : ℕ) (st : ℕ × ℕ × VanEckTrie) :
    trieDetRun d base (a + b) st = trieDetRun d base b (trieDetRun d base a st) := by {
  induction a generalizing st with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (trieDetStep d base st)
}

/-- Exact Horizon-Split Composition Law: `a + b` steps of `trieDetBase` decompose into `a` steps
followed by `b` steps from `trieDetRun d base a (m, cur, t)`. -/
theorem trieDetBase_add_eq (d : ℕ) (base : VanEckTrie) (a b : ℕ) :
    ∀ (m cur : ℕ) (t : VanEckTrie),
      trieDetBase d base (a + b) m cur t =
        (trieDetBase d base a m cur t ||
          let st := trieDetRun d base a (m, cur, t)
          trieDetBase d base b st.1 st.2.1 st.2.2) := by {
  induction a with
  | zero =>
    intro m cur t
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    intro m cur t
    rw [Nat.succ_add, trieDetBase_succ_eq, trieDetBase_succ_eq]
    dsimp only [trieDetRun, trieDetStep]
    cases hb : Nat.beq (trieDetNext d base t m cur) 2 with
    | true => rw [if_pos rfl, if_pos rfl, Bool.true_or]
    | false =>
      rw [if_neg (by { decide }), if_neg (by { decide })]
      exact ih (m + 1) (trieDetNext d base t m cur) (trieSet d t cur m)
}

/-- Exact Non-Refutation Transitivity across split horizons `a + b`. -/
theorem trieDetBase_add_eq_false_iff (d : ℕ) (base : VanEckTrie) (a b m cur : ℕ)
    (t : VanEckTrie) :
    trieDetBase d base (a + b) m cur t = false ↔
      trieDetBase d base a m cur t = false ∧
        trieDetBase d base b (trieDetRun d base a (m, cur, t)).1
          (trieDetRun d base a (m, cur, t)).2.1
          (trieDetRun d base a (m, cur, t)).2.2 = false := by {
  rw [trieDetBase_add_eq]
  exact Bool.or_eq_false_iff
}

/-- Fuel Monotonicity of `trieDetBase`: refutation at `fuel₁` persists for all `fuel₂ ≥ fuel₁`. -/
theorem trieDetBase_mono_fuel (d : ℕ) (base : VanEckTrie) {fuel₁ fuel₂ : ℕ}
    (hle : fuel₁ ≤ fuel₂) (m cur : ℕ) (t : VanEckTrie)
    (h : trieDetBase d base fuel₁ m cur t = true) :
    trieDetBase d base fuel₂ m cur t = true := by {
  have hsplit : fuel₂ = fuel₁ + (fuel₂ - fuel₁) := (Nat.add_sub_of_le hle).symm
  rw [hsplit, trieDetBase_add_eq, h, Bool.true_or]
}

/-- Syntactic Rollout Characterization: `trieDetBase` returns `true` iff `2` appears in the
deterministic rollout `trieDetRun` at some step `1 ≤ k ≤ fuel`. -/
theorem trieDetBase_eq_true_iff_exists_run_two (d : ℕ) (base : VanEckTrie) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie),
      trieDetBase d base fuel m cur t = true ↔
        ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (trieDetRun d base k (m, cur, t)).2.1 = 2 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t
    simp only [trieDetBase, Bool.false_eq_true, false_iff]
    rintro ⟨k, hk1, hk0, _⟩
    omega
  | succ fl ih =>
    intro m cur t
    rw [trieDetBase_succ_eq]
    by_cases h2 : trieDetNext d base t m cur = 2
    · rw [Nat.beq_eq.mpr h2, if_pos rfl]
      exact ⟨fun _ => ⟨1, le_rfl, by { omega }, h2⟩, fun _ => rfl⟩
    · rw [nat_beq_false_of_ne _ _ h2, if_neg (by { decide }), ih]
      constructor
      · rintro ⟨k, hk1, hk_le, hk2⟩
        exact ⟨k + 1, by { omega }, by { omega }, hk2⟩
      · rintro ⟨k, hk1, hk_le, hk2⟩
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => exact False.elim (h2 hk2)
          | succ k'' => exact ⟨k'' + 1, by { omega }, by { omega }, hk2⟩
}

/-- Exact One-Step `IsVanEckFrom` Simulation: on any valid `free = []` state, `trieDetNext`
equals `f (m + 1)` and `trieDetStep` preserves `ValidTrieBaseState` unconditionally. -/
lemma trieDetStep_simulates (f : ℕ → ℕ) (d K z_0 m cur : ℕ) (base t : VanEckTrie)
    (h_rec : IsVanEckFrom f z_0) (hm_lt : m < 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t []) :
    f (m + 1) = trieDetNext d base t m cur ∧
      ValidTrieBaseState f d K z_0 (m + 1) (trieDetNext d base t m cur)
        base (trieSet d t cur m) [] := by {
  have hc_lt : cur < 2 ^ d := Nat.lt_trans hs.hcur_lt hm_lt
  have hfr := trieBase_preserve_free f d K z_0 m cur t [] hc_lt hs.hfree
  have hr := h_rec m (Nat.le_of_lt hs.hm)
  have hnxt : f (m + 1) = trieDetNext d base t m cur := by {
    dsimp only [trieDetNext]
    cases hgt : trieGet d t cur with
    | some q =>
      rw [hs.hcur, (hs.ht_some cur hc_lt q hgt).2] at hr
      exact hr
    | none =>
      have hcur_nz : cur ≠ 0 := fun hc0 => by {
        rcases hs.hzero with ⟨qz, hqz⟩
        rw [← hc0, hgt] at hqz
        nomatch hqz
      }
      have hocc_m := lastOccBeforeFn_split_cut f z_0 m cur (Nat.le_of_lt hs.hm)
        (hs.ht_none cur hc_lt hgt)
      have hocc_k := lastOccBeforeFn_eq_of_lt_bound f K z_0 cur hs.hk_le (fun p hp => by {
        by_contra hge
        nomatch hs.hfree cur hc_lt p hcur_nz hgt (by { omega }) hp
      })
      rw [hs.hcur, hocc_m, hocc_k, ← hs.hbase cur hc_lt hcur_nz] at hr
      cases hgb : trieGet d base cur with
      | some q =>
        rw [hgb] at hr
        exact hr
      | none =>
        rw [hgb] at hr
        exact hr
  }
  exact ⟨hnxt, validTrieBaseState_step f d K z_0 m cur _ base t [] [] h_rec hm_lt hs hnxt hfr⟩
}

/-- Exact Multi-Step Simulation: for every `k` with `m + k ≤ 2 ^ d`, `trieDetRun` computes the
exact term `f (m + k)` and preserves `ValidTrieBaseState` with `free = []`. -/
theorem trieDetRun_simulates (f : ℕ → ℕ) (d K z_0 : ℕ) (base : VanEckTrie)
    (h_rec : IsVanEckFrom f z_0) :
    ∀ (k m cur : ℕ) (t : VanEckTrie),
      m + k ≤ 2 ^ d →
      ValidTrieBaseState f d K z_0 m cur base t [] →
      let st := trieDetRun d base k (m, cur, t)
      st.1 = m + k ∧ st.2.1 = f (m + k) ∧
        ValidTrieBaseState f d K z_0 st.1 st.2.1 base st.2.2 [] := by {
  intro k
  induction k with
  | zero =>
    intro m cur t _ hs
    dsimp only [trieDetRun]
    rw [Nat.add_zero]
    exact ⟨rfl, hs.hcur.symm, hs⟩
  | succ k ih =>
    intro m cur t hbnd hs
    have hstep := trieDetStep_simulates f d K z_0 m cur base t h_rec (by { omega }) hs
    have hih := ih (m + 1) (trieDetNext d base t m cur) (trieSet d t cur m)
      (by { omega }) hstep.2
    dsimp only [trieDetRun, trieDetStep] at hih ⊢
    have hidx : m + 1 + k = m + (k + 1) := by { omega }
    rw [hidx] at hih
    exact hih
}

/-- Exhausted-Pool Trajectory Determinism: any two `IsVanEckFrom · z_0` sequences sharing a valid
`free = []` state `(m, cur, base, t)` agree identically on `[m, 2 ^ d]`. -/
theorem validTrieBaseState_nil_trajectory_unique (f₁ f₂ : ℕ → ℕ) (d K z_0 m cur k : ℕ)
    (base t : VanEckTrie) (h_rec₁ : IsVanEckFrom f₁ z_0) (h_rec₂ : IsVanEckFrom f₂ z_0)
    (hs₁ : ValidTrieBaseState f₁ d K z_0 m cur base t [])
    (hs₂ : ValidTrieBaseState f₂ d K z_0 m cur base t []) (hbnd : m + k ≤ 2 ^ d) :
    f₁ (m + k) = f₂ (m + k) := by {
  have h1 := (trieDetRun_simulates f₁ d K z_0 base h_rec₁ k m cur t hbnd hs₁).2.1
  have h2 := (trieDetRun_simulates f₂ d K z_0 base h_rec₂ k m cur t hbnd hs₂).2.1
  exact h1.symm.trans h2
}

/-- Soundness & Completeness of `trieDetBase`: refutation holds iff `f` hits `2` in
`(m, m + fuel]`. -/
theorem trieDetBase_eq_true_iff_hits_two (f : ℕ → ℕ) (d K z_0 fuel m cur : ℕ)
    (base t : VanEckTrie) (h_rec : IsVanEckFrom f z_0) (hbnd : m + fuel ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t []) :
    trieDetBase d base fuel m cur t = true ↔ ∃ n, m < n ∧ n ≤ m + fuel ∧ f n = 2 := by {
  constructor
  · intro h
    exact trieDetBase_sound f d K z_0 base h_rec fuel m cur t hbnd h hs
  · rintro ⟨n, hgt, hle, hn2⟩
    have hsim := trieDetRun_simulates f d K z_0 base h_rec (n - m) m cur t (by { omega }) hs
    have hidx : m + (n - m) = n := by { omega }
    have hrun2 : (trieDetRun d base (n - m) (m, cur, t)).2.1 = 2 := by {
      rw [hsim.2.1, hidx, hn2]
    }
    exact (trieDetBase_eq_true_iff_exists_run_two d base fuel m cur t).mpr
      ⟨n - m, by { omega }, by { omega }, hrun2⟩
}

/-- Exact Equivalence between `trieDetBase` Non-Refutation and `IsVanEckFrom` Trajectory Survival
over `fuel` steps (`(m, m + fuel]`). -/
theorem trieDetBase_eq_false_iff_survives (f : ℕ → ℕ) (d K z_0 fuel m cur : ℕ)
    (base t : VanEckTrie) (h_rec : IsVanEckFrom f z_0) (hbnd : m + fuel ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t []) :
    trieDetBase d base fuel m cur t = false ↔ ∀ n, m < n → n ≤ m + fuel → f n ≠ 2 := by {
  rw [← Bool.not_eq_true, trieDetBase_eq_true_iff_hits_two f d K z_0 fuel m cur base t h_rec hbnd
    hs]
  constructor
  · intro hnot n hgt hle hn2
    exact hnot ⟨n, hgt, hle, hn2⟩
  · rintro hall ⟨n, hgt, hle, hn2⟩
    exact hall n hgt hle hn2
}

/-- Pure-Trie `(X, Y, X) → 2` Collision Law: any distance-`2` repeat at rollout steps
`j, j + 1, j + 2` (`j + 3 ≤ fuel`) forces step `j + 3` to emit `2` and `trieDetBase = true`. -/
theorem trieDetRun_collision_forces_refutation (d : ℕ) (base : VanEckTrie)
    (fuel j m cur : ℕ) (t : VanEckTrie) (hle : j + 3 ≤ fuel)
    (hX_lt : (trieDetRun d base j (m, cur, t)).2.1 < 2 ^ d)
    (hY_lt : (trieDetRun d base (j + 1) (m, cur, t)).2.1 < 2 ^ d)
    (hYX : (trieDetRun d base (j + 1) (m, cur, t)).2.1 ≠
      (trieDetRun d base j (m, cur, t)).2.1)
    (hZX : (trieDetRun d base (j + 2) (m, cur, t)).2.1 =
      (trieDetRun d base j (m, cur, t)).2.1) :
    (trieDetRun d base (j + 3) (m, cur, t)).2.1 = 2 ∧
      trieDetBase d base fuel m cur t = true := by {
  rcases hst : trieDetRun d base j (m, cur, t) with ⟨mj, X, tj⟩
  rw [hst] at hX_lt hYX hZX
  rw [trieDetRun_add d base j 1 (m, cur, t), hst] at hY_lt hYX
  rw [trieDetRun_add d base j 2 (m, cur, t), hst] at hZX
  let Y := trieDetNext d base tj mj X
  have hY_def : (trieDetRun d base 1 (mj, X, tj)).2.1 = Y := rfl
  rw [hY_def] at hY_lt hYX
  let t1 := trieSet d tj X mj
  let t2 := trieSet d t1 Y (mj + 1)
  have hZ : trieDetNext d base t1 (mj + 1) Y = X := hZX
  have hg2 : trieGet d t2 X = some mj := by {
    dsimp only [t2, t1]
    rw [trieGet_trieSet d _ Y (mj + 1) X hY_lt hX_lt, if_neg hYX.symm,
      trieGet_trieSet d tj X mj X hX_lt hX_lt, if_pos rfl]
  }
  have h3 : (trieDetRun d base (j + 3) (m, cur, t)).2.1 = 2 := by {
    rw [trieDetRun_add d base j 3 (m, cur, t), hst]
    change trieDetNext d base t2 (mj + 1 + 1) (trieDetNext d base t1 (mj + 1) Y) = 2
    rw [hZ]
    dsimp only [trieDetNext]
    rw [hg2]
    dsimp only
    omega
  }
  exact ⟨h3, (trieDetBase_eq_true_iff_exists_run_two d base fuel m cur t).mpr
    ⟨j + 3, by { omega }, hle, h3⟩⟩
}

/-- Sharp First-Hit Decomposition of `trieDetBase`. -/
lemma trieDetBase_exists_first_hit (d : ℕ) (base : VanEckTrie) :
    ∀ (fuel m cur : ℕ) (t : VanEckTrie),
      trieDetBase d base fuel m cur t = true →
      ∃ k, 1 ≤ k ∧ k ≤ fuel ∧
        trieDetBase d base (k - 1) m cur t = false ∧
        (trieDetRun d base k (m, cur, t)).2.1 = 2 := by {
  intro fuel
  induction fuel with
  | zero =>
    intro m cur t h
    simp [trieDetBase] at h
  | succ fl ih =>
    intro m cur t h
    by_cases hfl : trieDetBase d base fl m cur t = true
    · rcases ih m cur t hfl with ⟨k, hk1, hkle, hkf, hk2⟩
      exact ⟨k, hk1, by { omega }, hkf, hk2⟩
    · rcases (trieDetBase_eq_true_iff_exists_run_two d base (fl + 1) m cur t).mp h with
        ⟨j, hj1, hjle, hj2⟩
      have hjeq : j = fl + 1 := by {
        by_contra hne
        exact hfl ((trieDetBase_eq_true_iff_exists_run_two d base fl m cur t).mpr
          ⟨j, hj1, by { omega }, hj2⟩)
      }
      subst hjeq
      exact ⟨fl + 1, by { omega }, le_rfl, Bool.eq_false_iff.mpr hfl, hj2⟩
}

/-- Bounded-Horizon Collision Forcing on `IsVanEckFrom` Trajectories: when `2` appears in the
deterministic rollout (`trieDetBase = true`), there is a sharp first-hit horizon `1 ≤ k ≤ fuel`
where `f` survives `2`-free on `(m, m + k)` and suffers an exact `(X, Y, X)` collision at
`m + k - 1` forcing `f (m + k) = 2`. -/
theorem trieDetBase_forces_bounded_collision (f : ℕ → ℕ) (d K z_0 fuel m cur : ℕ)
    (base t : VanEckTrie) (h_rec : IsVanEckFrom f z_0) (hbnd : m + fuel ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t [])
    (h : trieDetBase d base fuel m cur t = true) :
    ∃ k, 1 ≤ k ∧ k ≤ fuel ∧
      (∀ n, m < n → n < m + k → f n ≠ 2) ∧
      2 ≤ m + k - 1 ∧
      f (m + k - 3) = f (m + k - 1) ∧
      f (m + k - 2) ≠ f (m + k - 1) ∧
      f (m + k) = 2 := by {
  rcases trieDetBase_exists_first_hit d base fuel m cur t h with ⟨k, hk1, hkle, hkf, hk2⟩
  have hsurv := (trieDetBase_eq_false_iff_survives f d K z_0 (k - 1) m cur base t h_rec
    (by { omega }) hs).mp hkf
  have hsim := trieDetRun_simulates f d K z_0 base h_rec k m cur t (by { omega }) hs
  have hfk2 : f (m + k) = 2 := hsim.2.1.symm.trans hk2
  have hm_pos := hs.hm
  have hidx_succ : (m + k - 1) + 1 = m + k := by { omega }
  have hfk2' : f ((m + k - 1) + 1) = 2 := by { rw [hidx_succ, hfk2] }
  have hlink := isVanEckFrom_pos_link f z_0 (m + k - 1) h_rec (by { omega }) (by { omega })
  have hsub3 : m + k - 1 - f ((m + k - 1) + 1) = m + k - 3 := by {
    rw [hfk2']
    omega
  }
  have heq : f (m + k - 3) = f (m + k - 1) := by {
    rw [← hsub3]
    exact hlink.2.1
  }
  have hne : f (m + k - 2) ≠ f (m + k - 1) :=
    hlink.2.2 (m + k - 2) (by {
      rw [hsub3]
      omega
    }) (by { omega })
  exact ⟨k, hk1, hkle, fun n hn1 hn2 => hsurv n hn1 (by { omega }), by { omega }, heq, hne, hfk2⟩
}

/-- Exact Bidirectional Characterization of `trieDetBase` via Window `(X, Y, X)` Collisions. -/
theorem trieDetBase_eq_true_iff_collision_in_window (f : ℕ → ℕ) (d K z_0 fuel m cur : ℕ)
    (base t : VanEckTrie) (h_rec : IsVanEckFrom f z_0) (hbnd : m + fuel ≤ 2 ^ d)
    (hs : ValidTrieBaseState f d K z_0 m cur base t []) :
    trieDetBase d base fuel m cur t = true ↔
      ∃ n, m ≤ n ∧ n + 1 ≤ m + fuel ∧ 2 ≤ n ∧ f (n - 2) = f n ∧ f (n - 1) ≠ f n := by {
  constructor
  · intro h
    rcases trieDetBase_forces_bounded_collision f d K z_0 fuel m cur base t h_rec hbnd hs h with
      ⟨k, hk1, hkle, _, hge2, heq, hne, _⟩
    have h3 : (m + k - 1) - 2 = m + k - 3 := by { omega }
    have h2 : (m + k - 1) - 1 = m + k - 2 := by { omega }
    exact ⟨m + k - 1, by { omega }, by { omega }, hge2, h3.symm ▸ heq, h2.symm ▸ hne⟩
  · rintro ⟨n, hmn, hnle, hge2, heq, hne⟩
    have hm_pos := hs.hm
    have h1 : (n - 1) - 1 = n - 2 := by { omega }
    have h2 : (n - 1) + 1 = n := by { omega }
    have h3 : (n - 1) + 2 = n + 1 := by { omega }
    have hne' : f ((n - 1) - 1) ≠ f (n - 1) := by {
      rw [h1]
      exact fun h => hne (heq.symm.trans h).symm
    }
    have heq' : f ((n - 1) + 1) = f ((n - 1) - 1) := by {
      rw [h1, h2]
      exact heq.symm
    }
    have hres := isVanEckFrom_muc_step_one_resonance f z_0 (n - 1) h_rec (by { omega })
      (by { omega }) hne' heq'
    rw [h3] at hres
    exact (trieDetBase_eq_true_iff_hits_two f d K z_0 fuel m cur base t h_rec hbnd hs).mpr
      ⟨n + 1, by { omega }, hnle, hres⟩
}

end R01Sub10
