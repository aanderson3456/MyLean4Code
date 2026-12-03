/- Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT -/
import Roads.Road06_OnesZerosTwosTriad

/-! # Sub-Road 06.07: Value Multiplicity vs Zero Count & Per-Value `ReturnForestFrom` Bounds
Audits `ZeroDominates.lean` (`n ≤ 200,000`: `#0 = 29,242` vs `#6 = 11,042`), proves an `M_0 = 3`
`IsVanEckFrom` counterexample, and proves ceiling, telescoping, and `O(√(N - A))` bounds. -/

namespace R06Sub07

def valOccIdx (g : ℕ → ℕ) (v A N : ℕ) : Finset ℕ := (Finset.Ico A N).filter (fun m => g m = v)
def emittedPosGaps (g : ℕ → ℕ) (v A N : ℕ) : Finset ℕ :=
  ((valOccIdx g v A N).filter (fun m => 0 < g (m + 1))).image (fun m => g (m + 1))
def constOneFromTwo (n : ℕ) : ℕ := if n < 2 then 0 else 1

/-- Formal `IsVanEckFrom` counterexample (`M_0 = 3`, `f 0 = 0, f 1 = 0, f 2 = 1`): `#0 = 2 < #1`. -/
theorem zeroDominates_isVanEckFrom_counterexample :
    constOneFromTwo 0 = 0 ∧ constOneFromTwo 1 = 0 ∧ constOneFromTwo 2 = 1 ∧
      IsVanEckFrom constOneFromTwo 3 ∧ (∀ n, constOneFromTwo n ≠ 2) ∧
      (∀ N ≥ 2, (valOccIdx constOneFromTwo 0 0 N).card = 2 ∧
        (valOccIdx constOneFromTwo 1 0 N).card = N - 2) ∧
      ∀ N ≥ 5, (valOccIdx constOneFromTwo 0 0 N).card <
        (valOccIdx constOneFromTwo 1 0 N).card := by {
  have h_cnt : ∀ N ≥ 2, (valOccIdx constOneFromTwo 0 0 N).card = 2 ∧
      (valOccIdx constOneFromTwo 1 0 N).card = N - 2 := fun N hN => by {
    have h0 : valOccIdx constOneFromTwo 0 0 N = Finset.Ico 0 2 := Finset.ext fun k => by {
      rcases k with _ | _ | k
      · simp [valOccIdx, constOneFromTwo, (by { omega } : 0 < N)]
      · simp [valOccIdx, constOneFromTwo, (by { omega } : 1 < N)]
      · simp [valOccIdx, constOneFromTwo] }
    have h1 : valOccIdx constOneFromTwo 1 0 N = Finset.Ico 2 N := Finset.ext fun k => by {
      rcases k with _ | _ | k
      · simp [valOccIdx, constOneFromTwo]
      · simp [valOccIdx, constOneFromTwo]
      · simp [valOccIdx, constOneFromTwo] }
    rw [h0, h1, Nat.card_Ico, Nat.card_Ico]
    exact ⟨rfl, rfl⟩ }
  refine ⟨rfl, rfl, rfl, fun m hm => ?_,
    fun n => if hn : n < 2 then by { simp [constOneFromTwo, hn] }
      else by { simp [constOneFromTwo, hn] }, h_cnt,
    fun N hN => (h_cnt N (by { omega })).1.symm ▸ (h_cnt N (by { omega })).2.symm ▸
      (by { omega } : 2 < N - 2)⟩
  have hocc := lastOccBeforeFn_eq_some_of_prev constOneFromTwo m (m - 1) 1 (by { omega })
    (if_neg (by { omega })) (fun _ hk1 hk2 => by { omega })
  have ⟨hr, hm1⟩ : constOneFromTwo (m + 1) = 1 ∧ constOneFromTwo m = 1 :=
    ⟨if_neg (by { omega }), if_neg (by { omega })⟩
  rw [hr, hm1, hocc]
  exact (by { omega } : 1 = m - (m - 1))
}

/-- Refutes `count_zero_eq_distinct`, shows `[4, 8)` failure, and bridges `(vanEck n).count`. -/
lemma vanEck_count_and_zeroDominates_audit :
    (vanEck 1).count 0 ≠ (List.eraseDups (vanEck 1)).length ∧
      (vanEck 1).count 0 ≠ (vanEck 1).dedup.length ∧
      (valOccIdx vanEckNthTerm 0 4 8).card < (valOccIdx vanEckNthTerm 2 4 8).card ∧
      ∀ n v, (vanEck n).count v = (valOccIdx vanEckNthTerm v 0 (n + 1)).card := by {
  refine ⟨by { decide }, by { decide }, by { decide }, fun n => ?_⟩
  induction n with
  | zero =>
    intro v
    by_cases hv : v = 0
    · rw [hv]
      rfl
    · change [0].count v = _
      rw [List.count_eq_zero.mpr (fun hm => hv (List.mem_singleton.mp hm))]
      refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m hm => ?_)).symm
      rw [Nat.lt_one_iff.mp (Finset.mem_Ico.mp hm).2]
      exact Ne.symm hv
  | succ k ih =>
    intro v
    have happ : vanEck (k + 1) = vanEck k ++ [vanEckNthTerm (k + 1)] :=
      congrArg (fun x => vanEck k ++ [x]) (list_nth_VE_eq_VE_next k).symm
    have hrhs : valOccIdx vanEckNthTerm v 0 (k + 1 + 1) =
        (insert (k + 1) (Finset.Ico 0 (k + 1))).filter (fun m => vanEckNthTerm m = v) := by {
      rw [valOccIdx, ← Finset.range_eq_Ico, Finset.range_add_one, Finset.range_eq_Ico] }
    rw [happ, List.count_append, ih v, hrhs, Finset.filter_insert, ← valOccIdx]
    by_cases hv : vanEckNthTerm (k + 1) = v
    · rw [if_pos hv, hv, Finset.card_insert_of_notMem (by { simp [valOccIdx] })]
      simp
    · simp [hv]
}

/-- Unconditional ceiling bound `#occ(v) ≤ (N - A + d_min - 1) / d_min` for `v`-gaps `≥ d_min`. -/
theorem valOccIdx_card_le_div_of_min_gap (g : ℕ → ℕ) (v A N d_min : ℕ) (hd : 1 ≤ d_min)
    (h_gap : ∀ p q, A ≤ p → p < q → q < N → g p = v → g q = v → d_min ≤ q - p) :
    (valOccIdx g v A N).card ≤ (N - A + d_min - 1) / d_min := by {
  have hlt_ne : ∀ a ∈ valOccIdx g v A N, ∀ b ∈ valOccIdx g v A N, a < b →
      (a - A) / d_min ≠ (b - A) / d_min := fun a ha b hb hab heq => by {
    have ⟨ha_dm, hb_dm⟩ := And.intro (Nat.div_add_mod (a - A) d_min) (Nat.div_add_mod (b - A) d_min)
    have hb_mod := Nat.mod_lt (b - A) (by { omega } : 0 < d_min)
    have ⟨hai, hbi⟩ := And.intro (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1)
    rw [heq] at ha_dm
    exact absurd (h_gap a b hai.1 hab hbi.2 (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2) (by { omega }) }
  have h_inj : Set.InjOn (fun p => (p - A) / d_min) (valOccIdx g v A N) := fun p hp q hq heq =>
    (lt_trichotomy p q).elim (fun h => absurd heq (hlt_ne p hp q hq h))
      (fun h => h.elim id (fun h => absurd heq.symm (hlt_ne q hq p hp h)))
  have h_sub : (valOccIdx g v A N).image (fun p => (p - A) / d_min) ⊆
      Finset.range ((N - A + d_min - 1) / d_min) := fun k hk => by {
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hpi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    have ⟨hp_dm, hM_dm⟩ := And.intro (Nat.div_add_mod (p - A) d_min)
      (Nat.div_add_mod (N - A + d_min - 1) d_min)
    have hM_mod := Nat.mod_lt (N - A + d_min - 1) (by { omega } : 0 < d_min)
    exact Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left
      (by { omega } : d_min * ((p - A) / d_min) < d_min * ((N - A + d_min - 1) / d_min))) }
  rw [← Finset.card_image_of_injOn h_inj, ← Finset.card_range ((N - A + d_min - 1) / d_min)]
  exact Finset.card_le_card h_sub
}

/-- Back-pointer bijection `m ↦ m - g (m + 1)` from `S.erase min'` onto `S.erase max'`. -/
lemma valOccIdx_erase_min_backPtr_spec (g : ℕ → ℕ) (M_0 v A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hne : (valOccIdx g v A N).Nonempty) :
    (∀ m ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne), 0 < g (m + 1) ∧
      g (m + 1) ≤ m ∧ m - g (m + 1) ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).max' hne)) ∧
    ∀ p ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).max' hne),
      ∃ m ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne), m - g (m + 1) = p := by {
  have ⟨hm0_f, hml_f⟩ := And.intro (Finset.mem_filter.mp (Finset.min'_mem (valOccIdx g v A N) hne))
    (Finset.mem_filter.mp (Finset.max'_mem (valOccIdx g v A N) hne))
  have hml_i := Finset.mem_Ico.mp hml_f.1
  refine ⟨fun m hm => ?_, fun p hp => ?_⟩
  · have hmf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)
    have ⟨hmi, hm0_i, hm_le⟩ := And.intro (Finset.mem_Ico.mp hmf.1) (And.intro
      (Finset.mem_Ico.mp hm0_f.1) (Finset.le_max' _ m (Finset.mem_of_mem_erase hm)))
    have hgt := lt_of_le_of_ne (Finset.min'_le _ m (Finset.mem_of_mem_erase hm))
      (Finset.ne_of_mem_erase hm).symm
    have hpos := (isVanEckFrom_pos_iff_seen g M_0 m h_rec (by { omega })).mpr
      ⟨_, hgt, hm0_f.2.trans hmf.2.symm⟩
    have hl := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) hpos
    have hge : (valOccIdx g v A N).min' hne ≤ m - g (m + 1) := by_contra fun hlt =>
      hl.2.2 _ (by { omega }) hgt (hm0_f.2.trans hmf.2.symm)
    exact ⟨hpos, hl.1, Finset.mem_erase.mpr ⟨by { omega }, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hl.2.1.trans hmf.2⟩⟩⟩
  · have hpf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
    have ⟨hpi, hmin_le⟩ := And.intro (Finset.mem_Ico.mp hpf.1)
      (Finset.min'_le (valOccIdx g v A N) p (Finset.mem_of_mem_erase hp))
    have hlt := lt_of_le_of_ne (Finset.le_max' _ p (Finset.mem_of_mem_erase hp))
      (Finset.ne_of_mem_erase hp)
    rcases exists_next_occ_from g p A N ⟨_, hlt, hml_i.1, hml_i.2, hml_f.2.trans hpf.2.symm⟩ with
      ⟨q, hpq, hAq, hqN, hq_eq, hq_min⟩
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec (by { omega }) hpq hq_eq.symm
      (fun k hpk hkq => hq_eq ▸ hq_min k hpk (by { omega }) hkq)
    exact ⟨q, Finset.mem_erase.mpr ⟨by { omega }, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hAq, hqN⟩, hq_eq.trans hpf.2⟩⟩, by { omega }⟩
}

/-- Exact per-value `ReturnForestFrom` telescoping law `∑_{S \ {min}} g(m + 1) = max S - min S`. -/
theorem valOccIdx_erase_min_telescoping_eq (g : ℕ → ℕ) (M_0 v A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hne : (valOccIdx g v A N).Nonempty) :
    ∑ m ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne), g (m + 1) =
      (valOccIdx g v A N).max' hne - (valOccIdx g v A N).min' hne := by {
  have hsp := valOccIdx_erase_min_backPtr_spec g M_0 v A N h_rec hA hne
  have h_bij : ∑ m ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne),
      ((m - g (m + 1) : ℕ) : ℤ) = ∑ p ∈ (valOccIdx g v A N).erase (_), (p : ℤ) :=
    Finset.sum_nbij (fun m => m - g (m + 1)) (fun m hm => (hsp.1 m hm).2.2)
      (fun m_1 hm_1 m_2 hm_2 heq => by {
        have ⟨i1, i2⟩ := And.intro
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm_1)).1)
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm_2)).1)
        exact isVanEckFrom_backPtr_inj g M_0 m_1 m_2 h_rec (by { omega }) (by { omega })
          (hsp.1 m_1 hm_1).1 (hsp.1 m_2 hm_2).1 heq })
      (fun p hp => by {
        rcases hsp.2 p (Finset.mem_coe.mp hp) with ⟨m, hm, heq⟩
        exact ⟨m, Finset.mem_coe.mpr hm, heq⟩ }) (fun _ _ => rfl)
  have h_diff : ∑ m ∈ (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne), (g (m + 1) : ℤ) =
      ∑ m ∈ (valOccIdx g v A N).erase (_), ((m : ℤ) - ((m - g (m + 1) : ℕ) : ℤ)) :=
    Finset.sum_congr rfl (fun m hm => by { exact Int.ofNat_sub (hsp.1 m hm).2.1 ▸ by { ring } })
  have ⟨he_min, he_max⟩ := And.intro
    (Finset.sum_erase_add (valOccIdx g v A N) (fun k => (k : ℤ)) (Finset.min'_mem _ hne))
    (Finset.sum_erase_add (valOccIdx g v A N) (fun k => (k : ℤ)) (Finset.max'_mem _ hne))
  rw [Finset.sum_sub_distrib, h_bij] at h_diff
  dsimp only at he_min he_max
  zify [Finset.min'_le (valOccIdx g v A N) _ (Finset.max'_mem _ hne)]
  linarith
}

/-- Collision-free `#occ(v)` vs distinct gaps emitted at `occ(v) + 1`. -/
theorem valOccIdx_collisionFree_distinct_gaps_eq (g : ℕ → ℕ) (M_0 v A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_inj : Set.InjOn (fun m => g (m + 1)) (valOccIdx g v A N)) :
    ((valOccIdx g v A N).image (fun m => g (m + 1))).card = (valOccIdx g v A N).card ∧
      ((valOccIdx g v A N).Nonempty →
        ((∃ i < A, g i = v) → (valOccIdx g v A N).card = (emittedPosGaps g v A N).card) ∧
        ((∀ i < A, g i ≠ v) → (valOccIdx g v A N).card = (emittedPosGaps g v A N).card + 1)) := by {
  have h_pos_card : (emittedPosGaps g v A N).card =
      ((valOccIdx g v A N).filter (fun m => 0 < g (m + 1))).card :=
    Finset.card_image_of_injOn (h_inj.mono (Finset.filter_subset _ _))
  refine ⟨Finset.card_image_of_injOn h_inj, fun hne => ?_⟩
  have hsp := (valOccIdx_erase_min_backPtr_spec g M_0 v A N h_rec hA hne).1
  have hm0_mem := Finset.min'_mem (valOccIdx g v A N) hne
  have ⟨hm0_f, hm0_i⟩ := And.intro (Finset.mem_filter.mp hm0_mem)
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hm0_mem).1)
  refine ⟨fun ⟨i, hiA, hiv⟩ => ?_, fun h_new => ?_⟩
  · have hm0_pos := (isVanEckFrom_pos_iff_seen g M_0 _ h_rec (by { omega })).mpr
      ⟨i, by { omega }, hiv.trans hm0_f.2.symm⟩
    rw [h_pos_card, Finset.filter_true_of_mem (fun m hm => if heq : m = (valOccIdx g v A N).min' hne
      then heq ▸ hm0_pos else (hsp m (Finset.mem_erase.mpr ⟨heq, hm⟩)).1)]
  · have hm0_z : g ((valOccIdx g v A N).min' hne + 1) = 0 :=
      (isVanEckFrom_zero_iff_first_occ g M_0 _ h_rec (by { omega })).mpr
        (fun i hi hgi => if hiA : i < A then h_new i hiA (hgi.trans hm0_f.2)
          else absurd (Finset.min'_le (valOccIdx g v A N) i (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hgi.trans hm0_f.2⟩)) (by { omega }))
    have h_er : (valOccIdx g v A N).filter (fun m => 0 < g (m + 1)) =
        (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne) := Finset.ext fun m =>
      ⟨fun hm => Finset.mem_erase.mpr ⟨fun heq => (heq.symm ▸
        (by { omega } : ¬ 0 < g ((valOccIdx g v A N).min' hne + 1))) (Finset.mem_filter.mp hm).2,
        (Finset.mem_filter.mp hm).1⟩,
        fun hm => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hm, (hsp m hm).1⟩⟩
    rw [h_pos_card, h_er, Finset.card_erase_of_mem hm0_mem]
    exact (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
}

/-- Sum of `k` distinct positive naturals satisfies `k * (k + 1) ≤ 2 * ∑ V`. -/
lemma finset_sum_pos_quad_lower (V : Finset ℕ) (hV : ∀ x ∈ V, 1 ≤ x) :
    V.card * (V.card + 1) ≤ 2 * ∑ x ∈ V, x := by {
  induction hc : V.card using Nat.strong_induction_on generalizing V with
  | h k ih =>
    cases k with
    | zero => omega
    | succ m =>
      have hne : V.Nonempty := Finset.card_pos.mp (by { omega })
      have hx : V.max' hne ∈ V := Finset.max'_mem V hne
      have hc_le : V.card ≤ (Finset.Icc 1 (V.max' hne)).card := Finset.card_le_card
        (fun v hv => Finset.mem_Icc.mpr ⟨hV v hv, Finset.le_max' V v hv⟩)
      simp only [Nat.card_Icc] at hc_le
      have hc' : (V.erase (V.max' hne)).card = m :=
        (Finset.card_erase_of_mem hx).trans (by { omega })
      have h_ih := ih m (by { omega }) (V.erase (V.max' hne))
        (fun v hv => hV v (Finset.mem_of_mem_erase hv)) hc'
      have hx_ge : m + 1 ≤ V.max' hne := by { omega }
      rw [← Finset.add_sum_erase V (fun y => y) hx]
      nlinarith
}

/-- Collision-free `O(√(N - A))` cap `#occ * (#occ - 1) ≤ 2 * (N - 1 - A)`. -/
theorem valOccIdx_collisionFree_quad_bound (g : ℕ → ℕ) (M_0 v A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (h_inj : Set.InjOn (fun m => g (m + 1)) (valOccIdx g v A N)) :
    (valOccIdx g v A N).card * ((valOccIdx g v A N).card - 1) ≤ 2 * (N - 1 - A) := by {
  by_cases hne : (valOccIdx g v A N).Nonempty
  · have hsp := (valOccIdx_erase_min_backPtr_spec g M_0 v A N h_rec hA hne).1
    have htel := valOccIdx_erase_min_telescoping_eq g M_0 v A N h_rec hA hne
    let S' := (valOccIdx g v A N).erase ((valOccIdx g v A N).min' hne)
    have hinj' : Set.InjOn (fun m => g (m + 1)) S' := h_inj.mono (Finset.erase_subset _ _)
    have hlow := finset_sum_pos_quad_lower (S'.image (fun m => g (m + 1))) fun x hx => by {
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact (hsp m hm).1 }
    rw [Finset.card_image_of_injOn hinj', Finset.sum_image hinj'] at hlow
    dsimp only [S'] at hlow
    rw [htel, Finset.card_erase_of_mem (Finset.min'_mem _ hne)] at hlow
    have ⟨hc_pos, hmin_i, hmax_i⟩ := And.intro (Finset.card_pos.mpr hne) (And.intro
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1))
    rw [Nat.sub_add_cancel hc_pos, mul_comm] at hlow
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega
}

/-- Master `(vanEck n).count v` ceiling, distinct-gap, and `count * (count - 1) ≤ 2 * n` bounds. -/
theorem vanEck_count_master_bounds (n v d_min : ℕ) (hd : 1 ≤ d_min) :
    ((∀ p q, p < q → q ≤ n → vanEckNthTerm p = v → vanEckNthTerm q = v → d_min ≤ q - p) →
      (vanEck n).count v ≤ (n + d_min) / d_min) ∧
    (Set.InjOn (fun m => vanEckNthTerm (m + 1)) (valOccIdx vanEckNthTerm v 0 (n + 1)) →
      (0 < (vanEck n).count v →
        (vanEck n).count v = (emittedPosGaps vanEckNthTerm v 0 (n + 1)).card + 1) ∧
      (vanEck n).count v * ((vanEck n).count v - 1) ≤ 2 * n) := by {
  rw [vanEck_count_and_zeroDominates_audit.2.2.2 n v]
  refine ⟨fun hgap => (by { omega } : n + 1 - 0 + d_min - 1 = n + d_min) ▸
      valOccIdx_card_le_div_of_min_gap vanEckNthTerm v 0 (n + 1) d_min hd
        (fun p q _ hpq hqn vp vq => hgap p q hpq (by { omega }) vp vq),
    fun hinj => ⟨fun hpos => ((valOccIdx_collisionFree_distinct_gaps_eq vanEckNthTerm 0 v 0 (n + 1)
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0) hinj).2
      (Finset.card_pos.mp hpos)).2 (fun _ hi => by { omega }),
    valOccIdx_collisionFree_quad_bound vanEckNthTerm 0 v 0 (n + 1)
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0) hinj⟩⟩
}

end R06Sub07
