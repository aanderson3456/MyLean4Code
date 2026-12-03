/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 07.10: Equivalence & Defect Bridges (`InfinitePosEvens`, `OnlyOddsAndZerosFrom`, `≤ E`).
-/
import Roads.Road07_ParityCascadeAndEvens
import Roads.Road08_DormancyAndGrowthJump

namespace R07Sub10

/-- `InfinitePosEvensFrom a` asserts that `a` emits infinitely many positive even terms. -/
def InfinitePosEvensFrom (a : ℕ → ℕ) : Prop := ∀ N, ∃ m > N, 0 < a m ∧ a m % 2 = 0

/-- Window indices `m ∈ [A, N)` emitting `g (m + 1) = 2` vs even gaps `g (m + 1) ≥ 4`. -/
def fromTwoGapIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => g (m + 1) = 2)

/-- Window indices `m ∈ [A, N)` emitting an even return gap `g (m + 1) ≥ 4`. -/
def fromEvenGeFourGapIdx (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (Finset.Ico A N).filter (fun m => 4 ≤ g (m + 1) ∧ g (m + 1) % 2 = 0)

/-- One-step right-endpoint expansion of card and `(-1)^m` sum on `(Finset.Ico A K).filter p`. -/
lemma ico_filter_succ_step (p : ℕ → Prop) [DecidablePred p] {A K : ℕ} (hAK : A ≤ K) :
    ((Finset.Ico A (K + 1)).filter p).card =
        ((Finset.Ico A K).filter p).card + (if p K then 1 else 0) ∧
      ∑ m ∈ (Finset.Ico A (K + 1)).filter p, (-1 : ℤ) ^ m =
        ∑ m ∈ (Finset.Ico A K).filter p, (-1 : ℤ) ^ m + (if p K then (-1 : ℤ) ^ K else 0) := by {
  have hnot : K ∉ (Finset.Ico A K).filter p := fun hm =>
    absurd (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2 (lt_irrefl K)
  have hico : Finset.Ico A (K + 1) = insert K (Finset.Ico A K) := Finset.ext fun m =>
    ⟨fun hm => by {
      have hmb := Finset.mem_Ico.mp hm
      exact if heq : m = K then Finset.mem_insert.mpr (Or.inl heq)
        else Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hmb.1, by { omega }⟩)
    }, fun hm => by {
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Finset.mem_Ico.mpr ⟨hAK, by { omega }⟩
      · have hmb := Finset.mem_Ico.mp hm'
        exact Finset.mem_Ico.mpr ⟨hmb.1, by { omega }⟩
    }⟩
  rw [hico, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot, add_comm ((-1 : ℤ) ^ K)]
    exact ⟨rfl, rfl⟩
  · exact ⟨(Nat.add_zero _).symm, (add_zero _).symm⟩
}

/-- Universal equivalences: `InfinitePosEvensFrom`, `OnlyOddsAndZerosFrom`, & even-defect bounds. -/
theorem infinitePosEvensFrom_iff_not_onlyOdds_and_defect_unbounded (a : ℕ → ℕ) :
    ((∀ N, ∃ m > N, 0 < a m ∧ a m % 2 = 0) ↔ ¬ ∃ N_0, OnlyOddsAndZerosFrom a N_0) ∧
      ((∃ N_0, OnlyOddsAndZerosFrom a N_0) ↔ ∀ A, ∃ E, ∀ N, (fromPosEvenGapIdx a A N).card ≤ E) ∧
      ((∃ N_0, OnlyOddsAndZerosFrom a N_0) ↔ ∃ A E, ∀ N, (fromPosEvenGapIdx a A N).card ≤ E) ∧
      (InfinitePosEvensFrom a ↔ ∀ A E, ∃ N, E < (fromPosEvenGapIdx a A N).card) := by {
  have h1 : (∀ N, ∃ m > N, 0 < a m ∧ a m % 2 = 0) ↔ ¬ ∃ N_0, OnlyOddsAndZerosFrom a N_0 :=
    ⟨fun h ⟨N_0, ho⟩ => Exists.elim (h N_0) fun m ⟨hm, hp, hev⟩ =>
      (ho m hm).elim (fun hz => by { omega }) (fun hod => by { omega }),
    fun hnot N => by_contra fun hnone => hnot ⟨N, fun m hm => if h0 : a m = 0 then Or.inl h0
      else Or.inr (by_contra fun hno => hnone ⟨m, hm, by { omega }, by { omega }⟩)⟩⟩
  have h_bdd : (∃ N_0, OnlyOddsAndZerosFrom a N_0) →
      ∀ A, ∃ E, ∀ N, (fromPosEvenGapIdx a A N).card ≤ E := fun ⟨N_0, ho⟩ A => ⟨N_0, fun N =>
    (Finset.card_le_card fun m hm => Finset.mem_range.mpr (by_contra fun hge =>
      (ho (m + 1) (by { omega })).elim
        (fun hz => absurd (Finset.mem_filter.mp hm).2.1 (by { omega }))
        (fun hod => absurd (Finset.mem_filter.mp hm).2.2 (by { omega })))).trans_eq
      (Finset.card_range N_0)⟩
  have h_unb : (∃ A E, ∀ N, (fromPosEvenGapIdx a A N).card ≤ E) →
      ∃ N_0, OnlyOddsAndZerosFrom a N_0 := fun ⟨A, E, hAE⟩ => by_contra fun hnot => by {
    have hgrow : ∀ k, ∃ N ≥ A, k ≤ (fromPosEvenGapIdx a A N).card := fun k => by {
      induction k with
      | zero => exact ⟨A, le_rfl, Nat.zero_le _⟩
      | succ k ih =>
        rcases ih with ⟨N, hAN, hk⟩
        rcases h1.mpr hnot N with ⟨m, hmN, hp, hev⟩
        have hnm : m - 1 ∉ fromPosEvenGapIdx a A N := fun hmem =>
          absurd (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2 (by { omega })
        have hins : insert (m - 1) (fromPosEvenGapIdx a A N) ⊆ fromPosEvenGapIdx a A m :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨by { omega }, by { omega }⟩, (congrArg a (by { omega } : (m - 1) + 1 = m)).symm ▸
              (⟨hp, hev⟩ : 0 < a m ∧ a m % 2 = 0)⟩,
            Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by { omega }))⟩
        have hc := (Finset.card_insert_of_notMem hnm) ▸ Finset.card_le_card hins
        exact ⟨m, by { omega }, by { omega }⟩
    }
    exact Exists.elim (hgrow (E + 1)) fun N ⟨_, hgt⟩ => absurd (hAE N) (by { omega })
  }
  exact ⟨h1, ⟨h_bdd, fun h => h_unb ⟨0, h 0⟩⟩, ⟨fun h => ⟨0, h_bdd h 0⟩, h_unb⟩,
    ⟨fun h A E => by_contra fun hle => h1.mp h (h_unb ⟨A, E, fun N => le_of_not_gt (hle ⟨N, ·⟩)⟩),
      fun h => h1.mpr fun hex => Exists.elim (h_bdd hex 0) fun E hE =>
        Exists.elim (h 0 E) fun N hN => absurd (hE N) (by { omega })⟩⟩
}

/-- Generalized last-positive-even before a zero: isolates a singleton `fromPosEvenGapIdx`. -/
lemma exists_last_pos_even_singleton_window (g : ℕ → ℕ) (B : ℕ)
    (hinf : InfinitePosEvensFrom g) (hz0s : ∀ K, ∃ z > K, g z = 0) :
    ∃ n > B, fromPosEvenGapIdx g (n - 1) (n - 1 + 2 * 1) = {n - 1} := by {
  rcases hinf B with ⟨m_ev, hmev, hp, hev⟩
  rcases hz0s m_ev with ⟨z, hz_gt, hz0⟩
  let S := (Finset.Icc m_ev z).filter (fun n => 0 < g n ∧ g n % 2 = 0)
  have hS : S.Nonempty :=
    ⟨m_ev, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by { omega }⟩, hp, hev⟩⟩
  have hmax := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hge_m := (Finset.mem_Icc.mp hmax.1).1
  have hlt_z : S.max' hS < z := lt_of_le_of_ne (Finset.mem_Icc.mp hmax.1).2
    (fun heq => absurd (hz0 ▸ heq ▸ hmax.2.1) (by { omega }))
  refine ⟨S.max' hS, by { omega }, Finset.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have hkb := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
    exact (by { omega } : k = S.max' hS - 1 ∨ k = S.max' hS).elim Finset.mem_singleton.mpr
      fun hke => absurd (Finset.le_max' S (S.max' hS + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by { omega }, by { omega }⟩, hke ▸ (Finset.mem_filter.mp hk).2⟩))
        (by { omega })
  · rw [Finset.mem_singleton.mp hk]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by { omega }⟩, (congrArg
      (fun n => 0 < g n ∧ g n % 2 = 0) (by { omega } : S.max' hS - 1 + 1 = S.max' hS)).mpr hmax.2⟩
}

/-- `IsVanEckFrom` equivalences: `OnlyOddsAndZerosFrom`, same-parity links, & parity-forest. -/
theorem isVanEckFrom_infinitePosEvens_equivalences (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    ((∀ N, ∃ m > N, 0 < g m ∧ g m % 2 = 0) ↔ ¬ ∃ N_0, OnlyOddsAndZerosFrom g N_0) ∧
      (InfinitePosEvensFrom g ↔ ∀ N, ∃ p q, N < q ∧ p < q ∧ p % 2 = q % 2 ∧ g p = g q ∧
        ∀ k, p < k → k < q → g k ≠ g q) ∧
      ((∀ K, ∃ z > K, g z = 0) → (InfinitePosEvensFrom g ↔ ∀ N_0, ∃ A ≥ N_0, ∃ L,
        ∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p + ∑ m ∈ fromZeroIdx g A (A + 2 * L),
          (-1 : ℤ) ^ m ≠ ∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p)) := by {
  have h1 := (infinitePosEvensFrom_iff_not_onlyOdds_and_defect_unbounded g).1
  refine ⟨h1, ⟨fun hinf N => ?_, fun hcon N => ?_⟩, fun hz0s => ⟨fun hinf N_0 => ?_, fun hex => ?_⟩⟩
  · rcases hinf (max M_0 (N + 1)) with ⟨m, hm, hp, hev⟩
    have hsub : (m - 1) + 1 = m := by { omega }
    have hl := isVanEckFrom_pos_link g M_0 (m - 1) h_rec (by { omega }) (hsub.symm ▸ hp)
    rw [hsub] at hl
    exact ⟨m - 1 - g m, m - 1, by { omega }, by { omega }, by { omega }, hl.2.1, hl.2.2⟩
  · rcases hcon (max M_0 N) with ⟨p, q, hq, hpq, hpar, heq, hno⟩
    have hg := isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec (by { omega }) hpq heq hno
    exact ⟨q + 1, by { omega }, by { omega }, by { omega }⟩
  · rcases exists_last_pos_even_singleton_window g (max M_0 (N_0 + 1)) hinf hz0s with
      ⟨n, hn, hsing⟩
    have hd := isVanEckFrom_even_window_parity_deficit g M_0 (n - 1) 1 h_rec (by { omega })
    rw [hsing, Finset.sum_singleton] at hd
    exact ⟨n - 1, by { omega }, 1, fun heq => (neg_one_pow_eq_one_or_neg_one (n - 1)).elim
      (fun _ => by { linarith }) (fun _ => by { linarith })⟩
  · refine h1.mpr fun ⟨N_0, ho⟩ => Exists.elim (hex (max M_0 N_0)) fun A ⟨hA, L, hne⟩ => ?_
    have hd := isVanEckFrom_even_window_parity_deficit g M_0 A L h_rec (by { omega })
    rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A (A + 2 * L) ho (by { omega }),
      Finset.sum_empty, mul_zero] at hd
    exact hne (by { linarith })
}

/-- Erasing `T.max'` preserves same-parity consecutive target membership in `P`. -/
lemma consec_same_parity_erase_max {T P : Finset ℕ} (hne : T.Nonempty)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, ¬ (a < c ∧ c < b)) → a % 2 = b % 2 → b + 1 ∈ P) :
    ∀ x ∈ T.erase (T.max' hne), ∀ y ∈ T.erase (T.max' hne), x < y →
      (∀ c ∈ T.erase (T.max' hne), ¬ (x < c ∧ c < y)) → x % 2 = y % 2 →
      y + 1 ≠ T.max' hne + 1 ∧ y + 1 ∈ P := by {
  intro x hx y hy hxy hno hp
  have hyb := lt_of_le_of_ne (Finset.le_max' T y (Finset.mem_of_mem_erase hy))
    (Finset.ne_of_mem_erase hy)
  exact ⟨by { omega }, hT x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    (fun c hc hcb => hno c (Finset.mem_erase.mpr ⟨by { omega }, hc⟩) hcb) hp⟩
}

/-- 2-or-1 peel lemma: if same-parity consecutive pairs `a < b` in `S` emit `b + 1 ∈ P`, then
`|∑_S (-1)^m| ≤ |P| + 1` and `|-2 * ∑_P (-1)^m - ∑_S (-1)^m| ≤ 2 * |P| + 1`. -/
lemma parity_defect_peel_bounds (S P : Finset ℕ)
    (h_step : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ c ∈ S, ¬ (a < c ∧ c < b)) → a % 2 = b % 2 → b + 1 ∈ P) :
    |∑ m ∈ S, (-1 : ℤ) ^ m| ≤ (P.card : ℤ) + 1 ∧
      |-2 * ∑ m ∈ P, (-1 : ℤ) ^ m - ∑ m ∈ S, (-1 : ℤ) ^ m| ≤ 2 * (P.card : ℤ) + 1 := by {
  induction h_card : S.card using Nat.strong_induction_on generalizing S P with
  | h k ih =>
    by_cases hk2 : 2 ≤ k
    · have hne : S.Nonempty := Finset.card_pos.mp (by { omega })
      have hb_mem : S.max' hne ∈ S := Finset.max'_mem S hne
      have hc1 := Finset.card_erase_add_one hb_mem
      have hne1 : (S.erase (S.max' hne)).Nonempty := Finset.card_pos.mp (by { omega })
      have ha1 : (S.erase (S.max' hne)).max' hne1 ∈ S.erase (S.max' hne) := Finset.max'_mem _ hne1
      have hab : (S.erase (S.max' hne)).max' hne1 < S.max' hne := lt_of_le_of_ne
        (Finset.le_max' S _ (Finset.mem_of_mem_erase ha1)) (Finset.ne_of_mem_erase ha1)
      have hsum1 := (Finset.sum_erase_add S (fun m => (-1 : ℤ) ^ m) hb_mem).symm
      by_cases hpar : (S.erase (S.max' hne)).max' hne1 % 2 = S.max' hne % 2
      · have hbP : S.max' hne + 1 ∈ P := h_step _ (Finset.mem_of_mem_erase ha1) _ hb_mem hab
          (fun c hc ⟨_, hcb⟩ => absurd (Finset.le_max' _ c
            (Finset.mem_erase.mpr ⟨ne_of_lt hcb, hc⟩)) (by { omega })) hpar
        have h_ih := ih _ (by { omega }) _ (P.erase (S.max' hne + 1)) (fun x hx y hy hxy hno hp =>
          Finset.mem_erase.mpr (consec_same_parity_erase_max hne h_step x hx y hy hxy hno hp)) rfl
        have hcP : ((P.erase (S.max' hne + 1)).card : ℤ) + 1 = (P.card : ℤ) :=
          (Nat.cast_add_one _).symm.trans (congrArg (Nat.cast (R := ℤ))
            (Finset.card_erase_add_one hbP))
        have h1 := abs_le.mp h_ih.1
        have h2 := abs_le.mp h_ih.2
        rw [hsum1, (Finset.sum_erase_add P (fun m => (-1 : ℤ) ^ m) hbP).symm,
          (pow_succ (-1 : ℤ) (S.max' hne)).trans (mul_neg_one _)]
        exact (neg_one_pow_eq_one_or_neg_one (S.max' hne)).elim
          (fun _ => ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩, abs_le.mpr ⟨by { linarith },
            by { linarith }⟩⟩) (fun _ => ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
            abs_le.mpr ⟨by { linarith }, by { linarith }⟩⟩)
      · have hc2 := Finset.card_erase_add_one ha1
        have h_ih := ih _ (by { omega }) ((S.erase (S.max' hne)).erase
          ((S.erase (S.max' hne)).max' hne1)) P (fun x hx y hy hxy hno hp =>
            (consec_same_parity_erase_max hne1 (fun u hu v hv huv hnu hpu =>
              (consec_same_parity_erase_max hne h_step u hu v hv huv hnu hpu).2)
              x hx y hy hxy hno hp).2) rfl
        have hp_neg := neg_one_pow_eq_neg_of_odd_sub (m := S.max' hne)
          (d := S.max' hne - (S.erase (S.max' hne)).max' hne1) (by { omega }) (by { omega })
        rw [(by { omega } : S.max' hne - (S.max' hne - (S.erase (S.max' hne)).max' hne1) =
          (S.erase (S.max' hne)).max' hne1)] at hp_neg
        rw [hsum1, (Finset.sum_erase_add _ (fun m => (-1 : ℤ) ^ m) ha1).symm, hp_neg,
          neg_add_cancel_right]
        exact h_ih
    · have hbS := abs_sum_neg_one_pow_le_card S
      have hbP := abs_sum_neg_one_pow_le_card P
      exact ⟨abs_le.mpr ⟨by { omega }, by { omega }⟩, abs_le.mpr ⟨by { omega }, by { omega }⟩⟩
}

/-- Core `[A, N)` zero-birth and even-gap cancellation bounds (`M_0 ≤ A`, no `g 0 = 0` needed). -/
lemma isVanEckFrom_zero_and_even_defect_core (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    |∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤ ((fromPosEvenGapIdx g A (N + 1)).card : ℤ) + 1 ∧
      |-2 * ∑ m ∈ fromPosEvenGapIdx g A (N + 1), (-1 : ℤ) ^ m -
          ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤
        2 * ((fromPosEvenGapIdx g A (N + 1)).card : ℤ) + 1 ∧
      |∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤ ((fromPosEvenGapIdx g A N).card : ℤ) + 2 ∧
      |-2 * ∑ m ∈ fromPosEvenGapIdx g A N, (-1 : ℤ) ^ m - ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤
        2 * ((fromPosEvenGapIdx g A N).card : ℤ) + 2 := by {
  have h_pair : ∀ K, |∑ m ∈ fromZeroIdx g A K, (-1 : ℤ) ^ m| ≤
      ((fromPosEvenGapIdx g A (K + 1)).card : ℤ) + 1 ∧
      |-2 * ∑ m ∈ fromPosEvenGapIdx g A (K + 1), (-1 : ℤ) ^ m -
        ∑ m ∈ fromZeroIdx g A K, (-1 : ℤ) ^ m| ≤
      2 * ((fromPosEvenGapIdx g A (K + 1)).card : ℤ) + 1 := fun K =>
    parity_defect_peel_bounds _ _ fun a ha b hb hab hno hpar => by {
      have haf := Finset.mem_filter.mp ha
      have hbf := Finset.mem_filter.mp hb
      have hai := Finset.mem_Ico.mp haf.1
      have hbi := Finset.mem_Ico.mp hbf.1
      have hg := isVanEckFrom_eq_gap_of_consec g M_0 (a + 1) (b + 1) h_rec (by { omega })
        (by { omega }) (haf.2.trans hbf.2.symm) fun k hk1 hk2 heq0 =>
          hno (k - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
            (by { omega } : k - 1 + 1 = k).symm ▸ heq0.trans hbf.2⟩) ⟨by { omega }, by { omega }⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
        by { omega }, by { omega }⟩
    }
  refine ⟨(h_pair N).1, (h_pair N).2, ?_⟩
  by_cases hAN : A < N
  · have h_prev := h_pair (N - 1)
    rw [(by { omega } : N - 1 + 1 = N)] at h_prev
    have hz_st := (ico_filter_succ_step (fun m => g (m + 1) = 0) (by { omega } : A ≤ N - 1)).2
    change ∑ m ∈ fromZeroIdx g A (N - 1 + 1), _ = ∑ m ∈ fromZeroIdx g A (N - 1), _ + _ at hz_st
    rw [(by { omega } : N - 1 + 1 = N)] at hz_st
    have h1 := abs_le.mp h_prev.1
    have h2 := abs_le.mp h_prev.2
    split_ifs at hz_st
    · exact (neg_one_pow_eq_one_or_neg_one (N - 1)).elim
        (fun _ => ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
          abs_le.mpr ⟨by { linarith }, by { linarith }⟩⟩)
        (fun _ => ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
          abs_le.mpr ⟨by { linarith }, by { linarith }⟩⟩)
    · exact ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
        abs_le.mpr ⟨by { linarith }, by { linarith }⟩⟩
  · have h0 : Finset.Ico A N = ∅ := Finset.Ico_eq_empty hAN
    simp [fromZeroIdx, fromPosEvenGapIdx, h0]
}

/-- **Sharp Signed Parity-Defect Inequalities** on `[A, N)` under `#fromPosEvenGapIdx g A N ≤ E`. -/
theorem isVanEckFrom_signed_parity_defect_bounds (g : ℕ → ℕ) (M_0 A N E : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hE : (fromPosEvenGapIdx g A N).card ≤ E) :
    |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p + ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p) -
        2 * ∑ m ∈ Finset.Ico A N, (-1 : ℤ) ^ m| ≤ 2 * (E : ℤ) ∧
      |∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p + ∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p| ≤ 2 * (E : ℤ) + 2 ∧
      |∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤ (E : ℤ) + 2 ∧
      |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p) -
        (∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p)| ≤ 2 * (E : ℤ) + 4 ∧
      ((fromPosEvenGapIdx g A (N + 1)).card ≤ E →
        |∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤ (E : ℤ) + 1 ∧
        |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p) -
          (∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p)| ≤ 2 * (E : ℤ) + 3) := by {
  have hd := isVanEckFrom_even_gap_parity_deficit g M_0 A N h_rec hA
  have h_ico := sum_neg_one_pow_Ico_bounds A N
  have hbP := abs_sum_neg_one_pow_le_card (fromPosEvenGapIdx g A N)
  have hc := isVanEckFrom_zero_and_even_defect_core g M_0 A N h_rec hA
  have hz2 := abs_le.mp hc.2.2.1
  have hc2 := abs_le.mp hc.2.2.2
  refine ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
    abs_le.mpr ⟨by { linarith }, by { linarith }⟩, abs_le.mpr ⟨by { omega }, by { omega }⟩,
    abs_le.mpr ⟨by { linarith }, by { linarith }⟩, fun hE1 => ?_⟩
  have hE1z : ((fromPosEvenGapIdx g A (N + 1)).card : ℤ) ≤ (E : ℤ) := by { exact_mod_cast hE1 }
  have hz1 : |∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m| ≤ (E : ℤ) + 1 :=
    hc.1.trans (by { linarith })
  by_cases hAN : A ≤ N
  · have hp_st := ico_filter_succ_step (fun m => 0 < g (m + 1) ∧ g (m + 1) % 2 = 0) hAN
    change (fromPosEvenGapIdx g A (N + 1)).card = (fromPosEvenGapIdx g A N).card + _ ∧
      ∑ m ∈ fromPosEvenGapIdx g A (N + 1), _ = ∑ m ∈ fromPosEvenGapIdx g A N, _ + _ at hp_st
    have hc1 := abs_le.mp hc.2.1
    split_ifs at hp_st
    · have hcard : ((fromPosEvenGapIdx g A N).card : ℤ) + 1 ≤ (E : ℤ) := by {
        exact_mod_cast (by { omega } : (fromPosEvenGapIdx g A N).card + 1 ≤ E)
      }
      exact ⟨hz1, (neg_one_pow_eq_one_or_neg_one N).elim
        (fun _ => abs_le.mpr ⟨by { linarith [hp_st.2] }, by { linarith [hp_st.2] }⟩)
        (fun _ => abs_le.mpr ⟨by { linarith [hp_st.2] }, by { linarith [hp_st.2] }⟩)⟩
    · exact ⟨hz1, abs_le.mpr ⟨by { linarith [hp_st.2] }, by { linarith [hp_st.2] }⟩⟩
  · have h0 : Finset.Ico A N = ∅ := Finset.Ico_eq_empty (by { omega })
    simp [fromLastIdx, fromZeroIdx, fromPreAnchorIdx, h0]
    omega
}

/-- **Sharp Even-Window Signed Parity-Defect Inequalities** on `[A, A + 2 * L)` (`M_0 ≤ A`). -/
theorem isVanEckFrom_even_window_parity_defect_bounds (g : ℕ → ℕ) (M_0 A L E : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hE : (fromPosEvenGapIdx g A (A + 2 * L)).card ≤ E) :
    |∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p +
        ∑ m ∈ fromZeroIdx g A (A + 2 * L), (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p| ≤ 2 * (E : ℤ) ∧
      |(∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p) -
        (∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p)| ≤ 2 * (E : ℤ) + 2 ∧
      ((fromPosEvenGapIdx g A (A + 2 * L + 1)).card ≤ E →
        |(∑ p ∈ fromLastIdx g A (A + 2 * L), (-1 : ℤ) ^ p) -
          (∑ p ∈ fromPreAnchorIdx g A (A + 2 * L), (-1 : ℤ) ^ p)| ≤ 2 * (E : ℤ) + 1) := by {
  have hd := isVanEckFrom_even_window_parity_deficit g M_0 A L h_rec hA
  have hbP := abs_sum_neg_one_pow_le_card (fromPosEvenGapIdx g A (A + 2 * L))
  have hc := isVanEckFrom_zero_and_even_defect_core g M_0 A (A + 2 * L) h_rec hA
  have hc2 := abs_le.mp hc.2.2.2
  refine ⟨abs_le.mpr ⟨by { linarith }, by { linarith }⟩,
    abs_le.mpr ⟨by { linarith }, by { linarith }⟩, fun hE1 => ?_⟩
  have hE1z : ((fromPosEvenGapIdx g A (A + 2 * L + 1)).card : ℤ) ≤ (E : ℤ) := by {
    exact_mod_cast hE1
  }
  have hp_st := ico_filter_succ_step (fun m => 0 < g (m + 1) ∧ g (m + 1) % 2 = 0)
    (by { omega } : A ≤ A + 2 * L)
  change (fromPosEvenGapIdx g A (A + 2 * L + 1)).card =
      (fromPosEvenGapIdx g A (A + 2 * L)).card + _ ∧
    ∑ m ∈ fromPosEvenGapIdx g A (A + 2 * L + 1), _ =
      ∑ m ∈ fromPosEvenGapIdx g A (A + 2 * L), _ + _ at hp_st
  have hc1 := abs_le.mp hc.2.1
  split_ifs at hp_st
  · have hcard : ((fromPosEvenGapIdx g A (A + 2 * L)).card : ℤ) + 1 ≤ (E : ℤ) := by {
      exact_mod_cast (by { omega } : (fromPosEvenGapIdx g A (A + 2 * L)).card + 1 ≤ E)
    }
    exact (neg_one_pow_eq_one_or_neg_one (A + 2 * L)).elim
      (fun _ => abs_le.mpr ⟨by { linarith [hp_st.2] }, by { linarith [hp_st.2] }⟩)
      (fun _ => abs_le.mpr ⟨by { linarith [hp_st.2] }, by { linarith [hp_st.2] }⟩)
  · exact abs_le.mpr ⟨by { linarith [hp_st.2] }, by { linarith [hp_st.2] }⟩
}

/-- **Exact Weighted Alternating Gap-Sum Defect Law** (`h(k) = k * (-1)^k`) for `IsVanEckFrom`. -/
theorem isVanEckFrom_weighted_gap_sum_defect_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    ∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m =
      (2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p +
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p) -
      2 * ∑ m ∈ fromPosEvenGapIdx g A N, ((m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m := by {
  have hw := isVanEckFrom_weighted_parity_balance g M_0 A N h_rec hA
  have h_m := sum_Ico_eq_zero_add_odd_add_posEven g A N (fun m => (m : ℤ) * (-1 : ℤ) ^ m)
  have h_g := sum_Ico_eq_zero_add_odd_add_posEven g A N (fun m => (g (m + 1) : ℤ) * (-1 : ℤ) ^ m)
  have h_g0 : ∑ m ∈ fromZeroIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m = 0 :=
    Finset.sum_eq_zero fun m hm => by { rw [(Finset.mem_filter.mp hm).2, Int.ofNat_zero, zero_mul] }
  have h_odd : ∑ m ∈ fromOddGapIdx g A N, (2 * (m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ fromOddGapIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ m ∈ fromOddGapIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m := by {
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by { ring }
  }
  have h_ev : 2 * ∑ m ∈ fromPosEvenGapIdx g A N, ((m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m =
      2 * ∑ m ∈ fromPosEvenGapIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        2 * ∑ m ∈ fromPosEvenGapIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m := by {
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by { ring }
  }
  linarith
}

/-- Triangle bound `|∑_{m ∈ S} f m * (-1)^m| ≤ E * B` when `S.card ≤ E` and `|f m| ≤ B`. -/
lemma abs_sum_mul_neg_one_pow_le (S : Finset ℕ) (f : ℕ → ℤ) (E B : ℕ) (hE : S.card ≤ E)
    (hB : ∀ m ∈ S, |f m| ≤ (B : ℤ)) :
    |∑ m ∈ S, f m * (-1 : ℤ) ^ m| ≤ (E : ℤ) * (B : ℤ) := by {
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B : ℤ)
    fun m hm => ?_).trans (nsmul_eq_mul _ (B : ℤ) ▸ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hE) (Nat.cast_nonneg B)))
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  exact hB m hm
}

/-- **Quantitative Weighted Parity-Defect Inequalities** under `#fromPosEvenGapIdx g A N ≤ E`. -/
theorem isVanEckFrom_weighted_parity_defect_bounds (g : ℕ → ℕ) (M_0 A N E : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hE : (fromPosEvenGapIdx g A N).card ≤ E) :
    |(∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p) -
        ∑ m ∈ fromOddGapIdx g A N, (2 * (m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m| ≤
      min ((E : ℤ) * (prefixMaxFn g N : ℤ)) ((E : ℤ) * ((N - 1 : ℕ) : ℤ)) ∧
    |(∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m) -
      (2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p +
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p)| ≤
      2 * (E : ℤ) * ((N - 3 : ℕ) : ℤ) := by {
  have hw := isVanEckFrom_weighted_parity_balance g M_0 A N h_rec hA
  have hwg := isVanEckFrom_weighted_gap_sum_defect_eq g M_0 A N h_rec hA
  have hpm := le_prefixMaxFn_and_mono g
  have h_pm := abs_sum_mul_neg_one_pow_le _ (fun m => (g (m + 1) : ℤ)) E (prefixMaxFn g N) hE
    fun m hm => (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr (le_trans
      (hpm.1 (m + 1)) (hpm.2 _ N (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2)))
  have h_n1 := abs_sum_mul_neg_one_pow_le _ (fun m => (g (m + 1) : ℤ)) E (N - 1) hE fun m hm => by {
    have hmi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    exact (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr (by { omega }))
  }
  have h_bp := abs_sum_mul_neg_one_pow_le _ (fun m => (m : ℤ) - (g (m + 1) : ℤ)) E (N - 3) hE
    fun m hm => by {
      rcases Finset.mem_filter.mp hm with ⟨hmi, hp, hev⟩
      have hmb := Finset.mem_Ico.mp hmi
      have hle := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
      dsimp only
      exact abs_le.mpr ⟨by { omega }, by { omega }⟩
    }
  have heq1 : (∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p -
      ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
      ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p) -
      ∑ m ∈ fromOddGapIdx g A N, (2 * (m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m =
      ∑ m ∈ fromPosEvenGapIdx g A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m := by { linarith }
  have heq2 : (∑ m ∈ Finset.Ico A N, (g (m + 1) : ℤ) * (-1 : ℤ) ^ m) -
      (2 * ∑ m ∈ Finset.Ico A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ m ∈ fromZeroIdx g A N, (m : ℤ) * (-1 : ℤ) ^ m -
        ∑ p ∈ fromLastIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p +
        ∑ p ∈ fromPreAnchorIdx g A N, (p : ℤ) * (-1 : ℤ) ^ p) =
      -2 * ∑ m ∈ fromPosEvenGapIdx g A N, ((m : ℤ) - (g (m + 1) : ℤ)) * (-1 : ℤ) ^ m := by {
    linarith
  }
  rw [heq1, heq2, abs_mul, (by { norm_num } : |(-2 : ℤ)| = 2)]
  exact ⟨le_min h_pm h_n1, by { linarith }⟩
}

/-- **Parity-Resolved Subtrack Stutter Equivalences for `2`s** (`(1, 1)`-free `IsVanEckFrom`). -/
theorem isVanEckFrom_subtrack_stutter_twos_iff (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_no11 : ∀ j, ¬ (g j = 1 ∧ g (j + 1) = 1)) :
    ((∀ N, ∃ k > N, g (2 * k + 1) = 2) ↔ ∀ N, ∃ k > N, g (2 * k) = g (2 * (k + 1))) ∧
      ((∀ N, ∃ k > N, g (2 * k) = 2) ↔ ∀ N, ∃ k > N, g (2 * k + 1) = g (2 * (k + 1) + 1)) ∧
      ((∀ N, ∃ m > N, g m = 2) ↔ (∀ N, ∃ k > N, g (2 * k) = g (2 * (k + 1))) ∨
        (∀ N, ∃ k > N, g (2 * k + 1) = g (2 * (k + 1) + 1))) := by {
  have h_odd : (∀ N, ∃ k > N, g (2 * k + 1) = 2) ↔ ∀ N, ∃ k > N, g (2 * k) = g (2 * (k + 1)) :=
    ⟨fun h N => Exists.elim (h (max M_0 (N + 1))) fun k ⟨hk, hk2⟩ => ⟨k - 1, by { omega },
      ((parity_add_three_eq_two_iff g M_0 (2 * (k - 1)) h_rec h_no11 (by { omega })).mp
        ((congrArg g (by { omega } : 2 * (k - 1) + 3 = 2 * k + 1)).trans hk2)).trans
        (congrArg g (by { omega } : 2 * (k - 1) + 2 = 2 * (k - 1 + 1)))⟩,
    fun h N => Exists.elim (h (max M_0 N)) fun k ⟨hk, heq⟩ => ⟨k + 1, by { omega },
      (congrArg g (by { omega } : 2 * (k + 1) + 1 = 2 * k + 3)).trans
        ((parity_add_three_eq_two_iff g M_0 (2 * k) h_rec h_no11 (by { omega })).mpr
          (heq.trans (congrArg g (by { omega } : 2 * (k + 1) = 2 * k + 2))))⟩⟩
  have h_ev : (∀ N, ∃ k > N, g (2 * k) = 2) ↔ ∀ N, ∃ k > N, g (2 * k + 1) = g (2 * (k + 1) + 1) :=
    ⟨fun h N => Exists.elim (h (max M_0 (N + 2))) fun k ⟨hk, hk2⟩ => ⟨k - 2, by { omega },
      ((parity_add_three_eq_two_iff g M_0 (2 * (k - 2) + 1) h_rec h_no11 (by { omega })).mp
        ((congrArg g (by { omega } : 2 * (k - 2) + 1 + 3 = 2 * k)).trans hk2)).trans
        (congrArg g (by { omega } : 2 * (k - 2) + 1 + 2 = 2 * (k - 2 + 1) + 1))⟩,
    fun h N => Exists.elim (h (max M_0 N)) fun k ⟨hk, heq⟩ => ⟨k + 2, by { omega },
      (congrArg g (by { omega } : 2 * (k + 2) = 2 * k + 1 + 3)).trans
        ((parity_add_three_eq_two_iff g M_0 (2 * k + 1) h_rec h_no11 (by { omega })).mpr
          (heq.trans (congrArg g (by { omega } : 2 * (k + 1) + 1 = 2 * k + 1 + 2))))⟩⟩
  refine ⟨h_odd, h_ev, ⟨fun h => by_contra fun hnot => ?_, fun h N => ?_⟩⟩
  · rcases not_or.mp hnot with ⟨hno_e, hno_o⟩
    rcases not_forall.mp (mt h_odd.mp hno_e) with ⟨N_1, hN1⟩
    rcases not_forall.mp (mt h_ev.mp hno_o) with ⟨N_2, hN2⟩
    rcases h (2 * max N_1 N_2 + 2) with ⟨m, hm, hm2⟩
    by_cases hmp : m % 2 = 0
    · exact hN2 ⟨m / 2, by { omega }, (congrArg g (by { omega } : 2 * (m / 2) = m)).trans hm2⟩
    · exact hN1 ⟨m / 2, by { omega }, (congrArg g (by { omega } : 2 * (m / 2) + 1 = m)).trans hm2⟩
  · exact h.elim (fun he => Exists.elim (h_odd.mpr he N) fun k ⟨hk, hk2⟩ =>
      ⟨2 * k + 1, by { omega }, hk2⟩) (fun ho => Exists.elim (h_ev.mpr ho N) fun k ⟨hk, hk2⟩ =>
      ⟨2 * k, by { omega }, hk2⟩)
}

/-- Partition of `fromPosEvenGapIdx` into `fromTwoGapIdx` and `fromEvenGeFourGapIdx`. -/
lemma fromPosEvenGapIdx_card_split (g : ℕ → ℕ) (A N : ℕ) :
    (fromPosEvenGapIdx g A N).card =
      (fromTwoGapIdx g A N).card + (fromEvenGeFourGapIdx g A N).card := by {
  have h2f : fromTwoGapIdx g A N = (fromPosEvenGapIdx g A N).filter (fun m => g (m + 1) = 2) := by {
    rw [fromPosEvenGapIdx, Finset.filter_filter, fromTwoGapIdx]
    exact Finset.filter_congr fun _ _ => ⟨fun h => ⟨⟨by { omega }, by { omega }⟩, h⟩, And.right⟩
  }
  have h4f : fromEvenGeFourGapIdx g A N =
      (fromPosEvenGapIdx g A N).filter (fun m => ¬ g (m + 1) = 2) := by {
    rw [fromPosEvenGapIdx, Finset.filter_filter, fromEvenGeFourGapIdx]
    exact Finset.filter_congr fun _ _ =>
      ⟨fun h => ⟨⟨by { omega }, h.2⟩, by { omega }⟩, fun h => ⟨by { omega }, h.1.2⟩⟩
  }
  rw [h2f, h4f]
  exact (Finset.card_filter_add_card_filter_not _).symm
}

/-- **Master Parity-to-`InfiniteTwos` Synthesis** on `vanEckNthTerm`. -/
theorem parity_bridges_to_infiniteTwos :
    (InfinitePosEvens ↔ ¬ ∃ N_0, OnlyOddsAndZerosFrom vanEckNthTerm N_0) ∧
      (InfinitePosEvens ↔
        InfiniteTwos ∨ ∀ N, ∃ m > N, 4 ≤ vanEckNthTerm m ∧ vanEckNthTerm m % 2 = 0) ∧
      (InfiniteTwos ↔ (¬ ∃ N_0, OnlyOddsAndZerosFrom vanEckNthTerm N_0) ∧
        ((∀ N, ∃ m > N, 4 ≤ vanEckNthTerm m ∧ vanEckNthTerm m % 2 = 0) → InfiniteTwos)) ∧
      (InfiniteTwos ↔ (∀ N, ∃ k > N, vanEckNthTerm (2 * k) = vanEckNthTerm (2 * (k + 1))) ∨
        (∀ N, ∃ k > N, vanEckNthTerm (2 * k + 1) = vanEckNthTerm (2 * (k + 1) + 1))) ∧
      (InfiniteTwos ↔ ∀ A, ∃ N, (fromEvenGeFourGapIdx vanEckNthTerm A N).card <
        (fromPosEvenGapIdx vanEckNthTerm A N).card) ∧
      (∀ A N, |∑ p ∈ fromLastIdx vanEckNthTerm A N, (-1 : ℤ) ^ p +
          ∑ m ∈ fromZeroIdx vanEckNthTerm A N, (-1 : ℤ) ^ m -
          ∑ p ∈ fromPreAnchorIdx vanEckNthTerm A N, (-1 : ℤ) ^ p| - 2 -
          2 * ((fromEvenGeFourGapIdx vanEckNthTerm A N).card : ℤ) ≤
        2 * ((fromTwoGapIdx vanEckNthTerm A N).card : ℤ)) := by {
  classical
  have h_pe := (infinitePosEvensFrom_iff_not_onlyOdds_and_defect_unbounded vanEckNthTerm).1
  have h_split : InfinitePosEvens ↔
      InfiniteTwos ∨ ∀ N, ∃ m > N, 4 ≤ vanEckNthTerm m ∧ vanEckNthTerm m % 2 = 0 :=
    ⟨fun h => if h2 : InfiniteTwos then Or.inl h2 else Or.inr fun N => by {
      rcases not_forall.mp h2 with ⟨N_0, hN0⟩
      rcases h (max N N_0) with ⟨m, hm, hp, hev⟩
      have hne2 : vanEckNthTerm m ≠ 2 := fun hm2 => hN0 ⟨m, by { omega }, hm2⟩
      exact ⟨m, by { omega }, by { omega }, hev⟩
    }, fun h N => h.elim (fun h2 => Exists.elim (h2 N) fun m ⟨hm, hm2⟩ =>
      ⟨m, hm, by { omega }, by { omega }⟩) (fun h4 => Exists.elim (h4 N) fun m ⟨hm, hm4, hev⟩ =>
      ⟨m, hm, by { omega }, hev⟩)⟩
  refine ⟨h_pe, h_split, ⟨fun h2 => ⟨h_pe.mp (h_split.mpr (Or.inl h2)), fun _ => h2⟩,
      fun ⟨hno, h42⟩ => (h_split.mp (h_pe.mpr hno)).elim id h42⟩,
    (isVanEckFrom_subtrack_stutter_twos_iff vanEckNthTerm 0
      (vanEckNthTerm_isVanEckFrom 0) vanEck_no_consecutive_ones).2.2,
    ⟨fun h2 A => Exists.elim (h2 A) fun m ⟨hm, hm2⟩ => ⟨m, by {
      have hpos : 0 < (fromTwoGapIdx vanEckNthTerm A m).card := Finset.card_pos.mpr ⟨m - 1,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
          (congrArg vanEckNthTerm (by { omega } : (m - 1) + 1 = m)).trans hm2⟩⟩
      have hc := fromPosEvenGapIdx_card_split vanEckNthTerm A m
      omega
    }⟩, fun hlt N => Exists.elim (hlt N) fun M hM => by {
      rw [fromPosEvenGapIdx_card_split vanEckNthTerm N M] at hM
      rcases Finset.card_pos.mp (by { omega } : 0 < (fromTwoGapIdx vanEckNthTerm N M).card) with
        ⟨m, hm⟩
      have hmb := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      exact ⟨m + 1, by { omega }, (Finset.mem_filter.mp hm).2⟩
    }⟩, fun A N => ?_⟩
  have hlb := isVanEckFrom_posEvenGap_card_lower_bound vanEckNthTerm 0 A N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A)
  rw [fromPosEvenGapIdx_card_split vanEckNthTerm A N, Nat.cast_add] at hlb
  linarith
}

end R07Sub10
