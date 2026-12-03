/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 07.08 — Post-Depletion Bipartite Chain Alternation Under `OnlyOddsAndZerosFrom`.
-/
import Roads.Road07_ParityCascadeAndEvens

namespace R07Sub08

/-- Positive return steps `(m - g (m + 1)) → m` (`A ≤ m`) flip index parity. -/
theorem onlyOddsFrom_pos_step_parity_flip (g : ℕ → ℕ) (M_0 A m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h_odds : OnlyOddsAndZerosFrom g A) (hA : M_0 ≤ A) (hm : A ≤ m) (h_pos : 0 < g (m + 1)) :
    g (m + 1) ≤ m ∧ g (m + 1) % 2 = 1 ∧ g (m - g (m + 1)) = g m ∧
      (m - g (m + 1)) % 2 ≠ m % 2 ∧ (m - g (m + 1)) % 2 = (m + 1) % 2 ∧
      (-1 : ℤ) ^ (m - g (m + 1)) = -(-1 : ℤ) ^ m := by {
  have hl := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) h_pos
  have h_odd : g (m + 1) % 2 = 1 := (h_odds (m + 1) (by { omega })).resolve_left (by { omega })
  exact ⟨hl.1, h_odd, hl.2.1, by { omega }, by { omega }, neg_one_pow_eq_neg_of_odd_sub hl.1 h_odd⟩
}

/-- Indices `m ∈ [A, N)` where `g m = v`. -/
def valueOcc (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ := (Finset.Ico A N).filter (fun m => g m = v)
/-- Even indices `m ∈ [A, N)` where `g m = v`. -/
def evenValueOcc (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ := (valueOcc g A N v).filter (· % 2 = 0)
/-- Odd indices `m ∈ [A, N)` where `g m = v`. -/
def oddValueOcc (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ := (valueOcc g A N v).filter (· % 2 = 1)
/-- Chronologically sorted occurrence chain of value `v` inside `[A, N)`. -/
def returnChain (g : ℕ → ℕ) (A N v : ℕ) : List ℕ := (valueOcc g A N v).sort (· ≤ ·)

/-- Length, fiber bijection, monotonicity, and strict monotonicity of `returnChain g A N v`. -/
lemma returnChain_strictMono_and_mem (g : ℕ → ℕ) (A N v : ℕ) :
    (returnChain g A N v).length = (valueOcc g A N v).card ∧
      (∀ j (hj : j < (returnChain g A N v).length), (returnChain g A N v)[j] ∈ valueOcc g A N v) ∧
      (∀ k ∈ valueOcc g A N v,
        ∃ (idx : ℕ) (hidx : idx < (returnChain g A N v).length), (returnChain g A N v)[idx] = k) ∧
      (∀ i j (hi : i < (returnChain g A N v).length) (hj : j < (returnChain g A N v).length),
        (i ≤ j → (returnChain g A N v)[i] ≤ (returnChain g A N v)[j]) ∧
          (i < j → (returnChain g A N v)[i] < (returnChain g A N v)[j])) := by {
  refine ⟨Finset.length_sort (· ≤ ·),
    fun j hj => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj),
    fun k hk => List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hk), fun i j hi hj => ?_⟩
  unfold returnChain at hi hj ⊢
  have h_lt : i < j → ((valueOcc g A N v).sort (· ≤ ·))[i] <
      ((valueOcc g A N v).sort (· ≤ ·))[j] := fun hij => by {
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ (· ≤ ·)) i j hi hj hij
    have hne := List.pairwise_iff_getElem.mp (Finset.sort_nodup _ (· ≤ ·)) i j hi hj hij
    omega
  }
  exact ⟨fun hij => (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (fun h => (h_lt h).le), h_lt⟩
}

/-- Adjacent entries `(chain[j], chain[j + 1])` form a positive return step `m - g (m + 1) → m`. -/
theorem returnChain_consec_step_link (g : ℕ → ℕ) (M_0 A N v j : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) (hj : j + 1 < (returnChain g A N v).length) :
    (returnChain g A N v)[j] < (returnChain g A N v)[j + 1] ∧
      (returnChain g A N v)[j + 1] ∈ fromPosIdx g A N ∧
      g ((returnChain g A N v)[j + 1] + 1) =
        (returnChain g A N v)[j + 1] - (returnChain g A N v)[j] ∧
      (returnChain g A N v)[j + 1] - g ((returnChain g A N v)[j + 1] + 1) =
        (returnChain g A N v)[j] := by {
  have hsm := returnChain_strictMono_and_mem g A N v
  have hj0 : j < (returnChain g A N v).length := by { omega }
  have hlt := (hsm.2.2.2 j (j + 1) hj0 hj).2 (by { omega })
  have hm0 := Finset.mem_filter.mp (hsm.2.1 j hj0)
  have hm1 := Finset.mem_filter.mp (hsm.2.1 (j + 1) hj)
  have hi := And.intro (Finset.mem_Ico.mp hm0.1) (Finset.mem_Ico.mp hm1.1)
  have h_no : ∀ k, (returnChain g A N v)[j] < k → k < (returnChain g A N v)[j + 1] →
      g k ≠ g ((returnChain g A N v)[j + 1]) := fun k hk0 hk1 heq => by {
    rcases hsm.2.2.1 k (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, heq.trans hm1.2⟩) with ⟨idx, hidx, rfl⟩
    exact (le_or_gt idx j).elim
      (fun hle => absurd ((hsm.2.2.2 idx j hidx hj0).1 hle) (by { omega }))
      (fun hgt => absurd ((hsm.2.2.2 (j + 1) idx hj hidx).1 hgt) (by { omega }))
  }
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 ((returnChain g A N v)[j])
    ((returnChain g A N v)[j + 1]) h_rec (by { omega }) hlt (hm0.2.trans hm1.2.symm) h_no
  exact ⟨hlt, Finset.mem_filter.mpr ⟨hm1.1, by { omega }⟩, hgap, by { omega }⟩
}

/-- Under `OnlyOddsAndZerosFrom g A`, `chain[j] % 2 = (chain[0] + j) % 2` along `returnChain`. -/
theorem onlyOddsFrom_returnChain_parity_alt (g : ℕ → ℕ) (M_0 A N v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g A) (hA : M_0 ≤ A) :
    (∀ j (hj : j + 1 < (returnChain g A N v).length),
      (returnChain g A N v)[j + 1] % 2 ≠ (returnChain g A N v)[j] % 2) ∧
    (∀ j (hj : j < (returnChain g A N v).length),
      (returnChain g A N v)[j] % 2 = ((returnChain g A N v)[0] + j) % 2) := by {
  have h_step : ∀ j (hj : j + 1 < (returnChain g A N v).length),
      (returnChain g A N v)[j + 1] % 2 ≠ (returnChain g A N v)[j] % 2 := fun j hj => by {
    have hlink := returnChain_consec_step_link g M_0 A N v j h_rec hA hj
    have hpf := Finset.mem_filter.mp hlink.2.1
    have hflip := onlyOddsFrom_pos_step_parity_flip g M_0 A ((returnChain g A N v)[j + 1])
      h_rec h_odds hA (Finset.mem_Ico.mp hpf.1).1 hpf.2
    rw [hlink.2.2.2] at hflip
    exact Ne.symm hflip.2.2.2.1
  }
  refine ⟨h_step, fun j hj => ?_⟩
  induction j with
  | zero => simp
  | succ k ih =>
    have h_ih := ih (by { omega })
    have h_ne := h_step k hj
    omega
}

/-- Even/odd multiplicity split, signed `(-1)^m` difference identity, and window fiber partition. -/
lemma valueOcc_bipartite_card_and_signed_sum (g : ℕ → ℕ) (A N v : ℕ) :
    (evenValueOcc g A N v).card + (oddValueOcc g A N v).card = (valueOcc g A N v).card ∧
      ∑ m ∈ valueOcc g A N v, (-1 : ℤ) ^ m =
        ((evenValueOcc g A N v).card : ℤ) - ((oddValueOcc g A N v).card : ℤ) ∧
      ∑ u ∈ (Finset.Ico A N).image g, (valueOcc g A N u).card = (Finset.Ico A N).card := by {
  have h_odd_eq : oddValueOcc g A N v = (valueOcc g A N v).filter (fun m => ¬ m % 2 = 0) :=
    Finset.filter_congr (fun _ _ => by { omega })
  have h_card : (evenValueOcc g A N v).card + (oddValueOcc g A N v).card =
      (valueOcc g A N v).card := by {
    rw [evenValueOcc, h_odd_eq]
    exact Finset.card_filter_add_card_filter_not (fun m => m % 2 = 0)
  }
  have h_ev : ∑ m ∈ evenValueOcc g A N v, (-1 : ℤ) ^ m = ((evenValueOcc g A N v).card : ℤ) := by {
    trans ∑ _m ∈ evenValueOcc g A N v, (1 : ℤ)
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      simpa using (neg_one_pow_eq_of_even_sub le_rfl (Finset.mem_filter.mp hm).2).symm
    · simp
  }
  have h_od : ∑ m ∈ oddValueOcc g A N v, (-1 : ℤ) ^ m = -((oddValueOcc g A N v).card : ℤ) := by {
    trans ∑ _m ∈ oddValueOcc g A N v, (-1 : ℤ)
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      have hp := neg_one_pow_eq_neg_of_odd_sub le_rfl (Finset.mem_filter.mp hm).2
      rw [Nat.sub_self, pow_zero] at hp
      omega
    · simp
  }
  have h_sp := Finset.sum_filter_add_sum_filter_not (valueOcc g A N v) (· % 2 = 0) ((-1 : ℤ) ^ ·)
  rw [← evenValueOcc, ← h_odd_eq, h_ev, h_od] at h_sp
  have h_biu : ((Finset.Ico A N).image g).biUnion (valueOcc g A N ·) = Finset.Ico A N := by {
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_image, valueOcc, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hm, _⟩ => hm, fun hm => ⟨g m, ⟨m, hm, rfl⟩, hm, rfl⟩⟩
  }
  have h_fib : ∑ u ∈ (Finset.Ico A N).image g, (valueOcc g A N u).card =
      (Finset.Ico A N).card := by {
    conv_rhs => rw [← h_biu]
    exact (Finset.card_biUnion (fun u1 _ u2 _ hne => Finset.disjoint_left.mpr (fun m hm1 hm2 =>
      hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)))).symm
  }
  exact ⟨h_card, by { linarith }, h_fib⟩
}

/-- Under `OnlyOddsAndZerosFrom g A`, every value fiber in `[A, N)` satisfies `|even - odd| ≤ 1`. -/
theorem onlyOddsFrom_inWindow_bipartite_balance (g : ℕ → ℕ) (M_0 A N v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g A) (hA : M_0 ≤ A) :
    ConsecParityAlt (valueOcc g A N v) ∧
      |((evenValueOcc g A N v).card : ℤ) - ((oddValueOcc g A N v).card : ℤ)| ≤ 1 ∧
      (evenValueOcc g A N v).card ≤ (oddValueOcc g A N v).card + 1 ∧
      (oddValueOcc g A N v).card ≤ (evenValueOcc g A N v).card + 1 ∧
      ((valueOcc g A N v).card % 2 = 0 →
        (evenValueOcc g A N v).card = (oddValueOcc g A N v).card) := by {
  have h_alt : ConsecParityAlt (valueOcc g A N v) := fun a ha b hb hab hno => by {
    have hfa := Finset.mem_filter.mp ha
    have hfb := Finset.mem_filter.mp hb
    have hi := And.intro (Finset.mem_Ico.mp hfa.1) (Finset.mem_Ico.mp hfb.1)
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 a b h_rec (by { omega }) hab
      (hfa.2.trans hfb.2.symm) (fun k hka hkb heq => hno k (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, heq.trans hfb.2⟩) ⟨hka, hkb⟩)
    have hflip := onlyOddsFrom_pos_step_parity_flip g M_0 A b h_rec h_odds hA hi.2.1 (by { omega })
    omega
  }
  have h_bal := sum_neg_one_pow_of_consecParityAlt (valueOcc g A N v) h_alt
  rw [(valueOcc_bipartite_card_and_signed_sum g A N v).2.1] at h_bal
  exact ⟨h_alt, abs_le.mpr ⟨h_bal.1.1, h_bal.1.2⟩, by { omega }, by { omega },
    fun hev => by { linarith [h_bal.2 hev] }⟩
}

/-- `fromPreAnchorIdx g A N = ∅` iff no value seen in `[A, N)` ever appeared before `A`. -/
lemma fromPreAnchorIdx_eq_empty_iff (g : ℕ → ℕ) (A N : ℕ) :
    fromPreAnchorIdx g A N = ∅ ↔ ∀ v ∈ (Finset.Ico A N).image g, ∀ i < A, g i ≠ v := by {
  refine ⟨fun hemp v hv i hiA hgi => ?_, fun h_no => Finset.filter_false_of_mem (fun p hp hc => ?_)⟩
  · let Pre := (Finset.range A).filter (fun k => g k = v)
    have hPre : Pre.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiA, hgi⟩⟩
    have hp_f := Finset.mem_filter.mp (Finset.max'_mem Pre hPre)
    rcases Finset.mem_image.mp hv with ⟨q, hq_ico, hqv⟩
    have hp_pre : Pre.max' hPre ∈ fromPreAnchorIdx g A N := by {
      refine Finset.mem_filter.mpr ⟨hp_f.1, fun r hr hgr => ?_, ⟨q, hq_ico, hqv.trans hp_f.2.symm⟩⟩
      exact absurd (Finset.le_max' Pre r (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Finset.mem_Ioo.mp hr).2, hgr.trans hp_f.2⟩))
        (not_le_of_gt (Finset.mem_Ioo.mp hr).1)
    }
    rw [hemp] at hp_pre
    exact Finset.notMem_empty _ hp_pre
  · rcases hc.2 with ⟨q, hq_ico, hqp⟩
    exact h_no (g p) (hqp ▸ Finset.mem_image_of_mem g hq_ico) p (Finset.mem_range.mp hp) rfl
}

/-- On anchor-depleted windows, back pointers stay in `[A, N)` and `[0, N)` fibers match. -/
lemma anchor_depleted_prefix_occ_eq (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (h_dep : fromPreAnchorIdx g A N = ∅) :
    (∀ m ∈ fromPosIdx g A N, m - g (m + 1) ∈ Finset.Ico A N \ fromLastIdx g A N) ∧
      (∀ v ∈ (Finset.Ico A N).image g, valueOcc g 0 N v = valueOcc g A N v ∧
        evenValueOcc g 0 N v = evenValueOcc g A N v ∧
        oddValueOcc g 0 N v = oddValueOcc g A N v) := by {
  refine ⟨fun m hm => by { simpa [h_dep] using isVanEckFrom_backPtr_mem g M_0 A N m h_rec hA hm },
    fun v hv => ?_⟩
  have h_occ : valueOcc g 0 N v = valueOcc g A N v := by {
    ext m
    simp only [valueOcc, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun hm => ⟨⟨?_, hm.1.2⟩, hm.2⟩, fun hm => ⟨⟨Nat.zero_le m, hm.1.2⟩, hm.2⟩⟩
    by_contra hltA
    exact (fromPreAnchorIdx_eq_empty_iff g A N).mp h_dep v hv m (by { omega }) hm.2
  }
  exact ⟨h_occ, by { rw [evenValueOcc, evenValueOcc, h_occ] },
    by { rw [oddValueOcc, oddValueOcc, h_occ] }⟩
}

/-- On anchor-depleted windows, every seen `returnChain` spans `fromZeroIdx` to `fromLastIdx`. -/
theorem anchor_depleted_returnChain_endpoints (g : ℕ → ℕ) (M_0 A N v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (h_dep : fromPreAnchorIdx g A N = ∅)
    (hv : v ∈ (Finset.Ico A N).image g) :
    0 < (returnChain g A N v).length ∧ ∀ _hpos : 0 < (returnChain g A N v).length,
      (returnChain g A N v)[0] ∈ fromZeroIdx g A N ∧
        (returnChain g A N v)[(returnChain g A N v).length - 1] ∈ fromLastIdx g A N := by {
  have hsm := returnChain_strictMono_and_mem g A N v
  rcases Finset.mem_image.mp hv with ⟨q, hq_ico, hqv⟩
  have hpos : 0 < (returnChain g A N v).length :=
    hsm.1 ▸ Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_ico, hqv⟩⟩
  refine ⟨hpos, fun _ => ⟨?_, ?_⟩⟩
  · have hc0 := Finset.mem_filter.mp (hsm.2.1 0 hpos)
    have hi0 := Finset.mem_Ico.mp hc0.1
    refine Finset.mem_filter.mpr ⟨hc0.1,
      (isVanEckFrom_zero_iff_first_occ g M_0 ((returnChain g A N v)[0]) h_rec (by { omega })).mpr
        (fun i hi heq => ?_)⟩
    by_cases hiA : i < A
    · exact (fromPreAnchorIdx_eq_empty_iff g A N).mp h_dep v hv i hiA (heq.trans hc0.2)
    · rcases hsm.2.2.1 i (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, heq.trans hc0.2⟩) with ⟨idx, hidx, rfl⟩
      exact absurd ((hsm.2.2.2 0 idx hpos hidx).1 (Nat.zero_le idx)) (by { omega })
  · have hlast_lt : (returnChain g A N v).length - 1 < (returnChain g A N v).length := by { omega }
    have hcl := Finset.mem_filter.mp (hsm.2.1 ((returnChain g A N v).length - 1) hlast_lt)
    refine Finset.mem_filter.mpr ⟨hcl.1, fun r hr heq => ?_⟩
    have hi := And.intro (Finset.mem_Ioo.mp hr) (Finset.mem_Ico.mp hcl.1)
    rcases hsm.2.2.1 r (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, hi.1.2⟩, heq.trans hcl.2⟩) with ⟨idx, hidx, rfl⟩
    exact absurd ((hsm.2.2.2 idx ((returnChain g A N v).length - 1) hidx hlast_lt).1
      (Nat.le_sub_one_of_lt hidx)) (by { omega })
}

/-- On anchor-depleted windows under `OnlyOddsAndZerosFrom g A`, each seen value's even/odd index
multiplicities differ by `≤ 1` on `[A, N)` and `[0, N)`, and a `B`-subtrack cap bounds `N - A`. -/
theorem anchor_depleted_bipartite_multiplicity_balance (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (h_odds : OnlyOddsAndZerosFrom g A)
    (hA : M_0 ≤ A) (h_dep : fromPreAnchorIdx g A N = ∅) :
    (∀ v ∈ (Finset.Ico A N).image g,
      |((evenValueOcc g A N v).card : ℤ) - ((oddValueOcc g A N v).card : ℤ)| ≤ 1 ∧
        (evenValueOcc g A N v).card ≤ (oddValueOcc g A N v).card + 1 ∧
        (oddValueOcc g A N v).card ≤ (evenValueOcc g A N v).card + 1 ∧
        |((evenValueOcc g 0 N v).card : ℤ) - ((oddValueOcc g 0 N v).card : ℤ)| ≤ 1 ∧
        ((valueOcc g A N v).card % 2 = 0 →
          (evenValueOcc g A N v).card = (oddValueOcc g A N v).card ∧
            (evenValueOcc g 0 N v).card = (oddValueOcc g 0 N v).card)) ∧
    (∀ B : ℕ, (∀ v ∈ (Finset.Ico A N).image g,
        (evenValueOcc g A N v).card ≤ B ∨ (oddValueOcc g A N v).card ≤ B) →
      N - A ≤ (2 * B + 1) * (fromZeroIdx g A N).card) := by {
  refine ⟨fun v hv => ?_, fun B hB => ?_⟩
  · have h_in := onlyOddsFrom_inWindow_bipartite_balance g M_0 A N v h_rec h_odds hA
    have hp := (anchor_depleted_prefix_occ_eq g M_0 A N h_rec hA h_dep).2 v hv
    rw [hp.2.1, hp.2.2]
    exact ⟨h_in.2.1, h_in.2.2.1, h_in.2.2.2.1, h_in.2.1,
      fun hev => ⟨h_in.2.2.2.2 hev, h_in.2.2.2.2 hev⟩⟩
  · have h_fib := (valueOcc_bipartite_card_and_signed_sum g A N 0).2.2
    rw [Nat.card_Ico] at h_fib
    have h_le : ∑ v ∈ (Finset.Ico A N).image g, (valueOcc g A N v).card ≤
        ∑ _v ∈ (Finset.Ico A N).image g, (2 * B + 1) := Finset.sum_le_sum (fun v hv => by {
      have h_card := (valueOcc_bipartite_card_and_signed_sum g A N v).1
      have h_in := onlyOddsFrom_inWindow_bipartite_balance g M_0 A N v h_rec h_odds hA
      exact (hB v hv).elim (fun _ => by { omega }) (fun _ => by { omega })
    })
    rw [h_fib, Finset.sum_const, smul_eq_mul, ← fromLastIdx_card_eq_image_card,
      isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA, h_dep, Finset.card_empty, add_zero,
      mul_comm] at h_le
    exact h_le
}

end R07Sub08
