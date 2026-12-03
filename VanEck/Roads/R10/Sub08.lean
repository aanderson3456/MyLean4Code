/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.08: Exact Quantitative Sliding-Window Distinctness Identity & `2`-Free Window Laws.
-/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road06_OnesZerosTwosTriad

namespace R10Sub08

/-! ## Section 1: Internal Return Links, Step Recurrence & Exact Window Bijection -/
/-- Internal positive return-link endpoints in `[n, n + W)` anchored inside `[n, n + W)`. -/
def inWindowLinkIdx (g : ℕ → ℕ) (n W : ℕ) : Finset ℕ :=
  (Finset.Ico n (n + W)).filter (fun m => 0 < g (m + 1) ∧ n ≤ m - g (m + 1))
/-- Short return-link endpoints in `[n + 1, n + W)` whose anchor crosses `< n`. -/
def crossWindowShortIdx (g : ℕ → ℕ) (n W : ℕ) : Finset ℕ :=
  (Finset.Ico (n + 1) (n + W)).filter
    (fun m => 1 ≤ g (m + 1) ∧ g (m + 1) ≤ W - 1 ∧ m - g (m + 1) < n)
/-- Indices `k ∈ [n + 2, n + W]` emitting positive gaps bounded by `W - 1`. -/
def windowShortGapIdx (g : ℕ → ℕ) (n W : ℕ) : Finset ℕ :=
  (Finset.Ico (n + 2) (n + W + 1)).filter (fun k => 1 ≤ g k ∧ g k ≤ W - 1)

/-- Gap bounds (`1 ≤ g(m + 1) ≤ m - n ≤ W - 1`), domain equivalences, and step recurrence. -/
lemma inWindowLinkIdx_bounds_and_succ (g : ℕ → ℕ) (M_0 n W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) :
    (∀ m ∈ inWindowLinkIdx g n W, n + 1 ≤ m ∧ m < n + W ∧ 1 ≤ g (m + 1) ∧
      g (m + 1) ≤ m - n ∧ g (m + 1) ≤ W - 1 ∧ g (m - g (m + 1)) = g m) ∧
      inWindowLinkIdx g n W =
        (Finset.Ico (n + 1) (n + W)).filter (fun m => 0 < g (m + 1) ∧ n ≤ m - g (m + 1)) ∧
      (1 ≤ W → inWindowLinkIdx g n W =
        (Finset.Icc (n + 1) (n + W - 1)).filter (fun m => 0 < g (m + 1) ∧ n ≤ m - g (m + 1))) ∧
      (inWindowLinkIdx g n (W + 1)).card = (inWindowLinkIdx g n W).card +
        (if 1 ≤ g (n + (W + 1)) ∧ g (n + (W + 1)) ≤ W then 1 else 0) := by {
  have h_mem : ∀ m ∈ inWindowLinkIdx g n W, n + 1 ≤ m ∧ m < n + W ∧ 1 ≤ g (m + 1) ∧
      g (m + 1) ≤ m - n ∧ g (m + 1) ≤ W - 1 ∧ g (m - g (m + 1)) = g m := fun m hm => by {
    rcases Finset.mem_filter.mp hm with ⟨hmi, hpos, hge⟩
    have hm_ico := Finset.mem_Ico.mp hmi
    have hl := isVanEckFrom_pos_link g M_0 m h_rec (by { omega }) hpos
    exact ⟨by { omega }, hm_ico.2, by { omega }, by { omega }, by { omega }, hl.2.1⟩ }
  have h_ico : inWindowLinkIdx g n W =
      (Finset.Ico (n + 1) (n + W)).filter (fun m => 0 < g (m + 1) ∧ n ≤ m - g (m + 1)) :=
    Finset.Subset.antisymm (fun m hm => Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(h_mem m hm).1, (h_mem m hm).2.1⟩, (Finset.mem_filter.mp hm).2⟩)
      (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (Nat.le_succ n)))
  have h_icc : 1 ≤ W → inWindowLinkIdx g n W =
      (Finset.Icc (n + 1) (n + W - 1)).filter (fun m => 0 < g (m + 1) ∧ n ≤ m - g (m + 1)) :=
    fun hW => by {
      rw [h_ico, ← Finset.Ico_add_one_right_eq_Icc,
        congrArg (Finset.Ico (n + 1)) (by { omega } : n + W - 1 + 1 = n + W)] }
  refine ⟨h_mem, h_ico, h_icc, ?_⟩
  have h_le_end : g (n + (W + 1)) ≤ n + W := (congrArg g (Nat.add_assoc n W 1)).symm ▸
    isVanEckFrom_succ_le g M_0 (n + W) h_rec (by { omega })
  have h_ins : Finset.Ico n (n + (W + 1)) = insert (n + W) (Finset.Ico n (n + W)) :=
    Finset.ext (fun x => by {
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega })
  have h_not : n + W ∉ inWindowLinkIdx g n W := fun hm =>
    absurd (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2 (by { omega })
  unfold inWindowLinkIdx
  rw [h_ins, Finset.filter_insert]
  change (if 0 < g (n + (W + 1)) ∧ n ≤ n + W - g (n + (W + 1)) then
      insert (n + W) (inWindowLinkIdx g n W) else inWindowLinkIdx g n W).card =
    (inWindowLinkIdx g n W).card + (if 1 ≤ g (n + (W + 1)) ∧ g (n + (W + 1)) ≤ W then 1 else 0)
  by_cases hc : 1 ≤ g (n + (W + 1)) ∧ g (n + (W + 1)) ≤ W
  · rw [if_pos (by { omega }), if_pos hc, Finset.card_insert_of_notMem h_not]
  · rw [if_neg (by { omega }), if_neg hc, Nat.add_zero]
}

/-- **Exact Quantitative Sliding-Window Distinctness Identity & Return-Link Bijection**:
on `[n, n + W)` (`M_0 ≤ n`), `m ↦ m - g (m + 1)` maps `inWindowLinkIdx g n W` bijectively onto
`Finset.Ico n (n + W) \ fromLastIdx g n (n + W)`, giving `W - |image| = #inWindowLinkIdx`. -/
theorem isVanEckFrom_inWindowLink_bijOn_and_card (g : ℕ → ℕ) (M_0 n W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) :
    Set.BijOn (fun m => m - g (m + 1)) (inWindowLinkIdx g n W : Set ℕ)
      ((Finset.Ico n (n + W) \ fromLastIdx g n (n + W) : Finset ℕ) : Set ℕ) ∧
      (Finset.Ico n (n + W)).card - ((Finset.Ico n (n + W)).image g).card =
        (inWindowLinkIdx g n W).card ∧
      ((Finset.Ico n (n + W)).image g).card + (inWindowLinkIdx g n W).card = W ∧
      (((Finset.Ico n (n + W)).image g).card = W ↔ inWindowLinkIdx g n W = ∅) := by {
  let repIdx := Finset.Ico n (n + W) \ fromLastIdx g n (n + W)
  have h_maps : ∀ m ∈ inWindowLinkIdx g n W, m - g (m + 1) ∈ repIdx := fun m hm => by {
    rcases Finset.mem_filter.mp hm with ⟨hmi, hpos, hge⟩
    rcases Finset.mem_union.mp (isVanEckFrom_backPtr_mem g M_0 n (n + W) m h_rec hn
      (Finset.mem_filter.mpr ⟨hmi, hpos⟩)) with h_in | h_pre
    · exact h_in
    · exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp h_pre).1) (by { omega }) }
  have h_inj : Set.InjOn (fun m => m - g (m + 1)) (inWindowLinkIdx g n W : Set ℕ) :=
    fun m₁ hm₁ m₂ hm₂ heq => isVanEckFrom_backPtr_inj g M_0 m₁ m₂ h_rec
      (hn.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1)
      (hn.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1)
      (Finset.mem_filter.mp hm₁).2.1 (Finset.mem_filter.mp hm₂).2.1 heq
  have h_surj : Set.SurjOn (fun m => m - g (m + 1)) (inWindowLinkIdx g n W : Set ℕ)
      (repIdx : Set ℕ) := fun p hp => by {
    have hp_mem : p ∈ repIdx := Finset.mem_coe.mp hp
    rcases isVanEckFrom_backPtr_surj g M_0 n (n + W) p h_rec hn
      (Finset.mem_union_left _ hp_mem) with ⟨m, hm_pos, hm_eq⟩
    rcases Finset.mem_filter.mp hm_pos with ⟨hmi, hpos⟩
    have hp_ge := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hp_mem).1).1
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmi, hpos, hm_eq.symm ▸ hp_ge⟩), hm_eq⟩ }
  have h_card_eq : (inWindowLinkIdx g n W).card = repIdx.card :=
    Finset.card_nbij (fun m => m - g (m + 1)) h_maps h_inj h_surj
  have h_sub : fromLastIdx g n (n + W) ⊆ Finset.Ico n (n + W) := Finset.filter_subset _ _
  have h_last_le := (fromLastIdx_card_eq_image_card g n (n + W)) ▸ Finset.card_le_card h_sub
  change (inWindowLinkIdx g n W).card =
    (Finset.Ico n (n + W) \ fromLastIdx g n (n + W)).card at h_card_eq
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, fromLastIdx_card_eq_image_card]
    at h_card_eq
  have h_ico : (Finset.Ico n (n + W)).card = W :=
    (Nat.card_Ico n (n + W)).trans (Nat.add_sub_cancel_left n W)
  refine ⟨⟨fun m hm => Finset.mem_coe.mpr (h_maps m (Finset.mem_coe.mp hm)), h_inj, h_surj⟩,
    h_card_eq.symm, by { omega }, ?_⟩
  rw [← Finset.card_eq_zero]
  omega
}

/-! ## Section 2: Short-Gap Counting Sandwich & Quantitative Window Upgrade -/
/-- Exact partition of `windowShortGapIdx` and `W - 2` bound on `crossWindowShortIdx`. -/
lemma shortGap_partition_and_cross_le (g : ℕ → ℕ) (M_0 n W : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hn : M_0 ≤ n) : (windowShortGapIdx g n W).card =
      (inWindowLinkIdx g n W).card + (crossWindowShortIdx g n W).card ∧
      (2 ≤ W → (crossWindowShortIdx g n W).card ≤ W - 2) := by {
  let allShort := (Finset.Ico (n + 1) (n + W)).filter (fun m => 1 ≤ g (m + 1) ∧ g (m + 1) ≤ W - 1)
  have h_shift : (windowShortGapIdx g n W).card = allShort.card := (Finset.card_nbij (· + 1)
    (fun m hm => by {
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      change m + 1 ∈ windowShortGapIdx g n W
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩,
        (Finset.mem_filter.mp hm).2⟩ })
    (fun m₁ _ m₂ _ heq => Nat.succ.inj heq) (fun k hk => by {
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hk) with ⟨hki, hbnd⟩
      have hi := Finset.mem_Ico.mp hki
      have hs : k - 1 + 1 = k := by { omega }
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hs.symm ▸ hbnd⟩), hs⟩ })).symm
  have hb := inWindowLinkIdx_bounds_and_succ g M_0 n W h_rec hn
  have h_in_eq : allShort.filter (fun m => n ≤ m - g (m + 1)) = inWindowLinkIdx g n W :=
    Finset.ext (fun m => ⟨fun hm => hb.2.1.symm ▸ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1, (Finset.mem_filter.mp hm).2⟩,
      fun hm => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨(hb.1 m hm).1, (hb.1 m hm).2.1⟩, (hb.1 m hm).2.2.1,
          (hb.1 m hm).2.2.2.2.1⟩, (Finset.mem_filter.mp hm).2.2⟩⟩)
  have h_cr_eq : allShort.filter (fun m => ¬ n ≤ m - g (m + 1)) = crossWindowShortIdx g n W :=
    Finset.ext (fun m => by {
      simp only [allShort, crossWindowShortIdx, Finset.mem_filter, Finset.mem_Ico]
      omega })
  have h_part := Finset.card_filter_add_card_filter_not (s := allShort)
    (p := fun m => n ≤ m - g (m + 1))
  rw [h_in_eq, h_cr_eq, ← h_shift] at h_part
  refine ⟨h_part.symm, fun hW2 => ?_⟩
  have h_inj : Set.InjOn (fun m => m - g (m + 1)) (crossWindowShortIdx g n W : Set ℕ) :=
    fun m₁ hm₁ m₂ hm₂ heq => isVanEckFrom_backPtr_inj g M_0 m₁ m₂ h_rec
      (hn.trans (Nat.le_of_succ_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1))
      (hn.trans (Nat.le_of_succ_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1))
      (Finset.mem_filter.mp hm₁).2.1 (Finset.mem_filter.mp hm₂).2.1 heq
  have h_sub : (crossWindowShortIdx g n W).image (fun m => m - g (m + 1)) ⊆
      Finset.Ico (n - (W - 2)) n := fun p hp => by {
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hmi, _, hleW, hlt_n⟩
    have hi := Finset.mem_Ico.mp hmi
    exact Finset.mem_Ico.mpr ⟨by { omega }, hlt_n⟩ }
  have hc := (Finset.card_image_of_injOn h_inj).symm.trans_le (Finset.card_le_card h_sub)
  rw [Nat.card_Ico] at hc
  omega
}

/-- **Two-Sided Quantitative Short-Gap Sandwich**: bounds `W - |image g [n, n + W)|` above by
`#{k ∈ [n + 2, n + W] | 1 ≤ g k ≤ W - 1}` (and `[n + 1, n + W]`) with `≤ W - 2` slack. -/
theorem isVanEckFrom_window_deficit_shortGap_sandwich (g : ℕ → ℕ) (M_0 n W : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) :
    (W - ((Finset.Ico n (n + W)).image g).card) + (crossWindowShortIdx g n W).card =
      (windowShortGapIdx g n W).card ∧
      W - ((Finset.Ico n (n + W)).image g).card ≤ (windowShortGapIdx g n W).card ∧
      (1 ≤ W → W - ((Finset.Ico n (n + W)).image g).card ≤
        ((Finset.Icc (n + 2) (n + W)).filter (fun k => 1 ≤ g k ∧ g k ≤ W - 1)).card) ∧
      (1 ≤ W → W - ((Finset.Ico n (n + W)).image g).card ≤
        ((Finset.Icc (n + 1) (n + W)).filter (fun k => 1 ≤ g k ∧ g k ≤ W - 1)).card) ∧
      (2 ≤ W → (windowShortGapIdx g n W).card ≤
        (W - ((Finset.Ico n (n + W)).image g).card) + (W - 2)) := by {
  have h_id := isVanEckFrom_inWindowLink_bijOn_and_card g M_0 n W h_rec hn
  have h_pt := shortGap_partition_and_cross_le g M_0 n W h_rec hn
  have h_ico : (Finset.Ico n (n + W)).card = W :=
    (Nat.card_Ico n (n + W)).trans (Nat.add_sub_cancel_left n W)
  rw [h_ico] at h_id
  have h_icc2 : windowShortGapIdx g n W =
      (Finset.Icc (n + 2) (n + W)).filter (fun k => 1 ≤ g k ∧ g k ≤ W - 1) := by {
    unfold windowShortGapIdx
    rw [Finset.Ico_add_one_right_eq_Icc] }
  have h_sub1 : (Finset.Icc (n + 2) (n + W)).filter (fun k => 1 ≤ g k ∧ g k ≤ W - 1) ⊆
      (Finset.Icc (n + 1) (n + W)).filter (fun k => 1 ≤ g k ∧ g k ≤ W - 1) := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.le_of_succ_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩, (Finset.mem_filter.mp hk).2⟩
  have h_le1 := Finset.card_le_card h_sub1
  refine ⟨by { omega }, by { omega }, fun _ => h_icc2 ▸ (by { omega }),
    fun _ => le_trans (h_icc2 ▸ (by { omega })) h_le1, fun hW2 => ?_⟩
  have h_cr := h_pt.2 hW2
  omega
}

/-- **Quantitative & Asymptotic Upgrade of Road 10's `infinite_le_K_iff_noninjective_windows`**
to arbitrary post-cut `IsVanEckFrom g M_0` sequences (`1 ≤ K`). -/
theorem isVanEckFrom_infinite_shortGaps_iff_noninjective_windows (g : ℕ → ℕ) (M_0 K : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hK : 1 ≤ K) :
    (∀ n ≥ M_0, ((Finset.Ico n (n + (K + 1))).image g).card ≤ K ↔
      ∃ m ∈ Finset.Ico (n + 1) (n + K + 1), 0 < g (m + 1) ∧ n ≤ m - g (m + 1)) ∧
      ((∀ N, ∃ k > N, 1 ≤ g k ∧ g k ≤ K) ↔
        ∀ N, ∃ n > N, ((Finset.Ico n (n + (K + 1))).image g).card ≤ K) := by {
  have h_win : ∀ n ≥ M_0, ((Finset.Ico n (n + (K + 1))).image g).card ≤ K ↔
      ∃ m ∈ Finset.Ico (n + 1) (n + K + 1), 0 < g (m + 1) ∧ n ≤ m - g (m + 1) := fun n hn => by {
    have hid := isVanEckFrom_inWindowLink_bijOn_and_card g M_0 n (K + 1) h_rec hn
    have hb := (inWindowLinkIdx_bounds_and_succ g M_0 n (K + 1) h_rec hn).2.1
    have h_pos : ((Finset.Ico n (n + (K + 1))).image g).card ≤ K ↔
        0 < (inWindowLinkIdx g n (K + 1)).card := by { omega }
    rw [h_pos, Finset.card_pos, hb]
    simp only [Finset.Nonempty, Finset.mem_filter, ← Nat.add_assoc] }
  refine ⟨h_win, ⟨fun h_inf N => ?_, fun h_noninj N => ?_⟩⟩
  · rcases h_inf (max N M_0 + K + 2) with ⟨k, hk_gt, hk1, hkK⟩
    let n := k - 1 - g k
    have hs : k - 1 + 1 = k := by { omega }
    exact ⟨n, by { omega }, (h_win n (by { omega })).mpr
      ⟨k - 1, Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, hs.symm ▸ hk1, hs.symm ▸ le_rfl⟩⟩
  · rcases h_noninj (max N M_0) with ⟨n, hn_gt, hcard⟩
    rcases (h_win n (by { omega })).mp hcard with ⟨m, hm_ico, hpos, hge⟩
    have hm_mem : m ∈ inWindowLinkIdx g n (K + 1) :=
      (inWindowLinkIdx_bounds_and_succ g M_0 n (K + 1) h_rec (by { omega })).2.1.symm ▸
        Finset.mem_filter.mpr ⟨hm_ico, hpos, hge⟩
    have hb := (inWindowLinkIdx_bounds_and_succ g M_0 n (K + 1) h_rec (by { omega })).1 m hm_mem
    have hmi := Finset.mem_Ico.mp hm_ico
    exact ⟨m + 1, by { omega }, hb.2.2.1, by { omega }⟩
}

/-! ## Section 3: Exact `W = 2, 3, 4` Laws & `2`-Free Tail Specializations -/
/-- Explicit cardinality formulas for `inWindowLinkIdx g n W` at `W = 2, 3, 4`. -/
lemma inWindowLinkIdx_card_two_three_four (g : ℕ → ℕ) (M_0 n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) :
    (inWindowLinkIdx g n 2).card = (if g (n + 2) = 1 then 1 else 0) ∧
      (inWindowLinkIdx g n 3).card =
        (if g (n + 2) = 1 then 1 else 0) + (if g (n + 3) = 1 ∨ g (n + 3) = 2 then 1 else 0) ∧
      (inWindowLinkIdx g n 4).card = (if g (n + 2) = 1 then 1 else 0) +
        (if g (n + 3) = 1 ∨ g (n + 3) = 2 then 1 else 0) +
        (if 1 ≤ g (n + 4) ∧ g (n + 4) ≤ 3 then 1 else 0) := by {
  have hc0 : (inWindowLinkIdx g n 0).card = 0 := by { simp [inWindowLinkIdx] }
  have hs0 := (inWindowLinkIdx_bounds_and_succ g M_0 n 0 h_rec hn).2.2.2
  have hs1 := (inWindowLinkIdx_bounds_and_succ g M_0 n 1 h_rec hn).2.2.2
  have hs2 := (inWindowLinkIdx_bounds_and_succ g M_0 n 2 h_rec hn).2.2.2
  have hs3 := (inWindowLinkIdx_bounds_and_succ g M_0 n 3 h_rec hn).2.2.2
  have hc1 : (inWindowLinkIdx g n 1).card = 0 := by {
    change (inWindowLinkIdx g n 1).card =
      (inWindowLinkIdx g n 0).card + (if 1 ≤ g (n + 1) ∧ g (n + 1) ≤ 0 then 1 else 0) at hs0
    rw [hs0, hc0, if_neg (by { omega })] }
  have hc2 : (inWindowLinkIdx g n 2).card = if g (n + 2) = 1 then 1 else 0 := by {
    change (inWindowLinkIdx g n 2).card =
      (inWindowLinkIdx g n 1).card + (if 1 ≤ g (n + 2) ∧ g (n + 2) ≤ 1 then 1 else 0) at hs1
    rw [hs1, hc1, Nat.zero_add]
    by_cases h2 : g (n + 2) = 1
    · rw [if_pos (by { omega }), if_pos h2]
    · rw [if_neg (by { omega }), if_neg h2] }
  have hc3 : (inWindowLinkIdx g n 3).card =
      (if g (n + 2) = 1 then 1 else 0) + (if g (n + 3) = 1 ∨ g (n + 3) = 2 then 1 else 0) := by {
    change (inWindowLinkIdx g n 3).card =
      (inWindowLinkIdx g n 2).card + (if 1 ≤ g (n + 3) ∧ g (n + 3) ≤ 2 then 1 else 0) at hs2
    rw [hs2, hc2]
    congr 1
    by_cases h3 : g (n + 3) = 1 ∨ g (n + 3) = 2
    · rw [if_pos (by { omega }), if_pos h3]
    · rw [if_neg (by { omega }), if_neg h3] }
  change (inWindowLinkIdx g n 4).card =
    (inWindowLinkIdx g n 3).card + (if 1 ≤ g (n + 4) ∧ g (n + 4) ≤ 3 then 1 else 0) at hs3
  exact ⟨hc2, hc3, hs3.trans (congrArg (· + _) hc3)⟩
}

/-- Clearance after `g(n + 2) = 1` and palindromic `[1, X, X, 1]` characterization. -/
lemma window_clearance_and_palindrome_iff (g : ℕ → ℕ) (M_0 n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) :
    ¬ (g (n + 2) = 1 ∧ g (n + 3) = 2) ∧
      (¬ (g (n + 2) = 1 ∧ g (n + 3) = 1) → g (n + 2) = 1 → g (n + 4) ≠ 1 ∧ g (n + 4) ≠ 3) ∧
      ((g (n + 3) = 1 ∧ g (n + 4) = 3) ↔
        (g n = 1 ∧ g (n + 1) = g (n + 2) ∧ g (n + 1) ≠ 1 ∧ g (n + 3) = 1)) := by {
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun hno11 h1 => ⟨fun h4_1 => ?_, fun h4_3 => ?_⟩,
    ⟨fun ⟨h3, h4⟩ => ?_, fun ⟨hn1, h12, hne1, h3⟩ => ⟨h3, ?_⟩⟩⟩
  · have heq_n := (isVanEckFrom_succ_eq_one_iff g M_0 (n + 1) h_rec
      (by { omega }) (by { omega })).mp h1
    change g n = g (n + 1) at heq_n
    have h2' : g ((n + 2) + 1) = 2 := h2
    have hl := isVanEckFrom_pos_link g M_0 (n + 2) h_rec (by { omega }) (by { omega })
    have hprev := (congrArg g (by { omega } : n = n + 2 - g ((n + 2) + 1))).trans hl.2.1
    exact hl.2.2 (n + 1) (by { omega }) (by { omega }) (heq_n.symm.trans hprev)
  · have heq := (isVanEckFrom_succ_eq_one_iff g M_0 (n + 3) h_rec
      (by { omega }) (by { omega })).mp h4_1
    change g (n + 2) = g (n + 3) at heq
    exact hno11 ⟨h1, heq.symm.trans h1⟩
  · have heq_n := (isVanEckFrom_succ_eq_one_iff g M_0 (n + 1) h_rec
      (by { omega }) (by { omega })).mp h1
    change g n = g (n + 1) at heq_n
    have h4' : g ((n + 3) + 1) = 3 := h4_3
    have hl := isVanEckFrom_pos_link g M_0 (n + 3) h_rec (by { omega }) (by { omega })
    have hprev := (congrArg g (by { omega } : n = n + 3 - g ((n + 3) + 1))).trans hl.2.1
    exact hl.2.2 (n + 1) (by { omega }) (by { omega }) (heq_n.symm.trans hprev)
  · have h12 := (isVanEckFrom_succ_eq_one_iff g M_0 (n + 2) h_rec
      (by { omega }) (by { omega })).mp h3
    change g (n + 1) = g (n + 2) at h12
    have h4' : g ((n + 3) + 1) = 3 := h4
    have hl := isVanEckFrom_pos_link g M_0 (n + 3) h_rec (by { omega }) (by { omega })
    have hn_eq := (congrArg g (by { omega } : n = n + 3 - g ((n + 3) + 1))).trans
      (hl.2.1.trans h3)
    exact ⟨hn_eq, h12, h3 ▸ hl.2.2 (n + 1) (by { omega }) (by { omega }), h3⟩
  · refine (isVanEckFrom_eq_gap_of_consec g M_0 n (n + 3) h_rec (by { omega }) (by { omega })
      (hn1.trans h3.symm) (fun k hk1 hk2 => ?_)).trans (by { omega })
    rw [h3]
    rcases (by { omega } : k = n + 1 ∨ k = n + 2) with rfl | rfl
    · exact hne1
    · exact h12 ▸ hne1
}

/-- **Exact `W = 2` & `W = 3` Sliding-Window Distinctness Laws** (general `IsVanEckFrom`,
`(1, 1)`-free lower bound `2 ≤ |image|`, and `2`-free reduction to `1`-count). -/
theorem isVanEckFrom_window_two_and_three_exact (g : ℕ → ℕ) (M_0 n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) :
    (2 - ((Finset.Ico n (n + 2)).image g).card = (if g (n + 2) = 1 then 1 else 0) ∧
      (((Finset.Ico n (n + 2)).image g).card = 2 ↔ g (n + 2) ≠ 1)) ∧
      3 - ((Finset.Ico n (n + 3)).image g).card =
        (if g (n + 2) = 1 then 1 else 0) + (if g (n + 3) = 1 ∨ g (n + 3) = 2 then 1 else 0) ∧
      (¬ (g (n + 2) = 1 ∧ g (n + 3) = 1) → 2 ≤ ((Finset.Ico n (n + 3)).image g).card) ∧
      (g (n + 3) ≠ 2 → 3 - ((Finset.Ico n (n + 3)).image g).card =
        ((Finset.Ico (n + 2) (n + 4)).filter (fun k => g k = 1)).card) := by {
  rcases inWindowLinkIdx_card_two_three_four g M_0 n h_rec hn with ⟨hc2, hc3, _⟩
  have hno_12 := (window_clearance_and_palindrome_iff g M_0 n h_rec hn).1
  have hid2 := (isVanEckFrom_inWindowLink_bijOn_and_card g M_0 n 2 h_rec hn).2.2.1
  have hid3 := (isVanEckFrom_inWindowLink_bijOn_and_card g M_0 n 3 h_rec hn).2.2.1
  have h_pair : Finset.Ico (n + 2) (n + 4) = insert (n + 2) {n + 3} := Finset.ext (fun k => by {
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega })
  have hnot : n + 2 ∉ ({n + 3} : Finset ℕ).filter (fun k => g k = 1) := fun hm =>
    absurd (Finset.mem_singleton.mp (Finset.mem_filter.mp hm).1) (by { omega })
  have hs3_card : (({n + 3} : Finset ℕ).filter (fun k => g k = 1)).card =
      if g (n + 3) = 1 then 1 else 0 := by {
    rw [Finset.filter_singleton, apply_ite Finset.card, Finset.card_singleton, Finset.card_empty] }
  refine ⟨⟨by { omega }, by {
    split_ifs at hc2 with h1
    · exact ⟨fun h => by { omega }, fun hne => absurd h1 hne⟩
    · exact ⟨fun _ => h1, fun _ => by { omega }⟩ }⟩, by { omega }, fun hno11 => ?_, fun hne2 => ?_⟩
  · by_cases h1 : g (n + 2) = 1
    · rw [if_pos h1, if_neg (fun h => h.elim (fun h3 => hno11 ⟨h1, h3⟩)
        (fun h3 => hno_12 ⟨h1, h3⟩))] at hc3
      omega
    · rw [if_neg h1] at hc3
      split_ifs at hc3 with h3
      · omega
      · omega
  · rw [h_pair, Finset.filter_insert]
    have hb3 : (if g (n + 3) = 1 ∨ g (n + 3) = 2 then 1 else 0) = if g (n + 3) = 1 then 1 else 0 :=
      if_congr ⟨fun h => h.resolve_right hne2, Or.inl⟩ rfl rfl
    rw [hb3] at hc3
    by_cases h2 : g (n + 2) = 1
    · rw [if_pos h2, Finset.card_insert_of_notMem hnot, hs3_card]
      rw [if_pos h2] at hc3
      omega
    · rw [if_neg h2, hs3_card]
      rw [if_neg h2] at hc3
      omega
}

/-- **Complete `W = 4` `2`-Free Distinctness & Palindromic `[1, X, X, 1]` Extremal Theorem**:
on any `(1, 1)`-free `2`-free window `[n, n + 4)`, `2 ≤ |image|`, `|image| = 2` iff `[1, X, X, 1]`
(`X ≠ 1`, hit at `n = 1798` in `vanEckNthTerm`), and `{1, 2}`-freeness forces `3 ≤ |image|`. -/
theorem isVanEckFrom_two_free_window_four_classification (g : ℕ → ℕ) (M_0 n : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hn : M_0 ≤ n) (hne3_2 : g (n + 3) ≠ 2) (hne4_2 : g (n + 4) ≠ 2)
    (hno11_2 : ¬ (g (n + 2) = 1 ∧ g (n + 3) = 1)) (hno11_3 : ¬ (g (n + 3) = 1 ∧ g (n + 4) = 1)) :
    4 - ((Finset.Ico n (n + 4)).image g).card =
      (if g (n + 2) = 1 then 1 else 0) + (if g (n + 3) = 1 then 1 else 0) +
        (if g (n + 4) = 1 ∨ g (n + 4) = 3 then 1 else 0) ∧
      2 ≤ ((Finset.Ico n (n + 4)).image g).card ∧
      (((Finset.Ico n (n + 4)).image g).card = 2 ↔ g (n + 3) = 1 ∧ g (n + 4) = 3) ∧
      (((Finset.Ico n (n + 4)).image g).card = 2 ↔
        g n = 1 ∧ g (n + 1) = g (n + 2) ∧ g (n + 1) ≠ 1 ∧ g (n + 3) = 1) ∧
      (g (n + 2) ≠ 1 → g (n + 3) ≠ 1 → g (n + 4) ≠ 1 →
        3 ≤ ((Finset.Ico n (n + 4)).image g).card) := by {
  have hc4 := (inWindowLinkIdx_card_two_three_four g M_0 n h_rec hn).2.2
  have hid4 := (isVanEckFrom_inWindowLink_bijOn_and_card g M_0 n 4 h_rec hn).2.2.1
  rcases (window_clearance_and_palindrome_iff g M_0 n h_rec hn).2 with ⟨hclr, h_pal⟩
  have hb3 : (if g (n + 3) = 1 ∨ g (n + 3) = 2 then 1 else 0) = if g (n + 3) = 1 then 1 else 0 :=
    if_congr ⟨fun h => h.resolve_right hne3_2, Or.inl⟩ rfl rfl
  have hb4 : (if 1 ≤ g (n + 4) ∧ g (n + 4) ≤ 3 then 1 else 0) =
      if g (n + 4) = 1 ∨ g (n + 4) = 3 then 1 else 0 :=
    if_congr ⟨fun _ => by { omega }, fun _ => by { omega }⟩ rfl rfl
  rw [hb3, hb4] at hc4
  have h_f : 4 - ((Finset.Ico n (n + 4)).image g).card =
      (if g (n + 2) = 1 then 1 else 0) + (if g (n + 3) = 1 then 1 else 0) +
        (if g (n + 4) = 1 ∨ g (n + 4) = 3 then 1 else 0) := by { omega }
  have h_eq2 : 2 ≤ ((Finset.Ico n (n + 4)).image g).card ∧
      (((Finset.Ico n (n + 4)).image g).card = 2 ↔ g (n + 3) = 1 ∧ g (n + 4) = 3) := by {
    by_cases c2 : g (n + 2) = 1
    · have nc3 : g (n + 3) ≠ 1 := fun h3 => hno11_2 ⟨c2, h3⟩
      have nc4 : ¬ (g (n + 4) = 1 ∨ g (n + 4) = 3) :=
        fun h => h.elim (hclr hno11_2 c2).1 (hclr hno11_2 c2).2
      rw [if_pos c2, if_neg nc3, if_neg nc4] at hc4
      exact ⟨by { omega }, ⟨fun h => by { omega }, fun ⟨h3, _⟩ => absurd h3 nc3⟩⟩
    · rw [if_neg c2, Nat.zero_add] at hc4
      split_ifs at hc4 with c3 c4 c4'
      · exact ⟨by { omega }, ⟨fun _ => ⟨c3, c4.resolve_left (fun h1 => hno11_3 ⟨c3, h1⟩)⟩,
          fun _ => by { omega }⟩⟩
      · exact ⟨by { omega }, ⟨fun h => by { omega }, fun ⟨_, h4⟩ => absurd (Or.inr h4) c4⟩⟩
      · exact ⟨by { omega }, ⟨fun h => by { omega }, fun ⟨h3, _⟩ => absurd h3 c3⟩⟩
      · exact ⟨by { omega }, ⟨fun h => by { omega }, fun ⟨h3, _⟩ => absurd h3 c3⟩⟩ }
  refine ⟨h_f, h_eq2.1, h_eq2.2, h_eq2.2.trans h_pal, fun hne2 hne3 hne4 => ?_⟩
  rw [if_neg hne2, if_neg hne3] at hc4
  split_ifs at hc4 with c4
  · omega
  · omega
}

/-- **Unconditional `vanEckNthTerm` Sliding-Window Distinctness & `InfiniteTwos` Bridges**. -/
theorem vanEck_sliding_window_distinctness_and_two_witness :
    (∀ n W, W - ((Finset.Ico n (n + W)).image vanEckNthTerm).card =
      (inWindowLinkIdx vanEckNthTerm n W).card ∧
      W - ((Finset.Ico n (n + W)).image vanEckNthTerm).card ≤
        (windowShortGapIdx vanEckNthTerm n W).card) ∧
      (∀ n, 2 ≤ ((Finset.Ico n (n + 3)).image vanEckNthTerm).card) ∧
      (∀ N_0 n, N_0 < n + 3 → ((Finset.Ico n (n + 4)).image vanEckNthTerm).card ≤ 2 →
        (vanEckNthTerm n ≠ 1 ∨ vanEckNthTerm (n + 3) ≠ 1) →
        ∃ m > N_0, vanEckNthTerm m = 2) ∧
      ((∀ N, ∃ n > N, ((Finset.Ico n (n + 4)).image vanEckNthTerm).card ≤ 2 ∧
        vanEckNthTerm (n + 3) ≠ 1) → InfiniteTwos) := by {
  have h0 := vanEckNthTerm_isVanEckFrom 0
  have h_gen : ∀ n W, W - ((Finset.Ico n (n + W)).image vanEckNthTerm).card =
      (inWindowLinkIdx vanEckNthTerm n W).card ∧
      W - ((Finset.Ico n (n + W)).image vanEckNthTerm).card ≤
        (windowShortGapIdx vanEckNthTerm n W).card := fun n W => by {
    have hid := isVanEckFrom_inWindowLink_bijOn_and_card vanEckNthTerm 0 n W h0 (Nat.zero_le n)
    have hsw := isVanEckFrom_window_deficit_shortGap_sandwich vanEckNthTerm 0 n W h0 (Nat.zero_le n)
    exact ⟨by { omega }, hsw.2.1⟩ }
  have h_w3 : ∀ n, 2 ≤ ((Finset.Ico n (n + 3)).image vanEckNthTerm).card := fun n =>
    (isVanEckFrom_window_two_and_three_exact vanEckNthTerm 0 n h0 (Nat.zero_le n)).2.2.1
      (vanEck_no_consecutive_ones (n + 2))
  have h_wit : ∀ N_0 n, N_0 < n + 3 → ((Finset.Ico n (n + 4)).image vanEckNthTerm).card ≤ 2 →
      (vanEckNthTerm n ≠ 1 ∨ vanEckNthTerm (n + 3) ≠ 1) →
      ∃ m > N_0, vanEckNthTerm m = 2 := fun N_0 n hN hle2 hnot_pal => by {
    by_contra h_none
    push Not at h_none
    have hc4 := isVanEckFrom_two_free_window_four_classification vanEckNthTerm 0 n h0
      (Nat.zero_le n) (h_none (n + 3) hN) (h_none (n + 4) (by { omega }))
      (vanEck_no_consecutive_ones (n + 2)) (vanEck_no_consecutive_ones (n + 3))
    have heq2 : ((Finset.Ico n (n + 4)).image vanEckNthTerm).card = 2 :=
      le_antisymm hle2 hc4.2.1
    rcases hc4.2.2.2.1.mp heq2 with ⟨hn1, _, _, h3_1⟩
    exact hnot_pal.elim (fun h => h hn1) (fun h => h h3_1) }
  refine ⟨h_gen, h_w3, h_wit, fun h_inf N => ?_⟩
  rcases h_inf N with ⟨n, hn_gt, hle2, hne3⟩
  exact h_wit N n (by { omega }) hle2 (Or.inr hne3)
}

end R10Sub08
