/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 07.09: Seen-Value Lifespan Parity Conservation (`ParityPreserving` vs `ParityFlipping`).
-/
import Roads.Road07_ParityCascadeAndEvens

namespace R07Sub09

/-- Distinct values active in the post-cut window `[A, N)`. -/
def windowSeenValues (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ := (Finset.Ico A N).image g

/-- Entry anchor of `v`'s active chain in `[A, N)`: last pre-cut occurrence in `[0, A)` if `v`
appeared before `A`, otherwise first window occurrence (birth) in `[A, N)`. -/
def chainAnchor (g : ℕ → ℕ) (A N v : ℕ) : ℕ :=
  if hp : ((Finset.range A).filter (fun p => g p = v)).Nonempty then
    ((Finset.range A).filter (fun p => g p = v)).max' hp
  else if hw : ((Finset.Ico A N).filter (fun m => g m = v)).Nonempty then
    ((Finset.Ico A N).filter (fun m => g m = v)).min' hw
  else 0

/-- Final occurrence of `v` in `[A, N)` (frontier endpoint of `v`'s active chain). -/
def chainLastOcc (g : ℕ → ℕ) (A N v : ℕ) : ℕ :=
  if hw : ((Finset.Ico A N).filter (fun m => g m = v)).Nonempty then
    ((Finset.Ico A N).filter (fun m => g m = v)).max' hw
  else 0

/-- Positive return links in `[A, N)` belonging to value `v`'s chain. -/
def chainPosIdx (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ := (fromPosIdx g A N).filter (fun m => g m = v)

/-- Odd return-gap links in `[A, N)` belonging to value `v`'s chain. -/
def chainOddGapIdx (g : ℕ → ℕ) (A N v : ℕ) : Finset ℕ :=
  (fromOddGapIdx g A N).filter (fun m => g m = v)

/-- Active chains in `[A, N)` whose frontier parity equals their entry-anchor parity. -/
def parityPreservingChains (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (windowSeenValues g A N).filter (fun v => chainLastOcc g A N v % 2 = chainAnchor g A N v % 2)

/-- Active chains in `[A, N)` whose frontier parity flips relative to their entry anchor. -/
def parityFlippingChains (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (windowSeenValues g A N).filter (fun v => chainLastOcc g A N v % 2 ≠ chainAnchor g A N v % 2)

/-- Parity-preserving chains in `[A, N)` that traverse at least one odd return gap. -/
def activeOddPreservingChains (g : ℕ → ℕ) (A N : ℕ) : Finset ℕ :=
  (parityPreservingChains g A N).filter (fun v => (chainOddGapIdx g A N v).Nonempty)

/-- Singleton frontier-fiber characterization of `chainLastOcc` and `chainAnchor ≤ chainLastOcc`. -/
lemma chainLastOcc_filter_eq (g : ℕ → ℕ) (A N v : ℕ) (hv : v ∈ windowSeenValues g A N) :
    (fromLastIdx g A N).filter (fun p => g p = v) = {chainLastOcc g A N v} ∧
      chainAnchor g A N v ≤ chainLastOcc g A N v := by {
  rcases Finset.mem_image.mp hv with ⟨q0, hq0_ico, rfl⟩
  let W := (Finset.Ico A N).filter (fun m => g m = g q0)
  have hw : W.Nonempty := ⟨q0, Finset.mem_filter.mpr ⟨hq0_ico, rfl⟩⟩
  have hl_eq : chainLastOcc g A N (g q0) = W.max' hw := dif_pos hw
  have hl_f := Finset.mem_filter.mp (hl_eq ▸ Finset.max'_mem W hw)
  have hl_i := Finset.mem_Ico.mp hl_f.1
  refine ⟨Finset.ext (fun p => ?_), ?_⟩
  · simp only [fromLastIdx, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hp_i, hp_no⟩, hp_v⟩ => ?_, fun hp => hp ▸ ⟨⟨hl_f.1, fun r hr heq => by {
      have hri := Finset.mem_Ioo.mp hr
      have hle := Finset.le_max' W r (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by { omega }, hri.2⟩, heq.trans hl_f.2⟩)
      omega }⟩, hl_f.2⟩⟩
    have hle := Finset.le_max' W p (Finset.mem_filter.mpr ⟨hp_i, hp_v⟩)
    by_contra hne
    exact hp_no _ (Finset.mem_Ioo.mpr ⟨by { omega }, hl_i.2⟩) (hl_f.2.trans hp_v.symm)
  · by_cases hp : ((Finset.range A).filter (fun p => g p = g q0)).Nonempty
    · have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hp)).1
      rw [chainAnchor, dif_pos hp]
      omega
    · rw [chainAnchor, dif_neg hp, dif_pos hw, hl_eq]
      exact Finset.min'_le W _ (Finset.max'_mem W hw)
}

/-- Singleton birth/pre-anchor fiber characterization of `chainAnchor` for `IsVanEckFrom g M_0`. -/
lemma chainAnchor_filter_eq (g : ℕ → ℕ) (M_0 A N v : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hA : M_0 ≤ A) (hv : v ∈ windowSeenValues g A N) :
    (fromZeroIdx g A N ∪ fromPreAnchorIdx g A N).filter (fun p => g p = v) =
      {chainAnchor g A N v} := by {
  rcases Finset.mem_image.mp hv with ⟨q0, hq0_ico, rfl⟩
  let W := (Finset.Ico A N).filter (fun m => g m = g q0)
  let P := (Finset.range A).filter (fun p => g p = g q0)
  have hw : W.Nonempty := ⟨q0, Finset.mem_filter.mpr ⟨hq0_ico, rfl⟩⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
  by_cases hp : P.Nonempty
  · have ha_eq : chainAnchor g A N (g q0) = P.max' hp := dif_pos hp
    have ha_f := Finset.mem_filter.mp (ha_eq ▸ Finset.max'_mem P hp)
    have ha_lt := Finset.mem_range.mp ha_f.1
    refine ⟨fun ⟨hzp, hp_v⟩ => ?_, fun hp_eq => hp_eq ▸ ⟨Or.inr (Finset.mem_filter.mpr
      ⟨ha_f.1, fun r hr heq => by {
        have hri := Finset.mem_Ioo.mp hr
        have hle := Finset.le_max' P r
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hri.2, heq.trans ha_f.2⟩)
        omega }, ⟨q0, hq0_ico, ha_f.2.symm⟩⟩), ha_f.2⟩⟩
    rcases hzp with hz | hpre
    · have hzf := Finset.mem_filter.mp hz
      have hp_ge := (Finset.mem_Ico.mp hzf.1).1
      exact False.elim (((isVanEckFrom_zero_iff_first_occ g M_0 p h_rec (by { omega })).mp hzf.2)
        _ (by { omega }) (ha_f.2.trans hp_v.symm))
    · have hpf := Finset.mem_filter.mp hpre
      have hle := Finset.le_max' P p (Finset.mem_filter.mpr ⟨hpf.1, hp_v⟩)
      exact by_contra (fun hne =>
        hpf.2.1 _ (Finset.mem_Ioo.mpr ⟨by { omega }, ha_lt⟩) (ha_f.2.trans hp_v.symm))
  · have ha_eq : chainAnchor g A N (g q0) = W.min' hw := by {
      rw [chainAnchor, dif_neg hp, dif_pos hw] }
    have ha_f := Finset.mem_filter.mp (ha_eq ▸ Finset.min'_mem W hw)
    have ha_i := Finset.mem_Ico.mp ha_f.1
    refine ⟨fun ⟨hzp, hp_v⟩ => ?_, fun hp_eq => hp_eq ▸ ⟨Or.inl (Finset.mem_filter.mpr ⟨ha_f.1,
      (isVanEckFrom_zero_iff_first_occ g M_0 _ h_rec (by { omega })).mpr (fun i hi heq =>
        if hiA : i < A then
          hp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiA, heq.trans ha_f.2⟩⟩
        else by {
          have hle := Finset.min'_le W i (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩, heq.trans ha_f.2⟩)
          omega })⟩), ha_f.2⟩⟩
    rcases hzp with hz | hpre
    · have hzf := Finset.mem_filter.mp hz
      have hp_ge := (Finset.mem_Ico.mp hzf.1).1
      have hle := Finset.min'_le W p (Finset.mem_filter.mpr ⟨hzf.1, hp_v⟩)
      exact by_contra (fun hne => ((isVanEckFrom_zero_iff_first_occ g M_0 p h_rec
        (by { omega })).mp hzf.2) _ (by { omega }) (ha_f.2.trans hp_v.symm))
    · exact False.elim (hp ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpre).1, hp_v⟩⟩)
}

/-- **Per-Chain Return-Forest Telescoping Theorem**: localizing to value `v` telescopes any
`AddCommGroup` potential `f` along `v`'s active chain in `[A, N)`. -/
theorem isVanEckFrom_chain_diff_eq {M : Type*} [AddCommGroup M] (g : ℕ → ℕ)
    (M_0 A N v : ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hv : v ∈ windowSeenValues g A N) (f : ℕ → M) :
    ∑ m ∈ chainPosIdx g A N v, (f m - f (m - g (m + 1))) =
      f (chainLastOcc g A N v) - f (chainAnchor g A N v) := by {
  let hv_fn : ℕ → M := fun k => if g k = v then f k else 0
  have h_glob := isVanEckFrom_sum_return_chain_diff_eq g M_0 A N h_rec hA hv_fn
  rw [sum_chain_diff_eq_sum_fromPosIdx] at h_glob
  have h_lhs : ∑ m ∈ fromPosIdx g A N, (hv_fn m - hv_fn (m - g (m + 1))) =
      ∑ m ∈ chainPosIdx g A N v, (f m - f (m - g (m + 1))) := by {
    rw [chainPosIdx, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp hm
    have hl := isVanEckFrom_pos_link g M_0 m h_rec (le_trans hA (Finset.mem_Ico.mp hmf.1).1) hmf.2
    dsimp [hv_fn]
    rw [hl.2.1]
    split_ifs
    · rfl
    · exact sub_self 0 }
  have h_disj : Disjoint (fromZeroIdx g A N) (fromPreAnchorIdx g A N) :=
    Finset.disjoint_left.mpr (fun p h1 h2 => by {
      have hp1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).1
      have hp2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      omega })
  rw [h_lhs, sub_sub, ← Finset.sum_union h_disj] at h_glob
  dsimp [hv_fn] at h_glob
  rw [← Finset.sum_filter, ← Finset.sum_filter, (chainLastOcc_filter_eq g A N v hv).1,
    chainAnchor_filter_eq g M_0 A N v h_rec hA hv, Finset.sum_singleton,
    Finset.sum_singleton] at h_glob
  exact h_glob
}

/-- **Per-Chain Span & Lifespan Parity Law**: positive gaps sum to `chainLastOcc - chainAnchor`,
even gaps cancel in `(-1)^m`, and `#chainOddGapIdx % 2 = (chainLastOcc - chainAnchor) % 2`. -/
theorem isVanEckFrom_chain_span_and_parity (g : ℕ → ℕ) (M_0 A N v : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) (hv : v ∈ windowSeenValues g A N) :
    ∑ m ∈ chainPosIdx g A N v, g (m + 1) = chainLastOcc g A N v - chainAnchor g A N v ∧
      2 * ∑ m ∈ chainOddGapIdx g A N v, (-1 : ℤ) ^ m =
        (-1 : ℤ) ^ chainLastOcc g A N v - (-1 : ℤ) ^ chainAnchor g A N v ∧
      (chainOddGapIdx g A N v).card % 2 =
        (chainLastOcc g A N v - chainAnchor g A N v) % 2 := by {
  have h_ord := (chainLastOcc_filter_eq g A N v hv).2
  have h_sz := isVanEckFrom_chain_diff_eq g M_0 A N v h_rec hA hv (fun k => (k : ℤ))
  have h_c : ∑ m ∈ chainPosIdx g A N v, ((m : ℤ) - ((m - g (m + 1) : ℕ) : ℤ)) =
      ((∑ m ∈ chainPosIdx g A N v, g (m + 1) : ℕ) : ℤ) := by {
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (le_trans hA (Finset.mem_Ico.mp hmf.1).1)
    omega }
  rw [h_c] at h_sz
  have h_span : ∑ m ∈ chainPosIdx g A N v, g (m + 1) =
    chainLastOcc g A N v - chainAnchor g A N v := by { omega }
  have h_flt : (chainPosIdx g A N v).filter (fun m => g (m + 1) % 2 = 1) =
      chainOddGapIdx g A N v := Finset.ext (fun m => by {
    simp only [chainPosIdx, chainOddGapIdx, fromPosIdx, fromOddGapIdx, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, by { omega }⟩, h.2⟩, h.1.2⟩⟩ })
  have h_sgn := isVanEckFrom_chain_diff_eq g M_0 A N v h_rec hA hv (fun k => (-1 : ℤ) ^ k)
  have h_pt : ∑ m ∈ chainPosIdx g A N v, ((-1 : ℤ) ^ m - (-1 : ℤ) ^ (m - g (m + 1))) =
      2 * ∑ m ∈ chainOddGapIdx g A N v, (-1 : ℤ) ^ m := by {
    rw [Finset.mul_sum, ← h_flt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmf := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    have hle := isVanEckFrom_succ_le g M_0 m h_rec (le_trans hA (Finset.mem_Ico.mp hmf.1).1)
    split_ifs with h1
    · rw [neg_one_pow_eq_neg_of_odd_sub hle h1]
      ring
    · rw [neg_one_pow_eq_of_even_sub hle (by { omega }), sub_self] }
  rw [h_pt] at h_sgn
  refine ⟨h_span, h_sgn, ?_⟩
  rw [← h_span, Finset.sum_nat_mod, ← h_flt, Finset.card_filter]
  refine congrArg (· % 2) (Finset.sum_congr rfl (fun m _ => ?_))
  split_ifs with h1
  · exact h1.symm
  · omega
}

/-- **Chain Lifespan Parity Dichotomy**: parity-preserving chains carry an even number of odd gaps
and zero alternating sum, while parity-flipping chains carry an odd number (`≥ 1`) of odd gaps. -/
lemma chain_parity_dichotomy (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (∀ v ∈ parityPreservingChains g A N,
      (chainOddGapIdx g A N v).card % 2 = 0 ∧ ∑ m ∈ chainOddGapIdx g A N v, (-1 : ℤ) ^ m = 0) ∧
      (∀ v ∈ parityFlippingChains g A N,
        (chainOddGapIdx g A N v).card % 2 = 1 ∧
          ∑ m ∈ chainOddGapIdx g A N v, (-1 : ℤ) ^ m = (-1 : ℤ) ^ chainLastOcc g A N v ∧
          ∑ m ∈ chainOddGapIdx g A N v, (-1 : ℤ) ^ m = -(-1 : ℤ) ^ chainAnchor g A N v) := by {
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases Finset.mem_filter.mp hv with ⟨hvs, hpar⟩
    have h_ord := (chainLastOcc_filter_eq g A N v hvs).2
    rcases isVanEckFrom_chain_span_and_parity g M_0 A N v h_rec hA hvs with ⟨_, h_sgn, h_mod⟩
    have hpow := neg_one_pow_eq_of_even_sub
      (Nat.sub_le (chainLastOcc g A N v) (chainAnchor g A N v)) (by { omega })
    rw [(by { omega } : chainLastOcc g A N v - (chainLastOcc g A N v - chainAnchor g A N v) =
      chainAnchor g A N v)] at hpow
    exact ⟨by { omega }, by { linarith }⟩
  · rcases Finset.mem_filter.mp hv with ⟨hvs, hpar⟩
    have h_ord := (chainLastOcc_filter_eq g A N v hvs).2
    rcases isVanEckFrom_chain_span_and_parity g M_0 A N v h_rec hA hvs with ⟨_, h_sgn, h_mod⟩
    have hpow := neg_one_pow_eq_neg_of_odd_sub
      (Nat.sub_le (chainLastOcc g A N v) (chainAnchor g A N v)) (by { omega })
    rw [(by { omega } : chainLastOcc g A N v - (chainLastOcc g A N v - chainAnchor g A N v) =
      chainAnchor g A N v)] at hpow
    exact ⟨by { omega }, by { linarith }, by { linarith }⟩
}

/-- **Seen-Value Lifespan Parity Conservation Theorem**: proves the exact `ℕ` pairing decomposition,
`#fromOddGapIdx % 2 = #parityFlippingChains % 2`, and the signed parity sum conservation law. -/
theorem isVanEckFrom_oddGap_signed_and_mod_two_conservation (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (fromOddGapIdx g A N).card = (parityFlippingChains g A N).card +
        2 * ∑ v ∈ windowSeenValues g A N, ((chainOddGapIdx g A N v).card / 2) ∧
      (fromOddGapIdx g A N).card % 2 = (parityFlippingChains g A N).card % 2 ∧
      ∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m =
        ∑ v ∈ parityFlippingChains g A N, (-1 : ℤ) ^ chainLastOcc g A N v ∧
      ∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m =
        -∑ v ∈ parityFlippingChains g A N, (-1 : ℤ) ^ chainAnchor g A N v := by {
  have hd := chain_parity_dichotomy g M_0 A N h_rec hA
  have h_map : ∀ m ∈ fromOddGapIdx g A N, g m ∈ windowSeenValues g A N :=
    fun m hm => Finset.mem_image_of_mem g (Finset.mem_filter.mp hm).1
  have hc := (Finset.sum_fiberwise_of_maps_to h_map (fun _ => (1 : ℕ))).symm
  simp only [← Finset.card_eq_sum_ones] at hc
  change (fromOddGapIdx g A N).card =
    ∑ v ∈ windowSeenValues g A N, (chainOddGapIdx g A N v).card at hc
  have h_pair : (fromOddGapIdx g A N).card = (parityFlippingChains g A N).card +
      2 * ∑ v ∈ windowSeenValues g A N, ((chainOddGapIdx g A N v).card / 2) := by {
    rw [hc, parityFlippingChains, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    split_ifs with hflip
    · have h1 := (hd.2 v (Finset.mem_filter.mpr ⟨hv, hflip⟩)).1
      omega
    · push Not at hflip
      have h0 := (hd.1 v (Finset.mem_filter.mpr ⟨hv, hflip⟩)).1
      omega }
  have hs : ∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m =
      ∑ v ∈ windowSeenValues g A N, ∑ m ∈ chainOddGapIdx g A N v, (-1 : ℤ) ^ m :=
    (Finset.sum_fiberwise_of_maps_to h_map (fun m => (-1 : ℤ) ^ m)).symm
  have hs1 : ∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m =
      ∑ v ∈ parityFlippingChains g A N, (-1 : ℤ) ^ chainLastOcc g A N v := by {
    rw [hs, parityFlippingChains, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    split_ifs with hflip
    · exact (hd.2 v (Finset.mem_filter.mpr ⟨hv, hflip⟩)).2.1
    · push Not at hflip
      exact (hd.1 v (Finset.mem_filter.mpr ⟨hv, hflip⟩)).2 }
  have hs2 : ∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m =
      -∑ v ∈ parityFlippingChains g A N, (-1 : ℤ) ^ chainAnchor g A N v := by {
    rw [hs1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun v hv => ((hd.2 v hv).2.1.symm.trans (hd.2 v hv).2.2)) }
  exact ⟨h_pair, by { omega }, hs1, hs2⟩
}

/-- **Sharp Lower Bounds & Signed-Imbalance Bottleneck**: `#parityFlippingChains` sits between
`|∑_{fromOddGapIdx} (-1)^m|` and `#fromOddGapIdx - 2 * #activeOddPreservingChains`. -/
theorem isVanEckFrom_lifespan_parity_lower_bounds (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (parityFlippingChains g A N).card + 2 * (activeOddPreservingChains g A N).card ≤
        (fromOddGapIdx g A N).card ∧
      (parityFlippingChains g A N).card ≤ (fromOddGapIdx g A N).card ∧
      |∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m| ≤ ((parityFlippingChains g A N).card : ℤ) ∧
      |(∑ p ∈ fromLastIdx g A N, (-1 : ℤ) ^ p) - (∑ m ∈ fromZeroIdx g A N, (-1 : ℤ) ^ m) -
          (∑ p ∈ fromPreAnchorIdx g A N, (-1 : ℤ) ^ p)| ≤
        2 * ((parityFlippingChains g A N).card : ℤ) := by {
  have h_con := isVanEckFrom_oddGap_signed_and_mod_two_conservation g M_0 A N h_rec hA
  have hd := (chain_parity_dichotomy g M_0 A N h_rec hA).1
  have h_act : (activeOddPreservingChains g A N).card ≤
      ∑ v ∈ windowSeenValues g A N, ((chainOddGapIdx g A N v).card / 2) := by {
    rw [Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum (fun v hv => ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (fun _ _ _ => Nat.zero_le _))
    have hvf := Finset.mem_filter.mp hv
    have hpos := Finset.card_pos.mpr hvf.2
    have hev := (hd v hvf.1).1
    omega }
  have h_abs : |∑ m ∈ fromOddGapIdx g A N, (-1 : ℤ) ^ m| ≤
      ((parityFlippingChains g A N).card : ℤ) := by {
    rw [h_con.2.2.1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_one : ∀ v ∈ parityFlippingChains g A N, |(-1 : ℤ) ^ chainLastOcc g A N v| = 1 :=
      fun v _ => by {
        rcases neg_one_pow_eq_one_or_neg_one (chainLastOcc g A N v) with h1 | hm1
        · rw [h1, abs_one]
        · rw [hm1, abs_neg, abs_one] }
    rw [Finset.sum_congr rfl h_one, Finset.sum_const, nsmul_eq_mul, mul_one] }
  have h_bal := isVanEckFrom_odd_gap_parity_balance g M_0 A N h_rec hA
  have h2_abs : |(2 : ℤ)| = 2 := by { norm_num }
  exact ⟨by { omega }, by { omega }, h_abs, by {
    rw [← h_bal, abs_mul, h2_abs]
    linarith }⟩
}

/-- **Master Window-Capacity Identity, Sharp Upper Bounds & Dual Preserving Conservation**:
couples both chain classes and `#fromPosEvenGapIdx` to `(Finset.Ico A N).card + #preAnchors`. -/
theorem isVanEckFrom_lifespan_capacity_and_dual_parity (g : ℕ → ℕ) (M_0 A N : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A) :
    (Finset.Ico A N).card + (fromPreAnchorIdx g A N).card =
        (parityPreservingChains g A N).card + (fromPosEvenGapIdx g A N).card +
          2 * (parityFlippingChains g A N).card +
          2 * ∑ v ∈ windowSeenValues g A N, ((chainOddGapIdx g A N v).card / 2) ∧
      2 * (parityFlippingChains g A N).card + (parityPreservingChains g A N).card +
          (fromPosEvenGapIdx g A N).card ≤
        (Finset.Ico A N).card + (fromPreAnchorIdx g A N).card ∧
      ((Finset.Ico A N).card + (fromPreAnchorIdx g A N).card) % 2 =
        ((parityPreservingChains g A N).card + (fromPosEvenGapIdx g A N).card) % 2 ∧
      (∀ N_0, OnlyOddsAndZerosFrom g N_0 → N_0 ≤ A →
        ((Finset.Ico A N).card + (fromPreAnchorIdx g A N).card) % 2 =
          (parityPreservingChains g A N).card % 2) := by {
  have h_part := sum_Ico_eq_zero_add_odd_add_posEven g A N (fun _ => (1 : ℕ))
  simp only [← Finset.card_eq_sum_ones] at h_part
  have h_disj : Disjoint (parityPreservingChains g A N) (parityFlippingChains g A N) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have h_un : parityPreservingChains g A N ∪ parityFlippingChains g A N = windowSeenValues g A N :=
    Finset.filter_union_filter_not_eq _ (windowSeenValues g A N)
  have h_ch : (parityPreservingChains g A N).card + (parityFlippingChains g A N).card =
      (fromZeroIdx g A N).card + (fromPreAnchorIdx g A N).card := by {
    rw [← Finset.card_union_of_disjoint h_disj, h_un, windowSeenValues,
      ← fromLastIdx_card_eq_image_card, isVanEckFrom_lastIdx_card_eq g M_0 A N h_rec hA] }
  have h_pair := (isVanEckFrom_oddGap_signed_and_mod_two_conservation g M_0 A N h_rec hA).1
  have h_cap : (Finset.Ico A N).card + (fromPreAnchorIdx g A N).card =
      (parityPreservingChains g A N).card + (fromPosEvenGapIdx g A N).card +
        2 * (parityFlippingChains g A N).card +
        2 * ∑ v ∈ windowSeenValues g A N, ((chainOddGapIdx g A N v).card / 2) := by { omega }
  refine ⟨h_cap, by { omega }, by { omega }, fun N_0 h_odds hNA => ?_⟩
  rw [fromPosEvenGapIdx_eq_empty_of_onlyOddsFrom g N_0 A N h_odds hNA, Finset.card_empty] at h_cap
  omega
}

/-- **Prefix `[0, N)` Lifespan Parity Conservation for `vanEckNthTerm`**: specializes the mod-`2`
law, signed sum identity, `#flip ≤ #fromOddGapIdx`, and `2 * #flip ≤ N` to `seenValues N`. -/
theorem vanEck_prefix_lifespan_parity_conservation (N : ℕ) :
    (fromOddGapIdx vanEckNthTerm 0 N).card % 2 =
        ((seenValues N).filter (fun v => lastOccIn N v % 2 ≠ firstOccIn N v % 2)).card % 2 ∧
      ∑ m ∈ fromOddGapIdx vanEckNthTerm 0 N, (-1 : ℤ) ^ m =
        ∑ v ∈ (seenValues N).filter (fun v => lastOccIn N v % 2 ≠ firstOccIn N v % 2),
          (-1 : ℤ) ^ lastOccIn N v ∧
      ((seenValues N).filter (fun v => lastOccIn N v % 2 ≠ firstOccIn N v % 2)).card ≤
        (fromOddGapIdx vanEckNthTerm 0 N).card ∧
      2 * ((seenValues N).filter (fun v => lastOccIn N v % 2 ≠ firstOccIn N v % 2)).card ≤ N := by {
  have h_con := isVanEckFrom_oddGap_signed_and_mod_two_conservation vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0)
  have h_cap := (isVanEckFrom_lifespan_capacity_and_dual_parity vanEckNthTerm 0 0 N
    (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le 0)).2.1
  have h_last : ∀ v, chainLastOcc vanEckNthTerm 0 N v = lastOccIn N v := fun v => by {
    simp [chainLastOcc, lastOccIn, occFiber] }
  have h_anc : ∀ v, chainAnchor vanEckNthTerm 0 N v = firstOccIn N v := fun v => by {
    simp [chainAnchor, firstOccIn, occFiber] }
  have h_flip : parityFlippingChains vanEckNthTerm 0 N =
      (seenValues N).filter (fun v => lastOccIn N v % 2 ≠ firstOccIn N v % 2) := by {
    simp only [parityFlippingChains, windowSeenValues, seenValues, ← Finset.range_eq_Ico,
      h_last, h_anc] }
  have h_pre0 : (fromPreAnchorIdx vanEckNthTerm 0 N).card = 0 := by { simp [fromPreAnchorIdx] }
  have h_ico : (Finset.Ico 0 N).card = N := by { simp }
  rw [h_flip] at h_con h_cap
  rw [h_pre0, h_ico] at h_cap
  simp only [h_last] at h_con
  exact ⟨h_con.2.1, h_con.2.2.1, by { omega }, by { omega }⟩
}

end R07Sub09
