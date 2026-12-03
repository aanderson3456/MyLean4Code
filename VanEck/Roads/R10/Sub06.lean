/-
Copyright (c) 2026 Austin Anderson. SPDX-License-Identifier: MIT
Sub-Road 10.06: Exact Decomposition `VanEckTailSurjective ↔ VanEckSurjective ∧ VanEckAllSeenRecur`
& Independence Models.
-/
import Roads.Road10_RecurrenceToTwosBridge
import Roads.Road06_OnesZerosTwosTriad
import Roads.Road07_ParityCascadeAndEvens

namespace R10Sub06

/-! ## Section 1: Abstract Recurrence & Tail-Surjectivity Factorization (`g : ℕ → ℕ`) -/

/-- Static surjectivity of an arbitrary sequence `g : ℕ → ℕ` onto `ℕ`. -/
def Surjective (g : ℕ → ℕ) : Prop :=
  ∀ v : ℕ, ∃ m : ℕ, g m = v

/-- Tail surjectivity: every natural number `v` occurs infinitely often in `g`. -/
def TailSurjective (g : ℕ → ℕ) : Prop :=
  ∀ v N : ℕ, ∃ m > N, g m = v

/-- Universal recurrence of seen values: every value appearing once in `g` recurs infinitely. -/
def AllSeenRecur (g : ℕ → ℕ) : Prop :=
  ∀ v : ℕ, (∃ k : ℕ, g k = v) → ∀ N : ℕ, ∃ m > N, g m = v

/-- No-dead-indices property: every index `m` is eventually followed by another occurrence `g q`. -/
def NoDeadIndices (g : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ q > m, g q = g m

/-- `InfiniteGt K` asserts that `vanEckNthTerm` strictly exceeds `K` infinitely often. -/
def InfiniteGt (K : ℕ) : Prop :=
  ∀ N : ℕ, ∃ m > N, K < vanEckNthTerm m

/-- Abstract equivalence `NoDeadIndices g ↔ AllSeenRecur g` for any sequence `g : ℕ → ℕ`. -/
theorem noDeadIndices_iff_allSeenRecur (g : ℕ → ℕ) :
    NoDeadIndices g ↔ AllSeenRecur g := by {
  constructor
  · intro h_nd v ⟨k, hk⟩ N
    have h_iter : ∀ d : ℕ, ∃ m ≥ k + d, g m = v := fun d => by {
      induction d with
      | zero => exact ⟨k, le_refl k, hk⟩
      | succ d ih =>
        rcases ih with ⟨m, hm_ge, hm_eq⟩
        rcases h_nd m with ⟨q, hq_gt, hq_eq⟩
        exact ⟨q, by { omega }, hq_eq.trans hm_eq⟩
    }
    rcases h_iter (N + 1) with ⟨m, hm_ge, hm_eq⟩
    exact ⟨m, by { omega }, hm_eq⟩
  · exact fun h_rec m => h_rec (g m) ⟨m, rfl⟩ m
}

/-- **Exact Two-Half Factorization (`TailSurjective ↔ Surjective ∧ AllSeenRecur`)**:
for any sequence `g : ℕ → ℕ`, tail surjectivity factors cleanly into static surjectivity
paired with universal recurrence of seen values. -/
theorem tailSurjective_iff_surjective_and_allSeenRecur (g : ℕ → ℕ) :
    TailSurjective g ↔ Surjective g ∧ AllSeenRecur g := by {
  constructor
  · intro h_tail
    refine ⟨fun v => ?_, fun v _ N => h_tail v N⟩
    rcases h_tail v 0 with ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  · exact fun ⟨h_surj, h_rec⟩ v N => h_rec v (h_surj v) N
}

/-- **Pointwise Fiber Factorization & Specialization to `vanEckNthTerm`**:
unites the single-value factorization `(∀ N, ∃ m > N, g m = v) ↔ v ∈ range g ∧ ValueRecurs`,
the `NoDeadIndices` reformulation, and the exact specializations on `vanEckNthTerm`. -/
theorem tailSurjective_pointwise_and_vanEck_iff (g : ℕ → ℕ) :
    (∀ v : ℕ, (∀ N : ℕ, ∃ m > N, g m = v) ↔
      v ∈ Set.range g ∧ ((∃ k : ℕ, g k = v) → ∀ N : ℕ, ∃ m > N, g m = v)) ∧
    (TailSurjective g ↔ Surjective g ∧ NoDeadIndices g) ∧
    (VanEckTailSurjective ↔ VanEckSurjective ∧ VanEckAllSeenRecur) ∧
    (VanEckTailSurjective ↔ VanEckSurjective ∧ VanEckNoDeadIndices) := by {
  refine ⟨fun v => ⟨fun h_inf => ?_, fun ⟨hk, h_rec⟩ N => h_rec hk N⟩, ?_,
    tailSurjective_iff_surjective_and_allSeenRecur vanEckNthTerm, ?_⟩
  · rcases h_inf 0 with ⟨m, _, hm⟩
    exact ⟨⟨m, hm⟩, fun _ N => h_inf N⟩
  · rw [tailSurjective_iff_surjective_and_allSeenRecur, noDeadIndices_iff_allSeenRecur]
  · change TailSurjective vanEckNthTerm ↔
      Surjective vanEckNthTerm ∧ NoDeadIndices vanEckNthTerm
    rw [tailSurjective_iff_surjective_and_allSeenRecur, noDeadIndices_iff_allSeenRecur]
}

/-- **Return-Forest Back-Pointer Characterization of `NoDeadIndices` & `AllSeenRecur`**:
on `IsVanEckFrom g M_0`, a post-cut index `p ≥ M_0` recurs iff `p` is the unique back-pointer
anchor `m - g (m + 1)` of a post-cut positive step, making `m ↦ m - g (m + 1)` bijective at `0`. -/
theorem isVanEckFrom_noDeadIndices_iff_backPtr_unique (g : ℕ → ℕ) (M_0 : ℕ)
    (h_rec : IsVanEckFrom g M_0) :
    (∀ p ≥ M_0, (∃ q > p, g q = g p) ↔
      ∃! m : ℕ, M_0 ≤ m ∧ 0 < g (m + 1) ∧ m - g (m + 1) = p) ∧
    (M_0 = 0 → (AllSeenRecur g ↔ ∀ p : ℕ, ∃! m : ℕ, 0 < g (m + 1) ∧ m - g (m + 1) = p)) := by {
  classical
  have h_post : ∀ p ≥ M_0, (∃ q > p, g q = g p) ↔
      ∃! m : ℕ, M_0 ≤ m ∧ 0 < g (m + 1) ∧ m - g (m + 1) = p := fun p hp => by {
    constructor
    · intro hex
      let q := Nat.find hex
      have hq_sp : q > p ∧ g q = g p := Nat.find_spec hex
      have hgap : g (q + 1) = q - p := isVanEckFrom_eq_gap_of_consec g M_0 p q h_rec
        (by { omega }) hq_sp.1 hq_sp.2.symm (fun k hk1 hk2 heq =>
          Nat.find_min hex hk2 ⟨hk1, heq.trans hq_sp.2⟩)
      exact ⟨q, ⟨by { omega }, by { omega }, by { omega }⟩, fun m hm =>
        isVanEckFrom_backPtr_inj g M_0 m q h_rec hm.1 (by { omega }) hm.2.1
          (by { omega }) (hm.2.2.trans (by { omega }))⟩
    · rintro ⟨m, ⟨hm_ge, hm_pos, hm_sub⟩, _⟩
      have hlink := isVanEckFrom_pos_link g M_0 m h_rec hm_ge hm_pos
      rw [hm_sub] at hlink
      exact ⟨m, by { omega }, hlink.2.1.symm⟩
  }
  refine ⟨h_post, fun hM0 => ?_⟩
  rw [← noDeadIndices_iff_allSeenRecur]
  refine ⟨fun h_nd p => ?_, fun h_bij p => ?_⟩
  · rcases (h_post p (by { omega })).mp (h_nd p) with ⟨m, hm, huniq⟩
    exact ⟨m, ⟨hm.2.1, hm.2.2⟩, fun m' hm' => huniq m' ⟨by { omega }, hm'.1, hm'.2⟩⟩
  · rcases h_bij p with ⟨m, hm, huniq⟩
    exact (h_post p (by { omega })).mpr
      ⟨m, ⟨by { omega }, hm.1, hm.2⟩, fun m' hm' => huniq m' ⟨hm'.2.1, hm'.2.2⟩⟩
}

/-! ## Section 2: Seen-Value Bridges & Consequences of `VanEckTailSurjective` -/

/-- **Three-Line Seen-Witness Bridge (`VanEckAllSeenRecur → InfiniteTwos`)**:
because `2 ∈ Set.range vanEckNthTerm` is already witnessed at `vanEckNthTerm 4 = 2`,
universal recurrence of seen values forces `InfiniteTwos` without assuming surjectivity. -/
theorem vanEckAllSeenRecur_implies_infiniteTwos (h : VanEckAllSeenRecur) : InfiniteTwos := by {
  have h2_mem : 2 ∈ Set.range vanEckNthTerm := ⟨4, rfl⟩
  rcases h2_mem with ⟨k, hk⟩
  exact h 2 ⟨k, hk⟩
}

/-- **Unconditional `InfiniteGt` & Full Consequence Bundle from `VanEckAllSeenRecur` Alone**:
`(∀ K, InfiniteGt K)` holds unconditionally on `vanEckNthTerm`, and `VanEckAllSeenRecur` alone
already implies `InfiniteTwos ∧ InfiniteOnes ∧ InfinitePosEvens ∧ (∀ K, InfiniteGt K)`. -/
theorem vanEck_infiniteGt_and_allSeenRecur_consequences :
    (∀ K : ℕ, InfiniteGt K) ∧
      (VanEckAllSeenRecur →
        InfiniteTwos ∧ InfiniteOnes ∧ InfinitePosEvens ∧ (∀ K : ℕ, InfiniteGt K)) := by {
  have h_gt : ∀ K : ℕ, InfiniteGt K := fun K N => by {
    rcases vanEck_unbounded (max K (prefixMaxFn vanEckNthTerm N)) with ⟨m, hm_gt⟩
    have hpm := le_prefixMaxFn_and_mono vanEckNthTerm
    have hm_gt_N : N < m := by {
      by_contra hle
      have h_le_pm := le_trans (hpm.1 m) (hpm.2 m N (Nat.le_of_not_gt hle))
      omega
    }
    exact ⟨m, hm_gt_N, by { omega }⟩
  }
  refine ⟨h_gt, fun h_rec => ?_⟩
  have h_twos : InfiniteTwos := vanEckAllSeenRecur_implies_infiniteTwos h_rec
  have h_evens : InfinitePosEvens := fun N => by {
    rcases h_twos N with ⟨m, hm_gt, hm_two⟩
    exact ⟨m, hm_gt, by { omega }, by { omega }⟩
  }
  exact ⟨h_twos, h_rec 1 ⟨2, rfl⟩, h_evens, h_gt⟩
}

/-- **Consequence Bundle of `VanEckTailSurjective`**:
`VanEckTailSurjective` implies `InfiniteTwos`, `InfiniteOnes`, `InfinitePosEvens`, and
`∀ K, InfiniteGt K`. -/
theorem vanEckTailSurjective_implies_consequences (h : VanEckTailSurjective) :
    InfiniteTwos ∧ InfiniteOnes ∧ InfinitePosEvens ∧ (∀ K : ℕ, InfiniteGt K) := by {
  have h_rec : VanEckAllSeenRecur :=
    ((tailSurjective_pointwise_and_vanEck_iff vanEckNthTerm).2.2.1.mp h).2
  exact vanEck_infiniteGt_and_allSeenRecur_consequences.2 h_rec
}

/-! ## Section 3: `IsVanEckFrom` Independence Models & Bilateral Separation -/

/-- Constant `1` sequence `[1, 1, 1, ...]`, the canonical `IsVanEckFrom _ 1` recurrence model. -/
def constOneSeq : ℕ → ℕ :=
  fun _ => 1

/-- Prefix-matched dead-index `IsVanEckFrom _ 6` model `[0, 0, 1, 0, 2, 1, 1, 1, ...]`. -/
def deadPrefixModel (n : ℕ) : ℕ :=
  if n ≤ 4 then vanEckNthTerm n else 1

/-- **Exact Classification of Constant `IsVanEckFrom` Models**:
a constant sequence `fun _ => c` satisfies `IsVanEckFrom (fun _ => c) M_0` iff `c = 1 ∧ 1 ≤ M_0`. -/
theorem isVanEckFrom_const_iff (c M_0 : ℕ) :
    IsVanEckFrom (fun _ => c) M_0 ↔ c = 1 ∧ 1 ≤ M_0 := by {
  constructor
  · intro h_rec
    have hM1 : 1 ≤ M_0 := by {
      by_contra hlt
      have h0 : c = 0 := h_rec 0 (by { omega })
      have h1 := h_rec 1 (by { omega })
      simp only [lastOccBeforeFn, ↓reduceIte] at h1
      change c = 1 - 0 at h1
      omega
    }
    have hm := h_rec M_0 (le_refl M_0)
    have h_eq : M_0 = (M_0 - 1) + 1 := by { omega }
    rw [h_eq] at hm
    simp only [lastOccBeforeFn, ↓reduceIte] at hm
    change c = (M_0 - 1) + 1 - (M_0 - 1) at hm
    exact ⟨by { omega }, hM1⟩
  · rintro ⟨rfl, hM1⟩ m hm
    have h_eq : m = (m - 1) + 1 := by { omega }
    rw [h_eq]
    simp only [lastOccBeforeFn, ↓reduceIte]
    change 1 = (m - 1) + 1 - (m - 1)
    omega
}

/-- **Model Proving `AllSeenRecur ↛ Surjective` Inside `IsVanEckFrom`**:
`constOneSeq` (`fun _ => 1`) satisfies `IsVanEckFrom constOneSeq 1`, `AllSeenRecur`, and
`NoDeadIndices`, yet has range `{1}`, is neither surjective nor tail-surjective, and omits `2`. -/
theorem constOneSeq_allSeenRecur_not_surjective :
    IsVanEckFrom constOneSeq 1 ∧ AllSeenRecur constOneSeq ∧ NoDeadIndices constOneSeq ∧
      Set.range constOneSeq = {1} ∧ ¬ Surjective constOneSeq ∧
      ¬ TailSurjective constOneSeq ∧ ∀ m : ℕ, constOneSeq m ≠ 2 := by {
  have h_ve : IsVanEckFrom constOneSeq 1 := (isVanEckFrom_const_iff 1 1).mpr ⟨rfl, le_refl 1⟩
  have h_nd : NoDeadIndices constOneSeq := fun m => ⟨m + 1, Nat.lt_succ_self m, rfl⟩
  have h_all : AllSeenRecur constOneSeq := (noDeadIndices_iff_allSeenRecur constOneSeq).mp h_nd
  have h_rng : Set.range constOneSeq = {1} := by {
    ext v
    simp only [Set.mem_range, constOneSeq, Set.mem_singleton_iff, exists_const]
    exact eq_comm
  }
  have h_nsurj : ¬ Surjective constOneSeq := fun h_surj => by {
    rcases h_surj 0 with ⟨_, hm⟩
    change 1 = 0 at hm
    omega
  }
  have h_ntail : ¬ TailSurjective constOneSeq := fun ht =>
    h_nsurj ((tailSurjective_iff_surjective_and_allSeenRecur constOneSeq).mp ht).1
  exact ⟨h_ve, h_all, h_nd, h_rng, h_nsurj, h_ntail, fun _ => (by { decide } : 1 ≠ 2)⟩
}

/-- **Bilateral Factorization Independence & `M_0 = 0` Anti-Collapse Synthesis**:
proves both halves of `TailSurjective ↔ Surjective ∧ AllSeenRecur` are independent, exhibits a
seen-`2` `IsVanEckFrom _ 6` model where `2` dies at `4`, and shows `M_0 = 0` forbids cycles. -/
theorem factorization_bilateral_independence :
    (∃ g : ℕ → ℕ, IsVanEckFrom g 1 ∧ AllSeenRecur g ∧ ¬ Surjective g ∧ ¬ TailSurjective g) ∧
    (∃ g : ℕ → ℕ, (∀ n ≤ 4, g n = vanEckNthTerm n) ∧ Surjective g ∧ ¬ AllSeenRecur g ∧
      ¬ TailSurjective g ∧ ∀ m > 4, g m ≠ 2) ∧
    (∃ g : ℕ → ℕ, (∀ n ≤ 4, g n = vanEckNthTerm n) ∧ IsVanEckFrom g 6 ∧ 2 ∈ Set.range g ∧
      ¬ AllSeenRecur g ∧ ∀ m > 4, g m ≠ 2) ∧
    (∀ g : ℕ → ℕ, IsVanEckFrom g 0 →
      g 1 = 0 ∧ ∀ k P : ℕ, 1 ≤ P → ¬ (∀ t : ℕ, g (k + t) = g (k + P + t))) := by {
  rcases constOneSeq_allSeenRecur_not_surjective with ⟨hve1, hall1, _, _, hns1, hnt1, _⟩
  rcases static_surjective_two_free_tail_exists with ⟨hpref_s, hsurj_s, _, hno2_s, _⟩
  have hnall_s : ¬ AllSeenRecur staticSurjTwoFreeSeq := fun hall => by {
    rcases hall 2 ⟨4, hpref_s 4 (by { decide })⟩ 4 with ⟨m, hm_gt, hm_eq⟩
    exact hno2_s m hm_gt hm_eq
  }
  have hve6 : IsVanEckFrom deadPrefixModel 6 := fun m hm => by {
    have hm1_v : deadPrefixModel (m + 1) = 1 := if_neg (by { omega })
    have hm_v : deadPrefixModel m = 1 := if_neg (by { omega })
    have hp_v : deadPrefixModel (m - 1) = 1 := if_neg (by { omega })
    have h_occ : lastOccBeforeFn deadPrefixModel m (deadPrefixModel m) = some (m - 1) := by {
      rw [hm_v]
      conv_lhs => rw [(by { omega } : m = (m - 1) + 1)]
      simp only [lastOccBeforeFn, hp_v, ↓reduceIte]
    }
    rw [hm1_v, h_occ]
    change 1 = m - (m - 1)
    omega
  }
  have hno2_d : ∀ m > 4, deadPrefixModel m ≠ 2 := fun m hm => by {
    rw [deadPrefixModel, if_neg (by { omega })]
    decide
  }
  refine ⟨⟨constOneSeq, hve1, hall1, hns1, hnt1⟩,
    ⟨staticSurjTwoFreeSeq, hpref_s, hsurj_s, hnall_s, fun ht =>
      hnall_s ((tailSurjective_iff_surjective_and_allSeenRecur _).mp ht).2, hno2_s⟩,
    ⟨deadPrefixModel, fun n hn => if_pos hn, hve6, ⟨4, rfl⟩, fun hall => by {
      rcases hall 2 ⟨4, rfl⟩ 4 with ⟨m, hm_gt, hm_eq⟩
      exact hno2_d m hm_gt hm_eq
    }, hno2_d⟩, fun g hrec0 => ⟨hrec0 0 (Nat.zero_le 0), fun k P hP hper =>
      isVanEckFrom_no_periodic_tail_of_post_cut_zero g 0 1 k P hrec0 (Nat.zero_le 1)
        (hrec0 0 (Nat.zero_le 0)) (Nat.zero_le k) hP hper⟩⟩
}

end R10Sub06
