/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 02.08: Crossed-Arc vs Nested-Arc Geometry of Return Chords (`p_m = m - g (m + 1)`).
1. Non-co-anchoring (`p_1 ≠ p_2`) and chromatic separation (`g m_1 ≠ g m_2`) on crossed/nested arcs.
2. Adjacent-chord trichotomy (`m_2 = m + 1`) and `2`-free endpoint/gap-difference laws.
3. Step-2 (`m_2 = m + 2`) forbidden crossed shifts (`p_2 - p_1 ∉ {0, 1, 2}`) and gap shrinkage.
4. Midpoint non-concentricity of crossed/tandem arcs and finite concentric-tower collapse.
5. Sharp 3-arc crossing/nesting bounds and the `2`-free 4-arc nesting jump `9 ≤ g (m + 4)`.
-/
import Roads.Road02_SwapEchoDynamics

namespace R02Sub08

/-- Back-pointer (left anchor) of the step at index `m`: `p_m = m - g (m + 1)`. -/
def backPtr (g : ℕ → ℕ) (m : ℕ) : ℕ := m - g (m + 1)

/-- Crossed return arcs `(p_1, m_1)` and `(p_2, m_2)`: `p_1 < p_2 < m_1 < m_2`. -/
def CrossedArcs (g : ℕ → ℕ) (m_1 m_2 : ℕ) : Prop :=
  backPtr g m_1 < backPtr g m_2 ∧ backPtr g m_2 < m_1 ∧ m_1 < m_2

/-- Nested return arcs `(p_1, m_1) ⊂ (p_2, m_2)`: `p_2 < p_1 < m_1 < m_2`. -/
def NestedArcs (g : ℕ → ℕ) (m_1 m_2 : ℕ) : Prop :=
  backPtr g m_2 < backPtr g m_1 ∧ backPtr g m_1 < m_1 ∧ m_1 < m_2

/-- Tandem (concatenated) return arcs: `p_1 < m_1 = p_2 < m_2`. -/
def TandemArcs (g : ℕ → ℕ) (m_1 m_2 : ℕ) : Prop :=
  backPtr g m_1 < m_1 ∧ backPtr g m_2 = m_1 ∧ m_1 < m_2

/-- Concentric return arcs: `(p_1, m_1)` and `(p_2, m_2)` share midpoint `(p + m) / 2`. -/
def ConcentricArcs (g : ℕ → ℕ) (m_1 m_2 : ℕ) : Prop :=
  backPtr g m_1 + m_1 = backPtr g m_2 + m_2

/-- Helper: evaluate `isVanEckFrom_pos_link` at explicit index, successor, value, and anchor. -/
lemma link_at (g : ℕ → ℕ) (M_0 k k1 p u v : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hk : M_0 ≤ k) (hk1 : k + 1 = k1) (hv : 0 < v) (hgu : g k = u) (hgv : g k1 = v)
    (hp : k - v = p) : g p = u := by {
  have hpos : 0 < g (k + 1) := by {
    rw [hk1, hgv]
    exact hv
  }
  have hl := isVanEckFrom_pos_link g M_0 k h_rec hk hpos
  rw [hk1, hgv, hp, hgu] at hl
  exact hl.2.1
}

/-- Distinct positive steps satisfy `p_1 ≠ p_2`, and crossed/nested pairs have `g m_1 ≠ g m_2`. -/
theorem return_arc_non_coterminal_and_chromatic (g : ℕ → ℕ) (M_0 m_1 m_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1 : M_0 ≤ m_1) (hlt : m_1 < m_2)
    (h1 : 0 < g (m_1 + 1)) (h2 : 0 < g (m_2 + 1)) :
    backPtr g m_1 < m_1 ∧ backPtr g m_2 < m_2 ∧ backPtr g m_1 ≠ backPtr g m_2 ∧
      ((CrossedArcs g m_1 m_2 ∨ NestedArcs g m_1 m_2) → g m_1 ≠ g m_2) := by {
  have hl1 := isVanEckFrom_pos_link g M_0 m_1 h_rec hm1 h1
  have hl2 := isVanEckFrom_pos_link g M_0 m_2 h_rec (by { omega }) h2
  have hne_p : backPtr g m_1 ≠ backPtr g m_2 := fun heq => by {
    have hinj := isVanEckFrom_backPtr_inj g M_0 m_1 m_2 h_rec hm1 (by { omega }) h1 h2 heq
    omega
  }
  unfold backPtr
  refine ⟨by { omega }, by { omega }, hne_p, fun hcn heq_v => ?_⟩
  rcases hcn with hc | hn
  · unfold CrossedArcs backPtr at hc
    exact hl1.2.2 (m_2 - g (m_2 + 1)) hc.1 hc.2.1 (hl2.2.1.trans heq_v.symm)
  · unfold NestedArcs backPtr at hn
    exact hl2.2.2 m_1 (by { omega }) hn.2.2 heq_v
}

/-- Adjacent Return-Chord Trichotomy (`m_2 = m + 1`): tandem (`g (m + 2) = 1`), crossed
(`2 ≤ g (m + 2) ≤ g (m + 1)`), or nested (`g (m + 1) + 2 ≤ g (m + 2)`). -/
theorem consec_return_arc_trichotomy (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ m) (h1 : 0 < g (m + 1)) (h2 : 0 < g (m + 2)) :
    (TandemArcs g m (m + 1) ↔ g (m + 2) = 1) ∧
      (CrossedArcs g m (m + 1) ↔ 2 ≤ g (m + 2) ∧ g (m + 2) ≤ g (m + 1)) ∧
      (NestedArcs g m (m + 1) ↔ g (m + 1) + 2 ≤ g (m + 2)) ∧
      (TandemArcs g m (m + 1) ∨ CrossedArcs g m (m + 1) ∨ NestedArcs g m (m + 1)) := by {
  have h1le : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec hm
  have h2le : g (m + 2) ≤ m + 1 := isVanEckFrom_succ_le g M_0 (m + 1) h_rec (by { omega })
  have hns : g (m + 2) ≠ g (m + 1) + 1 :=
    isVanEckFrom_no_succ_pair g M_0 (m + 1) h_rec (by { omega }) h1
  have hb0 : backPtr g m = m - g (m + 1) := rfl
  have hb1 : backPtr g (m + 1) = m + 1 - g (m + 2) := rfl
  unfold TandemArcs CrossedArcs NestedArcs
  rw [hb0, hb1]
  refine ⟨by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- `2`-Free Adjacent-Chord Bounds (`m_2 = m + 1`): crossed arcs clear `m - p_2 ≠ 1` with
`p_2 - p_1 = 1 ↔ g (m + 1) = g (m + 2) ∧ g (m + 3) = 1`, and nested arcs jump by `≥ 2`. -/
theorem consec_arc_two_free_bounds (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 ≤ m) (h1 : 0 < g (m + 1)) (h2 : 0 < g (m + 2))
    (h_no2_1 : g (m + 1) ≠ 2) (h_no2_2 : g (m + 2) ≠ 2) :
    (CrossedArcs g m (m + 1) →
        m - backPtr g (m + 1) ≠ 1 ∧ 3 ≤ g (m + 2) ∧ 3 ≤ g (m + 1) ∧
          (backPtr g (m + 1) - backPtr g m = 1 ↔ g (m + 1) = g (m + 2) ∧ g (m + 3) = 1)) ∧
      (NestedArcs g m (m + 1) →
        2 ≤ g (m + 2) - g (m + 1) ∧ 3 ≤ g (m + 2) ∧ m - backPtr g m ≠ 2 ∧
          (1 < g (m + 1) → 3 ≤ g (m + 1) ∧ 5 ≤ g (m + 2))) := by {
  have htri := consec_return_arc_trichotomy g M_0 m h_rec hm h1 h2
  have h1le : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec hm
  have h2le : g (m + 2) ≤ m + 1 := isVanEckFrom_succ_le g M_0 (m + 1) h_rec (by { omega })
  have hb0 : backPtr g m = m - g (m + 1) := rfl
  have hb1 : backPtr g (m + 1) = m + 1 - g (m + 2) := rfl
  constructor
  · intro hc
    have hcb := htri.2.1.mp hc
    rw [hb0, hb1]
    refine ⟨by { omega }, by { omega }, by { omega }, ⟨fun hd1 => ?_, fun _ => by { omega }⟩⟩
    have heq12 : g (m + 1) = g (m + 2) := by { omega }
    exact ⟨heq12, isVanEckFrom_consec_eq_emits_one g M_0 (m + 1) h_rec (by { omega }) heq12⟩
  · intro hn
    have hnb := htri.2.2.1.mp hn
    rw [hb0]
    exact ⟨by { omega }, by { omega }, by { omega }, fun _ => by { omega }⟩
}

/-- Step-2 Return-Chord Geometry (`m_2 = m + 2`) in a `2`-Free, `(1, 1)`-Free Tail: `p_2 - p_1`
avoids `{0, 1, 2}`, forcing crossed shrinkage `g (m + 3) + 1 ≤ g (m + 1)` and nested jump `≥ 3`. -/
theorem step_two_crossed_and_nested_bounds (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h1 : 0 < g (m + 1)) (h2 : 0 < g (m + 2)) (h3 : 0 < g (m + 3))
    (hp1 : M_0 + g (m + 1) < m + 1) (hp2 : M_0 + g (m + 2) < m + 1)
    (h_no2 : g (m + 4) ≠ 2) (h_no11 : ¬ (g (m + 1) = 1 ∧ g (m + 2) = 1)) :
    backPtr g (m + 2) ≠ backPtr g m ∧
      (backPtr g m ≤ backPtr g (m + 2) →
        backPtr g (m + 2) - backPtr g m ≠ 1 ∧ backPtr g (m + 2) - backPtr g m ≠ 2) ∧
      (CrossedArcs g m (m + 2) →
        3 ≤ backPtr g (m + 2) - backPtr g m ∧ 3 ≤ g (m + 3) ∧
          g (m + 3) + 1 ≤ g (m + 1) ∧ 4 ≤ g (m + 1)) ∧
      (NestedArcs g m (m + 2) → g (m + 1) + 3 ≤ g (m + 3)) := by {
  have h1le : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  have h3le : g (m + 3) ≤ m + 2 := isVanEckFrom_succ_le g M_0 (m + 2) h_rec (by { omega })
  have hne0 : g (m + 1) ≠ g (m + 3) :=
    no_step_two_repeat_from g M_0 (m + 1) h_rec h_no2 h_no11 (by { omega })
  have hne1 : g (m + 3) ≠ g (m + 1) + 1 :=
    isVanEckFrom_no_crossed_add_one_triple g M_0 (m + 1) h_rec h1 h2 hp2 hp1
  have hne2 : g (m + 3) ≠ g (m + 1) + 2 :=
    isVanEckFrom_no_skip_add_two g M_0 (m + 1) h_rec (by { omega }) h1
  have hb0 : backPtr g m = m - g (m + 1) := rfl
  have hb2 : backPtr g (m + 2) = m + 2 - g (m + 3) := rfl
  unfold CrossedArcs NestedArcs
  rw [hb0, hb2]
  refine ⟨by { omega }, fun _ => ⟨by { omega }, by { omega }⟩,
    fun _ => ⟨by { omega }, by { omega }, by { omega }, by { omega }⟩, fun _ => by { omega }⟩
}

/-- Midpoint Concentricity & Non-Concentricity of Crossed/Tandem Arcs (`m_1 < m_2`). -/
theorem concentric_arcs_iff_and_nested (g : ℕ → ℕ) (M_0 m_1 m_2 : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm1 : M_0 ≤ m_1) (hlt : m_1 < m_2)
    (h1 : 0 < g (m_1 + 1)) :
    (ConcentricArcs g m_1 m_2 ↔ g (m_2 + 1) = g (m_1 + 1) + 2 * (m_2 - m_1)) ∧
      (ConcentricArcs g m_1 m_2 → NestedArcs g m_1 m_2) ∧
      (CrossedArcs g m_1 m_2 → ¬ ConcentricArcs g m_1 m_2) ∧
      (TandemArcs g m_1 m_2 → ¬ ConcentricArcs g m_1 m_2) := by {
  have h1le : g (m_1 + 1) ≤ m_1 := isVanEckFrom_succ_le g M_0 m_1 h_rec hm1
  have h2le : g (m_2 + 1) ≤ m_2 := isVanEckFrom_succ_le g M_0 m_2 h_rec (by { omega })
  unfold ConcentricArcs NestedArcs CrossedArcs TandemArcs backPtr
  refine ⟨by { omega }, by { omega }, by { omega }, by { omega }⟩
}

/-- Concentric Tower Collapse: no concentric chord family persists up to `j = g (m + 1) + 2`. -/
theorem concentric_tower_collapse (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hL : 0 < g (m + 1)) (hm : M_0 + 2 * g (m + 1) + 2 ≤ m) :
    ¬ (∀ j ≤ g (m + 1) + 2, ConcentricArcs g m (m + j)) := by {
  intro hcon
  let L := g (m + 1)
  have hstep : ∀ j ≤ L + 2, g (m + j + 1) = L + 2 * j := fun j hj => by {
    have hc := hcon j hj
    unfold ConcentricArcs backPtr at hc
    have hle0 := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
    have hlej := isVanEckFrom_succ_le g M_0 (m + j) h_rec (by { omega })
    change (m - L) + m = (m + j - g (m + j + 1)) + (m + j) at hc
    omega
  }
  have hp1 := link_at g M_0 (m + 1) (m + 1 + 1) (m - L - 1) L (L + 2) h_rec
    (by { omega }) rfl (by { omega }) rfl (hstep 1 (by { omega })) (by { omega })
  have hp2 := link_at g M_0 (m + 2) (m + 2 + 1) (m - L - 2) (L + 2) (L + 4) h_rec
    (by { omega }) rfl (by { omega }) (hstep 1 (by { omega })) (hstep 2 (by { omega }))
    (by { omega })
  have h_small := link_at g M_0 (m - L - 2) (m - L - 1) (m - 2 * L - 2) (L + 2) L h_rec
    (by { omega }) (by { omega }) hL hp2 hp1 (by { omega })
  have h_big := link_at g M_0 (m + (L + 1) + 1) (m + (L + 2) + 1) (m - 2 * L - 2)
    (L + 2 * (L + 1)) (L + 2 * (L + 2)) h_rec (by { omega }) (by { omega }) (by { omega })
    (hstep (L + 1) (by { omega })) (hstep (L + 2) le_rfl) (by { omega })
  omega
}

/-- 3-Arc Mutual Crossing Bounds (`p_1 < p_2 < p_3 < m`): kills `p_2 - p_1 = 1` (`2 ≤ p_2 - p_1`),
forces `3 ≤ p_3 - p_1`, `3 ≤ g (m + 3) ≤ g (m + 2) < g (m + 1)`, and `4 ≤ g (m + 1)`. -/
theorem three_crossed_arcs_bounds (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h1 : 0 < g (m + 1)) (h2 : 0 < g (m + 2)) (h3 : 0 < g (m + 3))
    (hp1 : M_0 + g (m + 1) < m + 1) (hp2 : M_0 + g (m + 2) < m + 1)
    (h_no2 : g (m + 4) ≠ 2) (h_no11 : ¬ (g (m + 1) = 1 ∧ g (m + 2) = 1))
    (hc12 : CrossedArcs g m (m + 1)) (hc23 : CrossedArcs g (m + 1) (m + 2))
    (hc13 : CrossedArcs g m (m + 2)) :
    2 ≤ backPtr g (m + 1) - backPtr g m ∧ 3 ≤ backPtr g (m + 2) - backPtr g m ∧
      3 ≤ g (m + 3) ∧ g (m + 3) ≤ g (m + 2) ∧ g (m + 2) + 1 ≤ g (m + 1) ∧ 4 ≤ g (m + 1) := by {
  have hb13 := (step_two_crossed_and_nested_bounds g M_0 m h_rec
    h1 h2 h3 hp1 hp2 h_no2 h_no11).2.2.1 hc13
  have ht12 := (consec_return_arc_trichotomy g M_0 m h_rec (by { omega }) h1 h2).2.1.mp hc12
  have ht23 : 2 ≤ g (m + 3) ∧ g (m + 3) ≤ g (m + 2) :=
    (consec_return_arc_trichotomy g M_0 (m + 1) h_rec (by { omega }) h2 h3).2.1.mp hc23
  have hne12 : g (m + 1) ≠ g (m + 2) := fun heq => by {
    have hz1 : g (m + 3) = 1 :=
      isVanEckFrom_consec_eq_emits_one g M_0 (m + 1) h_rec (by { omega }) heq
    omega
  }
  have h1le : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  have h2le : g (m + 2) ≤ m + 1 := isVanEckFrom_succ_le g M_0 (m + 1) h_rec (by { omega })
  have hb0 : backPtr g m = m - g (m + 1) := rfl
  have hb1 : backPtr g (m + 1) = m + 1 - g (m + 2) := rfl
  refine ⟨by {
    rw [hb0, hb1]
    omega
  }, hb13.1, hb13.2.1, ht23.2, by { omega }, hb13.2.2.2⟩
}

/-- 3-Arc Consecutive Nesting (`p_3 < p_2 < p_1 < m`): forces `5 ≤ g (m + 3)` (`7 ≤ g (m + 3)` when
`g (m + 1) ∉ {1, 2}`) and forbids overhang `p_1 - p_3 = g (m + 2)`. -/
theorem three_nested_arcs_depth_bounds (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (h1 : 0 < g (m + 1)) (h2 : 0 < g (m + 2)) (h3 : 0 < g (m + 3))
    (hp : M_0 < m + 1 - g (m + 2))
    (hn12 : NestedArcs g m (m + 1)) (hn23 : NestedArcs g (m + 1) (m + 2)) :
    NestedArcs g m (m + 2) ∧ g (m + 1) + 2 ≤ g (m + 2) ∧ g (m + 2) + 2 ≤ g (m + 3) ∧
      g (m + 1) + 4 ≤ g (m + 3) ∧ 5 ≤ g (m + 3) ∧
      backPtr g m - backPtr g (m + 2) ≠ g (m + 2) ∧
      (g (m + 1) ≠ 1 → g (m + 1) ≠ 2 → 7 ≤ g (m + 3)) := by {
  have ht12 := (consec_return_arc_trichotomy g M_0 m h_rec (by { omega }) h1 h2).2.2.1.mp hn12
  have ht23 : g (m + 2) + 2 ≤ g (m + 3) :=
    (consec_return_arc_trichotomy g M_0 (m + 1) h_rec (by { omega }) h2 h3).2.2.1.mp hn23
  have hnsum : g (m + 3) ≠ g (m + 1) + g (m + 2) + 2 :=
    isVanEckFrom_no_sum_add_two_triple g M_0 (m + 1) h_rec h1 h2 hp
  have h1le : g (m + 1) ≤ m := isVanEckFrom_succ_le g M_0 m h_rec (by { omega })
  have h3le : g (m + 3) ≤ m + 2 := isVanEckFrom_succ_le g M_0 (m + 2) h_rec (by { omega })
  have hb0 : backPtr g m = m - g (m + 1) := rfl
  have hb1 : backPtr g (m + 1) = m + 1 - g (m + 2) := rfl
  have hb2 : backPtr g (m + 2) = m + 2 - g (m + 3) := rfl
  unfold NestedArcs at hn12 hn23 ⊢
  rw [hb0, hb1] at hn12
  rw [hb1, hb2] at hn23
  rw [hb0, hb2]
  refine ⟨⟨by { omega }, hn12.2.1, by { omega }⟩, ht12, ht23, by { omega }, by { omega },
    by { omega }, fun _ _ => by { omega }⟩
}

/-- Unconditional exclusion of `(1, Y, Y + 2, Y + 4)` (`2 ≤ Y`). -/
lemma no_one_concentric_three_tail (g : ℕ → ℕ) (M_0 m Y : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hY : 2 ≤ Y) (hm : M_0 + Y + 1 ≤ m) (hg1 : g (m + 1) = 1) (hg2 : g (m + 2) = Y)
    (hg3 : g (m + 3) = Y + 2) (hg4 : g (m + 4) = Y + 4) : False := by {
  have hp1 := link_at g M_0 (m + 1) (m + 2) (m + 1 - Y) 1 Y h_rec
    (by { omega }) rfl (by { omega }) hg1 hg2 rfl
  have hpY := link_at g M_0 (m + 2) (m + 3) (m - Y) Y (Y + 2) h_rec
    (by { omega }) rfl (by { omega }) hg2 hg3 (by { omega })
  have hpY2 := link_at g M_0 (m + 3) (m + 4) (m - 1 - Y) (Y + 2) (Y + 4) h_rec
    (by { omega }) rfl (by { omega }) hg3 hg4 (by { omega })
  have hs2 : m - 1 - Y + 2 = m + 1 - Y := by { omega }
  have hs1 : m - 1 - Y + 1 = m - Y := by { omega }
  rw [← hs2] at hp1
  have hcon := (isVanEckFrom_eq_one_iff_consec_eq g M_0 (m - 1 - Y) h_rec (by { omega })).mp hp1
  rw [hs1, hpY, hpY2] at hcon
  omega
}

/-- Unconditional exclusion of `(1, 3, 5, 8)` via `(3, 3)` stutter echo at `(m - 4, m - 3)`. -/
lemma no_one_three_five_eight (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 + 8 ≤ m) (hg1 : g (m + 1) = 1) (hg2 : g (m + 2) = 3)
    (hg3 : g (m + 3) = 5) (hg4 : g (m + 4) = 8) : False := by {
  have hm2 := link_at g M_0 (m + 1) (m + 2) (m - 2) 1 3 h_rec
    (by { omega }) rfl (by { omega }) hg1 hg2 (by { omega })
  have hm3 := link_at g M_0 (m + 2) (m + 3) (m - 3) 3 5 h_rec
    (by { omega }) rfl (by { omega }) hg2 hg3 (by { omega })
  have hm5 := link_at g M_0 (m + 3) (m + 4) (m - 5) 5 8 h_rec
    (by { omega }) rfl (by { omega }) hg3 hg4 (by { omega })
  have hs42 : m - 4 + 2 = m - 2 := by { omega }
  have hs43 : m - 4 + 1 = m - 3 := by { omega }
  rw [← hs42] at hm2
  have hm4 : g (m - 4) = 3 :=
    ((isVanEckFrom_eq_one_iff_consec_eq g M_0 (m - 4) h_rec (by { omega })).mp hm2).trans
      (by { rw [hs43, hm3] })
  have hst := isVanEckFrom_stutter_first_echo g M_0 (m - 4) h_rec (by { omega }) (by { omega })
    (by { rw [hs43, hm4, hm3] })
  rw [hm4] at hst
  have hs85 : m - 4 - 1 - 3 = m - 8 := by { omega }
  have hs55 : m - 4 - 1 = m - 5 := by { omega }
  have hl8 := link_at g M_0 (m - 8) (m - 4 - 3) (m - 11) 5 3 h_rec (by { omega }) (by { omega })
    (by { omega }) (by { rw [← hs85, hst.2.2.2.1, hs55, hm5] }) hst.1 (by { omega })
  have hl6 := link_at g M_0 (m - 6) (m - 5) (m - 11) (g (m - 6)) 5 h_rec
    (by { omega }) (by { omega }) (by { omega }) rfl hm5 (by { omega })
  have hs65 : m - 6 + 1 = m - 5 := by { omega }
  have heq65 : g (m - 6) = g (m - 6 + 1) := by { rw [hs65, ← hl6, hl8, hm5] }
  have hz1 := isVanEckFrom_consec_eq_emits_one g M_0 (m - 6) h_rec (by { omega }) heq65
  have hs64 : m - 6 + 2 = m - 4 := by { omega }
  rw [hs64] at hz1
  omega
}

/-- Sharp 4-Arc Nesting Depth Jump: in any `2`-free tail (`g (m + 1) ≠ 2`), four consecutive
nested return chords `p_4 < p_3 < p_2 < p_1 < m` satisfy `9 ≤ g (m + 4)` (tight at `(1,3,5,9)`). -/
theorem four_nested_arcs_outer_ge_nine (g : ℕ → ℕ) (M_0 m : ℕ) (h_rec : IsVanEckFrom g M_0)
    (hm : M_0 + 8 ≤ m) (h1 : 0 < g (m + 1)) (h2 : 0 < g (m + 2))
    (h3 : 0 < g (m + 3)) (h4 : 0 < g (m + 4)) (h_no2_1 : g (m + 1) ≠ 2)
    (hn12 : NestedArcs g m (m + 1)) (hn23 : NestedArcs g (m + 1) (m + 2))
    (hn34 : NestedArcs g (m + 2) (m + 3)) :
    9 ≤ g (m + 4) := by {
  have ht12 : g (m + 1) + 2 ≤ g (m + 2) :=
    (consec_return_arc_trichotomy g M_0 m h_rec (by { omega }) h1 h2).2.2.1.mp hn12
  have ht23 : g (m + 2) + 2 ≤ g (m + 3) :=
    (consec_return_arc_trichotomy g M_0 (m + 1) h_rec (by { omega }) h2 h3).2.2.1.mp hn23
  have ht34 : g (m + 3) + 2 ≤ g (m + 4) :=
    (consec_return_arc_trichotomy g M_0 (m + 2) h_rec (by { omega }) h3 h4).2.2.1.mp hn34
  by_contra hlt9
  have hg1 : g (m + 1) = 1 := by { omega }
  have hcases : (g (m + 2) = 3 ∧ g (m + 3) = 5 ∧ g (m + 4) = 7) ∨
      (g (m + 2) = 3 ∧ g (m + 3) = 5 ∧ g (m + 4) = 8) ∨
      (g (m + 2) = 3 ∧ g (m + 3) = 6 ∧ g (m + 4) = 8) ∨
      (g (m + 2) = 4 ∧ g (m + 3) = 6 ∧ g (m + 4) = 8) := by { omega }
  rcases hcases with ⟨h2e, h3e, h4e⟩ | ⟨h2e, h3e, h4e⟩ | ⟨h2e, h3e, _⟩ | ⟨h2e, h3e, h4e⟩
  · exact no_one_concentric_three_tail g M_0 m 3 h_rec (by { omega }) (by { omega })
      hg1 h2e h3e h4e
  · exact no_one_three_five_eight g M_0 m h_rec hm hg1 h2e h3e h4e
  · have hp3 : M_0 < m + 1 - g (m + 2) := by { omega }
    have hns : g (m + 3) ≠ g (m + 1) + g (m + 2) + 2 :=
      isVanEckFrom_no_sum_add_two_triple g M_0 (m + 1) h_rec h1 h2 hp3
    omega
  · exact no_one_concentric_three_tail g M_0 m 4 h_rec (by { omega }) (by { omega })
      hg1 h2e h3e h4e
}

end R02Sub08
