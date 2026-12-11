/-
Copyright (c) 2026 Austin Anderson. All rights reserved.
Released under the MIT License as described in the file LICENSE.
SPDX-License-Identifier: MIT
Authors: Austin Anderson (aided by Gemini)
-/
import VTlean.Networkx

open B List.Vector Finset BigOperators

/-- A subset `K` of length-`n` binary vectors is a conflict clique in the
single-deletion conflict graph if every pair of distinct elements shares at
least one deletion shadow. -/
def IsConflictClique {n : Nat} (K : Finset (List.Vector B n)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Disjoint (dS x) (dS y)

/-- Any single-deletion-correcting code `C` contains at most one codeword
from any conflict clique `K`. -/
lemma conflict_clique_card_filter_le_one {n : Nat}
    (C K : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) (hK : IsConflictClique K) :
    (C.filter (· ∈ K)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro x y hx hy
  rw [Finset.mem_filter] at hx hy
  by_contra hne
  exact hK x hx.2 y hy.2 hne (hC x hx.1 y hy.1 hne)

namespace RootDualCertificates

private lemma clique_list_double_count {n : Nat}
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    ∀ (cliques : List (Finset (List.Vector B n) × Nat)),
      (∀ kw ∈ cliques, IsConflictClique kw.1) →
      (∑ x ∈ C,
        ((cliques.filter (fun kw => decide (x ∈ kw.1))).map Prod.snd).sum) ≤
        (cliques.map Prod.snd).sum
  | [], _ => by simp
  | (K, w) :: rest, hCl => by
    have hK : IsConflictClique K := hCl (K, w) List.mem_cons_self
    have hRest : ∀ kw ∈ rest, IsConflictClique kw.1 := fun kw hkw =>
      hCl kw (List.mem_cons_of_mem _ hkw)
    have h_step : ∀ x : List.Vector B n,
        ((((K, w) :: rest).filter (fun kw => decide (x ∈ kw.1))).map
          Prod.snd).sum =
        (if x ∈ K then w else 0) +
          ((rest.filter (fun kw => decide (x ∈ kw.1))).map Prod.snd).sum := by
      intro x
      by_cases hx : x ∈ K <;> simp [List.filter, hx]
    calc
      (∑ x ∈ C,
          ((((K, w) :: rest).filter (fun kw => decide (x ∈ kw.1))).map
            Prod.snd).sum)
        = (∑ x ∈ C, if x ∈ K then w else 0) +
            (∑ x ∈ C,
              ((rest.filter (fun kw => decide (x ∈ kw.1))).map
                Prod.snd).sum) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => h_step x)
      _ ≤ w + (rest.map Prod.snd).sum := by
          apply Nat.add_le_add
          · have h_sum_ite :
                (∑ x ∈ C, if x ∈ K then w else 0) =
                  (C.filter (· ∈ K)).card * w := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            rw [h_sum_ite]
            have h_le1 := conflict_clique_card_filter_le_one C K hC hK
            simpa using Nat.mul_le_mul_right w h_le1
          · exact clique_list_double_count C hC rest hRest
      _ = (((K, w) :: rest).map Prod.snd).sum := by simp

end RootDualCertificates

/-- Pure `Nat` scaled LP-dual and non-Helly conflict-clique fractional cover
bound (zero `Rat` GCD overhead). -/
theorem scaled_nat_augmented_cover_bound {n : Nat}
    (S : Nat) (_hS : 0 < S)
    (u : List.Vector B (n - 1) → Nat)
    (cliques : List (Finset (List.Vector B n) × Nat))
    (hCliques : ∀ kw ∈ cliques, IsConflictClique kw.1)
    (hCover : ∀ x : List.Vector B n,
      S ≤ (∑ y ∈ dS x, u y) +
        ((cliques.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum)
    (C : Finset (List.Vector B n))
    (hC : is_OptimalCodeCandidate C) :
    S * C.card ≤
      (∑ y : List.Vector B (n - 1), u y) + (cliques.map Prod.snd).sum := by
  have h1 : S * C.card = ∑ _x ∈ C, S := by
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2 : (∑ _x ∈ C, S) ≤
      ∑ x ∈ C, ((∑ y ∈ dS x, u y) +
        ((cliques.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum) :=
    Finset.sum_le_sum (fun x _ => hCover x)
  have h_disj : (C : Set (List.Vector B n)).PairwiseDisjoint dS :=
    fun x hx y hy hne => hC x hx y hy hne
  have h_sh : (∑ x ∈ C, ∑ y ∈ dS x, u y) ≤
      ∑ y : List.Vector B (n - 1), u y := by
    rw [← Finset.sum_biUnion h_disj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h_cl :
      (∑ x ∈ C, ((cliques.filter (fun kw => x ∈ kw.1)).map Prod.snd).sum) ≤
        (cliques.map Prod.snd).sum :=
    RootDualCertificates.clique_list_double_count C hC cliques hCliques
  rw [Finset.sum_add_distrib] at h2
  exact le_trans (by rw [h1]; exact h2) (Nat.add_le_add h_sh h_cl)

namespace RootDualCertificates

/-- Primitive C++ kernel `Nat.beq` membership test (`O(1)` stack depth,
zero `Decidable` proof terms). -/
def natMemBool (x : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq x a || natMemBool x l

lemma natMemBool_eq_true_iff {x : Nat} :
    ∀ (l : List Nat), natMemBool x l = true ↔ x ∈ l
  | [] => by simp [natMemBool]
  | a :: l => by
    simp only [natMemBool, Bool.or_eq_true, Nat.beq_eq,
      natMemBool_eq_true_iff l, List.mem_cons]

/-- LSB-first bitmask index of `List B`, enabling `O(1)` `Array.getD` lookups
and `Nat.beq` comparisons inside kernel `decide`. -/
def lsbToNat : List B → Nat
  | [] => 0
  | B.O :: xs => 2 * lsbToNat xs
  | B.I :: xs => 2 * lsbToNat xs + 1

lemma lsbToNat_inj : ∀ (xs ys : List B),
    xs.length = ys.length → lsbToNat xs = lsbToNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | x :: xs, y :: ys, hlen, hval => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    cases x <;> cases y <;> simp only [lsbToNat] at hval
    · rw [lsbToNat_inj xs ys hlen' (by omega)]
    · omega
    · omega
    · rw [lsbToNat_inj xs ys hlen' (by omega)]

def vecIdx {m : Nat} (v : List.Vector B m) : Nat :=
  lsbToNat v.val

lemma vecIdx_inj {m : Nat} : Function.Injective (@vecIdx m) := by
  intro u v h
  apply Subtype.ext
  exact lsbToNat_inj u.val v.val (u.2.trans v.2.symm) h

lemma nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true =>
    rw [Nat.beq_eq] at hb
    exact False.elim (h hb)

/-- `O(m)` inverse decoder from `Nat` bitmask to `List.Vector B m`. -/
def natToVecLSB : (m : Nat) → Nat → List.Vector B m
  | 0, _ => List.Vector.nil
  | m + 1, k =>
    (if Nat.beq (k % 2) 1 then B.I else B.O) ::ᵥ natToVecLSB m (k / 2)

lemma natToVecLSB_vecIdx : ∀ {m : Nat} (v : List.Vector B m),
    natToVecLSB m (vecIdx v) = v
  | 0, ⟨l, hl⟩ => by
    cases l with
    | nil => rfl
    | cons _ _ => cases hl
  | m + 1, ⟨l, hl⟩ => by
    cases l with
    | nil => cases hl
    | cons b bs =>
      have hbs : bs.length = m := Nat.succ.inj hl
      let tailVec : List.Vector B m := ⟨bs, hbs⟩
      have ih : natToVecLSB m (lsbToNat bs) = tailVec :=
        natToVecLSB_vecIdx tailVec
      cases b with
      | O =>
        have h_mod : Nat.beq ((2 * lsbToNat bs) % 2) 1 = false :=
          nat_beq_false_of_ne (by omega)
        have h_div : (2 * lsbToNat bs) / 2 = lsbToNat bs := by omega
        have h_head :
            natToVecLSB (m + 1) (vecIdx ⟨B.O :: bs, hl⟩) =
              B.O ::ᵥ natToVecLSB m (lsbToNat bs) := by
          change (if Nat.beq ((2 * lsbToNat bs) % 2) 1 = true
            then B.I else B.O) ::ᵥ natToVecLSB m ((2 * lsbToNat bs) / 2) = _
          rw [h_mod, h_div]
          rfl
        rw [h_head, ih]
        exact Subtype.ext rfl
      | I =>
        have h_mod : Nat.beq ((2 * lsbToNat bs + 1) % 2) 1 = true := by
          rw [Nat.beq_eq]
          omega
        have h_div : (2 * lsbToNat bs + 1) / 2 = lsbToNat bs := by omega
        have h_head :
            natToVecLSB (m + 1) (vecIdx ⟨B.I :: bs, hl⟩) =
              B.I ::ᵥ natToVecLSB m (lsbToNat bs) := by
          change (if Nat.beq ((2 * lsbToNat bs + 1) % 2) 1 = true
            then B.I else B.O) ::ᵥ
              natToVecLSB m ((2 * lsbToNat bs + 1) / 2) = _
          rw [h_mod, h_div]
          rfl
        rw [h_head, ih]
        exact Subtype.ext rfl

/-- Two-level `16`-wide `Array (Array Nat)` bitmask lookup (`idx / 16 ≤ 7`,
`idx % 16 ≤ 15`) so `Array.getD` never exceeds depth `16` inside Lean's pure
kernel `decide` reducer. -/
abbrev WeightGrid := Array (Array Nat)

def gridGet (g : WeightGrid) (idx : Nat) : Nat :=
  (g.getD (idx / 16) (Array.mk [])).getD (idx % 16) 0

def arrWeight (uGrid : WeightGrid) {m : Nat} (y : List.Vector B m) : Nat :=
  gridGet uGrid (vecIdx y)

/-- Single-pass linear `O(2^m)` vector generator (zero `allVecs m` duplication
in Lean's pure kernel WHNF reducer). -/
def expandVecs {m : Nat} :
    List (List.Vector B m) → List (List.Vector B (m + 1))
  | [] => []
  | v :: vs => (B.O ::ᵥ v) :: (B.I ::ᵥ v) :: expandVecs vs

def allVecs : (m : Nat) → List (List.Vector B m)
  | 0 => [List.Vector.nil]
  | m + 1 => expandVecs (allVecs m)

lemma mem_expandVecs {m : Nat} (x : List.Vector B (m + 1)) :
    ∀ (l : List (List.Vector B m)),
      x ∈ expandVecs l ↔
        (∃ u ∈ l, B.O ::ᵥ u = x) ∨ (∃ u ∈ l, B.I ::ᵥ u = x)
  | [] => by simp [expandVecs]
  | v :: vs => by
    simp only [expandVecs, List.mem_cons, mem_expandVecs x vs]
    constructor
    · rintro (rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact Or.inl ⟨v, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨v, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨u, Or.inr hu, rfl⟩
      · exact Or.inr ⟨u, Or.inr hu, rfl⟩
    · rintro (⟨u, rfl | hu, rfl⟩ | ⟨u, rfl | hu, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩))

lemma mem_allVecs : ∀ {m : Nat} (x : List.Vector B m), x ∈ allVecs m
  | 0, ⟨l, hl⟩ => by
    cases l with
    | nil => simp [allVecs, List.Vector.nil]
    | cons _ _ => cases hl
  | m + 1, ⟨l, hl⟩ => by
    cases l with
    | nil => cases hl
    | cons b bs =>
      have hbs : bs.length = m := Nat.succ.inj hl
      have h_ih : (⟨bs, hbs⟩ : List.Vector B m) ∈ allVecs m :=
        mem_allVecs ⟨bs, hbs⟩
      simp only [allVecs, mem_expandVecs]
      cases b with
      | O => exact Or.inl ⟨⟨bs, hbs⟩, h_ih, Subtype.ext rfl⟩
      | I => exact Or.inr ⟨⟨bs, hbs⟩, h_ih, Subtype.ext rfl⟩

lemma cons_vec_inj {m : Nat} (b : B) :
    Function.Injective (fun v : List.Vector B m => b ::ᵥ v) := by
  intro u v h
  have hval : (b ::ᵥ u).val = (b ::ᵥ v).val := congrArg Subtype.val h
  exact Subtype.ext (List.cons.inj hval).2

lemma cons_O_ne_cons_I {m : Nat} (u v : List.Vector B m) :
    (B.O ::ᵥ u) ≠ (B.I ::ᵥ v) := by
  intro h
  have hval : (B.O ::ᵥ u).val = (B.I ::ᵥ v).val := congrArg Subtype.val h
  cases hval

lemma nodup_expandVecs {m : Nat} :
    ∀ {l : List (List.Vector B m)}, l.Nodup → (expandVecs l).Nodup
  | [], _ => by simp [expandVecs]
  | v :: vs, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hv, hvs⟩
    simp only [expandVecs]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, mem_expandVecs, not_or]
      refine ⟨cons_O_ne_cons_I v v, ?_, ?_⟩
      · rintro ⟨u, hu, h_eq⟩
        exact hv (cons_vec_inj B.O h_eq.symm ▸ hu)
      · rintro ⟨u, _, h_eq⟩
        exact cons_O_ne_cons_I v u h_eq.symm
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_expandVecs hvs⟩
      rw [mem_expandVecs, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, _, h_eq⟩
        exact cons_O_ne_cons_I u v h_eq
      · rintro ⟨u, hu, h_eq⟩
        exact hv (cons_vec_inj B.I h_eq.symm ▸ hu)

lemma nodup_allVecs : ∀ (m : Nat), (allVecs m).Nodup
  | 0 => by simp [allVecs]
  | m + 1 => nodup_expandVecs (nodup_allVecs m)

lemma toFinset_allVecs (m : Nat) :
    (allVecs m).toFinset = (Finset.univ : Finset (List.Vector B m)) := by
  ext x
  simp [mem_allVecs]

lemma univ_sum_eq_allVecs_sum {m : Nat} (f : List.Vector B m → Nat) :
    (∑ y : List.Vector B m, f y) = ((allVecs m).map f).sum := by
  rw [← toFinset_allVecs m, List.sum_toFinset f (nodup_allVecs m)]

lemma vt0_card_eq_filter_length (n : Nat) :
    (Finset.VTCode n 0).card =
      ((allVecs n).filter
        (fun x => Nat.beq (List.Vector.moment x % (n + 1)) 0)).length := by
  let p : List.Vector B n → Bool :=
    fun x => Nat.beq (List.Vector.moment x % (n + 1)) 0
  have h_eq : ((allVecs n).filter p).toFinset = Finset.VTCode n 0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, mem_allVecs, true_and,
      Finset.mem_VTCode, _root_.mem_VTCode, Nat.zero_mod, p, Nat.beq_eq]
  rw [← h_eq, List.toFinset_card_of_nodup ((nodup_allVecs n).filter p)]

/-- Pure `Bool` list deduplication via `natMemBool`. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | a :: l => if natMemBool a l then dedupNat l else a :: dedupNat l

lemma mem_dedupNat {x : Nat} : ∀ (l : List Nat), x ∈ dedupNat l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: l => by
    simp only [dedupNat]
    cases h : natMemBool a l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupNat l]
    · simp only [↓reduceIte, mem_dedupNat l, List.mem_cons]
      have ha : a ∈ l := (natMemBool_eq_true_iff l).mp h
      exact ⟨Or.inr, fun h' => h'.elim (fun hxa => hxa ▸ ha) id⟩

lemma nodup_dedupNat : ∀ (l : List Nat), (dedupNat l).Nodup
  | [] => by simp [dedupNat]
  | a :: l => by
    simp only [dedupNat]
    cases h : natMemBool a l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons,
        mem_dedupNat l]
      have hna : a ∉ l := fun hm => by
        rw [(natMemBool_eq_true_iff l).mpr hm] at h
        cases h
      exact ⟨hna, nodup_dedupNat l⟩
    · simp only [↓reduceIte]
      exact nodup_dedupNat l

/-- Proof-free `List B` deletion-index generator mirroring `dS_le`. -/
def dSValLe (xs : List B) : Nat → List Nat
  | 0 => [lsbToNat (List.sDel xs 0)]
  | k + 1 => lsbToNat (List.sDel xs (k + 1)) :: dSValLe xs k

lemma map_vecIdx_dS_le {n : Nat} (x : List.Vector B n) :
    ∀ (k : Nat), (dS_le x k).map vecIdx = dSValLe x.val k
  | 0 => rfl
  | k + 1 =>
    congrArg (lsbToNat (List.sDel x.val (k + 1)) :: ·) (map_vecIdx_dS_le x k)

def shadowIdxs {n : Nat} (x : List.Vector B n) : List Nat :=
  dedupNat (dSValLe x.val (n - 1))

lemma sum_dS_arrWeight_eq {n : Nat} (x : List.Vector B n) (uGrid : WeightGrid) :
    (∑ y ∈ dS x, arrWeight uGrid y) =
      ((shadowIdxs x).map (fun idx => gridGet uGrid idx)).sum := by
  have h_map : (dS_list x).map vecIdx = dSValLe x.val (n - 1) :=
    map_vecIdx_dS_le x (n - 1)
  have h_tf : (shadowIdxs x).toFinset = (dS x).image vecIdx := by
    ext idx
    simp [shadowIdxs, ← h_map, dS, mem_dedupNat]
  have h_img :
      (∑ idx ∈ (dS x).image vecIdx, gridGet uGrid idx) =
        ∑ y ∈ dS x, arrWeight uGrid y := by
    rw [Finset.sum_image (fun y1 _ y2 _ h => vecIdx_inj h)]
    rfl
  rw [← h_img, ← h_tf]
  exact List.sum_toFinset (fun idx => gridGet uGrid idx)
    (nodup_dedupNat (dSValLe x.val (n - 1)))

/-- Fast `O(|idxs| * n)` clique decoder via `natToVecLSB` (no `2^n` filtering). -/
def decodeClique (n : Nat) (idxs : List Nat) : List (List.Vector B n) :=
  idxs.map (natToVecLSB n)

def toFinsetCliques (n : Nat) (raw : List (List Nat × Nat)) :
    List (Finset (List.Vector B n) × Nat) :=
  raw.map (fun kw => ((decodeClique n kw.1).toFinset, kw.2))

def sharesShadowIdxBool (sx sy : List Nat) : Bool :=
  sx.any (fun idx => natMemBool idx sy)

lemma not_disjoint_of_sharesShadowIdx {n : Nat} (x y : List.Vector B n)
    (h : sharesShadowIdxBool (shadowIdxs x) (shadowIdxs y) = true) :
    ¬ Disjoint (dS x) (dS y) := by
  unfold sharesShadowIdxBool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨idx, hx_idx, hy_idx⟩
  rw [natMemBool_eq_true_iff] at hy_idx
  unfold shadowIdxs at hx_idx hy_idx
  rw [mem_dedupNat] at hx_idx hy_idx
  have hmx : (dS_list x).map vecIdx = dSValLe x.val (n - 1) :=
    map_vecIdx_dS_le x (n - 1)
  have hmy : (dS_list y).map vecIdx = dSValLe y.val (n - 1) :=
    map_vecIdx_dS_le y (n - 1)
  rw [← hmx, List.mem_map] at hx_idx
  rw [← hmy, List.mem_map] at hy_idx
  rcases hx_idx with ⟨dx, hdx, rfl⟩
  rcases hy_idx with ⟨dy, hdy, h_eq⟩
  have hd_eq : dy = dx := vecIdx_inj h_eq
  subst hd_eq
  intro h_disj
  rw [Finset.disjoint_left] at h_disj
  exact h_disj (List.mem_toFinset.mpr hdx) (List.mem_toFinset.mpr hdy)

def checkCliquePairsBool : List (Nat × List Nat) → Bool
  | [] => true
  | (ix, sx) :: rest =>
    rest.all (fun p => Nat.beq ix p.1 || sharesShadowIdxBool sx p.2) &&
      checkCliquePairsBool rest

lemma isConflictClique_of_checkCliquePairs {n : Nat} :
    ∀ (vs : List (List.Vector B n)),
      checkCliquePairsBool (vs.map (fun v => (vecIdx v, shadowIdxs v))) = true →
      IsConflictClique vs.toFinset
  | [], _ => by
    intro x hx
    simp at hx
  | z :: zs, h => by
    simp only [List.map, checkCliquePairsBool, Bool.and_eq_true,
      List.all_eq_true] at h
    rcases h with ⟨h_head, h_tail⟩
    have ih := isConflictClique_of_checkCliquePairs zs h_tail
    intro x hx y hy hne
    rw [List.mem_toFinset, List.mem_cons] at hx hy
    rcases hx with rfl | hx_zs
    · rcases hy with rfl | hy_zs
      · exact False.elim (hne rfl)
      · have hp := h_head (vecIdx y, shadowIdxs y)
          (List.mem_map.mpr ⟨y, hy_zs, rfl⟩)
        have hne_idx : Nat.beq (vecIdx x) (vecIdx y) = false :=
          nat_beq_false_of_ne (fun h_eq => hne (vecIdx_inj h_eq))
        rw [hne_idx, Bool.false_or] at hp
        exact not_disjoint_of_sharesShadowIdx x y hp
    · rcases hy with rfl | hy_zs
      · have hp := h_head (vecIdx x, shadowIdxs x)
          (List.mem_map.mpr ⟨x, hx_zs, rfl⟩)
        have hne_idx : Nat.beq (vecIdx y) (vecIdx x) = false :=
          nat_beq_false_of_ne (fun h_eq => hne (vecIdx_inj h_eq).symm)
        rw [hne_idx, Bool.false_or] at hp
        intro h_disj
        exact not_disjoint_of_sharesShadowIdx y x hp h_disj.symm
      · exact ih x (List.mem_toFinset.mpr hx_zs)
          y (List.mem_toFinset.mpr hy_zs) hne

def checkCliquesOnlyBool (n : Nat) (raw : List (List Nat × Nat)) : Bool :=
  raw.all (fun kw =>
    checkCliquePairsBool
      ((decodeClique n kw.1).map (fun v => (vecIdx v, shadowIdxs v))))

/-- Note: for `x ∈ C`, if `natMemBool (vecIdx x) idxs = true`, then
`vecIdx x ∈ idxs`, so `x = natToVecLSB n (vecIdx x) ∈ decodeClique n idxs`.
Thus `natMemBool (vecIdx x) kw.1` lower-bounds `decide (x ∈ kw.1)`! -/
lemma raw_filter_sum_le {n : Nat} (x : List.Vector B n) :
    ∀ (raw : List (List Nat × Nat)),
      ((raw.filter (fun kw => natMemBool (vecIdx x) kw.1)).map Prod.snd).sum ≤
        (((toFinsetCliques n raw).filter
          (fun kw => decide (x ∈ kw.1))).map Prod.snd).sum
  | [] => Nat.le_refl 0
  | (idxs, w) :: rest => by
    have h_cons : toFinsetCliques n ((idxs, w) :: rest) =
        ((decodeClique n idxs).toFinset, w) :: toFinsetCliques n rest := rfl
    rw [h_cons]
    cases h : natMemBool (vecIdx x) idxs
    · rw [List.filter_cons, h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hx : decide (x ∈ (decodeClique n idxs).toFinset)
      · rw [List.filter_cons, hx]
        exact raw_filter_sum_le x rest
      · rw [List.filter_cons, hx]
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        exact Nat.le_add_left_of_le (raw_filter_sum_le x rest)
    · have h_in : vecIdx x ∈ idxs := (natMemBool_eq_true_iff idxs).mp h
      have hx_mem : x ∈ (decodeClique n idxs).toFinset := by
        rw [List.mem_toFinset, decodeClique, List.mem_map]
        exact ⟨vecIdx x, h_in, natToVecLSB_vecIdx x⟩
      have hx : decide (x ∈ (decodeClique n idxs).toFinset) = true :=
        decide_eq_true hx_mem
      rw [List.filter_cons, List.filter_cons, h, hx]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (raw_filter_sum_le x rest) w

lemma map_snd_toFinsetCliques (n : Nat) :
    ∀ (raw : List (List Nat × Nat)),
      ((toFinsetCliques n raw).map Prod.snd).sum = (raw.map Prod.snd).sum
  | [] => rfl
  | (idxs, w) :: rest => by
    have h_cons : toFinsetCliques n ((idxs, w) :: rest) =
        ((decodeClique n idxs).toFinset, w) :: toFinsetCliques n rest := rfl
    rw [h_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      map_snd_toFinsetCliques n rest]

/-- Depth-`m` (`≤ 8`) binary-tree folds avoiding `256`-deep linear list
recursion inside kernel `decide`. -/
def allVecsAll : (m : Nat) → (List.Vector B m → Bool) → Bool
  | 0, f => f List.Vector.nil
  | m + 1, f =>
    allVecsAll m (fun v => f (B.O ::ᵥ v)) &&
      allVecsAll m (fun v => f (B.I ::ᵥ v))

lemma allVecsAll_eq_true :
    ∀ {m : Nat} {f : List.Vector B m → Bool},
      allVecsAll m f = true → ∀ x : List.Vector B m, f x = true
  | 0, _, h, ⟨l, hl⟩ => by
    cases l with
    | nil => exact h
    | cons _ _ => cases hl
  | m + 1, f, h, ⟨l, hl⟩ => by
    simp only [allVecsAll, Bool.and_eq_true] at h
    cases l with
    | nil => cases hl
    | cons b bs =>
      have hbs : bs.length = m := Nat.succ.inj hl
      cases b with
      | O => exact allVecsAll_eq_true h.1 ⟨bs, hbs⟩
      | I => exact allVecsAll_eq_true h.2 ⟨bs, hbs⟩

def allVecsSum : (m : Nat) → (List.Vector B m → Nat) → Nat
  | 0, f => f List.Vector.nil
  | m + 1, f =>
    allVecsSum m (fun v => f (B.O ::ᵥ v)) +
      allVecsSum m (fun v => f (B.I ::ᵥ v))

lemma expandVecs_map_sum {m : Nat} (f : List.Vector B (m + 1) → Nat) :
    ∀ (l : List (List.Vector B m)),
      ((expandVecs l).map f).sum =
        (l.map (fun v => f (B.O ::ᵥ v))).sum +
          (l.map (fun v => f (B.I ::ᵥ v))).sum
  | [] => rfl
  | v :: vs => by
    simp only [expandVecs, List.map_cons, List.sum_cons,
      expandVecs_map_sum f vs]
    omega

lemma allVecs_map_sum_eq_allVecsSum :
    ∀ (m : Nat) (f : List.Vector B m → Nat),
      ((allVecs m).map f).sum = allVecsSum m f
  | 0, f => by simp [allVecs, allVecsSum]
  | m + 1, f => by
    simp only [allVecs, allVecsSum, expandVecs_map_sum,
      allVecs_map_sum_eq_allVecsSum m]

def allVecsCount : (m : Nat) → (List.Vector B m → Bool) → Nat
  | 0, p => if p List.Vector.nil then 1 else 0
  | m + 1, p =>
    allVecsCount m (fun v => p (B.O ::ᵥ v)) +
      allVecsCount m (fun v => p (B.I ::ᵥ v))

lemma expandVecs_filter_length {m : Nat} (p : List.Vector B (m + 1) → Bool) :
    ∀ (l : List (List.Vector B m)),
      ((expandVecs l).filter p).length =
        (l.filter (fun v => p (B.O ::ᵥ v))).length +
          (l.filter (fun v => p (B.I ::ᵥ v))).length
  | [] => rfl
  | v :: vs => by
    simp only [expandVecs, List.filter_cons]
    cases p (B.O ::ᵥ v) <;> cases p (B.I ::ᵥ v) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        expandVecs_filter_length p vs] <;> omega

lemma allVecs_filter_length_eq_allVecsCount :
    ∀ (m : Nat) (p : List.Vector B m → Bool),
      ((allVecs m).filter p).length = allVecsCount m p
  | 0, p => by
    simp only [allVecs, allVecsCount, List.filter_cons, List.filter_nil]
    cases p List.Vector.nil <;> rfl
  | m + 1, p => by
    simp only [allVecs, allVecsCount, expandVecs_filter_length,
      allVecs_filter_length_eq_allVecsCount m]

def checkCoverAndBoundBool (n S : Nat) (uGrid : WeightGrid)
    (raw : List (List Nat × Nat)) : Bool :=
  let coverOk := allVecsAll n (fun x =>
    let ix := vecIdx x
    let shSum := ((shadowIdxs x).map (fun idx => gridGet uGrid idx)).sum
    let clSum :=
      ((raw.filter (fun kw => natMemBool ix kw.1)).map Prod.snd).sum
    Nat.ble S (shSum + clSum))
  let shTotal := allVecsSum (n - 1) (arrWeight uGrid)
  let clTotal := (raw.map Prod.snd).sum
  let vt0Card := allVecsCount n
    (fun x => Nat.beq (List.Vector.moment x % (n + 1)) 0)
  Nat.ble 1 S && coverOk && Nat.ble (shTotal + clTotal + 1) (S * (vt0Card + 1))

/-- Master Reflective Bridge: any certificate passing `checkCliquesOnlyBool`
and `checkCoverAndBoundBool` via kernel `decide` immediately proves
`C.card ≤ (Finset.VTCode n 0).card`. -/
theorem card_le_vt0_of_dual_cert {n S : Nat}
    (uGrid : WeightGrid) (raw : List (List Nat × Nat))
    (hClq : checkCliquesOnlyBool n raw = true)
    (hCov : checkCoverAndBoundBool n S uGrid raw = true)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  unfold checkCliquesOnlyBool at hClq
  rw [List.all_eq_true] at hClq
  unfold checkCoverAndBoundBool at hCov
  simp only [Bool.and_eq_true, Nat.ble_eq] at hCov
  rcases hCov with ⟨⟨hS, hCoverOk⟩, hBoundLe⟩
  have hCliques : ∀ kw ∈ toFinsetCliques n raw, IsConflictClique kw.1 := by
    intro kw hkw
    rw [toFinsetCliques, List.mem_map] at hkw
    rcases hkw with ⟨rw_item, hrw, rfl⟩
    exact isConflictClique_of_checkCliquePairs _ (hClq rw_item hrw)
  have hCover : ∀ x : List.Vector B n,
      S ≤ (∑ y ∈ dS x, arrWeight uGrid y) +
        (((toFinsetCliques n raw).filter
          (fun kw => x ∈ kw.1)).map Prod.snd).sum := by
    intro x
    have hx := allVecsAll_eq_true hCoverOk x
    rw [Nat.ble_eq] at hx
    rw [sum_dS_arrWeight_eq x uGrid]
    exact le_trans hx (Nat.add_le_add_left (raw_filter_sum_le x raw) _)
  have hScaled := scaled_nat_augmented_cover_bound S hS (arrWeight uGrid)
    (toFinsetCliques n raw) hCliques hCover C hC
  rw [univ_sum_eq_allVecs_sum (arrWeight uGrid),
    allVecs_map_sum_eq_allVecsSum (n - 1) (arrWeight uGrid),
    map_snd_toFinsetCliques n raw] at hScaled
  have h_vt_eq :
      (Finset.VTCode n 0).card =
        allVecsCount n
          (fun x => Nat.beq (List.Vector.moment x % (n + 1)) 0) := by
    rw [vt0_card_eq_filter_length n, allVecs_filter_length_eq_allVecsCount]
  rw [← h_vt_eq] at hBoundLe
  have hLt : S * C.card < S * ((Finset.VTCode n 0).card + 1) :=
    Nat.lt_of_le_of_lt hScaled hBoundLe
  have hCardLt : C.card < (Finset.VTCode n 0).card + 1 := by
    by_contra hNotLt
    have hGe : (Finset.VTCode n 0).card + 1 ≤ C.card := Nat.le_of_not_lt hNotLt
    exact Nat.not_le_of_gt hLt (Nat.mul_le_mul_left S hGe)
  exact Nat.lt_succ_iff.mp hCardLt

/-! ### Small-Integer Dual Certificates for `n = 1 .. 8` (16-wide `WeightGrid`) -/

def uArr1 : WeightGrid := Array.mk [Array.mk [1]]
def uArr2 : WeightGrid := Array.mk [Array.mk [1, 1]]
def uArr3 : WeightGrid := Array.mk [Array.mk [1, 0, 0, 1]]
def uArr4 : WeightGrid := Array.mk [Array.mk [1, 0, 0, 1, 1, 0, 0, 1]]
def uArr5 : WeightGrid := Array.mk [
  Array.mk [2, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 2, 0, 0, 2]
]
def uArr6 : WeightGrid := Array.mk [
  Array.mk [4, 2, 1, 2, 1, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1, 2],
  Array.mk [2, 1, 1, 2, 0, 1, 1, 0, 2, 1, 0, 1, 2, 1, 2, 4]
]
def uArr7 : WeightGrid := Array.mk [
  Array.mk [39, 16, 0, 23, 0, 6, 16, 16, 0, 11, 8, 4, 23, 1, 8, 23],
  Array.mk [0, 7, 15, 1, 8, 1, 0, 6, 16, 4, 0, 11, 8, 7, 9, 16],
  Array.mk [16, 9, 7, 8, 11, 0, 4, 16, 6, 0, 1, 8, 1, 15, 7, 0],
  Array.mk [23, 8, 1, 23, 4, 8, 11, 0, 16, 16, 6, 0, 23, 0, 16, 39]
]
def cliques7 : List (List Nat × Nat) := [
  ([22, 38, 42, 43, 45, 46, 54, 86], 3),
  ([5, 9, 10, 18, 21, 37], 5),
  ([21, 37, 69, 73, 74, 75, 77, 85], 3),
  ([9, 17, 33, 37, 41, 73], 1),
  ([36, 40, 72, 80, 82, 84], 5),
  ([17, 33, 34, 40, 41, 49, 81], 4),
  ([46, 58, 61, 93, 94], 2),
  ([46, 78, 86, 87, 93, 94, 110], 4),
  ([43, 45, 47, 55, 87, 91], 5),
  ([42, 50, 52, 53, 54, 58, 90, 106], 3),
  ([45, 53, 54, 55, 59, 61], 1),
  ([54, 86, 90, 94, 110, 118], 1),
  ([53, 57, 58, 59, 61, 93, 117], 4),
  ([33, 34, 66, 69, 81], 2),
  ([10, 34, 66, 68, 69, 70, 74], 4),
  ([66, 68, 72, 73, 74, 82], 1),
  ([41, 73, 81, 82, 84, 85, 89, 105], 3),
  ([90, 106, 109, 117, 118, 122], 5)
]
def uArr8 : WeightGrid := Array.mk [
  Array.mk [20, 8, 3, 12, 7, 0, 6, 10, 6, 5, 5, 1, 7, 4, 5, 10],
  Array.mk [7, 2, 3, 5, 1, 6, 4, 1, 7, 7, 2, 5, 8, 1, 6, 12],
  Array.mk [3, 4, 6, 1, 3, 5, 2, 4, 5, 1, 0, 6, 2, 4, 5, 0],
  Array.mk [6, 5, 2, 6, 5, 0, 4, 5, 5, 5, 5, 2, 6, 4, 5, 8],
  Array.mk [8, 6, 4, 6, 2, 4, 5, 5, 5, 3, 1, 5, 6, 2, 5, 6],
  Array.mk [0, 4, 5, 2, 6, 0, 0, 5, 4, 2, 4, 3, 1, 6, 4, 3],
  Array.mk [12, 6, 1, 8, 6, 2, 6, 8, 1, 4, 6, 1, 5, 3, 2, 7],
  Array.mk [10, 5, 4, 8, 0, 5, 5, 5, 10, 6, 0, 7, 12, 3, 8, 20]
]

lemma cert_n0 (C : Finset (List.Vector B 0)) :
    C.card ≤ (Finset.VTCode 0 0).card := by
  have h_sub : C ⊆ (allVecs 0).toFinset := by
    rw [toFinset_allVecs 0]
    exact Finset.subset_univ C
  have h_le : C.card ≤ (allVecs 0).toFinset.card :=
    Finset.card_le_card h_sub
  rw [List.toFinset_card_of_nodup (nodup_allVecs 0)] at h_le
  have h_len : (allVecs 0).length = 1 := rfl
  have h_vt : (Finset.VTCode 0 0).card = 1 := by
    rw [vt0_card_eq_filter_length 0]
    decide
  omega

lemma cert_clq_empty (n : Nat) : checkCliquesOnlyBool n [] = true := rfl

lemma cert_n1 : checkCoverAndBoundBool 1 1 uArr1 [] = true := by decide
lemma cert_n2 : checkCoverAndBoundBool 2 1 uArr2 [] = true := by decide
lemma cert_n3 : checkCoverAndBoundBool 3 1 uArr3 [] = true := by decide
lemma cert_n4 : checkCoverAndBoundBool 4 1 uArr4 [] = true := by decide
lemma cert_n5 : checkCoverAndBoundBool 5 2 uArr5 [] = true := by decide
lemma cert_n6 : checkCoverAndBoundBool 6 4 uArr6 [] = true := by decide
lemma cert_n7_clq : checkCliquesOnlyBool 7 cliques7 = true := by decide
lemma cert_n7_cov : checkCoverAndBoundBool 7 39 uArr7 cliques7 = true := by
  decide
lemma cert_n8 : checkCoverAndBoundBool 8 20 uArr8 [] = true := by decide

end RootDualCertificates

/-- Unconditional formal proof of Varshamov-Tenengolts optimality
`C.card ≤ (Finset.VTCode n 0).card` for all block lengths `n ≤ 8`, verified
via pure-kernel `Nat` LP-dual and non-Helly conflict-clique certificates. -/
theorem absolute_optimality_up_to_8 {n : Nat} (hn : n ≤ 8)
    (C : Finset (List.Vector B n)) (hC : is_OptimalCodeCandidate C) :
    C.card ≤ (Finset.VTCode n 0).card := by
  match n with
  | 0 => exact RootDualCertificates.cert_n0 C
  | 1 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr1 [] (RootDualCertificates.cert_clq_empty 1)
      RootDualCertificates.cert_n1 C hC
  | 2 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr2 [] (RootDualCertificates.cert_clq_empty 2)
      RootDualCertificates.cert_n2 C hC
  | 3 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr3 [] (RootDualCertificates.cert_clq_empty 3)
      RootDualCertificates.cert_n3 C hC
  | 4 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr4 [] (RootDualCertificates.cert_clq_empty 4)
      RootDualCertificates.cert_n4 C hC
  | 5 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr5 [] (RootDualCertificates.cert_clq_empty 5)
      RootDualCertificates.cert_n5 C hC
  | 6 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr6 [] (RootDualCertificates.cert_clq_empty 6)
      RootDualCertificates.cert_n6 C hC
  | 7 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr7 RootDualCertificates.cliques7
      RootDualCertificates.cert_n7_clq RootDualCertificates.cert_n7_cov C hC
  | 8 =>
    exact RootDualCertificates.card_le_vt0_of_dual_cert
      RootDualCertificates.uArr8 [] (RootDualCertificates.cert_clq_empty 8)
      RootDualCertificates.cert_n8 C hC
  | _ + 9 => omega
