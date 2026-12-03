/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 09.04: Non-Monotone Escape-Density Jump at `H = 6` (`α_esc(6) = 1 / 3 > 8 / 27`).
-/
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R09Sub04

open Road09

/-!
## Section 1: Symbolic `6`-Echo Obstruction & Strict `> 6` vs Full Escape Cycle (`6 / 23`)
-/

/-- **Symbolic `6`-Echo Obstruction Killing `H = 5`'s `8 / 27` Critical Cycle**:
every revolution of `H = 5`'s `8 / 27` critical cycle traverses `[4, 1, X, 5, 5, 1, 4]` (`X ≠ 4`),
forcing `g (p + 7) = 6` (local at `H = 6`!) and `g (p + 8) = 5 → g (p + 2) = 6 ∧ g (p - 5) = 1`. -/
theorem h5_critical_motif_forces_six_echo (g : ℕ → ℕ) (M_0 p : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hp : M_0 ≤ p)
    (hg0 : g p = 4) (hg1 : g (p + 1) = 1) (hg2 : g (p + 2) ≠ 4)
    (hg3 : g (p + 3) = 5) (hg4 : g (p + 4) = 5) (hg5 : g (p + 5) = 1) (hg6 : g (p + 6) = 4) :
    g (p + 7) = 6 ∧ (g (p + 8) = 5 → g (p + 2) = 6 ∧ (5 ≤ p → g (p - 5) = 1)) := by {
  have hgap := isVanEckFrom_eq_gap_of_consec g M_0 p (p + 6) h_rec (by { omega }) (by { omega })
    (hg0.trans hg6.symm) (fun k hk1 hk2 hkeq => by {
      have h4 : g k = 4 := hkeq.trans hg6
      rcases (by { omega } : k = p + 1 ∨ k = p + 2 ∨ k = p + 3 ∨ k = p + 4 ∨ k = p + 5) with
        rfl | rfl | rfl | rfl | rfl
      · omega
      · exact hg2 h4
      · omega
      · omega
      · omega
    })
  have hg7 : g (p + 7) = 6 := by {
    rw [(by { omega } : p + 6 + 1 = p + 7)] at hgap
    omega
  }
  refine ⟨hg7, fun hg8 => ?_⟩
  have hl7 := isVanEckFrom_pos_link g M_0 (p + 7) h_rec (by { omega }) (by {
    rw [(by { omega } : p + 7 + 1 = p + 8), hg8]
    omega
  })
  rw [(by { omega } : p + 7 + 1 = p + 8), hg8, (by { omega } : p + 7 - 5 = p + 2), hg7] at hl7
  refine ⟨hl7.2.1, fun hp5 => ?_⟩
  have hl1 := isVanEckFrom_pos_link g M_0 (p + 1) h_rec (by { omega }) (by {
    rw [(by { omega } : p + 1 + 1 = p + 2), hl7.2.1]
    omega
  })
  rw [(by { omega } : p + 1 + 1 = p + 2), hl7.2.1, (by { omega } : p + 1 - 6 = p - 5), hg1] at hl1
  exact hl1.2.1
}

/-- Explicit 23-step closed walk on `stepOutNorm 6` achieving strict `> 6` mean `6 / 23 < 1 / 3`. -/
def cyc23H6 : List (SymState × StepLbl) :=
  [(([0,0,8,1,5,4],false,0),(1,0)),(([0,8,1,5,4,8],true,0),(0,4)),(([0,0,5,4,8,1],true,4),(0,4)),
   (([0,0,4,8,1,5],true,4),(0,1)),(([0,4,8,1,0,5],true,1),(2,7)),(([0,8,1,0,5,2],false,0),(1,0)),
   (([0,1,0,5,2,8],true,0),(0,5)),(([0,0,5,2,8,1],true,5),(2,7)),(([0,5,2,8,1,6],false,4),(0,3)),
   (([0,2,0,1,6,8],true,3),(2,7)),(([0,0,1,6,8,4],false,0),(1,0)),(([0,1,6,8,4,8],true,0),(0,5)),
   (([0,6,8,4,8,1],true,5),(0,5)),(([0,8,4,8,1,6],true,5),(0,1)),(([0,4,8,1,0,6],true,1),(2,7)),
   (([0,8,1,0,6,2],false,0),(1,0)),(([0,1,0,6,2,8],true,0),(0,5)),(([0,0,6,2,8,1],true,5),(0,4)),
   (([0,0,2,8,1,6],true,4),(2,7)),(([0,2,8,1,6,5],false,0),(1,0)),(([0,8,1,6,5,8],true,0),(0,4)),
   (([0,0,6,5,8,1],true,4),(0,3)),(([0,6,0,8,1,5],true,3),(2,7))]

/-- **Strict `> 6` vs Full Escape Separation on `stepOutNorm 6` (`6 / 23 < 1 / 3 < 11 / 23`)**:
with unbounded zeros allowed, `costGtH` drops to `6 / 23`, whereas `costEsc` is `11 / 23`. -/
theorem h6_automaton_strict_gt6_cycle_6_div_23 :
    cyc23H6.length = 23 ∧
      (∀ k : Fin 23, ValidAutoStep 6 (cyc23H6.getD k.val (([], false, 0), (0, 0))).1
        (cyc23H6.getD k.val (([], false, 0), (0, 0))).2
        (cyc23H6.getD ((k.val + 1) % 23) (([], false, 0), (0, 0))).1) ∧
      (∑ k : Fin 23, costGtH (cyc23H6.getD k.val (([], false, 0), (0, 0))).2) = 6 ∧
      (∑ k : Fin 23, costEsc (cyc23H6.getD k.val (([], false, 0), (0, 0))).2) = 11 := by {
  unfold ValidAutoStep
  decide +kernel
}

/-!
## Section 2: Pruned 7-Way Core Automaton Potential & Kernel `rfl` Certificate (`α_esc(6) = 1 / 3`)
-/

inductive SVal where | v0 | v1 | v3 | v4 | v5 | v6 | v7

def toNatSVal : SVal → ℕ
  | .v0 => 0 | .v1 => 1 | .v3 => 3 | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7

def invNatSVal : ℕ → SVal
  | 0 => .v0 | 1 => .v1 | 3 => .v3 | 4 => .v4 | 5 => .v5 | 6 => .v6 | _ => .v7

def svalEq (x y : SVal) : Bool := Nat.beq (toNatSVal x) (toNatSVal y)

def isSmallSVal : SVal → Bool | .v0 | .v7 => false | _ => true

inductive Slots6 where | mk : SVal → SVal → SVal → SVal → SVal → SVal → Slots6

inductive DetRes where | timeout | dead : ℕ → DetRes | esc : Slots6 → ℕ → DetRes

def pot0Branch (s1 s2 s3 s4 s5 : SVal) : ℕ :=
  (s5.casesOn 2 (s4.casesOn 2 0 (s3.casesOn (s2.casesOn 12 0 0 12 7 10 11) 0 0 7 7 7 7) (s3.casesOn
    (s2.casesOn 12 0 12 0 10 10 11) 0 2 0 3 10 4) (s3.casesOn (s2.casesOn 12 0 9 12 0 10 12) 0 2 9
    0 2 5) (s3.casesOn (s2.casesOn 12 0 12 12 7 0 10) 0 7 7 2 0 5) (s3.casesOn (s2.casesOn 10 0 10
    10 7 10 10) 0 2 7 7 7 5)) (s4.casesOn 4 (s3.casesOn 10 0 0 5 (s2.casesOn (s1.casesOn 12 0 0 12
    0 12 7) 0 0 7 0 7 7) 9 10) 0 (s3.casesOn 10 4 0 0 (s2.casesOn 8 8 0 0 0 8 (s1.casesOn 10 10 0 0
    0 10 8)) 9 (s2.casesOn 11 11 0 0 11 (s1.casesOn 12 12 0 0 12 0 11) 10)) (s3.casesOn 5 5 0 5 0 5
    (s2.casesOn 5 (s1.casesOn 12 0 0 12 0 12 5) 0 (s1.casesOn 12 12 0 0 0 12 5) 0 5 (s1.casesOn 10
    10 0 10 0 10 5))) (s3.casesOn 9 4 0 10 7 0 (s2.casesOn 9 (s1.casesOn 11 0 0 11 11 0 9) 0 9
    (s1.casesOn 11 11 0 11 0 0 9) 0 (s1.casesOn 10 10 0 11 10 0 9))) (s3.casesOn 9 4 0 (s2.casesOn
    9 9 0 0 (s1.casesOn 11 11 0 0 0 11 9) 9 9) (s2.casesOn 7 (s1.casesOn 11 0 0 11 0 11 7) 0 7 0
    (s1.casesOn 11 11 0 11 0 0 7) (s1.casesOn 10 10 0 10 0 10 7)) (s2.casesOn 9 9 0 (s1.casesOn 12
    12 0 0 12 0 9) 9 0 9) 9)) (s4.casesOn 4 (s3.casesOn 9 0 9 0 (s2.casesOn (s1.casesOn 12 0 12 0 0
    12 9) 0 9 0 0 9 9) 11 (s2.casesOn 10 0 10 0 10 10 9)) 4 0 (s3.casesOn 7 (s2.casesOn 10 0 7 0 0
    10 10) 10 0 0 (s2.casesOn 9 9 9 0 0 0 (s1.casesOn 10 10 10 0 0 0 9)) (s2.casesOn 9 9 7 0 0
    (s1.casesOn 12 12 10 0 0 0 9) (s1.casesOn 10 10 10 0 0 10 9))) (s3.casesOn 10 (s2.casesOn 10 0
    10 0 4 0 (s1.casesOn 11 0 11 0 11 0 10)) (s2.casesOn 10 10 0 0 10 0 (s1.casesOn 11 11 0 0 11 0
    10)) 0 9 0 (s2.casesOn 7 7 10 0 (s1.casesOn 10 10 7 0 0 0 10) 0 (s1.casesOn 10 10 7 0 10 0
    10))) (s3.casesOn 9 (s2.casesOn 10 0 10 0 (s1.casesOn 12 0 12 0 0 12 4) 10 9) 9 0 (s2.casesOn 9
    9 (s1.casesOn 10 10 0 0 0 10 9) 0 0 9 (s1.casesOn 10 10 10 0 0 10 9)) 9 9)) (s4.casesOn 5
    (s3.casesOn 10 0 10 7 0 5 (s2.casesOn (s1.casesOn 11 0 10 11 0 11 10) 0 10 10 0 10 8))
    (s3.casesOn 10 11 0 10 0 (s2.casesOn 10 9 0 10 0 0 (s1.casesOn 10 10 0 5 0 0 10)) 10) 7 0
    (s3.casesOn 10 10 10 10 0 0 (s2.casesOn 10 10 10 8 0 0 9)) (s3.casesOn 10 11 10 (s2.casesOn 10
    10 10 0 0 10 9) 0 (s2.casesOn 9 9 9 9 0 0 (s1.casesOn 9 9 9 5 0 0 9)) 10)) (s4.casesOn 1
    (s3.casesOn 9 0 10 5 6 0 (s2.casesOn 10 0 10 10 10 0 9)) (s3.casesOn 8 1 0 10 (s2.casesOn 10 10
    0 11 0 0 (s1.casesOn 10 10 0 8 0 0 10)) 0 (s2.casesOn 10 10 0 10 10 0 (s1.casesOn 10 10 0 8 10
    0 10))) (s3.casesOn 10 (s2.casesOn 10 0 10 0 1 0 (s1.casesOn 12 0 12 0 12 0 10)) 9 0 8 0
    (s2.casesOn 10 (s1.casesOn 12 0 12 0 12 0 10) 10 0 11 0 10)) 4 0 (s3.casesOn 7 (s2.casesOn 9 0
    9 9 1 0 (s1.casesOn 9 0 9 7 9 0 9)) (s2.casesOn 9 (s1.casesOn 12 0 0 12 12 0 9) 0 9 8 0 9) 5
    (s2.casesOn 9 9 9 9 0 0 (s1.casesOn 10 10 10 7 0 0 9)) 0 (s2.casesOn 9 9 9 9 8 0 7)))
    (s4.casesOn 7 (s3.casesOn 0 0 10 (s2.casesOn 10 0 0 0 10 10 2) (s2.casesOn 10 0 0 7 0 10 10)
    (s2.casesOn 10 0 7 10 10 0 9) (s2.casesOn 10 0 0 10 10 10 10)) (s3.casesOn 7 (s2.casesOn 10 0 0
    (s1.casesOn 11 0 0 0 11 11 10) 10 10 10) 0 (s2.casesOn 10 10 0 0 10 7 10) (s2.casesOn 10 9 0 7
    0 (s1.casesOn 11 7 0 11 0 0 10) 10) 9 (s2.casesOn 9 10 0 9 9 (s1.casesOn 10 7 0 10 10 0 10) 9))
    (s3.casesOn 7 10 7 0 (s2.casesOn 8 8 8 0 0 (s1.casesOn 11 7 11 0 0 0 8) (s1.casesOn 10 10 10 0
    0 10 8)) 9 (s2.casesOn 8 (s1.casesOn 10 0 8 0 10 10 10) 9 0 8 7 8)) (s3.casesOn 7 9 (s2.casesOn
    8 9 0 8 0 (s1.casesOn 8 7 0 8 0 0 8) 8) 6 0 (s2.casesOn 8 9 8 8 0 0 (s1.casesOn 8 8 8 6 0 0 8))
    (s2.casesOn 8 9 8 8 0 7 8)) (s3.casesOn 10 (s2.casesOn 10 0 10 8 4 0 10) 10 (s2.casesOn 11 11
    11 0 11 0 10) 2 0 (s2.casesOn 9 7 10 9 9 0 9)) (s3.casesOn 7 9 (s2.casesOn 9 9 0 9 9 7 9)
    (s2.casesOn 9 9 9 0 9 7 9) 7 9 7)))

def pot7Branch (s1 s2 s3 s4 s5 : SVal) : ℕ :=
  (s5.casesOn 0 (s4.casesOn 2 0 7 (s3.casesOn (s2.casesOn 6 0 6 0 (s1.casesOn 10 0 10 0 0 6 10) 10
    (s1.casesOn 10 0 10 0 10 6 10)) 0 2 0 3 1 4) (s3.casesOn (s2.casesOn 2 0 2 2 0 9 (s1.casesOn 10
    0 10 10 0 9 10)) 0 2 2 0 2 2) (s3.casesOn (s2.casesOn 11 0 12 11 7 0 (s1.casesOn 11 0 11 11 11
    0 10)) 0 7 7 2 0 5) (s3.casesOn (s2.casesOn 9 0 9 9 7 10 8) 0 2 7 7 7 5)) (s4.casesOn 4
    (s3.casesOn 3 0 0 (s2.casesOn (s1.casesOn 13 0 0 0 13 3 11) 0 0 0 3 10 3) (s2.casesOn
    (s1.casesOn 12 0 0 12 0 3 7) 0 0 3 0 0 3) (s2.casesOn 10 0 0 11 10 0 9) (s2.casesOn (s1.casesOn
    10 0 0 10 10 3 10) 0 0 3 3 10 3)) 0 (s3.casesOn 9 4 0 0 (s2.casesOn 8 8 0 0 0 8 (s1.casesOn 10
    10 0 0 0 9 8)) 8 (s2.casesOn 9 9 0 0 9 10 9)) (s3.casesOn 5 5 0 5 0 (s2.casesOn 5 5 0 5 0 0
    (s1.casesOn 10 10 0 6 0 0 5)) (s2.casesOn 5 5 0 (s1.casesOn 9 9 0 0 0 9 5) 0 5 (s1.casesOn 9 9
    0 9 0 9 5))) (s3.casesOn 8 4 0 8 7 0 8) (s3.casesOn 9 4 0 9 (s2.casesOn 7 7 0 7 0 (s1.casesOn 8
    8 0 8 0 0 7) (s1.casesOn 10 10 0 10 0 10 7)) 9 9)) 0 (s4.casesOn 4 (s3.casesOn 4 0 7 4 0
    (s2.casesOn 10 0 10 10 0 0 5) (s2.casesOn (s1.casesOn 10 0 10 10 0 7 10) 0 7 7 0 4 7)) 5 4 0
    (s3.casesOn 10 10 8 10 0 0 (s2.casesOn 8 8 10 8 0 0 8)) (s3.casesOn 9 (s2.casesOn 11 0 11 11 0
    9 11) 10 (s2.casesOn 8 (s1.casesOn 8 0 8 0 0 10 8) 8 0 0 9 8) 0 (s2.casesOn 9 9 9 9 0 0
    (s1.casesOn 9 9 9 5 0 0 9)) 9)) (s4.casesOn 1 (s3.casesOn 9 0 10 5 (s2.casesOn (s1.casesOn 6 0
    6 6 0 0 12) 0 6 6 0 0 6) 0 9) 1 (s3.casesOn 10 (s2.casesOn 10 0 10 0 (s1.casesOn 13 0 13 0 0 0
    1) 0 10) 9 0 8 0 10) 4 0 (s3.casesOn 7 (s2.casesOn 9 0 9 9 (s1.casesOn 9 0 9 9 0 0 1) 0 7)
    (s2.casesOn 9 9 0 9 8 0 9) 5 (s2.casesOn 9 9 9 9 0 0 (s1.casesOn 10 10 10 7 0 0 9)) 0
    (s2.casesOn 9 9 9 9 8 0 7))) (s4.casesOn 7 (s3.casesOn 0 0 (s2.casesOn (s1.casesOn 10 0 0 10 10
    8 10) 0 0 8 8 9 8) (s2.casesOn (s1.casesOn 10 0 10 0 10 8 10) 0 0 0 8 9 2) (s2.casesOn
    (s1.casesOn 10 0 10 10 0 8 10) 0 0 7 0 0 8) (s2.casesOn 10 0 7 10 10 0 9) (s2.casesOn 8 0 0 8 8
    8 8)) (s3.casesOn 7 9 0 (s2.casesOn 9 9 0 0 9 7 9) 7 (s2.casesOn 7 7 0 9 7 0 7) 7) (s3.casesOn
    7 9 7 0 (s2.casesOn 8 8 8 0 0 7 8) 8 (s2.casesOn 8 8 9 0 8 7 8)) (s3.casesOn 7 8 (s2.casesOn 8
    9 0 8 0 (s1.casesOn 8 7 0 8 0 0 8) 8) 5 0 (s2.casesOn 8 9 8 8 0 0 (s1.casesOn 8 8 8 6 0 0 8))
    (s2.casesOn 8 9 8 8 0 7 8)) (s3.casesOn 10 (s2.casesOn 10 0 10 8 (s1.casesOn 10 0 10 10 0 0 4)
    0 10) 9 10 2 0 7) (s3.casesOn 7 8 (s2.casesOn 8 8 0 8 8 7 8) (s2.casesOn 8 8 8 0 8 7 8) 7 9
    7)))

def pot7Clamped : Slots6 → ℕ
  | .mk s0 s1 s2 s3 s4 s5 =>
    Nat.min (cond (svalEq s0 .v7) (pot7Branch s1 s2 s3 s4 s5) (pot0Branch s1 s2 s3 s4 s5)) 15

def stepMatch : Slots6 → SVal → Option (Slots6 × SVal)
  | .mk s0 s1 s2 s3 s4 s5, cur =>
    cond (svalEq s0 cur) (some (.mk s1 s2 s3 s4 s5 cur, .v6))
      (cond (svalEq s1 cur) (some (.mk .v0 s2 s3 s4 s5 cur, .v5))
        (cond (svalEq s2 cur) (some (.mk s1 .v0 s3 s4 s5 cur, .v4))
          (cond (svalEq s3 cur) (some (.mk s1 s2 .v0 s4 s5 cur, .v3))
            (cond (svalEq s4 cur) none
              (cond (svalEq s5 cur)
                (cond (svalEq cur .v1) none (some (.mk s1 s2 s3 s4 .v0 cur, .v1)))
                (some (.mk s1 s2 s3 s4 s5 cur, .v7)))))))

def detRun : ℕ → Slots6 → SVal → DetRes
  | 0, _, _ => .timeout
  | fuel + 1, s, cur =>
    match stepMatch s cur with
    | none => .dead 0
    | some pr =>
      cond (svalEq pr.2 .v7) (.esc pr.1 1)
        (match detRun fuel pr.1 pr.2 with
        | .timeout => .timeout | .dead r => .dead (r + 1) | .esc cs r => .esc cs (r + 1))

def potH6 (s : Slots6) (cv : SVal) : ℕ :=
  cond (svalEq cv .v7) (9 + pot7Clamped s)
    (match detRun 13 s cv with
    | .esc cs r => 12 + pot7Clamped cs - r | .dead r => 24 - r | .timeout => 0)

def checkCv7U (u1 : ℕ) (s0 s1 s2 s3 s4 s5 : SVal) : Bool :=
  Nat.ble u1 (3 + potH6 (.mk s1 s2 s3 s4 s5 .v7) .v7) &&
    cond (svalEq s0 .v7) (Nat.ble u1 (potH6 (.mk s1 s2 s3 s4 s5 .v7) .v6)) true &&
    cond (svalEq s1 .v7) (Nat.ble u1 (potH6 (.mk .v0 s2 s3 s4 s5 .v7) .v5)) true &&
    cond (svalEq s2 .v7) (Nat.ble u1 (potH6 (.mk s1 .v0 s3 s4 s5 .v7) .v4)) true &&
    cond (svalEq s3 .v7) (Nat.ble u1 (potH6 (.mk s1 s2 .v0 s4 s5 .v7) .v3)) true &&
    cond (svalEq s5 .v7) (Nat.ble u1 (potH6 (.mk s1 s2 s3 s4 .v0 .v7) .v1)) true

def checkCv7One : Slots6 → Bool
  | .mk s0 s1 s2 s3 s4 s5 => checkCv7U (1 + potH6 (.mk s0 s1 s2 s3 s4 s5) .v7) s0 s1 s2 s3 s4 s5

def detOk12 (s : Slots6) (cv : SVal) : Bool :=
  match detRun 12 s cv with | .timeout => false | .dead r => Nat.ble r 11 | .esc _ r => Nat.ble r 11

def fresh2 (v a : SVal) : Bool := !(isSmallSVal v && svalEq v a)

def fresh3 (v a b : SVal) : Bool := fresh2 v a && fresh2 v b

def fresh4 (v a b c : SVal) : Bool := fresh3 v a b && fresh2 v c

def fresh5 (v a b c d : SVal) : Bool := fresh4 v a b c && fresh2 v d

def fresh6 (v a b c d e : SVal) : Bool := fresh5 v a b c d && fresh2 v e

def dist5 (s1 s2 s3 s4 s5 : SVal) : Bool :=
  fresh2 s4 s5 && fresh3 s3 s4 s5 && fresh4 s2 s3 s4 s5 && fresh5 s1 s2 s3 s4 s5

def checkSmall5 (s1 s2 s3 s4 s5 cv : SVal) : Bool :=
  detOk12 (.mk .v0 s1 s2 s3 s4 s5) cv &&
    cond (fresh6 cv s1 s2 s3 s4 s5) (detOk12 (.mk cv s1 s2 s3 s4 s5) cv) true

def checkTuple5 (s1 s2 s3 s4 s5 : SVal) : Bool :=
  checkSmall5 s1 s2 s3 s4 s5 .v1 && checkSmall5 s1 s2 s3 s4 s5 .v3 &&
    checkSmall5 s1 s2 s3 s4 s5 .v4 && checkSmall5 s1 s2 s3 s4 s5 .v5 &&
    checkSmall5 s1 s2 s3 s4 s5 .v6 && checkCv7One (.mk .v0 s1 s2 s3 s4 s5) &&
    checkCv7One (.mk .v7 s1 s2 s3 s4 s5)

def forAllSVal (P : SVal → Bool) : Bool :=
  P .v0 && P .v1 && P .v3 && P .v4 && P .v5 && P .v6 && P .v7

def verifyH6Core : Bool :=
  forAllSVal fun s5 => forAllSVal fun s4 => forAllSVal fun s3 => forAllSVal fun s2 =>
    forAllSVal fun s1 => cond (dist5 s1 s2 s3 s4 s5) (checkTuple5 s1 s2 s3 s4 s5) true

set_option maxHeartbeats 600000 in
-- Zero-thunk 7-way decision evaluation across all 5,752 distinct-small 5-tuples.
/-- **Kernel `rfl` Verification of the Horizon `H = 6` `1 / 3` Escape-Core Potential**. -/
theorem cert_H6_esc_ok : verifyH6Core = true := by {
  rfl
}

/-!
## Section 3: Sequence Observation Projection & One-Step Telescoping Soundness
-/

def toSVal (v : ℕ) : SVal :=
  if v = 1 then .v1 else if v = 3 then .v3 else if v = 4 then .v4
  else if v = 5 then .v5 else if v = 6 then .v6 else .v7

def obsSlot (g : ℕ → ℕ) (p m : ℕ) : SVal :=
  if hasOccIn g (g p) (p + 1) (m - (p + 1)) then .v0 else toSVal (g p)

def obsSlots (g : ℕ → ℕ) (m : ℕ) : Slots6 :=
  .mk (obsSlot g (m - 6) m) (obsSlot g (m - 5) m) (obsSlot g (m - 4) m)
    (obsSlot g (m - 3) m) (obsSlot g (m - 2) m) (obsSlot g (m - 1) m)

def escCost (g : ℕ → ℕ) (m : ℕ) : ℕ := if g (m + 1) = 0 ∨ 6 < g (m + 1) then 1 else 0

lemma sval_and_toSVal_props :
    (∀ P, forAllSVal P = true → ∀ x, P x = true) ∧ (∀ x y, svalEq x y = true ↔ x = y) ∧
      ∀ v, (isSmallSVal (toSVal v) = true ↔ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) ∧
        (isSmallSVal (toSVal v) = false ↔ toSVal v = .v7) ∧
        (isSmallSVal (toSVal v) = true → toNatSVal (toSVal v) = v) ∧
        ((v = 0 ∨ 6 < v) → toSVal v = .v7) := by {
  have hinv : ∀ x, invNatSVal (toNatSVal x) = x := fun x => by {
    cases x
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  }
  refine ⟨fun P h x => ?_, fun x y => ?_, fun v => ?_⟩
  · simp only [forAllSVal, Bool.and_eq_true] at h
    cases x
    · exact h.1.1.1.1.1.1
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · unfold svalEq
    rw [Nat.beq_eq]
    exact ⟨fun h => (hinv x).symm.trans ((congrArg invNatSVal h).trans (hinv y)),
      congrArg toNatSVal⟩
  · unfold toSVal
    split_ifs
    · simp_all [isSmallSVal, toNatSVal]
    · simp_all [isSmallSVal, toNatSVal]
    · simp_all [isSmallSVal, toNatSVal]
    · simp_all [isSmallSVal, toNatSVal]
    · simp_all [isSmallSVal, toNatSVal]
    · simp_all [isSmallSVal]
}

lemma detRun_mono_and_bdd :
    (∀ f s cv, detRun f s cv ≠ .timeout → detRun (f + 1) s cv = detRun f s cv) ∧
      ∀ s cv, potH6 s cv ≤ 27 := by {
  refine ⟨?_, fun s cv => ?_⟩
  · intro f
    induction f with
    | zero => exact fun _ _ h => False.elim (h rfl)
    | succ k ih =>
      intro s cv h
      rw [detRun] at h
      conv_lhs => rw [detRun]
      conv_rhs => rw [detRun]
      cases hs : stepMatch s cv with
      | none => rfl
      | some pr =>
        simp only [hs] at h ⊢
        cases hc : svalEq pr.2 .v7 with
        | true => simp only [cond]
        | false =>
          simp only [hc, cond] at h ⊢
          rw [ih pr.1 pr.2 (fun ht => by {
            simp only [ht] at h
            exact h rfl
          })]
  · unfold potH6
    have hc1 : pot7Clamped s ≤ 15 := Nat.min_le_right _ 15
    cases svalEq cv .v7
    · cases detRun 13 s cv with
      | timeout => exact Nat.zero_le 27
      | dead r =>
        change 24 - r ≤ 27
        omega
      | esc cs r =>
        have hc2 : pot7Clamped cs ≤ 15 := Nat.min_le_right _ 15
        change 12 + pot7Clamped cs - r ≤ 27
        omega
    · change 9 + pot7Clamped s ≤ 27
      omega
}

lemma s0_equiv_props :
    (∀ a b s1 s2 s3 s4 s5 cv, svalEq a cv = svalEq b cv →
      potH6 (.mk a s1 s2 s3 s4 s5) cv = potH6 (.mk b s1 s2 s3 s4 s5) cv ∧
        detOk12 (.mk a s1 s2 s3 s4 s5) cv = detOk12 (.mk b s1 s2 s3 s4 s5) cv) ∧
    ∀ a b s1 s2 s3 s4 s5, svalEq a .v7 = svalEq b .v7 →
      checkCv7One (.mk a s1 s2 s3 s4 s5) = checkCv7One (.mk b s1 s2 s3 s4 s5) := by {
  have hpot : ∀ a b s1 s2 s3 s4 s5 cv, svalEq a cv = svalEq b cv →
      potH6 (.mk a s1 s2 s3 s4 s5) cv = potH6 (.mk b s1 s2 s3 s4 s5) cv := by {
    intro a b s1 s2 s3 s4 s5 cv hab
    unfold potH6
    cases h7 : svalEq cv .v7 with
    | true =>
      have hcv : cv = .v7 := (sval_and_toSVal_props.2.1 cv .v7).mp h7
      subst hcv
      dsimp only [cond, pot7Clamped]
      rw [hab]
    | false =>
      dsimp only [cond]
      change (match detRun (12 + 1) (.mk a s1 s2 s3 s4 s5) cv with
        | .esc cs r => 12 + pot7Clamped cs - r | .dead r => 24 - r | .timeout => 0) = _
      simp only [detRun, stepMatch, hab]
  }
  refine ⟨fun a b s1 s2 s3 s4 s5 cv hab => ⟨hpot a b s1 s2 s3 s4 s5 cv hab, ?_⟩,
    fun a b s1 s2 s3 s4 s5 hab7 => ?_⟩
  · unfold detOk12
    change (match detRun (11 + 1) (.mk a s1 s2 s3 s4 s5) cv with
      | .timeout => false | .dead r => Nat.ble r 11 | .esc _ r => Nat.ble r 11) = _
    simp only [detRun, stepMatch, hab]
  · simp only [checkCv7One, checkCv7U, hpot a b s1 s2 s3 s4 s5 .v7 hab7, hab7]
}

lemma potH6_eq_of_stepMatch (s s' : Slots6) (cv cv' : SVal)
    (hsm : isSmallSVal cv = true) (hst : stepMatch s cv = some (s', cv')) :
    potH6 s cv = match cond (svalEq cv' .v7) (DetRes.esc s' 1)
      (match detRun 12 s' cv' with
      | .timeout => DetRes.timeout
      | .dead r => DetRes.dead (r + 1)
      | .esc cs r => DetRes.esc cs (r + 1)) with
      | DetRes.esc cs r => 12 + pot7Clamped cs - r
      | DetRes.dead r => 24 - r
      | DetRes.timeout => 0 := by {
  have hcv7 : svalEq cv .v7 = false := Bool.eq_false_iff.mpr fun h => by {
    rw [(sval_and_toSVal_props.2.1 cv .v7).mp h] at hsm
    nomatch hsm
  }
  unfold potH6
  rw [hcv7]
  change (match detRun (12 + 1) s cv with
    | .esc cs r => 12 + pot7Clamped cs - r | .dead r => 24 - r | .timeout => 0) = _
  rw [detRun, hst]
}

lemma potH6_step_of_stepMatch (s s' : Slots6) (cv cv' : SVal)
    (hsm : isSmallSVal cv = true) (hok : detOk12 s cv = true)
    (hst : stepMatch s cv = some (s', cv')) :
    1 + potH6 s cv ≤ 3 * cond (svalEq cv' .v7) 1 0 + potH6 s' cv' := by {
  rw [potH6_eq_of_stepMatch s s' cv cv' hsm hst]
  cases hc' : svalEq cv' .v7 with
  | true =>
    unfold potH6
    rw [hc']
    change 1 + (12 + pot7Clamped s' - 1) ≤ 3 * 1 + (9 + pot7Clamped s')
    omega
  | false =>
    unfold detOk12 at hok
    change (match detRun (11 + 1) s cv with
      | .timeout => false | .dead r => Nat.ble r 11 | .esc _ r => Nat.ble r 11) = true at hok
    rw [detRun, hst] at hok
    simp only [hc', cond] at hok
    have hnt : detRun 11 s' cv' ≠ .timeout := fun ht => by {
      simp only [ht] at hok
      nomatch hok
    }
    have hd12 : detRun 12 s' cv' = detRun 11 s' cv' := detRun_mono_and_bdd.1 11 s' cv' hnt
    have hd13 : detRun 13 s' cv' = detRun 11 s' cv' :=
      (detRun_mono_and_bdd.1 12 s' cv' (fun ht => hnt (hd12.symm.trans ht))).trans hd12
    unfold potH6
    rw [hc', hd12, hd13]
    cases hd11 : detRun 11 s' cv' with
    | timeout => exact False.elim (hnt hd11)
    | dead r =>
      rw [hd11] at hok
      change Nat.ble (r + 1) 11 = true at hok
      rw [Nat.ble_eq] at hok
      change 1 + (24 - (r + 1)) ≤ 3 * 0 + (24 - r)
      omega
    | esc cs r =>
      rw [hd11] at hok
      change Nat.ble (r + 1) 11 = true at hok
      rw [Nat.ble_eq] at hok
      change 1 + (12 + pot7Clamped cs - (r + 1)) ≤ 3 * 0 + (12 + pot7Clamped cs - r)
      omega
}

lemma obsSlot_fresh_and_ne (g : ℕ → ℕ) (m : ℕ) :
    (∀ p q, p < q → q < m → fresh2 (obsSlot g p m) (obsSlot g q m) = true) ∧
      (∀ x cv, fresh2 x cv = true → isSmallSVal cv = true → svalEq x cv = false) ∧
      ∀ p < m, g p ≠ g m → isSmallSVal (toSVal (g m)) = true →
        svalEq (obsSlot g p m) (toSVal (g m)) = false := by {
  have hts := sval_and_toSVal_props
  refine ⟨fun p q hlt hqm => ?_, fun x cv hfr hsm => ?_, fun p _ hne hsm => ?_⟩
  · unfold fresh2
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hsm : isSmallSVal (obsSlot g p m) = true
    · refine Or.inr (Bool.eq_false_iff.mpr fun heq => ?_)
      have hspq := (hts.2.1 _ _).mp heq
      unfold obsSlot at hsm hspq
      split_ifs at hsm hspq with hop hoq
      · nomatch hsm
      · nomatch hsm
      · rw [hspq] at hsm
        nomatch hsm
      · have hgpq : g p = g q := by {
          rw [← (hts.2.2 (g p)).2.2.1 hsm, ← (hts.2.2 (g q)).2.2.1 (hspq ▸ hsm), hspq]
        }
        exact hop ((hasOccIn_iff g (g p) (p + 1) (m - (p + 1))).mpr
          ⟨q, by { omega }, by { omega }, hgpq.symm⟩)
    · exact Or.inl (Bool.eq_false_iff.mpr hsm)
  · refine Bool.eq_false_iff.mpr fun heq => ?_
    have hxc := (hts.2.1 x cv).mp heq
    subst hxc
    unfold fresh2 at hfr
    rw [hsm, (hts.2.1 x x).mpr rfl] at hfr
    nomatch hfr
  · refine Bool.eq_false_iff.mpr fun heq => ?_
    have hsp := (hts.2.1 _ _).mp heq
    unfold obsSlot at hsp
    split_ifs at hsp
    · rw [← hsp] at hsm
      nomatch hsm
    · exact hne (by {
        rw [← (hts.2.2 (g p)).2.2.1 (hsp.symm ▸ hsm), ← (hts.2.2 (g m)).2.2.1 hsm, hsp]
      })
}

lemma obsSlots_dist_props (g : ℕ → ℕ) (m : ℕ) (hm : 6 ≤ m) :
    dist5 (obsSlot g (m - 5) m) (obsSlot g (m - 4) m) (obsSlot g (m - 3) m)
      (obsSlot g (m - 2) m) (obsSlot g (m - 1) m) = true ∧
      fresh6 (obsSlot g (m - 6) m) (obsSlot g (m - 5) m) (obsSlot g (m - 4) m)
        (obsSlot g (m - 3) m) (obsSlot g (m - 2) m) (obsSlot g (m - 1) m) = true := by {
  have hfr := (obsSlot_fresh_and_ne g m).1
  have hf : ∀ i j, 1 ≤ i → i < j → j ≤ 6 →
      fresh2 (obsSlot g (m - j) m) (obsSlot g (m - i) m) = true :=
    fun i j hi1 hij hj6 => hfr (m - j) (m - i) (by { omega }) (by { omega })
  have h12 := hf 1 2 (by { omega }) (by { omega }) (by { omega })
  have h23 := hf 2 3 (by { omega }) (by { omega }) (by { omega })
  have h13 := hf 1 3 (by { omega }) (by { omega }) (by { omega })
  have h34 := hf 3 4 (by { omega }) (by { omega }) (by { omega })
  have h24 := hf 2 4 (by { omega }) (by { omega }) (by { omega })
  have h14 := hf 1 4 (by { omega }) (by { omega }) (by { omega })
  have h45 := hf 4 5 (by { omega }) (by { omega }) (by { omega })
  have h35 := hf 3 5 (by { omega }) (by { omega }) (by { omega })
  have h25 := hf 2 5 (by { omega }) (by { omega }) (by { omega })
  have h15 := hf 1 5 (by { omega }) (by { omega }) (by { omega })
  unfold dist5 fresh6 fresh5 fresh4 fresh3
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨h12, ⟨h23, h13⟩⟩, ⟨⟨h34, h24⟩, h14⟩⟩, ⟨⟨⟨h45, h35⟩, h25⟩, h15⟩⟩,
    ⟨⟨⟨⟨hf 5 6 (by { omega }) (by { omega }) (by { omega }),
      hf 4 6 (by { omega }) (by { omega }) (by { omega })⟩,
      hf 3 6 (by { omega }) (by { omega }) (by { omega })⟩,
      hf 2 6 (by { omega }) (by { omega }) (by { omega })⟩,
      hf 1 6 (by { omega }) (by { omega }) (by { omega })⟩⟩
}

lemma obsSlots_cert_at (g : ℕ → ℕ) (m : ℕ) (hm : 6 ≤ m) :
    checkCv7One (obsSlots g m) = true ∧
      ∀ cv, isSmallSVal cv = true → detOk12 (obsSlots g m) cv = true := by {
  have hts := sval_and_toSVal_props
  have hdp := obsSlots_dist_props g m hm
  have htup := hts.1 _ (hts.1 _ (hts.1 _ (hts.1 _ (hts.1 _ cert_H6_esc_ok (obsSlot g (m - 1) m))
    (obsSlot g (m - 2) m)) (obsSlot g (m - 3) m)) (obsSlot g (m - 4) m)) (obsSlot g (m - 5) m)
  rw [hdp.1] at htup
  dsimp only [cond, checkTuple5] at htup
  simp only [Bool.and_eq_true] at htup
  refine ⟨?_, fun cv hsm => ?_⟩
  · unfold obsSlots
    cases hs7 : svalEq (obsSlot g (m - 6) m) .v7
    · rw [s0_equiv_props.2 (obsSlot g (m - 6) m) .v0 _ _ _ _ _ hs7]
      exact htup.1.2
    · rw [s0_equiv_props.2 (obsSlot g (m - 6) m) .v7 _ _ _ _ _ hs7]
      exact htup.2
  · have hcs : checkSmall5 (obsSlot g (m - 5) m) (obsSlot g (m - 4) m) (obsSlot g (m - 3) m)
        (obsSlot g (m - 2) m) (obsSlot g (m - 1) m) cv = true := by {
      cases cv
      · nomatch hsm
      · exact htup.1.1.1.1.1.1
      · exact htup.1.1.1.1.1.2
      · exact htup.1.1.1.1.2
      · exact htup.1.1.1.2
      · exact htup.1.1.2
      · nomatch hsm
    }
    simp only [checkSmall5, Bool.and_eq_true] at hcs
    unfold obsSlots
    cases hsc : svalEq (obsSlot g (m - 6) m) cv
    · have h0c : svalEq .v0 cv = false := Bool.eq_false_iff.mpr fun h0 => by {
        rw [← (hts.2.1 .v0 cv).mp h0] at hsm
        nomatch hsm
      }
      rw [(s0_equiv_props.1 _ .v0 _ _ _ _ _ cv (hsc.trans h0c.symm)).2]
      exact hcs.1
    · have heq0 : obsSlot g (m - 6) m = cv := (hts.2.1 _ _).mp hsc
      have h2 := hcs.2
      rw [← heq0] at h2 ⊢
      rw [hdp.2] at h2
      exact h2
}

lemma obsSlot_step_and_gt6 (g : ℕ → ℕ) (m : ℕ) (hm : 6 ≤ m) :
    (∀ p < m, obsSlot g p (m + 1) = if g p = g m then .v0 else obsSlot g p m) ∧
      obsSlot g m (m + 1) = toSVal (g m) ∧
      ((∀ k, m - 5 ≤ k → k < m → g k ≠ g m) →
        obsSlots g (m + 1) = .mk (obsSlot g (m - 5) m) (obsSlot g (m - 4) m)
          (obsSlot g (m - 3) m) (obsSlot g (m - 2) m) (obsSlot g (m - 1) m) (toSVal (g m))) := by {
  have hstep : ∀ p < m, obsSlot g p (m + 1) = if g p = g m then .v0 else obsSlot g p m := by {
    intro p hp
    unfold obsSlot
    rw [(by { omega } : m + 1 - (p + 1) = (m - (p + 1)) + 1), hasOccIn_extend_one,
      (by { omega } : p + 1 + (m - (p + 1)) = m)]
    by_cases hgm : g p = g m
    · simp [hgm]
    · simp [hgm, Ne.symm hgm]
  }
  have hlast : obsSlot g m (m + 1) = toSVal (g m) := by {
    unfold obsSlot
    rw [Nat.sub_self]
    rfl
  }
  refine ⟨hstep, hlast, fun hno => ?_⟩
  unfold obsSlots
  rw [(by { omega } : m + 1 - 6 = m - 5), (by { omega } : m + 1 - 5 = m - 4),
    (by { omega } : m + 1 - 4 = m - 3), (by { omega } : m + 1 - 3 = m - 2),
    (by { omega } : m + 1 - 2 = m - 1), (by { omega } : m + 1 - 1 = m), hlast,
    hstep (m - 5) (by { omega }), if_neg (hno (m - 5) (by { omega }) (by { omega })),
    hstep (m - 4) (by { omega }), if_neg (hno (m - 4) (by { omega }) (by { omega })),
    hstep (m - 3) (by { omega }), if_neg (hno (m - 3) (by { omega }) (by { omega })),
    hstep (m - 2) (by { omega }), if_neg (hno (m - 2) (by { omega }) (by { omega })),
    hstep (m - 1) (by { omega }), if_neg (hno (m - 1) (by { omega }) (by { omega }))]
}

lemma obsSlots_succ_of_local (g : ℕ → ℕ) (m d : ℕ) (hm : 6 ≤ m) (hd1 : 1 ≤ d) (hd6 : d ≤ 6)
    (hgd : g (m - d) = g m) (hno : ∀ k, m - d < k → k < m → g k ≠ g m) :
    obsSlot g (m - d) m = toSVal (g m) ∧
      obsSlots g (m + 1) = .mk (if d = 5 then .v0 else obsSlot g (m - 5) m)
        (if d = 4 then .v0 else obsSlot g (m - 4) m)
        (if d = 3 then .v0 else obsSlot g (m - 3) m)
        (if d = 2 then .v0 else obsSlot g (m - 2) m)
        (if d = 1 then .v0 else obsSlot g (m - 1) m) (toSVal (g m)) := by {
  have hsl := obsSlot_step_and_gt6 g m hm
  refine ⟨?_, ?_⟩
  · unfold obsSlot
    have hocc : hasOccIn g (g (m - d)) (m - d + 1) (m - (m - d + 1)) = false :=
      Bool.eq_false_iff.mpr fun ht => by {
        rcases (hasOccIn_iff g (g (m - d)) (m - d + 1) (m - (m - d + 1))).mp ht with
          ⟨k, hk1, hk2, hkeq⟩
        exact hno k (by { omega }) (by { omega }) (hkeq.trans hgd)
      }
    rw [hocc, if_neg Bool.false_ne_true, hgd]
  · have hcomp : ∀ j, 1 ≤ j → j ≤ 5 →
        obsSlot g (m - j) (m + 1) = if d = j then .v0 else obsSlot g (m - j) m := by {
      intro j hj1 hj5
      rw [hsl.1 (m - j) (by { omega })]
      by_cases hdj : d = j
      · subst hdj
        rw [if_pos hgd, if_pos rfl]
      · rw [if_neg hdj]
        by_cases hgj : g (m - j) = g m
        · have hj_gt : d < j := by {
            by_contra hle
            exact hno (m - j) (by { omega }) (by { omega }) hgj
          }
          rw [if_pos hgj]
          unfold obsSlot
          rw [if_pos ((hasOccIn_iff g (g (m - j)) (m - j + 1) (m - (m - j + 1))).mpr
            ⟨m - d, by { omega }, by { omega }, hgd.trans hgj.symm⟩)]
        · exact if_neg hgj
    }
    unfold obsSlots
    rw [(by { omega } : m + 1 - 6 = m - 5), (by { omega } : m + 1 - 5 = m - 4),
      (by { omega } : m + 1 - 4 = m - 3), (by { omega } : m + 1 - 3 = m - 2),
      (by { omega } : m + 1 - 2 = m - 1), (by { omega } : m + 1 - 1 = m), hsl.2.1,
      hcomp 5 (by { omega }) (by { omega }), hcomp 4 (by { omega }) (by { omega }),
      hcomp 3 (by { omega }) (by { omega }), hcomp 2 (by { omega }) (by { omega }),
      hcomp 1 (by { omega }) (by { omega })]
}

lemma isVanEckFrom_no_recent_of_esc (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm0 : M_0 ≤ m) (he : g (m + 1) = 0 ∨ 6 < g (m + 1)) :
    ∀ k, m - 6 ≤ k → k < m → g k ≠ g m := fun k _ hk2 => by {
  rcases he with h0 | hgt
  · exact (isVanEckFrom_zero_iff_first_occ g M_0 m h_rec hm0).mp h0 k hk2
  · have hl := isVanEckFrom_pos_link g M_0 m h_rec hm0 (by { omega })
    exact hl.2.2 k (by { omega }) hk2
}

lemma obsSlots_step_esc (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm0 : M_0 ≤ m) (hm6 : 6 ≤ m) (hno2 : g (m + 1) ≠ 2)
    (hesc : toSVal (g m) = .v7) :
    1 + potH6 (obsSlots g m) .v7 ≤
      3 * escCost g m + potH6 (obsSlots g (m + 1)) (toSVal (g (m + 1))) := by {
  have hc7 := (obsSlots_cert_at g m hm6).1
  unfold obsSlots at hc7
  simp only [checkCv7One, checkCv7U, Bool.and_eq_true, Nat.ble_eq] at hc7
  by_cases he : g (m + 1) = 0 ∨ 6 < g (m + 1)
  · have hno := isVanEckFrom_no_recent_of_esc g M_0 m h_rec hm0 he
    unfold escCost
    rw [if_pos he, (obsSlot_step_and_gt6 g m hm6).2.2 (fun k hk1 hk2 => hno k (by { omega }) hk2),
      hesc, (sval_and_toSVal_props.2.2 (g (m + 1))).2.2.2 he]
    exact hc7.1.1.1.1.1
  · have hl := isVanEckFrom_pos_link g M_0 m h_rec hm0 (by { omega })
    have hsu := obsSlots_succ_of_local g m (g (m + 1)) hm6 (by { omega }) (by { omega })
      hl.2.1 hl.2.2
    have hslot7 : svalEq (obsSlot g (m - g (m + 1)) m) .v7 = true := by {
      rw [hsu.1, hesc]
      rfl
    }
    unfold escCost
    rw [if_neg he, Nat.mul_zero, Nat.zero_add, hsu.2, hesc]
    unfold obsSlots
    rcases (by { omega } : g (m + 1) = 6 ∨ g (m + 1) = 5 ∨ g (m + 1) = 4 ∨ g (m + 1) = 3 ∨
        g (m + 1) = 1) with hd | hd | hd | hd | hd
    · simp only [hd, ↓reduceIte, toSVal] at hslot7 ⊢
      simp only [hslot7, cond, Nat.ble_eq] at hc7
      exact hc7.1.1.1.1.2
    · simp only [hd, ↓reduceIte, toSVal] at hslot7 ⊢
      simp only [hslot7, cond, Nat.ble_eq] at hc7
      exact hc7.1.1.1.2
    · simp only [hd, ↓reduceIte, toSVal] at hslot7 ⊢
      simp only [hslot7, cond, Nat.ble_eq] at hc7
      exact hc7.1.1.2
    · simp only [hd, ↓reduceIte, toSVal] at hslot7 ⊢
      simp only [hslot7, cond, Nat.ble_eq] at hc7
      exact hc7.1.2
    · simp only [hd, ↓reduceIte, toSVal] at hslot7 ⊢
      simp only [hslot7, cond, Nat.ble_eq] at hc7
      exact hc7.2
}

lemma obsSlots_stepMatch_local (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm0 : M_0 ≤ m) (hm6 : 6 ≤ m)
    (hno2 : g (m + 1) ≠ 2) (hno11 : ¬ (g m = 1 ∧ g (m + 1) = 1))
    (hsm : isSmallSVal (toSVal (g m)) = true) (hne : ¬ (g (m + 1) = 0 ∨ 6 < g (m + 1))) :
    stepMatch (obsSlots g m) (toSVal (g m)) =
      some (obsSlots g (m + 1), toSVal (g (m + 1))) := by {
  have hfn := obsSlot_fresh_and_ne g m
  have hl := isVanEckFrom_pos_link g M_0 m h_rec hm0 (by { omega })
  have hsu := obsSlots_succ_of_local g m (g (m + 1)) hm6 (by { omega }) (by { omega })
    hl.2.1 hl.2.2
  have hself : svalEq (obsSlot g (m - g (m + 1)) m) (toSVal (g m)) = true :=
    hsu.1 ▸ (sval_and_toSVal_props.2.1 _ _).mpr rfl
  have hpr : ∀ j, g (m + 1) < j → j ≤ 6 →
      svalEq (obsSlot g (m - j) m) (toSVal (g m)) = false := fun j _ _ =>
    hfn.2.1 _ _ (hsu.1 ▸ hfn.1 (m - j) (m - g (m + 1)) (by { omega }) (by { omega })) hsm
  rw [hsu.2]
  unfold obsSlots stepMatch
  rcases (by { omega } : g (m + 1) = 6 ∨ g (m + 1) = 5 ∨ g (m + 1) = 4 ∨ g (m + 1) = 3 ∨
      g (m + 1) = 1) with hd | hd | hd | hd | hd
  · rw [hd] at hself ⊢
    simp only [hself, cond]
    rfl
  · simp only [hpr 6 (by { omega }) (by { omega }), cond]
    rw [hd] at hself ⊢
    simp only [hself]
    rfl
  · simp only [hpr 6 (by { omega }) (by { omega }), hpr 5 (by { omega }) (by { omega }), cond]
    rw [hd] at hself ⊢
    simp only [hself]
    rfl
  · simp only [hpr 6 (by { omega }) (by { omega }), hpr 5 (by { omega }) (by { omega }),
      hpr 4 (by { omega }) (by { omega }), cond]
    rw [hd] at hself ⊢
    simp only [hself]
    rfl
  · have hne1 : svalEq (toSVal (g m)) .v1 = false := Bool.eq_false_iff.mpr fun h1 =>
      hno11 ⟨((sval_and_toSVal_props.2.2 (g m)).2.2.1 hsm).symm.trans
        (congrArg toNatSVal ((sval_and_toSVal_props.2.1 _ .v1).mp h1)), hd⟩
    simp only [hpr 6 (by { omega }) (by { omega }), hpr 5 (by { omega }) (by { omega }),
      hpr 4 (by { omega }) (by { omega }), hpr 3 (by { omega }) (by { omega }),
      hpr 2 (by { omega }) (by { omega }), hne1, cond]
    rw [hd] at hself ⊢
    simp only [hself]
    rfl
}

lemma obsSlots_stepMatch_eq (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm0 : M_0 ≤ m) (hm6 : 6 ≤ m)
    (hno2 : g (m + 1) ≠ 2) (hno11 : ¬ (g m = 1 ∧ g (m + 1) = 1))
    (hsm : isSmallSVal (toSVal (g m)) = true) :
    stepMatch (obsSlots g m) (toSVal (g m)) =
      some (obsSlots g (m + 1), toSVal (g (m + 1))) := by {
  by_cases he : g (m + 1) = 0 ∨ 6 < g (m + 1)
  · have hfn := obsSlot_fresh_and_ne g m
    have hno := isVanEckFrom_no_recent_of_esc g M_0 m h_rec hm0 he
    have hneq : ∀ j ≤ 6, 1 ≤ j → svalEq (obsSlot g (m - j) m) (toSVal (g m)) = false :=
      fun j _ _ => hfn.2.2 (m - j) (by { omega }) (hno (m - j) (by { omega }) (by { omega })) hsm
    rw [(obsSlot_step_and_gt6 g m hm6).2.2 (fun k hk1 hk2 => hno k (by { omega }) hk2),
      (sval_and_toSVal_props.2.2 (g (m + 1))).2.2.2 he]
    unfold obsSlots stepMatch
    simp only [hneq 6 (by { omega }) (by { omega }), hneq 5 (by { omega }) (by { omega }),
      hneq 4 (by { omega }) (by { omega }), hneq 3 (by { omega }) (by { omega }),
      hneq 2 (by { omega }) (by { omega }), hneq 1 (by { omega }) (by { omega }), cond]
  · exact obsSlots_stepMatch_local g M_0 m h_rec hm0 hm6 hno2 hno11 hsm he
}

lemma obsSlots_one_step_potH6 (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm0 : M_0 ≤ m) (hm6 : 6 ≤ m)
    (hno2 : g (m + 1) ≠ 2) (hno11 : ¬ (g m = 1 ∧ g (m + 1) = 1)) :
    1 + potH6 (obsSlots g m) (toSVal (g m)) ≤
      3 * escCost g m + potH6 (obsSlots g (m + 1)) (toSVal (g (m + 1))) := by {
  cases hsm : isSmallSVal (toSVal (g m)) with
  | false =>
    have hesc := (sval_and_toSVal_props.2.2 (g m)).2.1.mp hsm
    rw [hesc]
    exact obsSlots_step_esc g M_0 m h_rec hm0 hm6 hno2 hesc
  | true =>
    have hok := (obsSlots_cert_at g m hm6).2 (toSVal (g m)) hsm
    have hst := obsSlots_stepMatch_eq g M_0 m h_rec hm0 hm6 hno2 hno11 hsm
    have hstep := potH6_step_of_stepMatch _ _ _ _ hsm hok hst
    have heq_cost : cond (svalEq (toSVal (g (m + 1))) .v7) 1 0 = escCost g m := by {
      unfold escCost
      by_cases he : g (m + 1) = 0 ∨ 6 < g (m + 1)
      · rw [if_pos he, (sval_and_toSVal_props.2.2 (g (m + 1))).2.2.2 he]
        rfl
      · rw [if_neg he]
        rcases (by { omega } : g (m + 1) = 1 ∨ g (m + 1) = 3 ∨ g (m + 1) = 4 ∨
            g (m + 1) = 5 ∨ g (m + 1) = 6) with h | h | h | h | h
        · rw [h]
          rfl
        · rw [h]
          rfl
        · rw [h]
          rfl
        · rw [h]
          rfl
        · rw [h]
          rfl
    }
    rw [heq_cost] at hstep
    exact hstep
}

/-!
## Section 4: Flagship `α_esc(6) = 1 / 3` Escape-Jump, Strict `> 6` & `vanEckNthTerm` Theorems
-/

/-- **Core Horizon `H = 6` `1 / 3` Escape-Density Lower Bound (`6 ≤ a`, Additive Slack `27`)**:
along EVERY `2`-free, `(1, 1)`-free `IsVanEckFrom g M_0` window `[a, a + L)` with `6 ≤ a`
(without ANY small-value birth cutoff!), at least `(L - 27) / 3` steps escape `{1..6}`. -/
theorem horizon_H6_escape_third_core (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha0 : M_0 ≤ a) (ha6 : 6 ≤ a)
    (hno2 : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 2)
    (hno11 : ∀ m ∈ Finset.Ico a (a + L), ¬ (g m = 1 ∧ g (m + 1) = 1)) :
    L ≤ 3 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card + 27 ∧
      (L : ℚ) * (1 / 3) - 9 ≤
        (((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card : ℚ) := by {
  let Step : (Slots6 × SVal) → ℕ → (Slots6 × SVal) → Prop := fun s m s' =>
    s = (obsSlots g m, toSVal (g m)) ∧ s' = (obsSlots g (m + 1), toSVal (g (m + 1))) ∧
      M_0 ≤ m ∧ 6 ≤ m ∧ g (m + 1) ≠ 2 ∧ ¬ (g m = 1 ∧ g (m + 1) = 1)
  have hwalk : ∀ t < L, Step (obsSlots g (a + t), toSVal (g (a + t))) (a + t)
      (obsSlots g (a + (t + 1)), toSVal (g (a + (t + 1)))) := by {
    intro t ht
    have hmem : a + t ∈ Finset.Ico a (a + L) := Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
    rw [(by { omega } : a + (t + 1) = a + t + 1)]
    exact ⟨rfl, rfl, by { omega }, by { omega }, hno2 (a + t) hmem, hno11 (a + t) hmem⟩
  }
  have hpot : ∀ s m s', Step s m s' → 1 + potH6 s.1 s.2 ≤ 3 * escCost g m + potH6 s'.1 s'.2 := by {
    rintro _ m _ ⟨rfl, rfl, hm0, hm6, h2, h11⟩
    exact obsSlots_one_step_potH6 g M_0 m h_rec hm0 hm6 h2 h11
  }
  have hbdd : ∀ s : Slots6 × SVal, potH6 s.1 s.2 ≤ 27 := fun s => detRun_mono_and_bdd.2 s.1 s.2
  have hnat := potential_lower_bound_walk Step (fun s => potH6 s.1 s.2) 27 1 3 (escCost g)
    (fun t => (obsSlots g (a + t), toSVal (g (a + t)))) (fun t => a + t) L hbdd hpot hwalk
  have hsum : (∑ t ∈ Finset.range L, escCost g (a + t)) =
      ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card :=
    sum_range_ind_eq_filter_ico a L (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1)) (escCost g)
      (fun _ => rfl)
  rw [Nat.mul_one, hsum] at hnat
  refine ⟨hnat, ?_⟩
  have hq : ((L : ℕ) : ℚ) ≤
      ((3 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card + 27 :
        ℕ) : ℚ) := by { exact_mod_cast hnat }
  push_cast at hq
  linarith
}

/-- **Non-Monotone Escape-Density Jump at `H = 6` (`α_esc(6) = 1 / 3 > 8 / 27 = α_esc(5)`)**:
holds uniformly for ALL `a ≥ M_0` and `L : ℕ` (`L ≤ 3 * #esc + 33`), reversing `H = 2..5` decay. -/
theorem horizon_H6_escape_jump_over_H5 (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha0 : M_0 ≤ a)
    (hno2 : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 2)
    (hno11 : ∀ m ∈ Finset.Ico a (a + L), ¬ (g m = 1 ∧ g (m + 1) = 1)) :
    L ≤ 3 * ((Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1))).card + 33 ∧
      ((8 : ℚ) / 27 < 1 / 3) := by {
  refine ⟨?_, by { norm_num }⟩
  by_cases hL : L ≤ 6
  · omega
  · have hsub : Finset.Ico (a + 6) (a + 6 + (L - 6)) ⊆ Finset.Ico a (a + L) := by {
      intro m hm
      have hi := Finset.mem_Ico.mp hm
      exact Finset.mem_Ico.mpr ⟨by { omega }, by { omega }⟩
    }
    have hcore := (horizon_H6_escape_third_core g M_0 (a + 6) (L - 6) h_rec
      (by { omega }) (by { omega }) (fun m hm => hno2 m (hsub hm))
      (fun m hm => hno11 m (hsub hm))).1
    have hle := Finset.card_le_card
      (Finset.filter_subset_filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1)) hsub)
    omega
}

/-- **Strict `> 6` Escape-Density Bound (`L ≤ 3 * #{6 < g(m + 1)} + 33`) on Zero-Free Windows**:
whenever `[a + 1, a + L]` is zero-free, every escape is strictly `> 6`, yielding `1 / 3` density. -/
theorem zero_free_window_strict_gt6_third_bound (g : ℕ → ℕ) (M_0 a L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (ha0 : M_0 ≤ a)
    (hno2 : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 2)
    (hno11 : ∀ m ∈ Finset.Ico a (a + L), ¬ (g m = 1 ∧ g (m + 1) = 1))
    (hzf : ∀ m ∈ Finset.Ico a (a + L), g (m + 1) ≠ 0) :
    L ≤ 3 * ((Finset.Ico a (a + L)).filter (fun m => 6 < g (m + 1))).card + 33 ∧
      (6 ≤ a → L ≤ 3 * ((Finset.Ico a (a + L)).filter (fun m => 6 < g (m + 1))).card + 27) := by {
  have hfeq : (Finset.Ico a (a + L)).filter (fun m => g (m + 1) = 0 ∨ 6 < g (m + 1)) =
      (Finset.Ico a (a + L)).filter (fun m => 6 < g (m + 1)) := by {
    refine Finset.filter_congr fun m hm => ?_
    exact ⟨fun h => h.resolve_left (hzf m hm), Or.inr⟩
  }
  refine ⟨?_, fun ha6 => ?_⟩
  · have hj := (horizon_H6_escape_jump_over_H5 g M_0 a L h_rec ha0 hno2 hno11).1
    rw [hfeq] at hj
    exact hj
  · have hc := (horizon_H6_escape_third_core g M_0 a L h_rec ha0 ha6 hno2 hno11).1
    rw [hfeq] at hc
    exact hc
}

/-- **Unconditional `vanEckNthTerm` Specialization & `InfiniteTwos` Escape-Deficit Bridge**:
every `2`-free window `[a + 1, a + L]` of `vanEckNthTerm` (for ANY `a : ℕ`, with no `66 ≤ a` cut)
satisfies `L ≤ 3 * #esc + 33` (and `L ≤ 3 * #{> 6} + 33` if zero-free), else `2`s recur. -/
theorem vanEck_H6_escape_jump_and_infiniteTwos :
    (∀ a L : ℕ, (∀ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ≠ 2) →
      L ≤ 3 * ((Finset.Ico a (a + L)).filter
        (fun m => vanEckNthTerm (m + 1) = 0 ∨ 6 < vanEckNthTerm (m + 1))).card + 33 ∧
      ((∀ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ≠ 0) →
        L ≤ 3 * ((Finset.Ico a (a + L)).filter
          (fun m => 6 < vanEckNthTerm (m + 1))).card + 33)) ∧
    ((∀ N : ℕ, ∃ a ≥ N, ∃ L : ℕ,
        3 * ((Finset.Ico a (a + L)).filter
          (fun m => vanEckNthTerm (m + 1) = 0 ∨ 6 < vanEckNthTerm (m + 1))).card + 33 < L) →
      ∀ N : ℕ, ∃ m > N, vanEckNthTerm m = 2) := by {
  have hve : ∀ a L : ℕ, (∀ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ≠ 2) →
      L ≤ 3 * ((Finset.Ico a (a + L)).filter
        (fun m => vanEckNthTerm (m + 1) = 0 ∨ 6 < vanEckNthTerm (m + 1))).card + 33 ∧
      ((∀ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ≠ 0) →
        L ≤ 3 * ((Finset.Ico a (a + L)).filter
          (fun m => 6 < vanEckNthTerm (m + 1))).card + 33) := by {
    intro a L hno2
    have h11 : ∀ m ∈ Finset.Ico a (a + L), ¬ (vanEckNthTerm m = 1 ∧ vanEckNthTerm (m + 1) = 1) :=
      fun m _ => vanEck_no_consecutive_ones m
    exact ⟨(horizon_H6_escape_jump_over_H5 vanEckNthTerm 0 a L (vanEckNthTerm_isVanEckFrom 0)
      (Nat.zero_le a) hno2 h11).1, fun hzf => (zero_free_window_strict_gt6_third_bound
      vanEckNthTerm 0 a L (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le a) hno2 h11 hzf).1⟩
  }
  refine ⟨hve, fun hdef N => ?_⟩
  rcases hdef N with ⟨a, haN, L, hlt⟩
  by_contra hno
  have h2 : ∀ m ∈ Finset.Ico a (a + L), vanEckNthTerm (m + 1) ≠ 2 := fun m hm h2eq =>
    hno ⟨m + 1, by {
      have ha_le := (Finset.mem_Ico.mp hm).1
      omega
    }, h2eq⟩
  have hle := (hve a L h2).1
  omega
}

end R09Sub04
