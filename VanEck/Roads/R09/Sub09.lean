/-
Copyright (c) 2026 Austin Anderson
SPDX-License-Identifier: MIT

Sub-Road 09.09 — Clamped-Age Automata & Karp Potentials for `{1, 2}`-Free and `{2, 3}`-Free
Shifts (`H = 4`, Birth-Surplus `B = 8`).
-/
import Roads.Road09_SymbolicAutomataAndEntropy

namespace R09Sub09

open Road09

def initStatesShift (H vBad : ℕ) : List SymState :=
  (initStates H).filter (fun s => !(s.2.1 && decide (s.2.2 = vBad)))

def liftLblB8 (lbl : StepLbl) : StepLbl := if lbl.1 = 1 then (1, 4) else lbl

def observeLblB8 (g : ℕ → ℕ) (H m : ℕ) : StepLbl := liftLblB8 (observeLbl g H m)

def stepOutShiftB8 (H vBad : ℕ) (st : SymState) : List (SymState × StepLbl) :=
  ((stepOutNorm H st).filter (fun p => decide (p.2 ≠ (0, vBad)))).map
    (fun p => (p.1, liftLblB8 p.2))

def coreInitStates (H vBad : ℕ) : ℕ → List SymState
  | 0 => initStatesShift H vBad
  | k + 1 => (coreInitStates H vBad k).flatMap (fun s => (stepOutShiftB8 H vBad s).map Prod.fst)

def verifyShiftSub (H vBad d : ℕ) (sp : CertSpec) (root : MTree) : MTree → Bool
  | .empty => true
  | .leaf s dsts p => potsBounded sp p && zipVerifyOuts d sp root p (stepOutShiftB8 H vBad s) dsts
  | .br l r => verifyShiftSub H vBad d sp root l && verifyShiftSub H vBad d sp root r

def verifyShiftCert (H vBad d : ℕ) (sp : CertSpec) (root : MTree) (initIds : List ℕ) : Bool :=
  zipVerifyInits d sp root (coreInitStates H vBad H) initIds &&
    verifyShiftSub H vBad d sp root root

inductive QPack where
  | e : QPack
  | q : ℕ → ℕ → ℕ → ℕ → QPack
  | b : QPack → QPack → QPack

def decSlots : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 8 - 1) :: decSlots fuel (n / 8)

def unpackBytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 256 - 1) :: unpackBytes fuel (n / 256)

def unpackInitWords (ws : List ℕ) : List ℕ := ws.flatMap (unpackBytes 8)

def wordLeaf (w : ℕ) : MTree :=
  if w = 0 then .empty
  else
    let c := w % 65536
    let pw := (w / 65536) % 17592186044416
    .leaf (decSlots 4 (c / 16), decide (c % 2 = 1), (c / 2) % 8)
      (unpackBytes 6 (w / 1152921504606846976))
      ⟨pw % 64, (pw / 64) % 32, (pw / 2048) % 128, (pw / 262144) % 1024,
        (pw / 268435456) % 16, (pw / 4294967296) % 32, (pw / 137438953472) % 16,
        (pw / 2199023255552) % 8⟩

def toMTree : QPack → MTree
  | .e => .empty
  | .q w0 w1 w2 w3 => .br (.br (wordLeaf w0) (wordLeaf w2)) (.br (wordLeaf w1) (wordLeaf w3))
  | .b l r => .br (toMTree l) (toMTree r)

def qpack12L : QPack :=
  (.b (.b (.b (.b (.b (.q 0x33408804830c2faa1 0x348100551750ad0fb91 0x50408827dfa1d5f12 0x0) (.q
  0xf0e807f00000e4a9d2bb90 0x883064bb3b919 0x0 0x0)) (.b (.q 0x51208821992e8bf19 0x883064bb3d797
  0x1b2044130e205bf92 0x0) (.q 0x883064bb3ff98 0x2720770906180fd11 0x0 0x0))) (.b (.b (.q
  0x2d2c00220e0a1cefe99 0x40208821992e8de97 0x72204409c7903eb92 0x0) (.q 0x8b208821992e8bf94
  0x16151300220e4a94cf910 0x0 0x0)) (.b (.q 0x403787700000dc99c8d790 0x220882c222e8d512 0x0 0x0)
  (.q 0x64204404c38cacb94 0x3a3900440e0a1ce5e99 0x0 0x0)))) (.b (.b (.b (.q 0x37208821992e85e97
  0x883064bb3bf97 0x5a590044098710eab99 0x0) (.q 0x883064bb3fb98 0x1020770906184f911 0x0 0x0)) (.b
  (.q 0x883064bb3ff18 0x1720882c222e8bfe9 0x0 0x0) (.q 0x883064bb3bf17 0x3231302e00110585046fd10
  0x0 0x0))) (.b (.b (.q 0x49408812cda1df719 0x5b208821992e8ab94 0xd60880e8b152bb92 0x0) (.q
  0x2625248f4100000dc99c8df90 0x883064bb3dd19 0x0 0x0)) (.b (.q 0x883064bb3f798 0x700221750ad0f519
  0x0 0x0) (.q 0x70204404c38c4eb94 0x2f204409c7903fe92 0x0 0x0))))) (.b (.b (.b (.b (.q
  0x883064bb3fa98 0x88205500000805f94 0x2a290022138f18fff17 0x0) (.q 0x883064bb3fb99
  0xf0e0c00220e4a952b910 0x0 0x0)) (.b (.q 0x54408827dfa1dff21 0x620882c222e8f7e9
  0x2a29910022138f18bff97 0x0) (.q 0x4f206608c598d5f19 0x2f204409c7903fd12 0x0 0x0))) (.b (.b (.q
  0x3231304600000504086fe90 0x2b20882c222e8fee9 0x883064bb3f797 0x0) (.q 0x883064bb3df99
  0x1b2044130e205bd12 0x0 0x0)) (.b (.q 0x77b00221750ad0f799 0x883064bb3f517 0x0 0x0) (.q
  0x883064bb3eb91 0x2320882c222e8de92 0x0 0x0)))) (.b (.b (.b (.q 0x2625244100000e0a1cade90
  0x3820882c222e85ee9 0x6620882c222e8cb92 0x0) (.q 0x4e4d86005517d1a4b5f97 0x14406604830c2f912 0x0
  0x0)) (.b (.q 0x883064bb3d799 0x2b20882c222e8ffe9 0x0 0x0) (.q 0x883064bb3ab97
  0x3400551750ad0fa91 0x0 0x0))) (.b (.b (.q 0xb0a4a000005040ccf710 0x636200441791258cb97
  0x14406604830c2fb92 0x0) (.q 0x2d2c9200220e0a1ceff99 0x2625242200220040808dd10 0x0 0x0)) (.b (.q
  0x883064bb3bb99 0x883064bb3f518 0x0 0x0) (.q 0x75747371002204c38c6eb90 0x4800551750ad0f711 0x0
  0x0))))))

def qpack12R : QPack :=
  (.b (.b (.b (.b (.b (.q 0x883064bb3fa99 0x3a398700440e0a1ce5f99 0x53408827dfa1dbf12 0x0) (.q
  0x33408804830c2fba1 0xd60880e8b152b912 0x0 0x0)) (.b (.q 0x1e1d1c5200000a4888fbf10
  0x487a00550e8b149f791 0x2320882c222e8df92 0x0) (.q 0x323130944600000504086ff90
  0x2d2c00220e0a1cefd19 0x0 0x0))) (.b (.b (.q 0x883064bb3fe98 0x444300550946986fe91
  0x220882c222e8d792 0x0) (.q 0x1e1d1c8c5200000a48889bf90 0x1918002217102cebd19 0x0 0x0)) (.b (.q
  0x79206609c7903f7a1 0x4030100220040808d510 0x0 0x0) (.q 0x69686765002204c38c8cb90
  0x3c206605448435e92 0x0 0x0)))) (.b (.b (.b (.q 0x883064bb3de99 0x44439000550946946ff91
  0x5d2044130e205ab92 0x0) (.q 0x16158436000005040ccfb90 0x883064bb3f919 0x0 0x0)) (.b (.q
  0x3231304600000504086ff10 0x21208d00221791258df97 0x0 0x0) (.q 0x444300550946986ff11
  0x35208821992e8fa97 0x0 0x0))) (.b (.b (.q 0x883064bb3f718 0x605f5e5c00330e8b149ab90
  0x12820022138f195fb97 0x0) (.q 0x42206609c7903ffa1 0x2320882c222e8dd12 0x0 0x0)) (.b (.q
  0xb0a7d4a000005040c9f790 0x9204409c7903f512 0x0 0x0) (.q 0x883064bb3eb98 0x883064bb3f717 0x0
  0x0))))) (.b (.b (.b (.b (.q 0x161536000005040ccfa90 0x3f3e3d893b00330e0a1c95f90
  0x57408827dfa1dff12 0x0) (.q 0x83204404c38c4fb94 0x120022138f195f917 0x0 0x0)) (.b (.q
  0x56204408c598dff19 0x3820882c222e85fe9 0x2f204409c7903ff92 0x0) (.q 0x3f3e3d3b00330e0a1ca5f10
  0x883064bb3fd18 0x0 0x0))) (.b (.b (.q 0x47408827dfa1df721 0x5820882c222e8abe9 0x9204409c7903f792
  0x0) (.q 0x8e204404c38cadf94 0x1e1d1c1a00110585049bd10 0x0 0x0)) (.b (.q 0x7c408812cda1df794
  0x5408812cda1df511 0x0 0x0) (.q 0x6f6e0044098710eeb99 0x45208821992e8fe97 0x0 0x0)))) (.b (.b (.b
  (.q 0x42206609c7903fea1 0x3f3e3d3b00330e0a1ca5e90 0x6c6b00330ecb94beb97 0x0) (.q
  0x19188a002217102cebf99 0x883064bb3f918 0x0 0x0)) (.b (.q 0x76408812cda1dd794 0x883064bb3d519 0x0
  0x0) (.q 0x883064bb3cb99 0x14406604830c2fa92 0x0 0x0))) (.b (.b (.q 0x4e4d005517d1a4f5f17
  0x6d20882c222e8ebe9 0x3c206605448435f92 0x0) (.q 0x93204404c38c0ff94 0x2a290022138f18ffd17 0x0
  0x0)) (.b (.q 0x7e208821992e8bb94 0xb0a0800110585049f510 0x0 0x0) (.q 0x883064bb3bb97
  0x4b408827dfa1df712 0x0 0x0))))))

def qpack12 : QPack := .b qpack12L qpack12R

def packedInits12 : List ℕ :=
  [0x807060504030201, 0x100f0e0d0c0b0a09, 0x1817161514131211, 0x201f1e1d1c1b1a19,
  0x2827262524232221, 0x302f2e2d2c2b2a29, 0x1514363534333231, 0x3d3c3b3a39383716,
  0x2625242341403f3e, 0x462d2c2b45444342, 0x4a4948473231302f, 0x3b4f4e4d4c0b0a4b,
  0x1c5352513f3e3d50, 0x2a29554443541e1d, 0x5958323130574656, 0x61605f5e5d5c5b5a,
  0x6968676665646362, 0x71706f6e6d6c6b6a, 0x7802777675747372, 0x77b06487a790403,
  0x7f7e0b0a7d094a7c, 0x113481330f0e800d, 0x1615841436831282, 0x3a3987384e4d8685,
  0x173f3e3d893c3b88, 0x1c8c1b528b19188a, 0x418e21208d1f1e1d, 0x4390422625248f23,
  0x2c922b2a29912844, 0x323130942f46932d]

def spec12Core : CertSpec :=
  ⟨11, 17, 51, 3, 7, 14, 77, 18, 73, 113, 6, 193, 2, 7, 8, 2, 7, 8, 0, 1, 0, 3⟩

def qpack23 : QPack :=
  (.b (.b (.b (.b (.b (.b (.q 0x1915c6c3e77c593 0x5c4f1475023637ce9 0x0 0x0) (.q
  0x1e1d6908333a81395ff99 0x1915c6c3e77ef94 0x0 0x0)) (.b (.q 0x1915c6c3e77ff19 0x1f20600600248fd18
  0x0 0x0) (.q 0xd3915bdc3cedc7b3 0x0 0x0 0x0))) (.b (.b (.q 0x332cb5318120bfda1
  0x13121004210000007f910 0x0 0x0) (.q 0x4420601b00494cb99 0x163915bdc3ceddf92 0x0 0x0)) (.b (.q
  0x13125b2804012340b47fb90 0x3d3915bdc3ced7892 0x0 0x0) (.q 0x302f2e2c04723840c165d90 0x0 0x0
  0x0)))) (.b (.b (.b (.q 0x13122804012340c0ff990 0x1915c6c3e77f911 0x0 0x0) (.q 0x1915c6c3e775f19
  0x4f2c65318120beb92 0x0 0x0)) (.b (.q 0x253915bdc3cedfba1 0x2b2a08843a813955d99 0x0 0x0) (.q
  0x302f2e652c04723840bd25f90 0x0 0x0 0x0))) (.b (.b (.q 0x1915c6c3e777899 0x1b0e3363c1d9ee513 0x0
  0x0) (.q 0x4c4b08645581515eb99 0x0 0x0 0x0)) (.b (.q 0x1915c6c3e77df94 0x1915c6c3e77cf94 0x0 0x0)
  (.q 0x1915c6c3e77ef19 0x0 0x0 0x0))))) (.b (.b (.b (.b (.q 0x1915c6c3e77f999 0x1c4492120030affe9
  0x0 0x0) (.q 0x1f20600600248ff98 0xc0b583a06012940a90ef90 0x0 0x0)) (.b (.q
  0x2423223704012340bcfff10 0x2608a455815ddf991 0x0 0x0) (.q 0x2b2a6408843a813955f99 0x0 0x0 0x0)))
  (.b (.b (.q 0x3642920c000c9fd98 0x163915bdc3ceddd12 0x0 0x0) (.q 0x4948474504521d409cecb90 0x0
  0x0 0x0)) (.b (.q 0x6362615f0a0146813d77c90 0x4368c40900180ff12 0x0 0x0) (.q 0x1c4492120030afde9
  0x0 0x0 0x0)))) (.b (.b (.b (.q 0x1918173204011d409cedd90 0x113915bdc3cedf912 0x0 0x0) (.q
  0x4173156c021d9e733 0x602c65318120b7c92 0x0 0x0)) (.b (.q 0x1915c6c3e77fb94 0x163915bdc3ceddd92
  0x0 0x0) (.q 0x35346808a45581552ff91 0x0 0x0 0x0))) (.b (.b (.q 0x1b0e3363c1d9ee713
  0x1e1d08333a81395fd19 0x0 0x0) (.q 0x4d20601b00414eb98 0x0 0x0 0x0)) (.b (.q
  0x1b670e334ec1bd2e793 0x395608a45581552ef91 0x0 0x0) (.q 0xc0b3a06012940a90ef10 0x0 0x0 0x0))))))
  (.b (.b (.b (.b (.b (.q 0x253915bdc3cedf9a1 0x294492120030a5fe9 0x0 0x0) (.q 0x1915c6c3e77ff94
  0x82b127e024edef98 0x0 0x0)) (.b (.q 0x1f20600600248ff18 0x242322200412234088ffd10 0x0 0x0) (.q
  0x265a08a42640b47fb91 0x0 0x0 0x0))) (.b (.b (.q 0x1e1d08333a81395fd99 0x1420601b00494dd19 0x0
  0x0) (.q 0x1915c6c3e77cb94 0x212c65318120bff92 0x0 0x0)) (.b (.q 0x5e5d0c335dc1bdd7c99
  0x4068c409001805f12 0x0 0x0) (.q 0x353408a45581599fd91 0x0 0x0 0x0)))) (.b (.b (.b (.q
  0x314b127502363dd99 0x1915c6c3e77f919 0x0 0x0) (.q 0x302f2e2c04723840c165f10 0x113915bdc3cedfb92
  0x0 0x0)) (.b (.q 0x1915c6c3e77fb99 0x2d2c954c8138b5d92 0x0 0x0) (.q 0x1a306554c1a53e7b3 0x0 0x0
  0x0))) (.b (.b (.q 0x3f3e3c0a0146814577890 0x1915c6c3e77fd11 0x0 0x0) (.q 0x1915c6c3e77eb94 0x0
  0x0 0x0)) (.b (.q 0x191817663204011d409cedf90 0x504545308014081216cf90 0x0 0x0) (.q
  0x82b127e024edef18 0x0 0x0 0x0))))) (.b (.b (.b (.b (.q 0x278512234084ff998 0xe0e3363c1e1ec513
  0x0 0x0) (.q 0x2423226a3704012340bcfff90 0x463915bdc3cedcb92 0x0 0x0)) (.b (.q
  0xe590e3363c1e1ec793 0x113915bdc3cedf992 0x0 0x0) (.q 0x1915c6c3e775f94 0x0 0x0 0x0))) (.b (.b
  (.q 0x2423223704012340bcffd90 0x1918171504323840b4edd10 0x0 0x0) (.q 0x1915c6c3e77eb91 0x0 0x0
  0x0)) (.b (.q 0x1420601b00494df99 0x12b127e024edcf99 0x0 0x0) (.q 0x3908a455815ddef11 0x0 0x0
  0x0)))) (.b (.b (.b (.q 0x1915c6c3e77e593 0xf20601b00414f918 0x0 0x0) (.q 0x353408a45581599ff11
  0x2d2c954c8138b5f92 0x0 0x0)) (.b (.q 0xf20601b00414fb98 0x212c65318120bfd92 0x0 0x0) (.q
  0x294492120030a5de9 0x0 0x0 0x0))) (.b (.b (.q 0x4268c40900180ff21 0x212c65318120bfd12 0x0 0x0)
  (.q 0x5251504e04422340a4feb90 0x0 0x0 0x0)) (.b (.q 0x332cb5318120bffa1 0x75708333a81395ef99 0x0
  0x0) (.q 0x4a4492120030aebe9 0x0 0x0 0x0)))))))

def packedInits23 : List ℕ :=
  [0x807060504030201, 0x100f0e0d0c0b0a09, 0x1817161514131211, 0x201f1e1d1c1b1a19,
  0x2827262524232221, 0x2d2c2b2a29131211, 0x1817163231302f2e, 0x361e1d1c35343319,
  0x839382423222137, 0x3f3e3d3c0c0b3b3a, 0x421b41302f2e402c, 0x24232243371f3534,
  0x4b4a494847464544, 0x15251504f4e4d4c, 0x3956550504540353, 0xb580a3a08075706, 0xf265a250e590d0c,
  0x5e5d5c13125b1128, 0x2a6429636261605f, 0x14302f2e652d2c2b, 0x671a191817661632,
  0x1d691c353468331b, 0x2423226a21371f1e]

def spec23Core : CertSpec :=
  ⟨10, 17, 55, 6, 13, 25, 4, 1, 7, 308, 17, 795, 2, 5, 5, 3, 13, 17, 2, 9, 12, 4⟩

/-- Kernel verification of the 148-state `H = 4` core `MTree` (`70` bisimulation classes)
for `{1, 2}`-free shifts. -/
theorem cert_12_H4_ok :
    verifyShiftCert 4 1 8 spec12Core (toMTree qpack12) (unpackInitWords packedInits12) =
      true := by {
  decide +kernel
}

/-- Kernel verification of the 106-state `H = 4` core `MTree` (`55` bisimulation classes)
for `{2, 3}`-free shifts. -/
theorem cert_23_H4_ok :
    verifyShiftCert 4 3 8 spec23Core (toMTree qpack23) (unpackInitWords packedInits23) =
      true := by {
  decide +kernel
}

lemma observeNorm_mem_stepOutShiftB8 (g : ℕ → ℕ) (M_0 H vBad A t : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2_1 : g (A + t + 1) ≠ 2) (hno2_2 : g (A + t + 2) ≠ 2) (hno_bad : g (A + t + 1) ≠ vBad)
    (hno11_t : ¬ (g (A + t) = 1 ∧ g (A + t + 1) = 1))
    (h_post_t : g (A + t) ≤ H → g (A + t + 1) ≠ 0) :
    (observeNorm g H A (t + 1), observeLblB8 g H (A + t)) ∈
      stepOutShiftB8 H vBad (observeNorm g H A t) := by {
  refine List.mem_map.mpr ⟨(observeNorm g H A (t + 1), observeLbl g H (A + t)),
    List.mem_filter.mpr ⟨observeNorm_mem_stepOutNorm g M_0 H A t h_rec hA
      hno2_1 hno2_2 hno11_t h_post_t, decide_eq_true (fun hl => hno_bad ?_)⟩, rfl⟩
  unfold observeLbl at hl
  by_cases hz : g (A + t + 1) = 0
  · simp [hz] at hl
  · by_cases hle : g (A + t + 1) ≤ H
    · simpa [hz, hle] using hl
    · simp [hz, hle] at hl
}

lemma observeNorm_mem_coreInitStates (g : ℕ → ℕ) (M_0 H vBad A k : ℕ)
    (hH : 1 ≤ H) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno2 : ∀ j, A ≤ j → j ≤ A + k + 1 → g j ≠ 2)
    (hno_bad : ∀ j, A ≤ j → j ≤ A + k → g j ≠ vBad)
    (hno11 : ∀ j, A ≤ j → j < A + k → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < k, g (A + t) ≤ H → g (A + t + 1) ≠ 0) :
    observeNorm g H A k ∈ coreInitStates H vBad k := by {
  induction k with
  | zero =>
    refine List.mem_filter.mpr ⟨observeNorm_zero_mem_initStates g H A hH
      (hno2 A le_rfl (by { omega })), ?_⟩
    unfold observeNorm observeRaw
    simp only [Nat.add_zero, Nat.zero_min, Nat.sub_zero, buildSlots, findLastWinIdx]
    have hne : g A ≠ vBad := hno_bad A le_rfl (by { omega })
    by_cases hle : g A ≤ H
    · simp [normS0, hle, hne]
    · simp [normS0, hle]
  | succ n ih =>
    have hprev := ih (fun j h1 h2 => hno2 j h1 (by { omega }))
      (fun j h1 h2 => hno_bad j h1 (by { omega }))
      (fun j h1 h2 => hno11 j h1 (by { omega })) (fun t ht => hpost t (by { omega }))
    have hstep := observeNorm_mem_stepOutShiftB8 g M_0 H vBad A n h_rec hA
      (hno2 (A + n + 1) (by { omega }) (by { omega }))
      (hno2 (A + n + 2) (by { omega }) (by { omega }))
      (hno_bad (A + n + 1) (by { omega }) (by { omega }))
      (hno11 (A + n) (by { omega }) (by { omega })) (hpost n (by { omega }))
    exact List.mem_flatMap.mpr ⟨_, hprev, List.mem_map.mpr ⟨_, hstep, rfl⟩⟩
}

lemma verifyShiftSub_lookup (H vBad d : ℕ) (sp : CertSpec) (root : MTree) :
    ∀ (m : ℕ) (sub : MTree) (k : ℕ) (s : SymState) (p : Pots8),
      verifyShiftSub H vBad d sp root sub = true → mGet m sub k = some (s, p) →
      ∃ dsts, zipVerifyOuts d sp root p (stepOutShiftB8 H vBad s) dsts = true := by {
  intro m
  induction m with
  | zero =>
    intro sub k s p hv hg
    cases sub with
    | empty => simp [mGet] at hg
    | br _ _ => simp [mGet] at hg
    | leaf sl dsts pl =>
      simp only [mGet, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      simp only [verifyShiftSub, Bool.and_eq_true] at hv
      exact ⟨dsts, hv.2⟩
  | succ n ih =>
    intro sub k s p hv hg
    cases sub with
    | empty => simp [mGet] at hg
    | leaf _ _ _ => simp [mGet] at hg
    | br l r =>
      simp only [verifyShiftSub, Bool.and_eq_true] at hv
      simp only [mGet] at hg
      split_ifs at hg
      · exact ih l (k / 2) s p hv.1 hg
      · exact ih r (k / 2) s p hv.2 hg
}

lemma extend_b8_walk (d A m : ℕ) (g : ℕ → ℕ) (sp : CertSpec) (root : MTree)
    (ids : ℕ → ℕ) (pm pn : Pots8) (idn : ℕ)
    (hgm : mGet d root (ids m) = some (observeNorm g 4 A (4 + m), pm))
    (hbm : potsBounded sp pm = true) (hb0 : potsBounded sp (potAt d root (ids 0)) = true)
    (hwalk : ∀ u < m, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (A + 4 + u)) (ids (u + 1)))
    (hgn : mGet d root idn = some (observeNorm g 4 A (4 + (m + 1)), pn))
    (hbn : potsBounded sp pn = true)
    (hed : all8EdgeOk sp pm (observeLblB8 g 4 (A + 4 + m)) pn = true) :
    ∃ ids' : ℕ → ℕ,
      (∃ pL, mGet d root (ids' (m + 1)) = some (observeNorm g 4 A (4 + (m + 1)), pL) ∧
        potsBounded sp pL = true) ∧
      potsBounded sp (potAt d root (ids' 0)) = true ∧
      ∀ u < m + 1,
        ValidIdStep d sp root (ids' u) (observeLblB8 g 4 (A + 4 + u)) (ids' (u + 1)) := by {
  let ids' : ℕ → ℕ := fun u => if u ≤ m then ids u else idn
  have hend : ¬ (m + 1 ≤ m) := by { omega }
  refine ⟨ids', ⟨pn, ?_, hbn⟩, ?_, fun u hu => ?_⟩
  · dsimp only [ids']
    rw [if_neg hend]
    exact hgn
  · dsimp only [ids']
    rw [if_pos (Nat.zero_le m)]
    exact hb0
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | rfl
    · dsimp only [ids']
      have hlt1 : u + 1 ≤ m := hlt
      rw [if_pos (Nat.le_of_lt hlt), if_pos hlt1]
      exact hwalk u hlt
    · dsimp only [ids']
      rw [if_pos le_rfl, if_neg hend]
      unfold ValidIdStep potAt
      rw [hgm, hgn]
      exact ⟨hbm, hbn, hed⟩
}

lemma exists_shift_core_walk (g : ℕ → ℕ) (M_0 vBad d A K : ℕ) (sp : CertSpec) (root : MTree)
    (initIds : List ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hcert : verifyShiftCert 4 vBad d sp root initIds = true)
    (hno2 : ∀ j, A ≤ j → j ≤ A + 4 + K + 1 → g j ≠ 2)
    (hno_bad : ∀ j, A ≤ j → j ≤ A + 4 + K → g j ≠ vBad)
    (hno11 : ∀ j, A ≤ j → j < A + 4 + K → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost : ∀ t < 4 + K, g (A + t) ≤ 4 → g (A + t + 1) ≠ 0) :
    ∃ ids : ℕ → ℕ, potsBounded sp (potAt d root (ids 0)) = true ∧
      ∀ u < K, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (A + 4 + u)) (ids (u + 1)) := by {
  have hm4 := observeNorm_mem_coreInitStates g M_0 4 vBad A 4 (by { omega }) h_rec hA
    (fun j h1 h2 => hno2 j h1 (by { omega })) (fun j h1 h2 => hno_bad j h1 (by { omega }))
    (fun j h1 h2 => hno11 j h1 (by { omega })) (fun t ht => hpost t (by { omega }))
  simp only [verifyShiftCert, Bool.and_eq_true] at hcert
  suffices h_ind : ∀ n ≤ K, ∃ ids : ℕ → ℕ,
      (∃ pn, mGet d root (ids n) = some (observeNorm g 4 A (4 + n), pn) ∧
        potsBounded sp pn = true) ∧
      potsBounded sp (potAt d root (ids 0)) = true ∧
      ∀ u < n, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (A + 4 + u)) (ids (u + 1)) by {
    rcases h_ind K le_rfl with ⟨ids, _, hb0, hw⟩
    exact ⟨ids, hb0, hw⟩
  }
  intro n hnK
  induction n with
  | zero =>
    rcases zipVerifyInits_mem d sp root _ initIds _ hcert.1 hm4 with ⟨id0, p0, hg0, hb0⟩
    refine ⟨fun _ => id0, ⟨p0, hg0, hb0⟩, ?_, fun _ hu => by { omega }⟩
    unfold potAt
    rw [hg0]
    exact hb0
  | succ m ih =>
    rcases ih (by { omega }) with ⟨ids, ⟨pm, hgm, hbm⟩, hb0, hwalk⟩
    have hstep := observeNorm_mem_stepOutShiftB8 g M_0 4 vBad A (4 + m) h_rec hA
      (hno2 (A + (4 + m) + 1) (by { omega }) (by { omega }))
      (hno2 (A + (4 + m) + 2) (by { omega }) (by { omega }))
      (hno_bad (A + (4 + m) + 1) (by { omega }) (by { omega }))
      (hno11 (A + (4 + m)) (by { omega }) (by { omega })) (hpost (4 + m) (by { omega }))
    have ha1 : A + (4 + m) = A + 4 + m := by { omega }
    have ha2 : 4 + (m + 1) = 4 + m + 1 := by { omega }
    rw [ha1, ← ha2] at hstep
    rcases verifyShiftSub_lookup 4 vBad d sp root d root (ids m) _ pm hcert.2 hgm with ⟨dsts, hz⟩
    rcases zipVerifyOuts_mem d sp root pm _ dsts _ _ hz hstep with ⟨idn, pn, hgn, hbn, hed⟩
    exact extend_b8_walk d A m g sp root ids pm pn idn hgm hbm hb0 hwalk hgn hbn hed
}

/-- Birth-surplus telescoping bridge: beyond `≤ 8` births, every zero step after position `0` was
preceded by a birth `g m ≥ 9`, crediting `+4` (`g`) and `+16` (`g^2`) on `(1, 4)` labels. -/
lemma sum_surplus_credit_le (g : ℕ → ℕ) (S K bonus : ℕ) (fc : StepLbl → ℕ) (fb : ℕ → ℕ)
    (hpost8 : ∀ u < K, g (S + u) ≤ 8 → g (S + u + 1) ≠ 0) (hz_eq : fc (1, 4) = bonus)
    (hnz_le : ∀ m, g (m + 1) ≠ 0 → fc (observeLblB8 g 4 m) ≤ fb m)
    (h9_le : ∀ m, 9 ≤ g (m + 1) → fc (observeLblB8 g 4 m) + bonus ≤ fb m) :
    ∑ u ∈ Finset.range K, fc (observeLblB8 g 4 (S + u)) ≤
      (∑ m ∈ Finset.Ico S (S + K), fb m) + bonus := by {
  suffices h_ind : ∀ k ≤ K,
      ∑ u ∈ Finset.range k, fc (observeLblB8 g 4 (S + u)) +
          (if 0 < k ∧ 9 ≤ g (S + k) then bonus else 0) ≤
        (∑ u ∈ Finset.range k, fb (S + u)) + bonus by {
    have hK := h_ind K le_rfl
    have hico := sum_range_le_sum_ico S K fb fb (fun _ => le_rfl)
    omega
  }
  intro k hkK
  induction k with
  | zero => simp
  | succ n ih =>
    have ihn := ih (by { omega })
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsa : S + (n + 1) = S + n + 1 := by { omega }
    rw [hsa]
    by_cases hz : g (S + n + 1) = 0
    · have hlbl : observeLblB8 g 4 (S + n) = (1, 4) := by {
        unfold observeLblB8 liftLblB8 observeLbl
        simp [hz]
      }
      have hn9 : ¬ (0 < n + 1 ∧ 9 ≤ g (S + n + 1)) := by { omega }
      rw [hlbl, hz_eq, if_neg hn9]
      cases n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        omega
      | succ r =>
        have hge9 : 9 ≤ g (S + (r + 1)) := by {
          by_contra hlt9
          exact hpost8 (r + 1) (by { omega }) (by { omega }) hz
        }
        rw [if_pos ⟨by { omega }, hge9⟩] at ihn
        omega
    · by_cases h9 : 9 ≤ g (S + n + 1)
      · rw [if_pos ⟨by { omega }, h9⟩]
        have hstep := h9_le (S + n) h9
        omega
      · have hn9 : ¬ (0 < n + 1 ∧ 9 ≤ g (S + n + 1)) := by { omega }
        rw [if_neg hn9]
        have hstep := hnz_le (S + n) hz
        omega
}

lemma walk_b8_lb (d : ℕ) (sp : CertSpec) (root : MTree) (proj : Pots8 → ℕ)
    (maxU p q : ℕ) (cost : StepLbl → ℕ) (ids : ℕ → ℕ) (g : ℕ → ℕ) (S K : ℕ)
    (h_bdd : ∀ pt, potsBounded sp pt = true → proj pt ≤ maxU)
    (h_ed : ∀ pt lbl pt', all8EdgeOk sp pt lbl pt' = true → p + proj pt ≤ q * cost lbl + proj pt')
    (hwalk : ∀ u < K, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (S + u)) (ids (u + 1))) :
    K * p ≤ q * (∑ u ∈ Finset.range K, cost (observeLblB8 g 4 (S + u))) + maxU := by {
  refine potential_lower_bound_walk (ValidIdStep d sp root)
    (fun id => min (proj (potAt d root id)) maxU) maxU p q cost
    ids (fun u => observeLblB8 g 4 (S + u)) K (fun _ => Nat.min_le_right _ _) ?_ hwalk
  intro id lbl id' ⟨hb1, hb2, hed⟩
  dsimp only
  rw [Nat.min_eq_left (h_bdd _ hb1), Nat.min_eq_left (h_bdd _ hb2)]
  exact h_ed _ lbl _ hed
}

lemma walk_b8_ub (d : ℕ) (sp : CertSpec) (root : MTree) (proj : Pots8 → ℕ)
    (maxU p q : ℕ) (cost : StepLbl → ℕ) (ids : ℕ → ℕ) (g : ℕ → ℕ) (S K : ℕ)
    (h_bdd : ∀ pt, potsBounded sp pt = true → proj pt ≤ maxU)
    (h_ed : ∀ pt lbl pt', all8EdgeOk sp pt lbl pt' = true → q * cost lbl + proj pt ≤ p + proj pt')
    (hwalk : ∀ u < K, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (S + u)) (ids (u + 1))) :
    q * (∑ u ∈ Finset.range K, cost (observeLblB8 g 4 (S + u))) ≤ K * p + maxU := by {
  refine potential_upper_bound_walk (ValidIdStep d sp root)
    (fun id => min (proj (potAt d root id)) maxU) maxU p q cost
    ids (fun u => observeLblB8 g 4 (S + u)) K (fun _ => Nat.min_le_right _ _) ?_ hwalk
  intro id lbl id' ⟨hb1, hb2, hed⟩
  dsimp only
  rw [Nat.min_eq_left (h_bdd _ hb1), Nat.min_eq_left (h_bdd _ hb2)]
  exact h_ed _ lbl _ hed
}

lemma walk_b8_rk (d S K : ℕ) (sp : CertSpec) (root : MTree) (ids : ℕ → ℕ) (g : ℕ → ℕ)
    (hb0 : potsBounded sp (potAt d root (ids 0)) = true)
    (hwalk : ∀ u < K, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (S + u)) (ids (u + 1)))
    (hloc : ∀ u < K, 1 ≤ g (S + u + 1) ∧ g (S + u + 1) ≤ 4) :
    K ≤ sp.mRk := by {
  refine ranking_escape_free_walk_bound (ValidIdStep d sp root) (fun id => (potAt d root id).rk)
    sp.mRk (fun lbl => decide (lbl.1 ≠ 0)) ids (fun u => observeLblB8 g 4 (S + u)) K
    (potsBounded_spec sp _ hb0).2.2.2.2.2.2.2 ?_ ?_
  · intro _ lbl _ ⟨_, _, hed⟩ hne
    refine (all8EdgeOk_spec sp _ lbl _ hed).2.2.2.2.2.2.2 ?_
    by_contra hnz
    have ht : decide (lbl.1 ≠ 0) = true := decide_eq_true hnz
    dsimp only at hne
    rw [ht] at hne
    nomatch hne
  · intro u hu
    rcases hloc u hu with ⟨hp1, hp4⟩
    have hnz : g (S + u + 1) ≠ 0 := by { omega }
    have hl0 : (observeLblB8 g 4 (S + u)).1 = 0 := by {
      simp [observeLblB8, liftLblB8, observeLbl, hnz, hp4]
    }
    exact ⟨hwalk u hu, decide_eq_false (not_not.mpr hl0)⟩
}

lemma lift_lb_sum_shift4 (A L p q c m : ℕ) (f : ℕ → ℕ)
    (hcore : 4 ≤ L → (L - 4) * p ≤ q * ((∑ x ∈ Finset.Ico (A + 4) (A + L), f x) + c) + m) :
    L * p ≤ q * (∑ x ∈ Finset.Ico A (A + L), f x) + (m + c * q + 4 * p) := by {
  by_cases h4 : 4 ≤ L
  · have hsub : Finset.Ico (A + 4) (A + L) ⊆ Finset.Ico A (A + L) :=
      Finset.Ico_subset_Ico (by { omega }) le_rfl
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _) (f := f)
    have hl : L * p = (L - 4) * p + 4 * p :=
      (congrArg (· * p) (Nat.sub_add_cancel h4)).symm.trans (Nat.add_mul (L - 4) 4 p)
    have hc := hcore h4
    rw [hl]
    nlinarith
  · have hlp : L * p ≤ 4 * p := Nat.mul_le_mul_right p (by { omega })
    omega
}

lemma lift_lb_card_shift4 (A L p q m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hcore : 4 ≤ L → (L - 4) * p ≤ q * ((Finset.Ico (A + 4) (A + L)).filter P).card + m) :
    L * p ≤ q * ((Finset.Ico A (A + L)).filter P).card + (m + 4 * p) := by {
  by_cases h4 : 4 ≤ L
  · have hsub : (Finset.Ico (A + 4) (A + L)).filter P ⊆ (Finset.Ico A (A + L)).filter P :=
      Finset.filter_subset_filter P (Finset.Ico_subset_Ico (by { omega }) le_rfl)
    have hcard := Finset.card_le_card hsub
    have hl : L * p = (L - 4) * p + 4 * p :=
      (congrArg (· * p) (Nat.sub_add_cancel h4)).symm.trans (Nat.add_mul (L - 4) 4 p)
    have hc := hcore h4
    rw [hl]
    nlinarith
  · have hlp : L * p ≤ 4 * p := Nat.mul_le_mul_right p (by { omega })
    omega
}

lemma lift_ub_card_shift4 (A L p q m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hcore : 4 ≤ L → q * ((Finset.Ico (A + 4) (A + L)).filter P).card ≤ (L - 4) * p + m) :
    q * ((Finset.Ico A (A + L)).filter P).card ≤ L * p + (m + 4 * q) := by {
  have hsub : (Finset.Ico A (A + L)).filter P ⊆
      Finset.Ico A (A + 4) ∪ (Finset.Ico (A + 4) (A + L)).filter P := fun x hx => by {
    rcases Finset.mem_filter.mp hx with ⟨hxi, hxp⟩
    rcases Finset.mem_Ico.mp hxi with ⟨h1, h2⟩
    by_cases hx4 : x < A + 4
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨h1, hx4⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by { omega }, h2⟩, hxp⟩)
  }
  have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rw [Nat.card_Ico] at hle
  by_cases h4 : 4 ≤ L
  · have hle4 : ((Finset.Ico A (A + L)).filter P).card ≤
        4 + ((Finset.Ico (A + 4) (A + L)).filter P).card := by { omega }
    have hl : L * p = (L - 4) * p + 4 * p :=
      (congrArg (· * p) (Nat.sub_add_cancel h4)).symm.trans (Nat.add_mul (L - 4) 4 p)
    have hc := hcore h4
    rw [hl]
    nlinarith
  · have hempty : Finset.Ico (A + 4) (A + L) = ∅ := Finset.Ico_eq_empty (by { omega })
    simp only [hempty, Finset.filter_empty, Finset.card_empty] at hle
    have hq : q * ((Finset.Ico A (A + L)).filter P).card ≤ q * 4 :=
      Nat.mul_le_mul_left q (by { omega })
    omega
}

lemma core_walk_moments (g : ℕ → ℕ) (d S K : ℕ) (sp : CertSpec) (root : MTree) (ids : ℕ → ℕ)
    (hpost8 : ∀ u < K, g (S + u) ≤ 8 → g (S + u + 1) ≠ 0)
    (hwalk : ∀ u < K, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (S + u)) (ids (u + 1))) :
    K * sp.pEg ≤ sp.qEg * ((∑ m ∈ Finset.Ico S (S + K), g (m + 1)) + 4) + sp.mEg ∧
      K * sp.pEg2 ≤
        sp.qEg2 * ((∑ m ∈ Finset.Ico S (S + K), g (m + 1) * g (m + 1)) + 16) + sp.mEg2 := by {
  have heg := walk_b8_lb d sp root Pots8.eg sp.mEg sp.pEg sp.qEg costGap ids g S K
    (fun _ h => (potsBounded_spec sp _ h).2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.1) hwalk
  have heg2 := walk_b8_lb d sp root Pots8.eg2 sp.mEg2 sp.pEg2 sp.qEg2 costGapSq ids g S K
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.1) hwalk
  have hnz_g : ∀ m, g (m + 1) ≠ 0 → costGap (observeLblB8 g 4 m) ≤ g (m + 1) := fun m hnz => by {
    by_cases hle : g (m + 1) ≤ 4
    · simp [observeLblB8, liftLblB8, observeLbl, costGap, hnz, hle]
    · simp [observeLblB8, liftLblB8, observeLbl, costGap, hnz, hle]
      omega
  }
  have hsg1 := sum_surplus_credit_le g S K 4 costGap (fun m => g (m + 1)) hpost8 rfl hnz_g
    (fun m h9 => by {
      have hnz : g (m + 1) ≠ 0 := by { omega }
      have hnle : ¬ g (m + 1) ≤ 4 := by { omega }
      simp [observeLblB8, liftLblB8, observeLbl, costGap, hnz, hnle]
      omega })
  have hsg2 := sum_surplus_credit_le g S K 16 costGapSq (fun m => g (m + 1) * g (m + 1)) hpost8 rfl
    (fun m hnz => Nat.mul_le_mul (hnz_g m hnz) (hnz_g m hnz))
    (fun m h9 => by {
      have hsq : 9 * 9 ≤ g (m + 1) * g (m + 1) := Nat.mul_le_mul h9 h9
      have hnz : g (m + 1) ≠ 0 := by { omega }
      have hnle : ¬ g (m + 1) ≤ 4 := by { omega }
      simp [observeLblB8, liftLblB8, observeLbl, costGapSq, hnz, hnle]
      omega })
  exact ⟨le_trans heg (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsg1) _),
    le_trans heg2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsg2) _)⟩
}

lemma core_walk_densities (g : ℕ → ℕ) (d S K : ℕ) (sp : CertSpec) (root : MTree) (ids : ℕ → ℕ)
    (hwalk : ∀ u < K, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (S + u)) (ids (u + 1))) :
    K * sp.pEsc ≤
        sp.qEsc * ((Finset.Ico S (S + K)).filter (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card +
          sp.mEsc ∧
      K * sp.pGtH ≤
        sp.qGtH * ((Finset.Ico S (S + K)).filter (fun m => 4 < g (m + 1))).card + sp.mGtH ∧
      sp.q0 * ((Finset.Ico S (S + K)).filter (fun m => g (m + 1) = 0)).card ≤
        K * sp.p0 + sp.m0 ∧
      sp.q1 * ((Finset.Ico S (S + K)).filter (fun m => g (m + 1) = 1)).card ≤
        K * sp.p1 + sp.m1 := by {
  have hlbl_eq : ∀ m, costEsc (observeLblB8 g 4 m) = costEsc (observeLbl g 4 m) ∧
      costGtH (observeLblB8 g 4 m) = costGtH (observeLbl g 4 m) ∧
      cost0 (observeLblB8 g 4 m) = cost0 (observeLbl g 4 m) ∧
      cost1 (observeLblB8 g 4 m) = cost1 (observeLbl g 4 m) := fun m => by {
    unfold observeLblB8 liftLblB8 costEsc costGtH cost0 cost1
    by_cases h1 : (observeLbl g 4 m).1 = 1
    · simp [h1]
    · simp [h1]
  }
  have hesc := walk_b8_lb d sp root Pots8.esc sp.mEsc sp.pEsc sp.qEsc costEsc ids g S K
    (fun _ h => (potsBounded_spec sp _ h).1) (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).1) hwalk
  have hgt := walk_b8_lb d sp root Pots8.gtH sp.mGtH sp.pGtH sp.qGtH costGtH ids g S K
    (fun _ h => (potsBounded_spec sp _ h).2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.1) hwalk
  have hub0 := walk_b8_ub d sp root Pots8.ub0 sp.m0 sp.p0 sp.q0 cost0 ids g S K
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.2.2.1) hwalk
  have hub1 := walk_b8_ub d sp root Pots8.ub1 sp.m1 sp.p1 sp.q1 cost1 ids g S K
    (fun _ h => (potsBounded_spec sp _ h).2.2.2.2.2.2.1)
    (fun _ _ _ h => (all8EdgeOk_spec sp _ _ _ h).2.2.2.2.2.2.1) hwalk
  simp only [fun u => (hlbl_eq (S + u)).1, sum_costEsc_eq_card] at hesc
  simp only [fun u => (hlbl_eq (S + u)).2.1, sum_costGtH_eq_card] at hgt
  simp only [fun u => (hlbl_eq (S + u)).2.2.1, sum_cost0_eq_card] at hub0
  simp only [fun u => (hlbl_eq (S + u)).2.2.2, sum_cost1_eq_card g 4 S K (by { omega })] at hub1
  exact ⟨hesc, hgt, hub0, hub1⟩
}

/-- **Master `H = 4` Core Shift Moment & Ranking Soundness Theorem**: lifts any verified shift
`MTree` certificate to birth-credited moments and local-run caps across `[A, A + L)` for all `L`. -/
theorem verified_shift_H4_moments (g : ℕ → ℕ) (M_0 vBad d A L : ℕ) (sp : CertSpec) (root : MTree)
    (initIds : List ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hcert : verifyShiftCert 4 vBad d sp root initIds = true)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno_bad : ∀ j, A ≤ j → j ≤ A + L → g j ≠ vBad)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost8 : ∀ t < L, g (A + t) ≤ 8 → g (A + t + 1) ≠ 0) :
    L * sp.pEg ≤
        sp.qEg * (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + (sp.mEg + 4 * sp.qEg + 4 * sp.pEg) ∧
      L * sp.pEg2 ≤
        sp.qEg2 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1)) +
          (sp.mEg2 + 16 * sp.qEg2 + 4 * sp.pEg2) ∧
      ((∀ t < L, 1 ≤ g (A + t + 1) ∧ g (A + t + 1) ≤ 4) → L ≤ 4 + sp.mRk) := by {
  have hw_ex : ∀ h4 : 4 ≤ L, ∃ ids : ℕ → ℕ, potsBounded sp (potAt d root (ids 0)) = true ∧
      ∀ u < L - 4, ValidIdStep d sp root (ids u) (observeLblB8 g 4 (A + 4 + u)) (ids (u + 1)) :=
    fun h4 => exists_shift_core_walk g M_0 vBad d A (L - 4) sp root initIds h_rec hA hcert
      (fun j h1 h2 => hno2 j h1 (by { omega })) (fun j h1 h2 => hno_bad j h1 (by { omega }))
      (fun j h1 h2 => hno11 j h1 (by { omega }))
      (fun t ht hle => hpost8 t (by { omega }) (by { omega }))
  have hcore : ∀ h4 : 4 ≤ L,
      (L - 4) * sp.pEg ≤ sp.qEg * ((∑ m ∈ Finset.Ico (A + 4) (A + L), g (m + 1)) + 4) + sp.mEg ∧
        (L - 4) * sp.pEg2 ≤
          sp.qEg2 * ((∑ m ∈ Finset.Ico (A + 4) (A + L), g (m + 1) * g (m + 1)) + 16) + sp.mEg2 :=
    fun h4 => by {
      rcases hw_ex h4 with ⟨ids, _, hw⟩
      have hSK : A + 4 + (L - 4) = A + L := by { omega }
      have hm := core_walk_moments g d (A + 4) (L - 4) sp root ids (fun u hu hle => by {
        have ha : A + 4 + u = A + (4 + u) := by { omega }
        rw [ha] at hle ⊢
        exact hpost8 (4 + u) (by { omega }) hle }) hw
      rwa [hSK] at hm
    }
  refine ⟨lift_lb_sum_shift4 A L _ _ _ _ _ (fun h4 => (hcore h4).1),
    lift_lb_sum_shift4 A L _ _ _ _ _ (fun h4 => (hcore h4).2), fun hloc => ?_⟩
  by_cases h4 : 4 ≤ L
  · rcases hw_ex h4 with ⟨ids, hb0, hw⟩
    have hr := walk_b8_rk d (A + 4) (L - 4) sp root ids g hb0 hw (fun u hu => by {
      have hl := hloc (4 + u) (by { omega })
      have ha : A + (4 + u) + 1 = A + 4 + u + 1 := by { omega }
      rwa [← ha] })
    omega
  · omega
}

/-- **Master `H = 4` Core Shift Escape & Density Soundness Theorem**: lifts any verified shift
`MTree` certificate to escape and small-value density bounds across `[A, A + L)` for all `L`. -/
theorem verified_shift_H4_densities (g : ℕ → ℕ) (M_0 vBad d A L : ℕ) (sp : CertSpec) (root : MTree)
    (initIds : List ℕ) (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hcert : verifyShiftCert 4 vBad d sp root initIds = true)
    (hno2 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2)
    (hno_bad : ∀ j, A ≤ j → j ≤ A + L → g j ≠ vBad)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost8 : ∀ t < L, g (A + t) ≤ 8 → g (A + t + 1) ≠ 0) :
    L * sp.pEsc ≤
        sp.qEsc * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card +
          (sp.mEsc + 4 * sp.pEsc) ∧
      L * sp.pGtH ≤
        sp.qGtH * ((Finset.Ico A (A + L)).filter (fun m => 4 < g (m + 1))).card +
          (sp.mGtH + 4 * sp.pGtH) ∧
      sp.q0 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤
        L * sp.p0 + (sp.m0 + 4 * sp.q0) ∧
      sp.q1 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 1)).card ≤
        L * sp.p1 + (sp.m1 + 4 * sp.q1) := by {
  have hd_fn : ∀ h4 : 4 ≤ L,
      (L - 4) * sp.pEsc ≤
          sp.qEsc * ((Finset.Ico (A + 4) (A + L)).filter
            (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card + sp.mEsc ∧
        (L - 4) * sp.pGtH ≤
          sp.qGtH * ((Finset.Ico (A + 4) (A + L)).filter (fun m => 4 < g (m + 1))).card + sp.mGtH ∧
        sp.q0 * ((Finset.Ico (A + 4) (A + L)).filter (fun m => g (m + 1) = 0)).card ≤
          (L - 4) * sp.p0 + sp.m0 ∧
        sp.q1 * ((Finset.Ico (A + 4) (A + L)).filter (fun m => g (m + 1) = 1)).card ≤
          (L - 4) * sp.p1 + sp.m1 := fun h4 => by {
    rcases exists_shift_core_walk g M_0 vBad d A (L - 4) sp root initIds h_rec hA hcert
      (fun j h1 h2 => hno2 j h1 (by { omega })) (fun j h1 h2 => hno_bad j h1 (by { omega }))
      (fun j h1 h2 => hno11 j h1 (by { omega }))
      (fun t ht hle => hpost8 t (by { omega }) (by { omega })) with ⟨ids, _, hw⟩
    have hSK : A + 4 + (L - 4) = A + L := by { omega }
    have hd := core_walk_densities g d (A + 4) (L - 4) sp root ids hw
    rwa [hSK] at hd
  }
  exact ⟨lift_lb_card_shift4 A L _ _ _ _ (fun h4 => (hd_fn h4).1),
    lift_lb_card_shift4 A L _ _ _ _ (fun h4 => (hd_fn h4).2.1),
    lift_ub_card_shift4 A L _ _ _ _ (fun h4 => (hd_fn h4).2.2.1),
    lift_ub_card_shift4 A L _ _ _ _ (fun h4 => (hd_fn h4).2.2.2)⟩
}

/-- **Stutter-Freeness & Sliding-Window-`3` Distinctness of `{1, 2}`-Free Tails**:
if `g(m + 2), g(m + 3) ∉ {1, 2}`, then `g m`, `g(m + 1)`, and `g(m + 2)` are pairwise distinct. -/
theorem one_two_free_window3_distinct (g : ℕ → ℕ) (M_0 m : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hm : M_0 ≤ m)
    (hno12 : ∀ j, m + 2 ≤ j → j ≤ m + 3 → g j ≠ 1 ∧ g j ≠ 2) :
    g m ≠ g (m + 1) ∧ g (m + 1) ≠ g (m + 2) ∧ g m ≠ g (m + 2) := by {
  have h01 : g m ≠ g (m + 1) := fun heq => by {
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 m (m + 1) h_rec (by { omega })
      (by { omega }) heq (fun _ h1 h2 => by { omega })
    change g (m + 2) = m + 1 - m at hgap
    exact (hno12 (m + 2) le_rfl (by { omega })).1 (by { omega })
  }
  have h12 : g (m + 1) ≠ g (m + 2) := fun heq => by {
    have hgap := isVanEckFrom_eq_gap_of_consec g M_0 (m + 1) (m + 2) h_rec (by { omega })
      (by { omega }) heq (fun _ h1 h2 => by { omega })
    change g (m + 3) = m + 2 - (m + 1) at hgap
    exact (hno12 (m + 3) (by { omega }) le_rfl).1 (by { omega })
  }
  refine ⟨h01, h12, fun heq => ?_⟩
  have hgap2 := isVanEckFrom_eq_gap_of_consec g M_0 m (m + 2) h_rec (by { omega })
    (by { omega }) heq (fun k hk1 hk2 hkeq => by {
      have hk : k = m + 1 := by { omega }
      rw [hk] at hkeq
      exact h12 hkeq
    })
  change g (m + 3) = m + 2 - m at hgap2
  exact (hno12 (m + 3) (by { omega }) le_rfl).2 (by { omega })
}

/-- **Flagship `{1, 2}`-Free Shift Karp Theorem (`E[g] ≥ 77/18 > 4`, `E[g^2] ≥ 113/6`)**:
on any post-`≤ 8`-birth `{1, 2}`-free window `[A, A + L + 1]` (`M_0 ≤ A`), `E[g] ≥ 77/18`,
`E[g^2] ≥ 113/6`, `α_esc ≥ 11/17`, `P(> 4) ≥ 3/7`, `#0 / L ≤ 2/7`, and `{3, 4}`-runs `≤ 7`. -/
theorem one_two_free_tail_karp_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno12 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 1 ∧ g j ≠ 2)
    (hpost8 : ∀ t < L, g (A + t) ≤ 8 → g (A + t + 1) ≠ 0) :
    77 * L ≤ 18 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 453 ∧
      113 * L ≤ 6 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1)) + 741 ∧
      11 * L ≤
        17 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card + 95 ∧
      3 * L ≤ 7 * ((Finset.Ico A (A + L)).filter (fun m => 4 < g (m + 1))).card + 26 ∧
      7 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 2 * L + 36 ∧
      ((∀ t < L, 1 ≤ g (A + t + 1) ∧ g (A + t + 1) ≤ 4) → L ≤ 7) := by {
  have hm := verified_shift_H4_moments g M_0 1 8 A L spec12Core (toMTree qpack12)
    (unpackInitWords packedInits12) h_rec hA cert_12_H4_ok
    (fun j h1 h2 => (hno12 j h1 h2).2) (fun j h1 h2 => (hno12 j h1 (by { omega })).1)
    (fun j h1 h2 ⟨hj1, _⟩ => (hno12 j h1 (by { omega })).1 hj1) hpost8
  have hd := verified_shift_H4_densities g M_0 1 8 A L spec12Core (toMTree qpack12)
    (unpackInitWords packedInits12) h_rec hA cert_12_H4_ok
    (fun j h1 h2 => (hno12 j h1 h2).2) (fun j h1 h2 => (hno12 j h1 (by { omega })).1)
    (fun j h1 h2 ⟨hj1, _⟩ => (hno12 j h1 (by { omega })).1 hj1) hpost8
  dsimp only [spec12Core] at hm hd
  rcases hm with ⟨heg, heg2, hrk⟩
  rcases hd with ⟨hesc, hgt, hub0, _⟩
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }, by { omega },
    fun hloc => by {
      have hr := hrk hloc
      omega }⟩
}

/-- **Flagship `{2, 3}`-Free Shift Karp Theorem (`E[g] ≥ 4`, `#0 / L ≤ 3/13 < 1/4`)**:
on any `(1, 1)`-free, post-`≤ 8`-birth `{2, 3}`-free window `[A, A + L + 1]`, `E[g] ≥ 4`,
`E[g^2] ≥ 308/17`, `α_esc ≥ 10/17`, `#0 / L ≤ 3/13 < 1/4` (`4 * #0 ≤ L + 23`), `#1 / L ≤ 2/9`. -/
theorem two_three_free_tail_karp_bounds (g : ℕ → ℕ) (M_0 A L : ℕ)
    (h_rec : IsVanEckFrom g M_0) (hA : M_0 ≤ A)
    (hno23 : ∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2 ∧ g j ≠ 3)
    (hno11 : ∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1))
    (hpost8 : ∀ t < L, g (A + t) ≤ 8 → g (A + t + 1) ≠ 0) :
    4 * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 27 ∧
      308 * L ≤ 17 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1) * g (m + 1)) + 2299 ∧
      10 * L ≤
        17 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0 ∨ 4 < g (m + 1))).card + 95 ∧
      13 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 3 * L + 69 ∧
      4 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ L + 23 ∧
      9 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 1)).card ≤ 2 * L + 48 := by {
  have hm := verified_shift_H4_moments g M_0 3 8 A L spec23Core (toMTree qpack23)
    (unpackInitWords packedInits23) h_rec hA cert_23_H4_ok
    (fun j h1 h2 => (hno23 j h1 h2).1) (fun j h1 h2 => (hno23 j h1 (by { omega })).2)
    hno11 hpost8
  have hd := verified_shift_H4_densities g M_0 3 8 A L spec23Core (toMTree qpack23)
    (unpackInitWords packedInits23) h_rec hA cert_23_H4_ok
    (fun j h1 h2 => (hno23 j h1 h2).1) (fun j h1 h2 => (hno23 j h1 (by { omega })).2)
    hno11 hpost8
  dsimp only [spec23Core] at hm hd
  exact ⟨by { omega }, by { omega }, by { omega }, by { omega }, by { omega },
    by { omega }⟩
}

/-- **Asymptotic Tail-Cut Corollary for `IsVanEckFrom` Shifts**: every `IsVanEckFrom g M_0`
admits a finite cut `M_8 ≥ M_0` beyond which all `{1, 2}`-free and `{2, 3}`-free windows satisfy
the `E[g] ≥ 77/18` (`> 4`) and `E[g] ≥ 4`, `#0 / L ≤ 3/13 < 1/4` Karp bounds unconditionally. -/
theorem exists_shift_tail_cut_bounds (g : ℕ → ℕ) (M_0 : ℕ) (h_rec : IsVanEckFrom g M_0) :
    ∃ M_8 ≥ M_0,
      (∀ A L, M_8 ≤ A → (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 1 ∧ g j ≠ 2) →
        77 * L ≤ 18 * (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 453 ∧
          7 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 2 * L + 36) ∧
      (∀ A L, M_8 ≤ A → (∀ j, A ≤ j → j ≤ A + L + 1 → g j ≠ 2 ∧ g j ≠ 3) →
        (∀ j, A ≤ j → j < A + L → ¬ (g j = 1 ∧ g (j + 1) = 1)) →
        4 * L ≤ (∑ m ∈ Finset.Ico A (A + L), g (m + 1)) + 27 ∧
          13 * ((Finset.Ico A (A + L)).filter (fun m => g (m + 1) = 0)).card ≤ 3 * L + 69) := by {
  rcases exists_post_small_births_cut g M_0 8 h_rec with ⟨M_8, hM8, hpost⟩
  refine ⟨M_8, hM8, fun A L hA h12 => ?_, fun A L hA h23 hno11 => ?_⟩
  · have hb := one_two_free_tail_karp_bounds g M_0 A L h_rec (by { omega }) h12
      (fun t _ => hpost (A + t) (by { omega }))
    exact ⟨hb.1, hb.2.2.2.2.1⟩
  · have hb := two_three_free_tail_karp_bounds g M_0 A L h_rec (by { omega }) h23 hno11
      (fun t _ => hpost (A + t) (by { omega }))
    exact ⟨hb.1, hb.2.2.2.1⟩
}

/-- **Unconditional Specialization to `vanEckNthTerm` (`A ≥ 66`)**: holds on every `{1, 2}`-free
or `{2, 3}`-free window `[A, A + L + 1]` of the true Van Eck sequence without extra assumptions. -/
theorem vanEck_shift_windows_unconditional (A L : ℕ) (hA : 66 ≤ A) :
    ((∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 1 ∧ vanEckNthTerm j ≠ 2) →
      77 * L ≤ 18 * (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) + 453 ∧
        113 * L ≤
          6 * (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1) * vanEckNthTerm (m + 1)) + 741 ∧
        7 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤
          2 * L + 36) ∧
    ((∀ j, A ≤ j → j ≤ A + L + 1 → vanEckNthTerm j ≠ 2 ∧ vanEckNthTerm j ≠ 3) →
      4 * L ≤ (∑ m ∈ Finset.Ico A (A + L), vanEckNthTerm (m + 1)) + 27 ∧
        13 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 0)).card ≤
          3 * L + 69 ∧
        9 * ((Finset.Ico A (A + L)).filter (fun m => vanEckNthTerm (m + 1) = 1)).card ≤
          2 * L + 48) := by {
  have hpost : ∀ t < L, vanEckNthTerm (A + t) ≤ 8 → vanEckNthTerm (A + t + 1) ≠ 0 :=
    fun t _ => vanEckNthTerm_post_small_births_le_eight (A + t) (by { omega })
  refine ⟨fun h12 => ?_, fun h23 => ?_⟩
  · have hb := one_two_free_tail_karp_bounds vanEckNthTerm 0 A L
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) h12 hpost
    exact ⟨hb.1, hb.2.1, hb.2.2.2.2.1⟩
  · have hb := two_three_free_tail_karp_bounds vanEckNthTerm 0 A L
      (vanEckNthTerm_isVanEckFrom 0) (Nat.zero_le A) h23
      (fun j _ _ => vanEck_no_consecutive_ones j) hpost
    exact ⟨hb.1, hb.2.2.2.1, hb.2.2.2.2.2⟩
}

end R09Sub09
