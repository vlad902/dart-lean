module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingTheorems.T_86
public import DartLean.Slop.RingTheorems.T_87
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_198
public import DartLean.Slop.RingTheorems.T_201
public import DartLean.Slop.RingTheorems.T_202
public import DartLean.Slop.RingTheorems.T_230
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000374`: *"ring is perfect on the right AND ring is self-injective on the left and
right `===>` ring is quasi-Frobenius."*

`PROP_000082` (perfect) carries DART side code `3` ("on the right"), i.e. `P_82.right R`;
`PROP_000080` (self-injective) carries side code `1` ("on the left and right"), i.e.
`P_80.left R ∧ P_80.right R`; `PROP_000019` (quasi-Frobenius) is symmetric.

**The chain**, composing eleven already-formalized theorems:

1. `T_91` (self-injective `⟹` FI-injective) then `T_159` (FI-injective `⟹` simple-injective),
   applied to each side of the self-injective hypothesis independently, give `P_107.left R` and
   `P_107.left Rᵐᵒᵖ` (`= P_107.right R`) — simple-injectivity on both sides, using nothing but
   self-injectivity.
2. `T_105_right` (perfect on the right `⟺` T-nilpotent radical on the right ∧ semilocal), the
   right-handed corollary recorded alongside `T_105` (`LOG_000105`), extracts `P_24 R` (semilocal)
   from the perfect hypothesis.
3. `T_551` (`LOG_000551`, mirror form `T_551_mirror : P_82.right R → P_177.left R`) then `T_552`
   (`LOG_000552`, mirror form `T_552_mirror : P_177.left R → P_101.left R`) chain the same perfect
   hypothesis down to `P_101.left R` (essential socle on the left).
4. `T_86` (`LOG_000086`, PF `⟺` essential socle ∧ self-injective ∧ semilocal), used backwards with
   the outputs of steps 1–3, gives `P_78.left R` (`R` is a left PF ring).
5. `T_87` (`LOG_000087`, PF `⟺` right Kasch ∧ left cogenerator ring), used forwards, extracts
   `P_81.right R` (Kasch on the right) and `P_102.left R` (cogenerator on the left).
6. `T_202` (`LOG_000202`, cogenerator `⟹` Kasch, stated entirely on the left) turns the
   cogenerator half of step 5 into `P_81.left R` (Kasch on the left) — so both sides of Kasch are
   now available with no need to redo steps 2–5 mirrored, which would have needed perfection on
   the *left* (not given).
7. `T_230` (`LOG_000230`, Kasch ∧ simple-injective `⟹` dual), applied on each side (`R` and
   `Rᵐᵒᵖ`), gives `P_91.left R` and `P_91.left Rᵐᵒᵖ` (`= P_91.right R`) — dual on both sides.
8. `T_201` (`LOG_000201`, dual on both sides `⟹` Ikeda–Nakayama on both sides) gives
   `P_106.left R ∧ P_106.right R`.
9. `T_198` (`LOG_000198`, Ikeda–Nakayama on both sides ∧ perfect on the right `⟹`
   quasi-Frobenius), fed the result of step 8 together with the original perfect hypothesis,
   finishes. -/
@[dart_ring_theorem]
theorem T_374 : P_82.right R ∧ (P_80.left R ∧ P_80.right R) → P_19 R := by
  rintro ⟨hperfR, hSIL, hSIR⟩
  have hSimpInjL : P_107.left R := T_159 (T_91 hSIL)
  have hSimpInjR : P_107.left Rᵐᵒᵖ := T_159 (T_91 hSIR)
  have hsemilocal : P_24 R := (T_105_right.mp hperfR).2
  have hessL : P_101.left R := T_552_mirror (T_551_mirror hperfR)
  have hpf : P_78.left R := T_86.mpr ⟨hessL, hSIL, hsemilocal⟩
  obtain ⟨hKR, hcogL⟩ := T_87.mp hpf
  have hKL : P_81.left R := T_202 hcogL
  have hdualL : P_91.left R := T_230 ⟨hKL, hSimpInjL⟩
  have hdualR : P_91.left Rᵐᵒᵖ := T_230 (R := Rᵐᵒᵖ) ⟨hKR, hSimpInjR⟩
  have hIN : P_106.left R ∧ P_106.right R := T_201 ⟨hdualL, hdualR⟩
  exact T_198 ⟨hIN, hperfR⟩

end DartLean
