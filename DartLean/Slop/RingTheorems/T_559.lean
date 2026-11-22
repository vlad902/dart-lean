module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_240
public import DartLean.Slop.RingTheorems.T_241
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.RingTheorems.T_378
public import DartLean.Slop.RingTheorems.T_390
public import DartLean.Slop.RingTheorems.T_555
public import DartLean.Slop.RingTheorems.T_563

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000559`: *"ring is Noetherian on the right AND ring is semi-Artinian on the right
`===>` ring is Artinian on the right."*

`PROP_000064` (Noetherian), `PROP_000177` (semi-Artinian) and `PROP_000063` (Artinian) all carry
DART side code `3` ("on the right"), i.e. `.right` on all three, per this repo's side-code
convention.

**The chain**, composing eleven already-formalized theorems. Write `hNoethR : P_64.right R` and
`hsaR : P_177.right R` for the two hypotheses.

1. `T_555` (`LOG_000555`, semi-Artinian on the right `⟹` T-nilpotent radical on the left) applied
   to `hsaR` gives `P_97.left R` directly.
2. `T_563` (`LOG_000563`, semi-Artinian on the right `⟹` exchange) applied to `hsaR` gives
   `P_47 R`.
3. `T_378` (`LOG_000378`, exchange `⟹` potent) then `T_377` (`LOG_000377`, potent `⟺` `I₀` ∧
   lift/rad) extract `P_48 R` (`I₀`) and `P_26 R` (lift/rad) from step 2.
4. `T_10` (`LOG_000010`, Noetherian `⟹` Goldie) then `T_116` (`LOG_000116`, Goldie `⟺` ACC
   annihilator ∧ finite uniform dimension), both read on the right, extract `P_85.right R`
   (finite uniform dimension) from `hNoethR`.
5. `T_240` (`LOG_000240`, `I₀` ∧ finite uniform dimension (either side) `⟹` semiperfect), fed the
   `P_48 R` of step 3 and the `P_85.right R` of step 4, gives `P_25 R`.
6. `T_103` (`LOG_000103`, semiperfect `⟺` lift/rad ∧ semilocal) extracts `P_24 R` (semilocal) from
   step 5.
7. `T_105` (`LOG_000105`, perfect on the left `⟺` T-nilpotent radical on the left ∧ semilocal),
   used backwards on the `P_97.left R` of step 1 and the `P_24 R` of step 6, gives `P_82.left R`
   (`R` is left perfect).
8. `T_390`'s left-handed core `T_390_mirror` (`LOG_000390`, perfect `⟺` π-regular ∧ max ring ∧
   orthogonally finite, all on the same side), used forwards on step 7, gives `P_46 R`
   (π-regular — symmetric, so no side to track).
9. `T_241` (`LOG_000241`, Artinian `⟺` π-regular ∧ Noetherian), read at `Rᵐᵒᵖ` and fed the
   (symmetric) π-regularity of step 8 together with `hNoethR`, gives `P_63.left Rᵐᵒᵖ`, i.e.
   `P_63.right R`. -/
@[dart_ring_theorem]
theorem T_559 : P_64.right R ∧ P_177.right R → P_63.right R := by
  rintro ⟨hNoethR, hsaR⟩
  have hTnilpL : P_97.left R := T_555 hsaR
  have hexch : P_47 R := T_563 hsaR
  have hpotent : P_146 R := T_378 hexch
  obtain ⟨hI0, -⟩ := T_377.mp hpotent
  have hGoldieR : P_86.right R := T_10 (R := Rᵐᵒᵖ) hNoethR
  have hFinUnifDimR : P_85.right R := (T_116.mp hGoldieR).2
  have hsp : P_25 R := T_240 ⟨hI0, Or.inr hFinUnifDimR⟩
  have hsemilocal : P_24 R := (T_103.mp hsp).2
  have hperfL : P_82.left R := T_105.mpr ⟨hTnilpL, hsemilocal⟩
  have hpiRegular : P_46 R := (T_390_mirror.mp hperfL).1
  have hpiRegularOp : P_46 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P_46).mp hpiRegular
  exact (T_241 (R := Rᵐᵒᵖ)).mpr ⟨hpiRegularOp, hNoethR⟩

end DartLean
