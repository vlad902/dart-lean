module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingTheorems.T_76
public import DartLean.Slop.RingTheorems.T_564

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000266`: *"ring is Artinian on the left or right AND ring is commutative AND ring
is local AND ring is simple socle on the left or right `===>` ring is quasi-Frobenius."*

`PROP_000063` (Artinian) and `PROP_000098` (simple socle) both carry DART side code `4` ("on the
left or right"), formalized as `P_63.left R ∨ P_63.right R` and `P_98.left R ∨ P_98.right R`;
`PROP_000023` (local) and `PROP_000001` (commutative) carry side code `0` and are
`SymmetricRingProperty`s (`P_23 R`, `P_1 R`); the conclusion `PROP_000019` (quasi-Frobenius) is
also symmetric (`P_19 R`).

**Commutativity collapses both disjunctions.** Once `P_1 R` is in hand,
`RingProperty.left_iff_right_of_isMulCommutative` converts either disjunct of `P_63.left R ∨
P_63.right R` into *both* `P_63.left R` and `P_63.right R` (and likewise for `P_98`), so the
two-sided hypotheses `T_564` actually needs are available for free.

**The chain**, composing two already-formalized theorems:

1. `T_564` (`LOG_000564`, over a two-sided Artinian local ring: simple socles on both sides `⟺`
   Frobenius), used forwards with the (now two-sided) Artinian and simple-socle hypotheses plus
   locality, gives `P_18 R`, i.e. `R` is Frobenius.
2. `T_76` (`LOG_000076`, Frobenius `⟹` quasi-Frobenius — the first projection of DART's own
   definition of Frobenius) finishes. -/
@[dart_ring_theorem]
theorem T_266 :
    (P_63.left R ∨ P_63.right R) ∧ P_1 R ∧ P_23 R ∧ (P_98.left R ∨ P_98.right R) → P_19 R := by
  rintro ⟨hart, hcomm, hloc, hss⟩
  have hcommMul : IsMulCommutative R := hcomm
  have hartL : P_63.left R :=
    hart.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr h
  have hartR : P_63.right R := RingProperty.right_of_isMulCommutative hcommMul hartL
  have hssL : P_98.left R :=
    hss.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr h
  have hssR : P_98.right R := RingProperty.right_of_isMulCommutative hcommMul hssL
  have hfrob : P_18 R := (T_564 (R := R)).mp ⟨hloc, ⟨hartL, hartR⟩, hssL, hssR⟩ |>.2.2
  exact T_76 hfrob

end DartLean
