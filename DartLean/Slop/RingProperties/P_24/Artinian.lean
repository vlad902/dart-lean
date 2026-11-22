module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # An Artinian ring is semilocal

`P_24` ("semilocal", `PROP_000024`) is *defined* as `IsArtinianRing (R ⧸ Ring.jacobson R)`, so the
step from `P_63` ("Artinian", `PROP_000063`) is not the classical "Artinian rings have only
finitely many maximal ideals" argument at all — it is simply **"a quotient of an Artinian ring is
Artinian"**, which Mathlib already has in the strongest form
(`Function.Surjective.isArtinianRing`).  No commutativity, no chain-condition bookkeeping, no
prime-avoidance.

This is the noncommutative statement, and it needs only *one* side: `IsArtinianRing R` is the DCC
on **left** ideals, and `Ideal.Quotient.mk` is a surjective ring hom, so `R ⧸ J(R)` is left
Artinian; `P_24` is a `SymmetricRingProperty`, so that single hypothesis already delivers both of
DART's recorded sides.

DART itself derives this fact through two of its own rules rather than directly: `LOG_000008`
(`T_8 : P_63.left R ∨ P_63.right R → P_20 R`, Artinian ⟹ semiprimary) followed by `LOG_000093`
(`T_93 : P_20 R ↔ P_21 R ∧ P_24 R`).  There is no DART rule stating "Artinian ⟹ semilocal"
directly; the composite route needs `J(R)` nilpotent as an intermediate, which the direct proof
below does not.
-/

/-- `P_24 R` unfolds to "`R ⧸ J(R)` is Artinian" — the bridge between DART's property bundle and
the Mathlib predicate. -/
theorem p₂₄_iff_isArtinianRing_quotient_jacobson (R : Type u) [Ring R] :
    P_24 R ↔ IsArtinianRing (R ⧸ Ring.jacobson R) := Iff.rfl

/-- **A (left) Artinian ring is semilocal**: `R ⧸ J(R)` is a quotient of `R`, and quotients inherit
the descending chain condition. -/
theorem p₂₄_of_isArtinianRing (R : Type u) [Ring R] [IsArtinianRing R] : P_24 R :=
  Ideal.Quotient.mk_surjective.isArtinianRing

/-- `PROP_000063` (on either side) implies `PROP_000024`.  Stated on `RingProperty.left`/`.right`
so it can be applied straight to a ring's recorded `P_63` fact; `P_24` is symmetric, so one
conclusion covers both of DART's sides. -/
theorem p₂₄_of_p₆₃ {R : Type u} [Ring R] : P_63.left R ∨ P_63.right R → P_24 R :=
  SymmetricRingProperty.of_left_or_right_imp
    (fun S _ h ↦ haveI : IsArtinianRing S := h; p₂₄_of_isArtinianRing S)

end DartLean
