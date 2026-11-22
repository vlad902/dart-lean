module

public import DartLean.Slop.RingTheorems.T_101112.BezoutNIStablyFinite
public import DartLean.RingProperties.P_42.Def
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is Bezout on the left AND ring is NI `===>` ring is stably finite."*

**Citation.**  No published source for the rule was found (`citation: []`).  The domain step is
folklore (a left Bezout domain is left Ore).

**Proof** (`BezoutNI.isStablyFiniteRing` in `DartLean/Slop/RingTheorems/T_101112/BezoutNIStablyFinite.lean`).  Only
"`Ra + Rb` is principal" is used.
1. *A domain `D` with this property is left Ore.*  Given `a ≠ 0 ≠ b`, write `μa + νb = c`,
   `a = αc`, `b = βc`.  Then `(αμ - 1) a = -(αν) b`; if `αμ ≠ 1` this is a common left multiple,
   and otherwise `αν b = 0` forces `ν = 0`, so `b = βμ a`.  Hence `D` embeds in its left Ore
   quotient division ring and is stably finite.
2. *Reduced case.*  Minimal primes of a reduced ring are completely prime (`T_42`) and meet in
   `0`; each `R ⧸ P` is a domain inheriting the pair property, so `BA - 1` (for `AB = 1` in
   `Mₙ(R)`) has entries in every minimal prime, hence is `0`.
3. *NI.*  The nilpotents form an ideal `N` inside `J(R)`; `R ⧸ N` is reduced, hence stably finite
   by step 2, and stable finiteness lifts modulo an ideal inside `J`
   (`isStablyFiniteRing_of_forall_isMaximal`).

**Over the entry.**  Same statement. -/
@[dart_ring_theorem]
theorem T_101112 : P_67.left R ∧ P_33 R → P_42 R := by
  rintro ⟨hbez, hNI⟩
  have : IsBezout R := hbez
  exact BezoutNI.isStablyFiniteRing hNI (BezoutNI.pairCond_of_isBezout R)

/-- **Mirror** (side codes `3 ∧ 0 ⟹ 0`), by `T_101112` at `Rᵐᵒᵖ`. -/
theorem T_101112_right : P_67.right R ∧ P_33 R → P_42 R :=
  fun ⟨hb, hNI⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (T_101112 (R := Rᵐᵒᵖ) ⟨hb, P_33.symmetric hNI⟩)

end DartLean
