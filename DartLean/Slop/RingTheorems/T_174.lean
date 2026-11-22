module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Radicals.Levitzki


@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed core of DART `LOG_000174` (**Levitzki's theorem**, specialized to the
Jacobson radical): in a *left* Noetherian ring a nil Jacobson radical is nilpotent.

This is the whole mathematical content of the rule. The commutative statement is
`IsNoetherianRing.isNilpotent_nilradical` (`Ideal.FG.isNilpotent_iff_le_nilradical`); the
noncommutative statement is proved in
`DartLean/Slop/Radicals/Levitzki.lean` (`Levitzki.isNilpotent_of_nil`, in the general form: a nil two-sided
ideal of a left Noetherian ring is nilpotent; Lam, *FC*, (10.30)). -/
private theorem T_174_core (h64 : IsNoetherianRing R)
    (h22 : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    IsNilpotent (Ring.jacobson R) :=
  haveI := h64
  Levitzki.isNilpotent_jacobson h22

/-- DART `LOG_000174`: *"ring is Noetherian on the left or right AND ring is nil radical ===>
ring is nilpotent radical."*

DART records the hypothesis as a conjunction of `PROP_000064` (Noetherian) at side code `4` =
"on the left or right" — a genuine *disjunction* of the two one-sided readings, not the `L&R`
conjunction — with `PROP_000022` (nil radical, side code `0`). `PROP_000064` is `symmetric: false`
in DART (there are left- but not right-Noetherian rings), so `P_64` is a plain `RingProperty` and
the hypothesis is spelled `P_64.left R ∨ P_64.right R`. `PROP_000022` and the conclusion
`PROP_000021` (nilpotent radical) are both `symmetric: true`, hence `SymmetricRingProperty` here,
and that is exactly what lets the disjunction collapse: the right branch is `T_174_core`
instantiated at `Rᵐᵒᵖ` (`P_64.right R` is by definition `IsNoetherianRing Rᵐᵒᵖ`), fed the
transported hypothesis `P_22 Rᵐᵒᵖ` and transported back along
`SymmetricRingProperty.symmetric_iff` for `P_21`.

The rule is Levitzki's theorem: a nil one-sided ideal of a ring with ACC on left ideals is
nilpotent. -/
@[dart_ring_theorem]
theorem T_174 : (P_64.left R ∨ P_64.right R) ∧ P_22 R → P_21 R := by
  dsimp [P_64, P_21, P_22]
  rintro ⟨(h | h), hnil⟩
  · exact T_174_core h hnil
  · exact (SymmetricRingProperty.symmetric_iff R P_21).mpr
      (T_174_core (R := Rᵐᵒᵖ) h (P_22.symmetric hnil))

end DartLean
