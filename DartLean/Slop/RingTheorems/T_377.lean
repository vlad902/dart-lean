module

public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_146.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000377`: *"ring is potent `<==>` ring is `I₀` AND ring is lift/rad"*.

All three properties are `SymmetricRingProperty`s (`P_146` is "potent", `P_48` is `I₀`/semipotent,
`P_26` is "lift/rad"), so no sidedness question arises.

This is essentially Nicholson's *definition* of a potent ring (W. K. Nicholson, *Lifting
idempotents and exchange rings*, Trans. Amer. Math. Soc. **229** (1977), 269–278, §1): `R` is
potent iff idempotents lift modulo `J(R)` and every left ideal not contained in `J(R)` contains a
nonzero idempotent. Accordingly `P_146` in this repo is already *defined* as
`P_48 R ∧ P146.LiftRad R`, and the only content left here is that `P146.LiftRad` (stated for
elements `x : R` whose class `mk x` is idempotent) agrees with `P_26` (stated for idempotents
`e'` of the quotient ring `R ⧸ J(R)`). That is just surjectivity of `Ideal.Quotient.mk`. -/
@[dart_ring_theorem]
theorem T_377 : P_146 R ↔ P_48 R ∧ P_26 R := by
  dsimp [P_146, P_48, P_26, P146.LiftRad]
  refine and_congr_right fun _ => ⟨fun h e' he' => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact h x he'
  · exact h _ hx

end DartLean
