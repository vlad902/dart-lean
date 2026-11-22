module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000091`: "ring is self-injective on the right ===> ring is FI-injective on the right"
(`P_80 ⟹ P_108`).

Per this repo's left-handed convention both sides are read on the **left**: `P_80` is
`Module.Injective R R` (left self-injective) and `P_108` says that whenever `f : T →ₗ[R] R` is
defined on a *left* ideal `T` and has finitely generated range, `f` extends to an endomorphism of
`R`. DART's literal right-handed reading is this theorem instantiated at `R := Sᵐᵒᵖ`.

After unfolding `P_108` the conclusion is an instance of **Baer's criterion**: `Module.Baer R R`
is by definition `∀ (I : Ideal R) (g : I →ₗ[R] R), ∃ g' : R →ₗ[R] R, ∀ x ∈ I, g' x = g ⟨x, _⟩`,
which is exactly `IdealHomExtension.Extends`. So `Module.Baer.of_injective` closes it, and the
finite-generation hypothesis on `LinearMap.range f` is simply not needed — self-injectivity gives
the extension for *every* left ideal and *every* map, finitely generated range or not.

The `[Small.{u} R]` side condition of `Module.Baer.of_injective` is discharged automatically:
the module is `R` itself, so `small_self` applies. -/
@[dart_ring_theorem]
theorem T_91 : P_80.left R → P_108.left R := by
  dsimp [P_80, P_108]
  intro h T f _
  exact Module.Baer.of_injective h T f

end DartLean
