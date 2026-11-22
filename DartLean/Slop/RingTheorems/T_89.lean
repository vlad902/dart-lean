module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

namespace T_89

/-- A direct summand of a self-injective ring is an injective module: the `M = R` case of
`DartLean.injective_of_isCompl`. -/
theorem injective_of_isCompl (hR : Module.Injective R R) {D D' : Submodule R R}
    (h : IsCompl D D') : Module.Injective R D :=
  DartLean.injective_of_isCompl hR h

/-- An injective left ideal is a direct summand of `R`: the `M = R` case of
`DartLean.exists_isCompl_of_injective`. -/
theorem exists_isCompl_of_injective (I : Submodule R R) (hI : Module.Injective R I) :
    ∃ I' : Submodule R R, IsCompl I I' :=
  DartLean.exists_isCompl_of_injective hI

/-- **Condition (C2) for a self-injective ring**: a left ideal isomorphic to a direct summand of
`R` is itself a direct summand.

This is the half of `LOG_000089` that closes without injective hulls: `D` is a summand of the
injective module `R`, hence injective; `I ≃ₗ[R] D` makes `I` injective; and an injective submodule
is a summand. -/
theorem c2_of_selfInjective (hR : Module.Injective R R) (I D : Submodule R R)
    (hD : ∃ D' : Submodule R R, IsCompl D D') (hiso : Nonempty (I ≃ₗ[R] D)) :
    ∃ I' : Submodule R R, IsCompl I I' := by
  obtain ⟨D', hD'⟩ := hD
  obtain ⟨e⟩ := hiso
  exact exists_isCompl_of_injective I
    (DartLean.injective_of_linearEquiv e.symm (injective_of_isCompl hR hD'))

end T_89

/-- DART `LOG_000089`: *"ring is self-injective on the right `===>` ring is continuous on the
right."*

Both `PROP_000080` (self-injective) and `PROP_000092` (continuous) carry DART side code `3` ("on
the right") and are recorded `symmetric: false`, so each is spelled `.left` per this repo's
left-handed convention: the rule is stated uniformly on one side, so mirroring both
occurrences at once is exactly DART's statement read in a mirror.

`P_92.left R` is the conjunction of the two Utumi conditions, both spelled out:

* **(C1)** `IsCSRing R` — every left ideal is essential in a direct summand of `R`, the shared
  definition in `DartLean/Slop/Injectivity/Essential.lean`;
* **(C2)** a left ideal isomorphic to a direct summand of `R` is itself a direct summand.

**(C2) is proved here** (`T_89.c2_of_selfInjective`). **(C1)** is
`DartLean.isCSRing_of_injective` from `DartLean/Slop/Injectivity/InjectiveHull.lean`: a left ideal `N` is
essential in a closed left ideal (`exists_isEssentialIn_isClosedSubmodule`), and a closed
submodule of an injective module is a direct summand
(`IsClosedSubmodule.exists_isCompl_of_injective`) — i.e. the injective hull `E(N) ⊆ R`, built
inside `R` rather than abstractly. -/
@[dart_ring_theorem]
theorem T_89 : P_80.left R → P_92.left R := by
  dsimp only [P_80, P_92, RingProperty.left]
  intro hR
  exact ⟨isCSRing_of_injective hR, T_89.c2_of_selfInjective hR⟩

end DartLean
