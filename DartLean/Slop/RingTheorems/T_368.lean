module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000368`: *"ring is domain AND ring is universally Japanese `===>` ring is N-2."*

All three properties are `SymmetricRingProperty`s (`P_8` is `IsDomain`; `P_138` and `P_139` are
built with `ofCommRingProperty`), so no sidedness bookkeeping is needed.

**Proof.** Unfolding, `P_139 R` says: `R` is commutative and *every* finite-type `R`-algebra which
is a domain is Japanese (N-2).  `P_138 R` says: `R` is commutative, a domain, and Japanese.  So the
implication is just the instantiation of the universally-Japanese condition at the `R`-algebra
`A := R` itself — which is of finite type over itself (`Algebra.FiniteType.self`) and is a domain
by the `P_8` hypothesis.  The commutativity witness needed by `P_138` is taken verbatim from
`P_139`'s, so the two `IsMulCommutative.instCommRing` instances agree definitionally. -/
@[dart_ring_theorem]
theorem T_368 : P_8 R ∧ P_139 R → P_138 R := by
  dsimp [P_8, P_138, P_139]
  rintro ⟨hdom, hcomm, hJ⟩
  refine ⟨hcomm, hdom, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact hJ R inferInstance hdom

end DartLean
