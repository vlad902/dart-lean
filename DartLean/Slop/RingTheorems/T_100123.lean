module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.ChainConditions.CampsDicks

@[expose] public section

universe u

namespace DartLean

/-! # `T_100123` — finite left uniform dimension + right Kasch ⟹ semilocal

**Citation** (`T_100123/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Proposition 5.55, p. 119, resting on R. Camps and W. Dicks,
*On semilocal rings*, Israel J. Math. 81 (1993) 203–211, Theorem 1 / Theorem 3.

**Statement vs. entry.**  Same as the entry.  The engine
(`CampsDicks.isSemisimpleRing_quotient_jacobson_of_udim`) is stronger: finite left uniform
dimension + "every left-regular element is a unit" already gives semilocal; right Kasch is used
only to make left-regular elements right invertible, and finite uniform dimension (Dedekind
finiteness) upgrades that to a unit.

Proof: `CampsDicks.isSemisimpleRing_quotient_jacobson_of_kasch_right` (Camps–Dicks' measure
argument with `μ r = udim l(r)`, `l(a) ⊕ l(1 - a b) ≤ l(a - a b a)`). -/

variable {R : Type u} [Ring R]

/-- **T_100123** (N&Y Prop. 5.55): finite left uniform dimension ∧ right Kasch ⟹ semilocal. -/
@[dart_ring_theorem]
theorem T_100123 : P_85.left R ∧ P_81.right R → P_24 R := fun ⟨h85, h81⟩ => by
  have := CampsDicks.isSemisimpleRing_quotient_jacobson_of_kasch_right h85 h81
  exact (inferInstance : IsArtinianRing (R ⧸ Ring.jacobson R))

end DartLean
