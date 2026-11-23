module

public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingTheorems.T_270
public import Mathlib.RingTheory.Artinian.Algebra

@[expose] public section

/-! # A local finite group algebra over a field is uniform

If `G` is finite and `k[G]` is local (e.g. `k` of characteristic `p` and `G` a `p`-group), then
`k[G]` is quasi-Frobenius (`GroupAlgebraFrobenius.P_19_monoidAlgebra`), so its left socle is
simple (`P_98_of_isLocalRing_of_P_19`); being Artinian, the socle is essential
(`isEssential_socle_of_isArtinianRing`), and a simple essential socle makes the ring left
uniform (`T_270`). -/

namespace DartLean

namespace GroupAlgebraUniform

/-- A local group algebra of a finite group over a field is **left uniform**. -/
theorem P_105_left_monoidAlgebra (k G : Type*) [Field k] [Group G] [Finite G]
    [IsLocalRing (MonoidAlgebra k G)] : P_105.left (MonoidAlgebra k G) := by
  have : IsArtinianRing (MonoidAlgebra k G) := IsArtinianRing.of_finite k _
  exact T_270 ⟨isEssential_socle_of_isArtinianRing _,
    P_98_of_isLocalRing_of_P_19 _ (GroupAlgebraFrobenius.P_19_monoidAlgebra k G)⟩

end GroupAlgebraUniform

end DartLean
