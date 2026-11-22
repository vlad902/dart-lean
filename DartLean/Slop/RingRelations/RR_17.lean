module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.FreeAlgebraSurjective
public import DartLean.Slop.Rings.R_79.Def
public import DartLean.Slop.Rings.R_166.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000017`: `RING_000079` (Cohn's non-IBN ring `ℤ⟨A, B⟩/(AB = I₂, BA = I₃)`)
`IMAGE_OF` `RING_000166` (`ℤ⟨x₀, x₁, …⟩`). Send the countably many generators onto the twelve
generators of `F_79` along a surjection `ℕ → Gen_79`, then take the quotient `π_79`. -/
@[dart_ring_rel]
theorem RR_17 : ImageOf R_79 R_166 := by
  obtain ⟨g, hg⟩ := exists_surjective_nat Gen_79
  exact ⟨π_79.comp (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ g) : FreeAlgebra ℤ ℕ →+* F_79),
    π_79_surjective.comp (RingRelations.freeAlgebra_lift_ι_comp_surjective hg)⟩

end DartLean
