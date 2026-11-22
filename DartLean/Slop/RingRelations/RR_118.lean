module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.FreeAlgebraSurjective
public import DartLean.Slop.Rings.R_166.Def
public import DartLean.Slop.Rings.R_167.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000118`: `RING_000167` (`ℤ[x₀, x₁, …]`) `IMAGE_OF` `RING_000166`
(`ℤ⟨x₀, x₁, …⟩`). Abelianization `ι i ↦ X i`. -/
@[dart_ring_rel]
theorem RR_118 : ImageOf R_167 R_166 :=
  ⟨(FreeAlgebra.lift ℤ (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) :
      FreeAlgebra ℤ ℕ →+* MvPolynomial ℕ ℤ),
    RingRelations.freeAlgebra_lift_X_surjective ℤ ℕ⟩

end DartLean
