module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Polynomial.MvPolynomialFinTwoPolyEquiv
public import DartLean.Slop.Rings.R_207.Def
public import DartLean.Slop.Rings.R_7.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000212`: `RING_000207` (`ℚ[x,y]`) `POLYNOMIAL_RING_OF` `RING_000007` (`ℚ[x]`).
`mvPolyFinTwoEquiv ℚ : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ)` (`x ↦ X`, `y ↦ C X`)
is exactly `R_207 ≃+* R_7[X]`, since `R_7 := Polynomial ℚ`. -/
@[dart_ring_rel]
theorem RR_212 : PolynomialRingOf R_207 R_7 :=
  ⟨mvPolyFinTwoEquiv ℚ⟩

end DartLean
