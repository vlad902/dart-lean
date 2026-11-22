module

public import DartLean.Slop.Rings.R_208.Def

@[expose] public section

namespace DartLean

/-- Each factor `Rₙ = ℚ[x, y₁, …, yₙ]/(xy₁, …, xyₙ)` of `RING_000208` is Noetherian: `Poly208 n`
is a finitely-generated polynomial ring over the Noetherian ring `ℚ[x]` (`Polynomial.isNoetherianRing`
composed with `MvPolynomial.isNoetherianRing`, an automatic instance since `Fin n` is finite), and
Noetherianness passes to the quotient `Factor208 n` along the surjective quotient map. This is the
fact DART's own reason text for `RING_000208` asserts (`DartLean/Slop/Rings/R_208/Def.lean`:
*"`Rᵢ` is Noetherian, hence coherent"*) but that was never packaged as a Lean instance. -/
theorem factor208_isNoetherianRing (n : ℕ) : IsNoetherianRing (Factor208 n) :=
  isNoetherianRing_of_surjective (Poly208 n) (Factor208 n) (Ideal.Quotient.mk (I_208 n))
    Ideal.Quotient.mk_surjective

end DartLean
