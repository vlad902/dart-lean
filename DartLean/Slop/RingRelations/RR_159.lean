module

public import DartLean.Slop.RingRelations.RR_158

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000159`: `RING_000182` (`lim ℚ^{2ⁿ}`) `IMAGE_OF` `RING_000181`
(`lim T_{2ⁿ}(ℚ)`): the diagonal map `RR_158.Ψ : R_181 →+* R_182`, which has the right inverse
`RR_158.Φ` (DaRT's note: it is the quotient by the Jacobson radical; only surjectivity is
formalized here). -/
@[dart_ring_rel]
theorem RR_159 : ImageOf R_182 R_181 :=
  ⟨RR_158.Ψ, Function.RightInverse.surjective RR_158.Ψ_Φ⟩

end DartLean
