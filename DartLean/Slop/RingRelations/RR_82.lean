module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_175.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000082`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000175`
(`ℚ[x, x⁻¹]`, Laurent polynomials). The map is Mathlib's `Polynomial.toLaurent`. -/
@[dart_ring_rel]
theorem RR_82 : SubringOf R_7 R_175 :=
  ⟨Polynomial.toLaurent, Polynomial.toLaurent_injective⟩

end DartLean
