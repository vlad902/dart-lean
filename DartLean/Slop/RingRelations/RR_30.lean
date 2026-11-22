module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000030`: `RING_000167` (`ℤ[x_0, x_1, x_2, …]`) `SUBRING_OF` `RING_000088`
(`ℝ[x_1, x_2, x_3, …]`). The map is coefficientwise `ℤ ↪ ℝ`. -/
@[dart_ring_rel]
theorem RR_30 : SubringOf R_167 R_88 :=
  ⟨MvPolynomial.map (Int.castRingHom ℝ), MvPolynomial.map_injective _ Int.cast_injective⟩

end DartLean
