module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_199.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000189`: `RING_000198` (`ℍ[X]`) `SUBRING_OF` `RING_000199` (`M_2(ℍ[X])`),
via the scalar/diagonal embedding into `Matrix (Fin 2) (Fin 2) R_198`. -/
@[dart_ring_rel]
theorem RR_189 : SubringOf R_198 R_199 := MatrixPatterns.subringOf (by norm_num)

end DartLean
