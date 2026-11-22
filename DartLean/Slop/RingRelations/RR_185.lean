module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000185`: `RING_000005` (`ℍ`) `IMAGE_OF` `RING_000198` (`ℍ[x]`). The constant-term
map `Polynomial.constantCoeff` is a ring hom even for a noncommutative base ring (it is `eval` at
`0`, and `(p*q).coeff 0 = p.coeff 0 * q.coeff 0` needs no commutativity), and it is surjective
(`Polynomial.constantCoeff_surjective`, via `C`). -/
@[dart_ring_rel]
theorem RR_185 : ImageOf R_5 R_198 :=
  ⟨Polynomial.constantCoeff, Polynomial.constantCoeff_surjective⟩

end DartLean
