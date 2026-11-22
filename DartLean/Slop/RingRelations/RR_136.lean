module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_100.Def
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000136`: `RING_000100` (Nagata's Noetherian infinite Krull dimension ring)
`SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`), for every choice of DaRT's partition parameter.
An instance of `subringOf_R_174_of_ratHom` (every countable `ℚ`-algebra embeds in `RCFM_ω(ℚ)`). -/
@[dart_ring_rel]
theorem RR_136 : ∀ prm : R_100.Param, SubringOf (R_100 prm) R_174 := by
  intro prm
  have : Countable R_100Poly := Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  have : Countable (R_100 prm) :=
    (IsLocalization.mk'_surjective (S_100 prm) (S := R_100 prm)).countable
  exact subringOf_R_174_of_ratHom
    ((algebraMap R_100Poly (R_100 prm)).comp (algebraMap ℚ R_100Poly))

end DartLean
