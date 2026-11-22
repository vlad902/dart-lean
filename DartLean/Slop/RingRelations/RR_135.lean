module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_103.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000135`: `RING_000103` (Hochster's connected, nondomain, locally-domain ring) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_135 : SubringOf R_103 R_174 :=
  subringOf_R_174_of_ratHom (algebraMap ℚ (MonoidAlgebra ℚ M_103))

end DartLean
