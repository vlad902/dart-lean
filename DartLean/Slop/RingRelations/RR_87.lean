module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.RegularRepresentation
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Rings.R_156.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000087`: `RING_000156` (division algebra with no anti-automorphism)
`SUBRING_OF` `RING_000012` (`Mₙ(ℚ)`).
DaRT's `RING_000012` is the family `Mₙ(ℚ)`, `n > 1`; `R_156` is `9`-dimensional over `ℚ`
(`finrank_R_156`), so the relation holds exactly when `9 ∣ n`: a unital embedding `R_156 → Mₙ(ℚ)`
makes `ℚⁿ` an `R_156`-vector space, so `9 ∣ n`, and conversely block-diagonal copies of the
regular representation embed it. It is stated for the concrete member `n = 9`.
The embedding is the left regular representation (`RegularRepresentation`). -/
@[dart_ring_rel]
theorem RR_87 : SubringOf R_156 (R_12 ⟨9, by norm_num⟩) :=
  RegularRepresentation.exists_injective_matrix_rat (A := R_156) (n := 9) (by norm_num)
    finrank_R_156

end DartLean
