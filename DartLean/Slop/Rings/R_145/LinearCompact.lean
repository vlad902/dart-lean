module

public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.Rings.R_145.Def

@[expose] public section

noncomputable section

namespace DartLean

variable {prm : R_145.Param}

/-- **`R_145` is not linearly compact.**

Linear compactness of a ring descends along surjective ring homomorphisms
(`IsLinearlyCompact.ofRingHom_surjective`, Zelinsky Prop. 2), and `R_145` surjects onto
`R_144`.  But `R_144` is a *domain*, and a linearly compact commutative domain is local
(`isLocalRing_of_isLinearlyCompact`, the idempotent-free core of Brandal 2.9), whereas
`R_144` has the two distinct maximal ideals `M144`, `M144sec` (`R_144_not_isLocalRing`). -/
theorem R_145_not_isLinearlyCompact : ¬ IsLinearlyCompact (R_145 prm) (R_145 prm) := fun h =>
  R_144_not_isLocalRing
    (isLocalRing_of_isLinearlyCompact
      (h.ofRingHom_surjective _ fstHom145_surjective))

end DartLean
