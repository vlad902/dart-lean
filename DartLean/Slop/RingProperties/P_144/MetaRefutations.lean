module

public import DartLean.Slop.RingProperties.P_144.FreeAlgebraImage
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_157.Properties
public import DartLean.Slop.Rings.R_86.P_144
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_100243.T2Compressible
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_144`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- DaRT: `PROP_000144` does not satisfy `METAPROP_000002`, example `RING_000086` (Bergman,
*Some examples of non-compressible rings*, Comm. Algebra 12 (1984), §2; `CITE_000132`):
`R_86` is compressible (`P_144_R_86`) but `M₂(R_86)` is not (`not_P_144_matrix_R_86`). -/
@[dart_metaproperty]
theorem not_MP_2_P_144.{u} : ¬ MP_2.{u} P_144 :=
  (MatrixPatterns.matrixRingOf (B := R_86) (n := 2) (by norm_num)).not_MP_2
    (P_144.ulift_iff.mpr P_144_R_86)
    (fun h => not_P_144_matrix_R_86 (P_144.ulift_iff.mp h))

/-- **Quotients — REFUTED**: `RING_000157 = 𝔽₂[S₄]` is a quotient of the free `ℤ`-algebra on its
underlying set (`imageOf_freeAlgebraInt`), a domain and hence abelian and compressible
(`P_144_freeAlgebraInt`), while `R_157` is not compressible (`not_P_144_R_157`). -/
@[dart_metaproperty]
theorem not_MP_4_P_144.{u} : ¬ MP_4.{u} P_144 :=
  (imageOf_freeAlgebraInt R_157).not_MP_4 (P_144.ulift_iff.mpr (P_144_freeAlgebraInt _))
    (fun h => not_P_144_R_157 (P_144.ulift_iff.mp h))

/-- **`I`-adic completion — REFUTED** (DART-unrecorded).  `T₂(K[X])` (`K = ULift ℚ`) is
compressible (`R_100243.P_144_T2`), but its completion at `I = [[0, K[X]], [0, (X)]]`,
`≅ [[K[X], K⟦X⟧], [0, K⟦X⟧]]`, is not: at `ê = E₂₂` the element `Σ Xⁱ` of the corner `K⟦X⟧`
is central there but not a compression of the centre `K[X]`
(`R_100243.not_P_144_completion`). -/
@[dart_metaproperty]
theorem not_MP_13_P_144.{u} : ¬ MP_13.{u} P_144 := fun h =>
  R_100243.not_P_144_completion (K := ULift.{u} ℚ)
    (h _ R_100243.I_ne_top R_100243.P_144_T2)

end DartLean
