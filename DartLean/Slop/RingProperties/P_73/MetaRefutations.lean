module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_49.Properties
public import DartLean.Slop.Rings.R_100190.AdicSquareZeroWitness
public import DartLean.Slop.RingProperties.P_73.Meta
public import DartLean.Slop.Rings.R_100001.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Triangular.TriangularCorner
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_73`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- **`MP_13` fails for `P_73`** (nonsingular).  DART-unrecorded.  Witness: the domain
`R = ℤ + ℤX + X²ℚ[X]` completed at `(2)` (`DartLean/Slop/Rings/R_100190/AdicSquareZeroWitness.lean`): `X² ∈ 2ⁿR`
for every `n` while `X ∉ 2R`, so the image of `X` is a nonzero square-zero element of `R̂`, which a
commutative nonsingular ring cannot have.  (A cheap non-Noetherian substitute for Nagata's
analytically ramified local domain.) -/
@[dart_metaproperty]
theorem not_MP_13_P_73.{u} : ¬ MP_13.{u} P_73 :=
  R_100190.not_MP_13_of_domain_sq_zero
    (fun _ _ _ => isLeftNonsingular_of_isReduced inferInstance)
    (fun _ _ hB z hz => eq_zero_of_isCentral_mul_self_eq_zero hB (fun r => mul_comm r z) hz)

/-- **`MP_7` fails for `P_73` (left nonsingular).**  DART-unrecorded.  `[[ℝ, R_49], [0, R_49]]` is left
nonsingular (`Triangular.isLeftNonsingular_of_faithful`), but its corner `e₂₂ R e₂₂ ≅ R_49 =
ℝ[x]/(x²)` is not (`not_P_73_left_R_49`). -/
@[dart_metaproperty]
theorem not_MP_7_P_73.{v} : ¬ MP_7.{v} P_73 :=
  (Triangular.cornerOf_B (A := ℝ) (B := R_49) (N := R_49)).not_MP_7
    (P_73.ulift_iff.mpr R_100001.isLeftNonsingular_T)
    (fun h => not_P_73_left_R_49 (P_73.ulift_iff.mp h))

end DartLean
