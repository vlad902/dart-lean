module

public import DartLean.Slop.Rings.R_216.Basic
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_155.TrivSqZeroExt

@[expose] public section

/-! # `R_216 = 𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²`: ring-property facts

Only `P_1` and `P_155` are recorded; the rest of the property table follows from these by the
rule base. -/

namespace DartLean

/-- `𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²` is commutative. -/
@[dart_ring_property]
theorem P_1_R_216 : P_1 R_216 := by
  dsimp [P_1, R_216]
  infer_instance

/-- **`R_216` is Armendariz** (`PROP_000155`): `R_216 ≅ 𝔽₂ ⋉ 𝔽₂⁴` (`R_216.ringEquiv`), a trivial
extension of a field (`P_155_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_155_R_216 : P_155 R_216 :=
  P_155.well_defined R_216.ringEquiv.symm P_155_trivSqZeroExt

end DartLean
