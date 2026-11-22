module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Rings.R_135.Def

@[expose] public section

namespace DartLean

/-- `B_135 = S⁻¹R` is a domain: `S` avoids the zero divisors of the domain `R_135T`
(`S_135_le_nonZeroDivisors`). -/
noncomputable instance instIsDomain_B_135 {k : Type u} [Field k] (prm : R_135.FieldParam k) : IsDomain (B_135 prm) :=
  IsLocalization.isDomain_localization (M := S_135 prm) (S_135_le_nonZeroDivisors prm)

/-- **`PROP_000008` (domain) holds for `RING_000135`**: `R_135 = A_135 = ℚ + rad(B)` is a
`Subring` of the domain `B_135`, hence a domain (Mathlib's generic `Subring`-of-a-domain
instance). -/
@[dart_ring_property]
theorem P_8_R_135 (prm : R_135.Param.{u}) : P_8 (R_135 prm) := by
  dsimp [P_8, R_135]
  infer_instance

end DartLean
