module

public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.RingProperties.P_145.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000371`: "ring is field ===> ring is Goldman domain".

`P_54` is `IsField R`; `P_145` ("Goldman domain"/G-domain) asks for a commutative domain whose
field of fractions is `R[u⁻¹]` for some `u ≠ 0`, i.e. `IsLocalization.Away u (FractionRing R)`.

Proof: a field is commutative and a domain, and it *is* its own field of fractions — for
`M = R⁰` with `0 ∉ M` the localization map `R → FractionRing R` is bijective
(`IsField.localization_map_bijective`), so `IsLocalization.away_of_isUnit_of_bijective` gives
`Away u` for any unit `u`; take `u = 1`. So the witness is the degenerate one, `K = R[1⁻¹] = R`.

Both properties are symmetric (commutativity is bundled by the `ofIsMulCommutative` /
`ofCommRingProperty` wrappers), so no handedness question arises. -/
@[dart_ring_theorem]
theorem T_371 : P_54 R → P_145 R := by
  dsimp [P_54, P_145]
  intro hfield
  have hcomm : IsMulCommutative R := ⟨⟨hfield.mul_comm⟩⟩
  refine ⟨hcomm, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : Field R := hfield.toField
  refine ⟨inferInstance, 1, one_ne_zero, ?_⟩
  exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
    (IsField.localization_map_bijective (M := nonZeroDivisors R) (by simp) hfield)

end DartLean
