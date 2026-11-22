module

public import DartLean.Slop.Rings.R_151.Coordinates
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-- `RING_000151` (`𝔸_ℚ`) has **essential socle** (`PROP_000101`, `has_on_left = true`).

DART's reason: *"socle `ℝ ⊕ (⊕ ℚ_p)`"*.  Every coordinate idempotent generates a minimal ideal
(`R_151.isAtom_span_finIdem`, `R_151.isAtom_span_infIdem`), so all of them lie in the socle; and
every nonzero ideal contains one, because a nonzero adele multiplies into a coordinate idempotent
(`R_151.exists_mul_eq_coordIdem`).  Hence the socle meets every nonzero ideal. -/
@[dart_ring_property]
theorem P_101_left_R_151 : P_101.left R_151 := by
  refine P_101.well_defined R_151.equiv.symm ?_
  intro K hK
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  rcases R_151.exists_mul_eq_coordIdem hx0 with ⟨v, y, hy⟩ | ⟨v, y, hy⟩
  · intro hc
    refine R_151.finIdem_ne_zero v ((Submodule.eq_bot_iff _).mp hc _ ?_)
    exact Submodule.mem_inf.mpr ⟨R_151.finIdem_mem_socle v, hy ▸ Ideal.mul_mem_right y K hxK⟩
  · intro hc
    refine R_151.infIdem_ne_zero v ((Submodule.eq_bot_iff _).mp hc _ ?_)
    exact Submodule.mem_inf.mpr ⟨R_151.infIdem_mem_socle v, hy ▸ Ideal.mul_mem_right y K hxK⟩

end DartLean
