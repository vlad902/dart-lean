module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_1.P_6

@[expose] public section

namespace DartLean

/-- `ℤ` is not top regular (`PROP_000031`): `J(ℤ) = 0` (`P_6_R_1`), so top regularity would make
`ℤ` von Neumann regular, but `2 = 2 · y · 2` has no solution. -/
@[dart_ring_property]
theorem not_P_31_R_1 : ¬ P_31 R_1 := by
  intro h
  have hJ : Ring.jacobson R_1 = ⊥ := P_6_R_1
  obtain ⟨y', hy⟩ := h (Ideal.Quotient.mk (Ring.jacobson R_1) 2)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, hJ, Ideal.mem_bot] at hy
  have hy' : (2 : ℤ) - 2 * (show ℤ from y) * 2 = 0 := hy
  omega

end DartLean
