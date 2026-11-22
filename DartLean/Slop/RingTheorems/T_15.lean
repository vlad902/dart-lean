module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.RingProperties.P_12.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000015`: a division ring is strongly regular (von Neumann regular and reduced).

`IsDivisionRing.toDivisionRing` upgrades the hypothesis to a genuine `DivisionRing R` whose
multiplication is the ambient one, after which `a = a * a⁻¹ * a` is `mul_inv_cancel₀` and
`IsReduced R` is inferred (via `DivisionRing.isDomain`). -/
@[dart_ring_theorem]
theorem T_15 : P_2 R → P_12 R := by
  dsimp [P_2, P_12]
  intro h
  let _ := h.toDivisionRing
  refine ⟨fun a ↦ ⟨a⁻¹, ?_⟩, inferInstance⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [mul_inv_cancel₀ ha, one_mul]

end DartLean
