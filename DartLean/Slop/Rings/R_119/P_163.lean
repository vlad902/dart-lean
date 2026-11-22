module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_119.Def

@[expose] public section

namespace DartLean

/-- The relabelling of the two generators that the involution of `RING_000119` uses: `x ↔ y`. -/
private def R_119Swap : Fin 2 → Fin 2 := ![1, 0]

private theorem R_119Swap_involutive : Function.Involutive R_119Swap := by
  intro i
  fin_cases i <;> rfl

private theorem R_119_revHom_X0 :
    FreeAlgebraStar.revHom R_119.Rel R_119Swap R_119.X0 = MulOpposite.op R_119.y := by
  rw [R_119.X0, FreeAlgebraStar.revHom_ι]
  rfl

private theorem R_119_revHom_Y0 :
    FreeAlgebraStar.revHom R_119.Rel R_119Swap R_119.Y0 = MulOpposite.op R_119.x := by
  rw [R_119.Y0, FreeAlgebraStar.revHom_ι]
  rfl

/-- `RING_000119` (the Toeplitz–Jacobson algebra `ℚ⟨x, y⟩/(xy - 1)`) is **involutive**
(`PROP_000163`), by DART's own reason: *"The map interchanging `x` and `y`"*.

The map meant is the anti-automorphism `τ` with `τ x = y`, `τ y = x` — word reversal composed
with the swap of the two generators.  Note that reversal *alone* does **not** descend here: it
would send the relation `x·y = 1` to `y·x = 1`, which is exactly the identity that fails in this
ring (`R_119.y_mul_x_ne_one`).  With the swap it does: `τ(x·y) = τ(y)·τ(x) = x·y = 1`.  And `τ` is
involutive because the swap is. -/
@[dart_ring_property]
theorem P_163_R_119 : P_163 R_119 := by
  dsimp [P_163, R_119]
  refine ⟨FreeAlgebraStar.starRing R_119.Rel R_119Swap ?_ R_119Swap_involutive⟩
  rintro _ _ ⟨⟩
  rw [map_mul, map_one, R_119_revHom_X0, R_119_revHom_Y0, ← MulOpposite.op_mul, R_119.x_mul_y,
    MulOpposite.op_one]

end DartLean
