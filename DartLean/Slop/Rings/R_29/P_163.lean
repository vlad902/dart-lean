module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_29.Def

@[expose] public section

namespace DartLean

/-- `RING_000029` (Osofsky's `32`-element ring) is **involutive** (`PROP_000163`): reflection in
the antidiagonal, `[[a, n], [0, b]] ↦ [[b, n], [0, a]]`, is an involutive anti-automorphism.  It
is an anti-automorphism precisely because the two corner rings coincide (`ℤ/(4)`, commutative) and
the bimodule `(2)/(4) ≅ ℤ/(2)` is balanced — both `ℤ/(4)`-actions on it are reduction mod `2`
followed by multiplication in the commutative ring `ℤ/(2)`.  See `Triangular.starRing`. -/
@[dart_ring_property]
theorem P_163_R_29 : P_163 R_29 := by
  dsimp [P_163]
  refine ⟨Triangular.starRing (A := ZMod 4) (N := R_29N) (fun a a' => mul_comm a a') ?_⟩
  intro a n
  rw [R_29N.op_smul_def, R_29N.smul_def]
  exact op_smul_eq_smul _ _

end DartLean
