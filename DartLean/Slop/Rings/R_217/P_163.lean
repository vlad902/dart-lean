module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_217.Def

@[expose] public section

namespace DartLean

/-- `RING_000217` (`T_2(𝔽_2)`) is **involutive** (`PROP_000163`): reflection in the antidiagonal,
`[[a, n], [0, b]] ↦ [[b, n], [0, a]]`, is an involutive anti-automorphism.  The two corner rings
coincide (`𝔽_2`, commutative) and the bimodule is balanced — both `𝔽_2`-actions on it are
multiplication in `𝔽_2`.  See `Triangular.starRing`. -/
@[dart_ring_property]
theorem P_163_R_217 : P_163 R_217 := by
  dsimp [P_163]
  refine ⟨Triangular.starRing (A := ZMod 2) (N := R_217N) (fun a a' => mul_comm a a') ?_⟩
  intro a n
  exact op_smul_eq_smul _ _

end DartLean
