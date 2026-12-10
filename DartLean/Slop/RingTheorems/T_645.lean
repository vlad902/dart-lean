module

public import DartLean.Slop.Injectivity.MininjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_645` — right mininjective ∧ nonzero right socle ⟹ nonzero left socle

DaRT `LOG_000645` (`CITE_000757`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 2.21 (DaRT `PUB_000034`).  Side codes
`3:179 ∧ 3:100 ⟹ 2:100`, read as `.right`/`.left`; not symmetric, so the engine also applies the
left mirror `T_645_left`.  Subsumes `T_100590` and `T_100591`; the proof is the same
(`MinInjHelpers.P_100_right_of_minInjective`). -/

variable {R : Type u} [Ring R]

/-- **T_645** (`3:179 ∧ 3:100 ⟹ 2:100`): *right mininjective ∧ nonzero right socle ⟹ nonzero left
socle.* -/
@[dart_ring_theorem]
theorem T_645 : P_179.right R ∧ P_100.right R → P_100.left R := fun h =>
  MinInjHelpers.P_100_right_of_minInjective (R := Rᵐᵒᵖ) h.1 h.2
    |> P_100.well_defined (RingEquiv.opOp R).symm

/-- **T_645, mirror** (`2:179 ∧ 2:100 ⟹ 3:100`). -/
theorem T_645_left : P_179.left R ∧ P_100.left R → P_100.right R := fun h =>
  MinInjHelpers.P_100_right_of_minInjective h.1 h.2

end DartLean
