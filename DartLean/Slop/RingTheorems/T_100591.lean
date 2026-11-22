module

public import DartLean.Slop.Injectivity.MininjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100591` — P-injective (L) ∧ nonzero socle (L) ⟹ nonzero socle (R)

**Proof.**  A left P-injective ring is left mininjective (a minimal left ideal is principal).
In a left mininjective ring `soc(_R R) ⊆ soc(R_R)` (`MinInjHelpers.op_mem_socle`; see `T_100590`
for the argument), the mirror of W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Mathematics 158, Cambridge University Press, 2003, Theorem 2.21(a),(c)
(DaRT `PUB_000034`).  P-injective and simple-injective are incomparable, so T_100590 and T_100591 are two
separate DaRT rows sharing one lemma.
-/

variable {R : Type u} [Ring R]

/-- **T_100591** (side codes `2:95 ∧ 2:100 ⟹ 3:100`): *left P-injective ∧ nonzero left socle
⟹ nonzero right socle.* -/
@[dart_ring_theorem]
theorem T_100591 : P_95.left R ∧ P_100.left R → P_100.right R := fun ⟨h95, h100⟩ =>
  MinInjHelpers.P_100_right_of_minInjective (MinInjKasch.minInjective_of_P_95 h95) h100

/-- **T_100591, mirror** (`3:95 ∧ 3:100 ⟹ 2:100`). -/
theorem T_100591_right : P_95.right R ∧ P_100.right R → P_100.left R := fun h =>
  T_100591 (R := Rᵐᵒᵖ) h |> P_100.well_defined (RingEquiv.opOp R).symm

end DartLean
