module

public import DartLean.Slop.Injectivity.MininjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100590` — simple-injective (L) ∧ nonzero socle (L) ⟹ nonzero socle (R)

**Proof.**  A left simple-injective ring is left mininjective (every map from a minimal left
ideal into `R` has simple image, so it is a right multiplication).  In a left mininjective ring,
if `Rk` is a minimal left ideal and `kr ≠ 0`, then `x ↦ xr` is an isomorphism `Rk → Rkr`, and its
inverse extends to right multiplication by some `s`, so `k = krs ∈ krR`; hence `kR` is a minimal
right ideal and `soc(_R R) ⊆ soc(R_R)` (`MinInjHelpers.op_mem_socle`).  This is the mirror of
W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Mathematics 158,
Cambridge University Press, 2003, Theorem 2.21(a),(c) (DaRT `PUB_000034`).  The same argument
with left P-injectivity is `T_100591`.
-/

variable {R : Type u} [Ring R]

/-- **T_100590** (side codes `2:107 ∧ 2:100 ⟹ 3:100`): *left simple-injective ∧ nonzero left socle
⟹ nonzero right socle.* -/
@[dart_ring_theorem]
theorem T_100590 : P_107.left R ∧ P_100.left R → P_100.right R := fun ⟨h107, h100⟩ =>
  MinInjHelpers.P_100_right_of_minInjective (MinInjKasch.minInjective_of_P_107 h107) h100

/-- **T_100590, mirror** (`3:107 ∧ 3:100 ⟹ 2:100`). -/
theorem T_100590_right : P_107.right R ∧ P_100.right R → P_100.left R := fun h =>
  T_100590 (R := Rᵐᵒᵖ) h |> P_100.well_defined (RingEquiv.opOp R).symm

end DartLean
