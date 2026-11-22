module

public import DartLean.RingProperties.P_42.Def
public import DartLean.RingProperties.P_44.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Stably finite ⟹ IBN: `IsStablyFiniteRing` + `Nontrivial` ⟹ `RankCondition` ⟹
`InvariantBasisNumber`, `Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber` /
`Mathlib.LinearAlgebra.InvariantBasisNumber`. The `[Nontrivial R]` hypothesis is necessary, not
just an artifact of the Mathlib proof: without it the statement is false, witnessed by the zero
ring, which is vacuously stably finite (every `Matrix (Fin n) (Fin n) R` is a subsingleton monoid,
so Dedekind-finiteness holds trivially) yet fails `InvariantBasisNumber` (`Fin n → R` is a
subsingleton for every `n`, so a linear equiv `(Fin 1 → R) ≃ₗ[R] Fin 2 → R` exists despite
`1 ≠ 2`). -/
@[dart_ring_theorem]
theorem T_108 [Nontrivial R] : P_42 R → P_44 R := by
  dsimp [P_42, P_44]
  intro h
  infer_instance

end DartLean
