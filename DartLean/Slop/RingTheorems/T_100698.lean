module

public import DartLean.Slop.Annihilators.McCoyMatrixUnits

@[expose] public section

universe u

namespace DartLean

/-! # `T_100698` — Zorn ∧ McCoy (left or right) ⟹ NI

**Proof** (`McCoyMatrix.P_33_of_P_49_of_P_156`, in `McCoyMatrixUnits.lean`).  Zorn is
`I₀` with `J` nil.  If `R ⧸ J` had `x̄² = 0 ≠ x̄`, then `x₀ ∉ J` and `I₀` puts a nonzero idempotent
`c x₀` into `R x₀`; it is not in `J` (`J` is nil), so `ε = c̄ x̄` is a nonzero idempotent of `R ⧸ J`
in `(R ⧸ J) x̄`.  Camillo–Nielsen's Peirce pair built from `(ε, x̄)` (left: `(ε, ε c̄ (1 - ε), x̄)`;
right: `(h, (1 - h) ε c̄, x̄)`, `h = x̄ ε c̄`) lifts to `R` because idempotents lift modulo the nil
ideal `J`, and refutes left and right McCoy (`ExchangeMcCoy.not_P_156_left_of_matrixUnit`).  So
`R ⧸ J` is reduced, every nilpotent of `R` lies in `J`, and since `J` is nil the nilpotents are
exactly `J`: `R` is NI.  This is `T_100405`'s argument (exchange ∧ McCoy ⟹ quasi-duo) with the
exchange input replaced by `I₀` plus lifting modulo a nil radical; the proof shows more, namely
that in a Zorn McCoy ring the set of nilpotent elements equals `J(R)`.

**Citation.**  None: the proof is this project's own.  A search of
DaRT's publications for a source of this statement found none.
-/

/-- **T_100698**: a Zorn ring which is left or right McCoy is NI. -/
@[dart_ring_theorem]
theorem T_100698 {R : Type u} [Ring R] : P_49 R ∧ (P_156.left R ∨ P_156.right R) → P_33 R :=
  fun ⟨h49, hmc⟩ => McCoyMatrix.P_33_of_P_49_of_P_156 h49 hmc

end DartLean
