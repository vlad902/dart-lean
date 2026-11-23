module

public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.Rings.R_199.Def
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_3.Properties
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.Matrix.ICMatrixPID
public import DartLean.Slop.Rings.R_198.Properties
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_70.Meta

@[expose] public section

/-! # `R_199`: ring-property facts

Proofs of `P_m` facts about `R_199` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `PROP_000070` (hereditary) for `RING_000199`, `M₂(ℍ[X])`

`ℍ[X]` is hereditary on both sides (`P_70_left_R_198` / `P_70_right_R_198`), and hereditariness
passes to matrix rings (`MP_2_P_70`).  For the right-hand cell,
`RingProperty.right_matrix_of_MP_2` applies `MP_2_P_70` to `R_198ᵐᵒᵖ` and transports along
`RingEquiv.mopMatrix : M₂(Rᵐᵒᵖ) ≃+* M₂(R)ᵐᵒᵖ`. -/

@[dart_ring_property]
theorem P_70_left_R_199 : P_70.left R_199 :=
  MP_2_P_70 (R := R_198) 2 (by norm_num) P_70_left_R_198

end

section

open Polynomial MulOpposite

local notation "D" => Polynomial (Quaternion ℝ)

namespace R_199

/-- `e = E₀₀`. -/
noncomputable def e : Matrix (Fin 2) (Fin 2) D := !![1, 0; 0, 0]
/-- `f = E₀₀ + X E₁₀`. -/
noncomputable def f : Matrix (Fin 2) (Fin 2) D := !![1, 0; X, 0]
/-- `m = E₁₀`. -/
noncomputable def m : Matrix (Fin 2) (Fin 2) D := !![0, 0; 1, 0]
/-- The central scalar matrix `X · 1`. -/
noncomputable def c : Matrix (Fin 2) (Fin 2) D := !![X, 0; 0, X]

theorem e_idem : IsIdempotentElem e := by
  unfold IsIdempotentElem e; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem f_idem : IsIdempotentElem f := by
  unfold IsIdempotentElem f; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem X_mul_ne_one (p : D) : X * p ≠ 1 := by
  intro h
  have := congrArg (fun q : D => q.coeff 0) h
  simp at this

end R_199

end

section

/-- DART records `PROP_000149` (countable) as **false on both sides** for `RING_000199`
(`M₂(ℍ[X])`), with the reason "ring=3 lacks property=149 and is SUBRING_OF ring=199".

DART's stated route is `MP_3_P_149` (subrings) applied contrapositively to `R_3 = ℝ`, but that
structural link is *not* realised at the Lean level here: `ℝ ⊆ M₂(ℍ[X])` (as constant scalar
matrices) is not built as a `Subring R_199` anywhere in this repo.  Rather than bundle the subring
plus the `RingEquiv ↥S ≃+* R_3`, this reproduces DART's actual reasoning directly, as the same
chain of injections that the subring would encode:
`ℝ ↪ ℍ` (`algebraMap`, injective out of a division ring), `ℍ ↪ ℍ[X]` (`Polynomial.C`), and
`ℍ[X] ↪ M₂(ℍ[X])` (constant matrices).  Countability pulls back along each, so a countable
`R_199` would make `R_3 = ℝ` countable, contradicting `not_P_149_R_3` (`#ℝ = 𝔠`).

`P_149` is a `SymmetricRingProperty`, so this covers `has_on_left = has_on_right = false`. -/
@[dart_ring_property]
theorem not_P_149_R_199 : ¬ P_149 R_199 := by
  dsimp [P_149, R_199]
  intro h
  have h1 : Countable (Polynomial (Quaternion ℝ)) :=
    Function.Injective.countable
      (f := fun p : Polynomial (Quaternion ℝ) =>
        (Matrix.of fun _ _ => p : Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))))
      (fun p q hpq => by
        simpa using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ)) => M 0 0) hpq)
  have h2 : Countable (Quaternion ℝ) := Polynomial.C_injective.countable
  refine not_P_149_R_3 ?_
  dsimp [P_149, R_3]
  exact (algebraMap ℝ (Quaternion ℝ)).injective.countable

end

section

/-- **`R_199 = M₂(ℍ[X])` is an IC ring** (`PROP_000158`, recorded by DART as true on both sides,
`input` origin, citing Khurana–Lam, *Rings with internal cancellation*, J. Algebra **284** (2005),
Proposition 5.10: *"Since `D[x]` is a PRID, all modules in `P(D[x])` are free. By 5.7, this implies
that `D[x]` is stably IC, so `R = Mₙ(D[x])` is IC."*).

`ℍ[X]` is a (noncommutative) left principal ideal domain — `Polynomial.isPrincipalIdealRing`,
from the left division algorithm, the same input as `P_65_left_R_198` — so every submodule of
`ℍ[X]²`
is free of finite rank (`free_finite_submodule_pi`) and the rank count gives internal cancellation
for the module `ℍ[X]²`, hence for its endomorphism ring `M₂(ℍ[X])`
(`ic_matrix_of_isPrincipalIdealRing`).

Note that IC is not Morita invariant, so this cell genuinely cannot be reduced to `R_198`; and the
matrix size matters, since `R_201 = M₂(ℍ[X])[Y] ≅ M₂(ℍ[X, Y])` is *not* IC. -/
@[dart_ring_property]
theorem P_158_R_199 : P_158 R_199 := by
  have : IsPrincipalIdealRing (Polynomial (Quaternion ℝ)) :=
    Polynomial.isPrincipalIdealRing (Quaternion ℝ)
  exact ic_matrix_of_isPrincipalIdealRing (R := Polynomial (Quaternion ℝ)) 2

end

end DartLean
