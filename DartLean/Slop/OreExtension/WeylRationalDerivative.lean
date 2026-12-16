module

public import DartLean.Slop.OreExtension.WeylAlgebraField
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.RingTheory.Derivation.Localization

@[expose] public section

/-! # Extending the Weyl coefficient derivation to rational functions -/

namespace DartLean.WeylK

open Polynomial

variable (K : Type*) [Field K]

/-- Ordinary differentiation extends from `K[X]` to the rational function field. -/
noncomputable def rationalDerivative : RingDerivation (RatFunc K) :=
  RingDerivation.ofDerivation
    (((Algebra.linearMap (Polynomial K) (RatFunc K)).compDer
      (Polynomial.derivative' (R := K))).extendOfIsLocalization (nonZeroDivisors (Polynomial K)))

@[simp]
theorem rationalDerivative_algebraMap (p : Polynomial K) :
    rationalDerivative K (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) (dq K p) :=
  Derivation.extendOfIsLocalization_algebraMap (nonZeroDivisors (Polynomial K))
    ((Algebra.linearMap (Polynomial K) (RatFunc K)).compDer
      (Polynomial.derivative' (R := K))) p

end DartLean.WeylK
