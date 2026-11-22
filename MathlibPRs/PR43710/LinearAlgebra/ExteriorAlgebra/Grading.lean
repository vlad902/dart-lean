/-
Copyright (c) 2021 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Delta of mathlib4 PR #43710 on `Mathlib/LinearAlgebra/ExteriorAlgebra/Grading.lean`
-/

@[expose] public section

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (R M)

open scoped DirectSum

/-- Projection from `ExteriorAlgebra` to exterior power. -/
def toExteriorPower (i : ℕ) : ExteriorAlgebra R M →ₗ[R] (⋀[R]^i M) :=
    (DFinsupp.lapply i).comp (GradedAlgebra.liftι R M).toLinearMap

lemma toExteriorPower_eq (i : ℕ) (x : ⋀[R]^i M) : toExteriorPower R M i x = x := by
  simp [toExteriorPower, GradedAlgebra.liftι_eq]

end ExteriorAlgebra
