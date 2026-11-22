module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

-- `RING_000199` is `M_2(ℍ[X])`, exact (`n = 2` fixed by DART). `ℍ[X]` is
-- `Polynomial (Quaternion ℝ)`.
@[implicit_reducible]
def R_199 := Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))

noncomputable instance : Ring R_199 := Matrix.instRing

instance : Nontrivial R_199 := inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))))

-- DART lists no cardinality or Krull dimension for `M_2(ℍ[X])`, so no
-- `R_199_card_eq` / `R_199_krullDim_eq` is added (and `ringKrullDim` would need
-- `[CommSemiring R]` anyway, which this noncommutative matrix ring doesn't have).

attribute [dart_ring] R_199

end DartLean
