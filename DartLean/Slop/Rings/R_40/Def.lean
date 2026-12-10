module

public import DartLean.Slop.Rings.R_54.Def
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DartLean

/-! # DART `RING_000040`: a non-simple-injective matrix ring `M₂(R_54)`

DART's description: "Non-simple-injective matrix ring", `R = M_2(R_54)`, where `R_54` is Clark's
uniserial ring `T(ℤ_(2), ℚ/ℤ_(2))`.  Source: Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003),
Example 6.21 p. 144 (`CITE_000767`). -/

/-- DART `RING_000040`: `M₂(R_54)`. -/
@[implicit_reducible]
noncomputable def R_40 := Matrix (Fin 2) (Fin 2) R_54

noncomputable instance : Ring R_40 :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) R_54))

instance : Nontrivial R_40 :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) R_54))

attribute [dart_ring] R_40

end DartLean
