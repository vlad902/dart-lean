module

public import Mathlib.Algebra.MvPolynomial.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_167 := MvPolynomial ℕ ℤ

noncomputable instance : CommRing R_167 := by unfold R_167; infer_instance

instance : Nontrivial R_167 := inferInstanceAs (Nontrivial (MvPolynomial ℕ ℤ))

attribute [dart_ring] R_167

end DartLean
