module

public import DartLean.Slop.Idealization.SkewSquareZero
public import DartLean.Slop.Radicals.NilpotentsLemmas

/-! # Nilpotents of the skew square-zero ring

`SkewSquareZero.nilpotents_dual` computes the nilpotents of `Dual k` (the pairs `(0, b)`),
`SkewSquareZero.isNilpotent_iff_of_equiv_op` transports nilpotency along an isomorphism to an
opposite ring, and `SkewSquareZero.isNilpotent_iff_fst_eq_zero` handles `(Dual k)ᵐᵒᵖ`.
-/

@[expose] public section

namespace DartLean

namespace SkewSquareZero

/-- **Nilpotents of the pair ring `k ⋉ k`** (`(a, b)(c, d) = (ac, φ(a)d + bc)`) over a field `k`:
the pairs `(0, b)`. -/
theorem nilpotents_dual {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k] :
    nilpotents (Dual k) = {z | TrivSqZeroExt.fst z = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := k) (M := Twist k)

/-- Nilpotency transported along a ring isomorphism to an opposite ring. -/
theorem isNilpotent_iff_of_equiv_op {A B : Type*} [Ring A] [Ring B] (e : A ≃+* Bᵐᵒᵖ) (x : A) :
    IsNilpotent x ↔ IsNilpotent (e x).unop := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg (fun y => (e y).unop) hn
    simpa [map_pow, MulOpposite.unop_pow] using this
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    apply MulOpposite.unop_injective
    simpa [map_pow, MulOpposite.unop_pow] using hn

/-- **Nilpotents of the opposite pair ring**: transported along `A ≃+* (k ⋉ k)ᵐᵒᵖ`, `x` is
nilpotent iff the first coordinate of its image is `0`. -/
theorem isNilpotent_iff_fst_eq_zero {k : Type*} [Field k]
    [MulSemiringAction (Multiplicative ℕ) k] {A : Type*} [Ring A] (e : A ≃+* (Dual k)ᵐᵒᵖ)
    (x : A) : IsNilpotent x ↔ TrivSqZeroExt.fst (e x).unop = 0 := by
  rw [isNilpotent_iff_of_equiv_op e x]
  exact Set.ext_iff.mp (nilpotents_dual (k := k)) (e x).unop

end SkewSquareZero

end DartLean
