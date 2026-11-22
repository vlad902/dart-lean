module

public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-! # `R_100017`: `M₂(B) × M₂(B)ᵐᵒᵖ`, `B = 𝔽₂Q`, `Q : 0 → 1, 0 → 2`

`B := 𝔽₂Q` for the quiver `Q : 0 → 1, 0 → 2` (DaRT's `1 → 2, 1 → 3`), realized as the subring `QB`
of `M₃(𝔽₂)` of matrices supported on the diagonal and the entries `(0,1)`, `(0,2)`;
`QC := M₂(B)`.  `R_100017 := QC × QCᵐᵒᵖ` is involutive (`Properties.lean`), while its full corner
`R_100018 = B × M₂(B)ᵐᵒᵖ` (`DartLean/Slop/Rings/R_100018/`) is not even anti-automorphic. -/

namespace DartLean

namespace R_100017

/-- `𝔽₂Q` for the quiver `0 → 1, 0 → 2` (a 5-dimensional basic hereditary algebra), realized as the
matrices in `M₃(𝔽₂)` supported on the diagonal and the entries `(0,1)`, `(0,2)`. -/
def QB : Subring (Matrix (Fin 3) (Fin 3) (ZMod 2)) where
  carrier := {x | x 1 0 = 0 ∧ x 2 0 = 0 ∧ x 1 2 = 0 ∧ x 2 1 = 0}
  mul_mem' := by
    rintro x y ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3, h4, k1, k2, k3, k4]
  one_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    simp [h1, h2, h3, h4, k1, k2, k3, k4]
  zero_mem' := by simp
  neg_mem' := by
    rintro x ⟨h1, h2, h3, h4⟩
    simp [h1, h2, h3, h4]

namespace QB

/-- The element `[[a, b, c], [0, d, 0], [0, 0, f]]`. -/
def mk (a b c d f : ZMod 2) : QB :=
  ⟨!![a, b, c; 0, d, 0; 0, 0, f], by simp [QB]⟩

theorem eq_mk (x : QB) : x = mk (x.val 0 0) (x.val 0 1) (x.val 0 2) (x.val 1 1) (x.val 2 2) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := x
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk, h1, h2, h3, h4]

theorem mk_mul (a b c d f a' b' c' d' f' : ZMod 2) :
    mk a b c d f * mk a' b' c' d' f' =
      mk (a * a') (a * b' + b * d') (a * c' + c * f') (d * d') (f * f') := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk]

theorem mk_eq_mk {a b c d f a' b' c' d' f' : ZMod 2} :
    mk a b c d f = mk a' b' c' d' f' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ f = f' := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [mk] using congrFun (congrFun h' 0) 0
    · simpa [mk] using congrFun (congrFun h' 0) 1
    · simpa [mk] using congrFun (congrFun h' 0) 2
    · simpa [mk] using congrFun (congrFun h' 1) 1
    · simpa [mk] using congrFun (congrFun h' 2) 2
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

theorem zero_eq_mk : (0 : QB) = mk 0 0 0 0 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk]

end QB

/-- `C := M₂(B)`. -/
abbrev QC := Matrix (Fin 2) (Fin 2) QB

end R_100017

/-- Ring `R_100017`: `M₂(B) × M₂(B)ᵐᵒᵖ`, `B = 𝔽₂Q`, `Q : 0 → 1, 0 → 2`. -/
abbrev R_100017 := R_100017.QC × R_100017.QCᵐᵒᵖ

end DartLean
