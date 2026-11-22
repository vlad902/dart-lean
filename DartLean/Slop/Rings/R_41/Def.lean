module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import DartLean.Attributes
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace DartLean

/-! # `RING_000041` — the right-not-left Kasch ring

DART: *let `F₂` be the field of two elements, and `R` be the subring of matrices in `M₄(F₂)` of
the form*
```
⎡a 0 b c⎤
⎢0 a 0 d⎥
⎢0 0 a 0⎥
⎣0 0 0 e⎦
```

Five free entries over `F₂`, so `|R| = 32` — exactly DART's recorded cardinality.  Closure under
multiplication is the computation

`M(a,b,c,d,e) · M(a',b',c',d',e') = M(aa', ab' + ba', ac' + ce', ad' + de', ee')`

(`R_41.mk_mul_mk` below).

DART records no subsets for this ring; its recorded dimensions are cardinality `32`
(`R_41_fintypeCard_eq`), composition length `5`, and classical Krull dimension `0` (not statable via
Mathlib's `ringKrullDim`, which needs a `CommSemiring`, since `R_41` is not commutative —
`R_41_not_forall_mul_comm`).
-/

open Matrix

/-- The matrix pattern cutting out `RING_000041` inside `M₄(F₂)`. -/
def R_41Mat (a b c d e : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![a, 0, b, c;
     0, a, 0, d;
     0, 0, a, 0;
     0, 0, 0, e]

theorem R_41Mat_injective {a b c d e a' b' c' d' e' : ZMod 2}
    (h : R_41Mat a b c d e = R_41Mat a' b' c' d' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 2
  · exact congrFun (congrFun h 0) 3
  · exact congrFun (congrFun h 1) 3
  · exact congrFun (congrFun h 3) 3

theorem R_41Mat_zero : R_41Mat 0 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem R_41Mat_one : R_41Mat 1 0 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R_41Mat]

theorem R_41Mat_add (a b c d e a' b' c' d' e' : ZMod 2) :
    R_41Mat a b c d e + R_41Mat a' b' c' d' e'
      = R_41Mat (a + a') (b + b') (c + c') (d + d') (e + e') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R_41Mat]

theorem R_41Mat_neg (a b c d e : ZMod 2) :
    -R_41Mat a b c d e = R_41Mat (-a) (-b) (-c) (-d) (-e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R_41Mat]

theorem R_41Mat_mul (a b c d e a' b' c' d' e' : ZMod 2) :
    R_41Mat a b c d e * R_41Mat a' b' c' d' e'
      = R_41Mat (a * a') (a * b' + b * a') (a * c' + c * e') (a * d' + d * e') (e * e') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R_41Mat, Matrix.mul_apply, Fin.sum_univ_four]

/-- `RING_000041` as a subring of `M₄(F₂)`. -/
def R_41Subring : Subring (Matrix (Fin 4) (Fin 4) (ZMod 2)) where
  carrier := {M | ∃ a b c d e : ZMod 2, M = R_41Mat a b c d e}
  zero_mem' := ⟨0, 0, 0, 0, 0, R_41Mat_zero.symm⟩
  one_mem' := ⟨1, 0, 0, 0, 1, R_41Mat_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, e, rfl⟩ ⟨a', b', c', d', e', rfl⟩
    exact ⟨_, _, _, _, _, R_41Mat_add ..⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, e, rfl⟩
    exact ⟨_, _, _, _, _, R_41Mat_neg ..⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, e, rfl⟩ ⟨a', b', c', d', e', rfl⟩
    exact ⟨_, _, _, _, _, R_41Mat_mul ..⟩

/-- **DART's `RING_000041`**: the right-not-left Kasch ring, a `32`-element subring of
`M₄(F₂)`. -/
@[implicit_reducible]
def R_41 := R_41Subring

instance : Ring R_41 := inferInstanceAs (Ring R_41Subring)

namespace R_41

/-- The element `[[a,0,b,c],[0,a,0,d],[0,0,a,0],[0,0,0,e]]` of `R_41`. -/
def mk (a b c d e : ZMod 2) : R_41 := ⟨R_41Mat a b c d e, ⟨a, b, c, d, e, rfl⟩⟩

theorem exists_mk (x : R_41) : ∃ a b c d e, x = mk a b c d e := by
  obtain ⟨M, a, b, c, d, e, rfl⟩ := x
  exact ⟨a, b, c, d, e, rfl⟩

theorem mk_injective {a b c d e a' b' c' d' e' : ZMod 2}
    (h : mk a b c d e = mk a' b' c' d' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' :=
  R_41Mat_injective (congrArg Subtype.val h)

@[simp] theorem mk_zero : mk 0 0 0 0 0 = 0 := Subtype.ext R_41Mat_zero
@[simp] theorem mk_one : mk 1 0 0 0 1 = 1 := Subtype.ext R_41Mat_one

theorem mk_add_mk (a b c d e a' b' c' d' e' : ZMod 2) :
    mk a b c d e + mk a' b' c' d' e'
      = mk (a + a') (b + b') (c + c') (d + d') (e + e') :=
  Subtype.ext (R_41Mat_add ..)

theorem mk_mul_mk (a b c d e a' b' c' d' e' : ZMod 2) :
    mk a b c d e * mk a' b' c' d' e'
      = mk (a * a') (a * b' + b * a') (a * c' + c * e') (a * d' + d * e') (e * e') :=
  Subtype.ext (R_41Mat_mul ..)

/-- `R_41` is parameterized by its five free entries. -/
def equivFive : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃ R_41 where
  toFun p := mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  invFun x := (x.val 0 0, x.val 0 2, x.val 0 3, x.val 1 3, x.val 3 3)
  left_inv p := by
    obtain ⟨a, b, c, d, e⟩ := p
    rfl
  right_inv x := by
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
    rfl

end R_41

instance : Fintype R_41 := Fintype.ofEquiv _ R_41.equivFive

instance : Finite R_41 := Finite.of_fintype _

instance : Nontrivial R_41 := by
  refine ⟨0, 1, ?_⟩
  rw [← R_41.mk_zero, ← R_41.mk_one]
  intro h
  exact one_ne_zero (α := ZMod 2) (R_41.mk_injective h).1.symm

/-- `R_41` is not commutative — DART's `is_commutative = false`. -/
theorem R_41_not_forall_mul_comm : ¬ ∀ x y : R_41, x * y = y * x := by
  intro h
  have := h (R_41.mk 1 0 0 0 0) (R_41.mk 0 0 1 0 0)
  rw [R_41.mk_mul_mk, R_41.mk_mul_mk] at this
  have h3 := (R_41.mk_injective this).2.2.1
  simp at h3

instance : IsArtinianRing R_41 := isArtinian_of_finite

instance : IsNoetherianRing R_41 := isNoetherian_of_finite _ _

attribute [dart_ring] R_41

end DartLean
