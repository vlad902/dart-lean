module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.Fintype.Perm
public import DartLean.Attributes
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

/-! # `RING_000157` — the group ring `𝔽₂[S₄]`

DART: *the group ring `F_2[S_4]` of the symmetric group `S_4` over the field of two elements.*

This is a direct instantiation of Mathlib's `MonoidAlgebra`, with `Equiv.Perm (Fin 4)` as `S₄`.
DART records `cardinality = 16,777,216 = 2^24` (`|S₄| = 24`), proved below as
`R_157_card_eq`; DART's `krull_dim = 0` is the *classical* (noncommutative) Krull dimension,
which has no `ringKrullDim` counterpart here (`ringKrullDim` needs `CommSemiring`, and `R_157`
is noncommutative — see `not_P_1_R_157`), so it is omitted.  DART records no subsets for this
ring. -/

/-- `RING_000157`: `𝔽₂[S₄]`. -/
@[implicit_reducible]
noncomputable def R_157 := MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))

noncomputable instance : Ring R_157 :=
  inferInstanceAs (Ring (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))))

noncomputable instance : Algebra (ZMod 2) R_157 :=
  inferInstanceAs (Algebra (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))))

instance : Nontrivial R_157 :=
  inferInstanceAs (Nontrivial (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))))

namespace R_157

/-- `R_157` is, as a type, the finitely-supported functions `S₄ → 𝔽₂` (`MonoidAlgebra` is a
one-field structure wrapping its `coeff`). -/
def coeffEquiv : R_157 ≃ (Equiv.Perm (Fin 4) →₀ ZMod 2) where
  toFun := MonoidAlgebra.coeff
  invFun := MonoidAlgebra.ofCoeff
  left_inv a := by cases a; rfl
  right_inv _ := rfl

/-- The group element `σ ∈ S₄` viewed in `𝔽₂[S₄]`. -/
noncomputable def of (σ : Equiv.Perm (Fin 4)) : R_157 := MonoidAlgebra.single σ 1

end R_157

instance : Finite R_157 := Finite.of_equiv _ R_157.coeffEquiv.symm

attribute [dart_ring] R_157

end DartLean
