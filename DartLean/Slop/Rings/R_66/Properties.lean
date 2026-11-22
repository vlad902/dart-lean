module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_66.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Rings.R_66.MatrixPrincipal
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_37.Def
public import Mathlib.Algebra.GroupWithZero.Idempotent

@[expose] public section

/-! # `R_66`: ring-property facts

Proofs of `P_m` facts about `R_66` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `PROP_000003` ("simple") holds for `RING_000066`: `A₁(ℚ)` is a simple ring in characteristic
zero (DART cites Lam, *Lectures on Modules and Rings*, p. 45). -/
@[dart_ring_property]
theorem P_3_R_66 : P_3 R_66 := R_66_isSimpleRing

end

section

/-! `PROP_000064` ("Noetherian") holds for `RING_000066` on both sides.  The left statement is the
Hilbert basis theorem for `A₁(ℚ) = ℚ[y][x; d/dy]` (`R_66_isNoetherianRing`); the right one follows
from the anti-automorphism `x ↔ y` (`R_66_ringEquivOp`).  DART's citation is McConnell & Robson,
*Noncommutative Noetherian Rings*, p. 250. -/

/-- `PROP_000064` for `RING_000066`, **left** — see the note above. -/
@[dart_ring_property]
theorem P_64_left_R_66 : P_64.left R_66 := R_66_isNoetherianRing

/-- `PROP_000064` for `RING_000066`, **right** — see the note above. -/
@[dart_ring_property]
theorem P_64_right_R_66 : P_64.right R_66 := R_66_isNoetherianRing_op

end

section

/-! ### `PROP_000066` (principal ideal ring) for `RING_000066` and `M₂(RING_000066)`

`A₁(ℚ)` is not a left principal ideal ring (Stafford's non-principal left ideal,
McConnell–Robson 7.11.8), but `M₂(A₁(ℚ))` is (McConnell–Robson 7.11.7), see
`DartLean/Slop/Rings/R_66/MatrixPrincipal.lean`. -/



@[dart_ring_property]
theorem not_P_66_left_R_66 : ¬ P_66.left R_66 := R_66.not_isPrincipalIdealRing

@[dart_ring_property]
theorem not_P_66_right_R_66 : ¬ P_66.right R_66 := fun h =>
  not_P_66_left_R_66 ((R_66_left_iff_right P_66).2 h)

theorem P_66_left_matrix_R_66 : P_66.left (Matrix (Fin 2) (Fin 2) R_66) :=
  R_66.isPrincipalIdealRing_matrix

end

section

/-! ### `PROP_000067` (Bézout) for `RING_000066` and `M₂(RING_000066)`

`A₁(ℚ)` is not left Bézout (Stafford's non-principal f.g. left ideal, McConnell–Robson 7.11.8),
but `M₂(A₁(ℚ))` is (McConnell–Robson 7.11.7), see
`DartLean/Slop/Rings/R_66/MatrixPrincipal.lean`. -/



@[dart_ring_property]
theorem not_P_67_left_R_66 : ¬ P_67.left R_66 := R_66.not_isBezout

@[dart_ring_property]
theorem not_P_67_right_R_66 : ¬ P_67.right R_66 := fun h =>
  not_P_67_left_R_66 ((R_66_left_iff_right P_67).2 h)

theorem P_67_left_matrix_R_66 : P_67.left (Matrix (Fin 2) (Fin 2) R_66) :=
  R_66.isBezout_matrix

end

section

/-- `ℚ⟨x, y⟩` is countable (words in two letters with rational coefficients). -/
theorem countable_WeylFree : Countable WeylFree := by
  have h1 : Countable (FreeMonoid (Fin 2)) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

/-- `A₁(ℚ)` is countable, being a quotient of the countable ring `ℚ⟨x, y⟩`. -/
@[dart_ring_property]
theorem P_149_R_66 : P_149 R_66 := by
  dsimp [P_149]
  have := countable_WeylFree
  exact R_66.mk_surjective.countable

end

section

/-! ### `RING_000066` (first Weyl algebra) is involutive (`PROP_000163`)

`σ(a) = unop (opHom a)` is the anti-automorphism swapping the generators `x ↔ y`
(`R_66.opHom`); `σ ∘ σ = opInv ∘ opHom = id`. -/

/-- The star structure `a ↦ (opHom a).unop` on `R_66` makes it involutive. -/
@[dart_ring_property]
theorem P_163_R_66 : P_163 R_66 := ⟨{
  star a := (R_66.opHom a).unop
  star_involutive a := by
    change (R_66.opHom (R_66.opHom a).unop).unop = a
    exact congrArg (fun f : R_66 →ₐ[ℚ] R_66 => f a) R_66.opInv_comp_opHom
  star_mul a b := by
    change (R_66.opHom (a * b)).unop = (R_66.opHom b).unop * (R_66.opHom a).unop
    rw [map_mul]
    rfl
  star_add a b := by
    change (R_66.opHom (a + b)).unop = (R_66.opHom a).unop + (R_66.opHom b).unop
    rw [map_add]
    rfl }⟩

end

/-- **`PROP_000037` (strongly connected) for `RING_000066`**. -/
@[dart_ring_property]
theorem P_37_R_66 : P_37 R_66 := by
  have := R_66_isDomain
  exact fun _ he => IsIdempotentElem.iff_eq_zero_or_one.mp he

end DartLean
