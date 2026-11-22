module

public import DartLean.Slop.RingProperties.P_163.Def
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

namespace DartLean

/-! # Every group algebra over a commutative ring is involutive

`k[G] → k[G]`, `∑ aᵍ g ↦ ∑ aᵍ g⁻¹`, is an involutive anti-automorphism of the group algebra of
any group `G` over any commutative ring `k`: on group elements `(gh)⁻¹ = h⁻¹g⁻¹` reverses the
product, and the coefficients commute, so the whole map is anti-multiplicative.

This is DART's stated reason for `PROP_000163` on every group-ring entry of the table (e.g.
`RING_000157` = `𝔽₂[S₄]`, *"There's a canonical one defined by `g ↦ g⁻¹`"*).

The construction is `MonoidAlgebra.lift` of the monoid homomorphism `g ↦ op (g⁻¹)` into
`k[G]ᵐᵒᵖ`; `star_mul` and `star_add` are then just `map_mul`/`map_add` read through
`MulOpposite.unop`, and involutivity is one `MonoidAlgebra.induction_on`.
-/

namespace MonoidAlgebraStar

variable (k M : Type*) [CommSemiring k] [Monoid M] (θ : M →* Mᵐᵒᵖ)

/-- `m ↦ op (θ m)`, a monoid homomorphism `M →* (k[M])ᵐᵒᵖ`, for `θ` an anti-endomorphism of the
monoid `M` (a homomorphism `M →* Mᵐᵒᵖ`). -/
noncomputable def ofOp : M →* (MonoidAlgebra k M)ᵐᵒᵖ where
  toFun m := MulOpposite.op (MonoidAlgebra.of k M (θ m).unop)
  map_one' := by
    rw [show ((θ 1).unop : M) = 1 by rw [map_one]; rfl, map_one, MulOpposite.op_one]
  map_mul' a b := by
    rw [show ((θ (a * b)).unop : M) = (θ b).unop * (θ a).unop by rw [map_mul]; rfl, map_mul,
      MulOpposite.op_mul]

/-- The `k`-algebra homomorphism `k[M] →ₐ[k] (k[M])ᵐᵒᵖ` induced by the monoid anti-endomorphism
`θ`. -/
noncomputable def revAlgHom : MonoidAlgebra k M →ₐ[k] (MonoidAlgebra k M)ᵐᵒᵖ :=
  MonoidAlgebra.lift k _ M (ofOp k M θ)

@[simp] theorem revAlgHom_of (m : M) :
    revAlgHom k M θ (MonoidAlgebra.of k M m)
      = MulOpposite.op (MonoidAlgebra.of k M (θ m).unop) :=
  MonoidAlgebra.lift_of _ m

variable {k M θ}

/-- `∑ aₘ m ↦ ∑ aₘ θ(m)`. -/
noncomputable def rev (x : MonoidAlgebra k M) : MonoidAlgebra k M :=
  MulOpposite.unop (revAlgHom k M θ x)

@[simp] theorem rev_of (m : M) :
    rev (θ := θ) (MonoidAlgebra.of k M m) = MonoidAlgebra.of k M (θ m).unop := by
  rw [rev, revAlgHom_of, MulOpposite.unop_op]

theorem rev_zero : rev (θ := θ) (0 : MonoidAlgebra k M) = 0 := by
  rw [rev, map_zero, MulOpposite.unop_zero]

theorem rev_one : rev (θ := θ) (1 : MonoidAlgebra k M) = 1 := by
  rw [rev, map_one, MulOpposite.unop_one]

theorem rev_add (x y : MonoidAlgebra k M) :
    rev (θ := θ) (x + y) = rev (θ := θ) x + rev (θ := θ) y := by
  rw [rev, rev, rev, map_add, MulOpposite.unop_add]

theorem rev_smul (r : k) (x : MonoidAlgebra k M) :
    rev (θ := θ) (r • x) = r • rev (θ := θ) x := by
  rw [rev, rev, map_smul, MulOpposite.unop_smul]

theorem rev_mul (x y : MonoidAlgebra k M) :
    rev (θ := θ) (x * y) = rev (θ := θ) y * rev (θ := θ) x := by
  rw [rev, rev, rev, map_mul, MulOpposite.unop_mul]

theorem rev_algebraMap (r : k) :
    rev (θ := θ) (algebraMap k (MonoidAlgebra k M) r) = algebraMap k (MonoidAlgebra k M) r := by
  rw [rev, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

theorem rev_involutive (hθ : ∀ m : M, (θ (θ m).unop).unop = m) :
    Function.Involutive (rev (θ := θ) : MonoidAlgebra k M → MonoidAlgebra k M) := by
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of m => rw [rev_of, rev_of, hθ m]
  | add x y hx hy => rw [rev_add, rev_add, hx, hy]
  | smul r x hx => rw [rev_smul, rev_smul, hx]

/-- **An involutive anti-endomorphism of a monoid `M` makes `k[M]` involutive**, for any
commutative `k`. -/
@[instance_reducible]
noncomputable def starRing (hθ : ∀ m : M, (θ (θ m).unop).unop = m) :
    StarRing (MonoidAlgebra k M) where
  star := (rev (θ := θ) : MonoidAlgebra k M → MonoidAlgebra k M)
  star_involutive := rev_involutive hθ
  star_mul := rev_mul
  star_add := rev_add

end MonoidAlgebraStar

namespace GroupAlgebraStar

variable (k G : Type*) [CommSemiring k] [Group G]

/-- `g ↦ op (g⁻¹)`, the inversion anti-automorphism of a group. -/
def invOp : G →* Gᵐᵒᵖ where
  toFun g := MulOpposite.op g⁻¹
  map_one' := by rw [inv_one, MulOpposite.op_one]
  map_mul' g h := by rw [mul_inv_rev, MulOpposite.op_mul]

theorem invOp_involutive (g : G) : ((invOp G) ((invOp G) g).unop).unop = g := by
  change (g⁻¹)⁻¹ = g
  rw [inv_inv]

/-- **A group algebra over a commutative ring is involutive**: `g ↦ g⁻¹` extended by linearity is
an involutive anti-automorphism.  This is DART's stated reason for `PROP_000163` on every group
ring in the table (e.g. `RING_000157` = `𝔽₂[S₄]`). -/
@[instance_reducible]
noncomputable def starRing : StarRing (MonoidAlgebra k G) :=
  MonoidAlgebraStar.starRing (θ := invOp G) (invOp_involutive (G := G))

end GroupAlgebraStar

/-- **`PROP_000163` ("involutive") holds for every group algebra `k[G]` with `k` commutative.** -/
theorem P_163_monoidAlgebra (k G : Type*) [CommRing k] [Group G] :
    P_163 (MonoidAlgebra k G) :=
  ⟨GroupAlgebraStar.starRing k G⟩

end DartLean
