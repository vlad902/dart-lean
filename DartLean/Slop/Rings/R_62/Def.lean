module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000062`: the trivial extension `T(ℚ, V)`

DaRT: *Let `V` be a `ℚ`-vector space of countably infinite dimension, and consider the trivial
extension `T(ℚ, V)`.*

`V` is a parameter, so `R_62` is an explicit function of `R_62.Param`, the type of all such
spaces; every cell below is stated for an arbitrary `prm`.  (All of them are isomorphic to
`ℚ^(ℕ)`, but the statement does not depend on that.)
`T(ℚ, V) = ℚ ⊕ V` with `(a, m)(a', m')= (aa', a·m' + a'·m)` is Mathlib's `TrivSqZeroExt`.

`R_62.Param` carries DaRT's hypothesis and nothing else: `V` is a `ℚ`-vector space with
`dim V = ℵ₀`. -/

/-- DaRT's parameter for `RING_000062`: a `ℚ`-vector space of countably infinite dimension. -/
structure R_62.Param where
  /-- The `ℚ`-vector space. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module ℚ V]
  /-- `V` has countably infinite dimension. -/
  rank_eq : Module.rank ℚ V = Cardinal.aleph0

attribute [instance] R_62.Param.addCommGroup R_62.Param.module

/-- Vacuity guard: an empty `Param` would make every cell about `R_62` vacuously true.  Witness:
`ℚ^(ℕ)`, whose standard basis is indexed by `ℕ`. -/
instance R_62.Param.nonempty : Nonempty R_62.Param.{u} :=
  ⟨{ V := ULift.{u} ℕ →₀ ℚ
     rank_eq := by
       rw [rank_finsupp_self, Cardinal.mk_eq_aleph0, Cardinal.lift_aleph0] }⟩

/-- `V` is not finite dimensional. -/
theorem R_62.Param.not_finiteDimensional (prm : R_62.Param.{u}) : ¬ FiniteDimensional ℚ prm.V :=
  fun h => (Module.rank_lt_aleph0_iff.mpr h).ne prm.rank_eq

/-- `V` is countable: it is `ℚ^(ι)` for a basis index `ι` of cardinality `ℵ₀`. -/
instance R_62.Param.countable (prm : R_62.Param.{u}) : Countable prm.V := by
  let b := Module.Free.chooseBasis ℚ prm.V
  have : Countable (Module.Free.ChooseBasisIndex ℚ prm.V) := by
    rw [← Cardinal.mk_le_aleph0_iff, b.mk_eq_rank'', prm.rank_eq]
  exact b.repr.toEquiv.injective.countable

/-- `ℚ` acts on `V` on the right through `ℚᵐᵒᵖ ≃+* ℚ`: the bimodule of the trivial extension is
the symmetric one. -/
noncomputable instance (prm : R_62.Param.{u}) : Module ℚᵐᵒᵖ prm.V :=
  Module.compHom _ ((RingEquiv.toOpposite ℚ).symm.toRingHom)

instance (prm : R_62.Param.{u}) : IsCentralScalar ℚ prm.V := ⟨fun _ _ => rfl⟩

/-- **DART `RING_000062`**: the trivial extension `T(ℚ, V) = ℚ ⊕ V` of `ℚ` by a `ℚ`-vector space
of countably infinite dimension, with `V² = 0`. -/
@[implicit_reducible]
def R_62 (prm : R_62.Param.{u}) : Type u := TrivSqZeroExt ℚ prm.V

noncomputable instance (prm : R_62.Param.{u}) : CommRing (R_62 prm) :=
  inferInstanceAs (CommRing (TrivSqZeroExt ℚ prm.V))

instance (prm : R_62.Param.{u}) : Nontrivial (R_62 prm) :=
  inferInstanceAs (Nontrivial (TrivSqZeroExt ℚ prm.V))

attribute [dart_ring] R_62

end DartLean
