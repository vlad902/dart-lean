module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.Attributes
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

/-! # `RING_000117`: `ℚ[ℚ]`

DART: *"The group ring of the group `(ℚ, +)` over the field `ℚ`."* (`CITE_000345`.)

Formalized as `AddMonoidAlgebra ℚ ℚ` — the `ℚ`-algebra of finitely supported functions `ℚ → ℚ`
under convolution, i.e. finite `ℚ`-combinations of symbols `x^q`, `q ∈ ℚ`.

It is a commutative domain (`UniqueSums ℚ` gives `NoZeroDivisors`), countably infinite, and DART
records classical Krull dimension `1`, Jacobson radical `{0}`, and (all consequences of being a
domain) nilpotents `{0}`, zero divisors `{0}`, idempotents `{0, 1}`.

The Krull dimension is proved in `Dimension.lean` (`R_117_krullDim_eq`) and the Jacobson
radical in `Subsets.lean` (`R_117_jacobson_eq`); `P_153_R_117` (in `Properties.lean`) proves that `ℚ[ℚ]` is an almost
Dedekind domain.  The shared level-tower presentation `ℚ[ℚ] = ⋃_N ℚ[(1/N)ℤ]` lives in
`DartLean/Slop/Rings/R_117/RatGroupAlgebraLevels.lean`. -/

/-- `RING_000117`: the group ring `ℚ[ℚ]`. -/
@[implicit_reducible]
noncomputable def R_117 := AddMonoidAlgebra ℚ ℚ

noncomputable instance : CommRing R_117 := by unfold R_117; infer_instance

instance : IsDomain R_117 := by unfold R_117; infer_instance

instance : Countable R_117 := by
  unfold R_117
  exact Function.Injective.countable (f := AddMonoidAlgebra.coeff)
    (fun a b h => AddMonoidAlgebra.ext h)

instance : Infinite R_117 := by
  unfold R_117
  refine Infinite.of_injective (fun q : ℚ => (AddMonoidAlgebra.single q (1 : ℚ))) ?_
  intro a b h
  have hc := congrArg AddMonoidAlgebra.coeff h
  simp only [AddMonoidAlgebra.coeff_single] at hc
  exact Finsupp.single_left_injective one_ne_zero hc

attribute [dart_ring] R_117

end DartLean
