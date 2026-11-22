module

public import DartLean.Slop.Rings.R_100190.AdicSquareZeroWitness
public import DartLean.RingProperties.P_10.Def
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_10` -/

namespace DartLean

/-- **`MP_13` fails for `P_10`** (reduced).  DART-unrecorded.  Witness: the domain
`R = ℤ + ℤX + X²ℚ[X]` completed at `(2)` (`DartLean/Slop/Rings/R_100190/AdicSquareZeroWitness.lean`): `X² ∈ 2ⁿR`
for every `n` while `X ∉ 2R`, so the image of `X` is a nonzero square-zero element of `R̂`, which a
commutative reduced ring cannot have.  (A cheap non-Noetherian substitute for Nagata's
analytically ramified local domain.) -/
@[dart_metaproperty]
theorem not_MP_13_P_10.{u} : ¬ MP_13.{u} P_10 :=
  R_100190.not_MP_13_of_domain_sq_zero
    (fun A _ _ => (inferInstance : IsReduced A))
    (fun B _ hB z hz => (hB : IsReduced B).eq_zero z ⟨2, by rw [sq]; exact hz⟩)

end DartLean
