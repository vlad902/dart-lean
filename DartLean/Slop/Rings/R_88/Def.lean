module

public import Mathlib.Algebra.MvPolynomial.Basic
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal

namespace DartLean

/-- RING_000088: `ℝ[x₁, x₂, x₃, …]`, polynomials over `ℝ` in countably many indeterminates. -/
@[implicit_reducible]
def R_88 := MvPolynomial ℕ ℝ

noncomputable instance : CommRing R_88 := by unfold R_88; infer_instance

instance : Nontrivial R_88 := inferInstanceAs (Nontrivial (MvPolynomial ℕ ℝ))

attribute [dart_ring] R_88

end DartLean
