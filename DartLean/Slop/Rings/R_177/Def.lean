module

public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

namespace DartLean

-- `RING_000177` is $\prod_{i=0}^\infty \mathbb Q$, the countable product of copies of `ℚ`.
@[implicit_reducible]
def R_177 := (ℕ → ℚ)

instance : CommRing R_177 := by unfold R_177; infer_instance

instance : Nontrivial R_177 := by unfold R_177; infer_instance

-- `R_177` is von Neumann regular: every `f` has a pointwise pseudo-inverse `g` with `f*g*f=f`
-- (choosing `f i⁻¹` where `f i ≠ 0`, and anything where `f i = 0`). This is what drives Krull
-- dimension `0` below: quotients of a von Neumann regular ring by a prime ideal are fields.
theorem R_177_vnreg (f : R_177) : ∃ g : R_177, f * g * f = f := by
  classical
  refine ⟨fun i => if f i = 0 then 0 else (f i)⁻¹, ?_⟩
  funext i
  change f i * (if f i = 0 then 0 else (f i)⁻¹) * f i = f i
  by_cases h : f i = 0
  · rw [ite_eq_left h, h]; ring
  · rw [ite_eq_right h, mul_inv_cancel₀ h, one_mul]

attribute [dart_ring] R_177

end DartLean
