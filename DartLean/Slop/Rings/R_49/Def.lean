module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Artinian.Module
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.RingTheory.DualNumber

@[expose] public section

/-!
# `RING_000049 = ℝ[x]/(x²)`

The ring `R_49` and its nilpotent `ε`.
-/

open Cardinal

namespace DartLean

-- `RING_000049` is $\mathbb R[x]/(x^2)$, i.e. the dual numbers over `ℝ` (`DualNumber ℝ =
-- TrivSqZeroExt ℝ ℝ`) — exact type, no representative choice.
@[implicit_reducible]
def R_49 := DualNumber ℝ

instance : CommRing R_49 := by unfold R_49; infer_instance

instance : Algebra ℝ R_49 := by unfold R_49; infer_instance

instance : Module.Finite ℝ R_49 := by
  unfold R_49; exact inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))

instance : IsArtinianRing R_49 := IsArtinianRing.of_finite ℝ R_49

instance : Nontrivial R_49 := by unfold R_49; infer_instance

attribute [dart_ring] R_49

section

open DualNumber TrivSqZeroExt

/-! ## The nilpotent `ε` of `RING_000049 = ℝ[x]/(x²) = ℝ[ε]`

`R_49` is *definitionally* `DualNumber ℝ`, so all of mathlib's `DualNumber` API applies; this
section only records the transported names used by the property files (`P_11`, `P_73`, `P_142`,
`P_129`). -/

/-- The class of `x` in `R_49 = ℝ[x]/(x²)`, i.e. `ε ∈ ℝ[ε]`. -/
def eps_49 : R_49 := (ε : DualNumber ℝ)

theorem eps_49_ne_zero : eps_49 ≠ 0 := by
  intro h
  have h1 : TrivSqZeroExt.snd (ε : DualNumber ℝ) = TrivSqZeroExt.snd (0 : DualNumber ℝ) :=
    congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

@[simp] theorem eps_49_mul_eps_49 : eps_49 * eps_49 = 0 :=
  DualNumber.eps_mul_eps (R := ℝ)

theorem R_49_not_isReduced : ¬ IsReduced R_49 := fun h ↦
  eps_49_ne_zero (h.eq_zero eps_49 ⟨2, by rw [pow_two, eps_49_mul_eps_49]⟩)

theorem R_49_not_isField : ¬ IsField R_49 := fun h ↦
  R_49_not_isReduced (by let := h.toField; infer_instance)

/-- The ideal lattice of `ℝ[ε]` is the chain `⊥ ⊂ (ε) ⊂ ⊤` (mathlib's
`DualNumber.ideal_trichotomy`). -/
theorem R_49_ideal_trichotomy (I : Ideal R_49) :
    I = ⊥ ∨ I = Ideal.span {eps_49} ∨ I = ⊤ :=
  DualNumber.ideal_trichotomy (K := ℝ) I

theorem span_eps_49_ne_bot : Ideal.span {eps_49} ≠ ⊥ := by
  intro h
  exact eps_49_ne_zero (by simpa [h] using Ideal.mem_span_singleton_self eps_49)

end

end DartLean
