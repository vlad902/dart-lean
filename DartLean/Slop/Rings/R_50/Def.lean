module

public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import DartLean.Attributes
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal MvPolynomial
open scoped Pointwise

namespace DartLean

/-- The defining ideal of DART `RING_000050`: `(x², y², xz, yz, z² − xy) ⊆ ℝ[x, y, z]`. -/
noncomputable def I_50 : Ideal (MvPolynomial (Fin 3) ℝ) :=
  Ideal.span {X 0 ^ 2, X 1 ^ 2, X 0 * X 2, X 1 * X 2, X 2 ^ 2 - X 0 * X 1}

/-- Membership in `I_50` from an explicit representation in the five generators. -/
theorem mem_I_50 {f : MvPolynomial (Fin 3) ℝ} (a b c d e : MvPolynomial (Fin 3) ℝ)
    (h : f = a * X 0 ^ 2 + b * X 1 ^ 2 + c * (X 0 * X 2) + d * (X 1 * X 2)
      + e * (X 2 ^ 2 - X 0 * X 1)) : f ∈ I_50 := by
  subst h
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- `I_50` consists of polynomials with zero constant term. -/
theorem I_50_le_ker : I_50 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 3 → ℝ)) := by
  rw [I_50, Ideal.span_le]
  rintro f (rfl | rfl | rfl | rfl | rfl) <;> simp [RingHom.mem_ker]

theorem I_50_ne_top : I_50 ≠ ⊤ := by
  intro h
  have h1 : (1 : MvPolynomial (Fin 3) ℝ) ∈ I_50 := h ▸ Submodule.mem_top
  have := I_50_le_ker h1
  simp [RingHom.mem_ker] at this

/-- DART `RING_000050`, the local Artinian ring `ℝ[x, y, z]/(x², y², xz, yz, z² − xy)`. -/
@[implicit_reducible]
noncomputable def R_50 := MvPolynomial (Fin 3) ℝ ⧸ I_50

noncomputable instance : CommRing R_50 := by unfold R_50; infer_instance

instance : Nontrivial R_50 := by
  unfold R_50
  exact Ideal.Quotient.nontrivial_iff.mpr I_50_ne_top

/-- The residue map `ℝ[x, y, z] → R_50`. -/
noncomputable def π_50 : MvPolynomial (Fin 3) ℝ →+* R_50 := Ideal.Quotient.mk I_50

/-- Evaluation at the origin descends to `R_50 → ℝ`; its kernel is the maximal ideal. -/
noncomputable def ev_50 : R_50 →+* ℝ :=
  Ideal.Quotient.lift I_50 (MvPolynomial.eval (0 : Fin 3 → ℝ)) fun _ ha ↦ I_50_le_ker ha

@[simp]
theorem ev_50_π (f : MvPolynomial (Fin 3) ℝ) : ev_50 (π_50 f) = MvPolynomial.eval 0 f := rfl

theorem ev_50_surjective : Function.Surjective ev_50 :=
  fun r ↦ ⟨π_50 (C r), by simp⟩

theorem π_50_surjective : Function.Surjective π_50 := Ideal.Quotient.mk_surjective

/-- Every cubic monomial in `x, y, z` lies in `I_50`: the maximal ideal has cube zero. -/
theorem X_mul_X_mul_X_mem_I_50 (i j k : Fin 3) : X i * X j * X k ∈ I_50 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
      | (refine mem_I_50 (X 0) 0 0 0 0 ?_; ring1)
      | (refine mem_I_50 (X 1) 0 0 0 0 ?_; ring1)
      | (refine mem_I_50 (X 2) 0 0 0 0 ?_; ring1)
      | (refine mem_I_50 0 (X 0) 0 0 0 ?_; ring1)
      | (refine mem_I_50 0 (X 1) 0 0 0 ?_; ring1)
      | (refine mem_I_50 0 (X 2) 0 0 0 ?_; ring1)
      | (refine mem_I_50 0 0 (X 1) 0 0 ?_; ring1)
      | (refine mem_I_50 0 0 (X 2) 0 0 ?_; ring1)
      | (refine mem_I_50 0 0 0 (X 2) 0 ?_; ring1)
      | (refine mem_I_50 0 0 (X 1) 0 (X 2) ?_; ring1)

theorem span_X_pow_three_le_I_50 :
    (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ))) ^ 3 ≤ I_50 := by
  have h : (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ))) ^ 3
      = Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ) *
        Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ) *
        Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)) := by
    rw [pow_succ, pow_succ, pow_one, Ideal.span_mul_span, Ideal.span_mul_span]
  rw [h, Ideal.span_le]
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
  exact X_mul_X_mul_X_mem_I_50 i j k

/-- The kernel of `ev_50` is a nil ideal: `R_50` is local with nilpotent maximal ideal. -/
theorem R_50_isNilpotent_of_ev_eq_zero {x : R_50} (hx : ev_50 x = 0) : IsNilpotent x := by
  obtain ⟨f, rfl⟩ := π_50_surjective x
  refine ⟨3, ?_⟩
  have hf : f ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)) :=
    mem_span_X_of_eval_zero hx
  have : f ^ 3 ∈ I_50 := span_X_pow_three_le_I_50 (Ideal.pow_mem_pow hf 3)
  rw [← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr this

theorem R_50_ker_ev_isMaximal : (RingHom.ker ev_50).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ ev_50_surjective

attribute [dart_ring] R_50

end DartLean
