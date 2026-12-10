module

public import DartLean.Slop.RingProperties.P_51.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

namespace P51

/-! # A ring whose commutators square to zero is a PI ring

DART records the identity `(xy - yx)² = 0` verbatim as its `PROP_000051` witness for
`RING_000110` (*"satisfies `(xy-yx)^2=0`"*). The witness polynomial is `[x₀, x₁]² =
(x₀x₁ - x₁x₀)(x₀x₁ - x₁x₀)`, expanded into the four length-`4` words `x₀x₁x₀x₁`, `x₀x₁x₁x₀`,
`x₁x₀x₀x₁`, `x₁x₀x₁x₀`. Since all four words already have the *same* length, monicity — some
coefficient-`1` word of maximal length in the support — is immediate: any of them works. -/

private noncomputable def commSq : FreeIntAlgebra 2 :=
  MonoidAlgebra.single
      (FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1)) (1 : ℤ)
    - MonoidAlgebra.single
        (FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 1 * FreeMonoid.of 0)) (1 : ℤ)
    - MonoidAlgebra.single
        (FreeMonoid.of 1 * FreeMonoid.of 0 * (FreeMonoid.of 0 * FreeMonoid.of 1)) (1 : ℤ)
    + MonoidAlgebra.single
        (FreeMonoid.of 1 * FreeMonoid.of 0 * (FreeMonoid.of 1 * FreeMonoid.of 0)) (1 : ℤ)

private theorem w0110_ne_w0101 :
    (FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 1 * FreeMonoid.of 0) :
        FreeMonoid (Fin 2))
      ≠ FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1) :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

private theorem w1001_ne_w0101 :
    (FreeMonoid.of 1 * FreeMonoid.of 0 * (FreeMonoid.of 0 * FreeMonoid.of 1) :
        FreeMonoid (Fin 2))
      ≠ FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1) :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

private theorem w1010_ne_w0101 :
    (FreeMonoid.of 1 * FreeMonoid.of 0 * (FreeMonoid.of 1 * FreeMonoid.of 0) :
        FreeMonoid (Fin 2))
      ≠ FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1) :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

private theorem coeff_commSq :
    commSq.coeff (FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1)) = 1 := by
  classical
  simp only [commSq, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply,
    ite_eq_right w0110_ne_w0101, ite_eq_right w1001_ne_w0101, ite_eq_right w1010_ne_w0101]
  simp

/-- `commSq` is monic: every word in its support is one of the four (equal-length) words above,
each of length `4`, matching the length of the coefficient-`1` word `x₀x₁x₀x₁`. -/
private theorem commSq_monic :
    ∀ v ∈ commSq.coeff.support,
      v.toList.length ≤
        (FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1) :
          FreeMonoid (Fin 2)).toList.length := by
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  by_cases h0101 : v = FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 0 * FreeMonoid.of 1)
  · subst h0101; exact le_rfl
  by_cases h0110 : v = FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 1 * FreeMonoid.of 0)
  · subst h0110; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  by_cases h1001 : v = FreeMonoid.of 1 * FreeMonoid.of 0 * (FreeMonoid.of 0 * FreeMonoid.of 1)
  · subst h1001; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  by_cases h1010 : v = FreeMonoid.of 1 * FreeMonoid.of 0 * (FreeMonoid.of 1 * FreeMonoid.of 0)
  · subst h1010; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  · classical
    refine absurd ?_ hv
    simp only [commSq, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
      Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply,
      ite_eq_right (Ne.symm h0101), ite_eq_right (Ne.symm h0110), ite_eq_right (Ne.symm h1001),
      ite_eq_right (Ne.symm h1010)]
    ring

private theorem evalPI_commSq {R : Type u} [Ring R] (r : Fin 2 → R) :
    evalPI r commSq = (r 0 * r 1 - r 1 * r 0) * (r 0 * r 1 - r 1 * r 0) := by
  simp only [evalPI, commSq, Fin.isValue, map_add, map_sub, MonoidAlgebra.lift_single,
    FreeMonoid.lift_apply, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul]
  noncomm_ring

/-- **A ring in which every commutator squares to zero is a PI ring**, via `(x₀x₁ - x₁x₀)²`. -/
theorem P_51_of_comm_sq_zero {R : Type u} [Ring R]
    (h : ∀ x y : R, (x * y - y * x) * (x * y - y * x) = 0) : P_51 R := by
  refine ⟨2, commSq, ⟨_, coeff_commSq, commSq_monic⟩, fun r => ?_⟩
  rw [evalPI_commSq]
  exact h (r 0) (r 1)

end P51

end DartLean
