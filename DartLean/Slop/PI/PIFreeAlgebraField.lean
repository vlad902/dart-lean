module

public import DartLean.Slop.RingProperties.P_51.Def
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Refuting `PROP_000051` over a field of any characteristic

`P51.not_P_51_of_freeFamily` asks for `ℤ`-linearly independent monomials, which never happens in
positive characteristic.  Over a field `K` the monic witness polynomial's coefficient `1` survives
the cast `ℤ → K`, so `K`-linear independence of the monomials suffices
(`not_P_51_of_linearIndependent`).  Consequences: a free algebra over a field on infinitely many
generators is not PI (`not_P_51_freeAlgebra`), and neither is any ring it embeds in
(`DartLean.PICentralSimple.P_51_of_injective`, a universe-polymorphic version of `P51.P_51_of_injective`).
-/

namespace DartLean

namespace P51

/-- **Free families over a field refute PI.**  If for every arity `n` there are `n` elements of
the `K`-algebra `R` whose monomials are `K`-linearly independent, `R` is not a PI ring.  Only the
coefficient `1` of the witness polynomial is used, which stays nonzero in `K`. -/
theorem not_P_51_of_linearIndependent {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (h : ∀ n : ℕ, ∃ r : Fin n → R,
      LinearIndependent K fun w : FreeMonoid (Fin n) => FreeMonoid.lift r w) :
    ¬ P_51 R := by
  rintro ⟨n, P, ⟨w₀, hw₀, -⟩, hid⟩
  obtain ⟨r, hr⟩ := h n
  have hlc : Finsupp.linearCombination K
      (fun w : FreeMonoid (Fin n) => FreeMonoid.lift r w)
        (P.coeff.mapRange (Int.cast : ℤ → K) Int.cast_zero) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
        (h := fun w (a : K) => a • FreeMonoid.lift r w)
        fun _ => zero_smul _ _,
      ← hid r, evalPI_apply]
    exact Finsupp.sum_congr fun w _ => Int.cast_smul_eq_zsmul K _ _
  have hz := linearIndependent_iff.mp hr _ hlc
  have := congrArg (· w₀) hz
  simp [hw₀] at this

/-- The monomial `x_{w₁} ⋯ x_{w_k}` of the free algebra is the basis vector at the word `w`. -/
theorem lift_ι_eq_basisFreeMonoid {K X : Type*} [CommSemiring K] (w : FreeMonoid X) :
    FreeMonoid.lift (FreeAlgebra.ι K) w = FreeAlgebra.basisFreeMonoid K X w := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- `FreeMonoid.map` along an injection is injective. -/
theorem freeMonoid_map_injective {X Y : Type*} {e : X → Y} (he : Function.Injective e) :
    Function.Injective (FreeMonoid.map e) := fun a b h => by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_map] at this
  exact FreeMonoid.ext ((List.map_injective_iff.2 he) this)

/-- **A free algebra over a field on infinitely many generators is not PI.** -/
theorem not_P_51_freeAlgebra {K X : Type*} [Field K] [Infinite X] :
    ¬ P_51 (FreeAlgebra K X) := by
  refine not_P_51_of_linearIndependent (K := K) fun n => ?_
  let e : Fin n ↪ X := (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ).trans (Infinite.natEmbedding X)
  refine ⟨fun i => FreeAlgebra.ι K (e i), ?_⟩
  have hmap : ∀ w : FreeMonoid (Fin n), FreeMonoid.lift (fun i => FreeAlgebra.ι K (e i)) w =
      FreeAlgebra.basisFreeMonoid K X (FreeMonoid.map e w) := fun w => by
    rw [← lift_ι_eq_basisFreeMonoid]
    simp [FreeMonoid.lift_apply, FreeMonoid.toList_map, List.map_map, Function.comp_def]
  simp_rw [hmap]
  exact (FreeAlgebra.basisFreeMonoid K X).linearIndependent.comp _
    (freeMonoid_map_injective e.injective)

end P51

end DartLean
