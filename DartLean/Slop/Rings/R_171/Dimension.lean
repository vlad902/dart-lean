module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_171.Properties
public import DartLean.Slop.Dimension.ClassicalKrullCorner
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000171` has cardinality `max ℵ₀ #k`** (`DIM_000003`).  `R_171` is a quotient of the
free `k`-algebra on five generators, so `#R_171 ≤ max ℵ₀ #k`; conversely `k` embeds, and `R_171`
is infinite because it is not Dedekind-finite (`not_P_41_R_171`), while finite rings are. -/
@[dart_ring_fact]
theorem R_171_card_eq (prm : R_171.Param.{u}) : Cardinal.mk (R_171 prm) = max ℵ₀ (#prm.k) := by
  have : Infinite (R_171 prm) :=
    CardFam.infinite_of_not_isDedekindFiniteMonoid fun h => not_P_41_R_171 prm h
  refine CardFam.mk_eq_max_of_le (algebraMap (R_171.K prm) (R_171 prm)) ?_
  refine (mk_le_of_surjective (R_171.mk_surjective prm)).trans ?_
  refine (FreeAlgebra.cardinalMk_le_max_lift _ _).trans ?_
  have : Finite R_171.Gen := by
    refine Finite.of_surjective (fun i : Option (Bool × Fin 2) => match i with
      | none => R_171.Gen.e
      | some (true, j) => R_171.Gen.x j
      | some (false, j) => R_171.Gen.y j) ?_
    rintro (_ | i | i)
    exacts [⟨none, rfl⟩, ⟨some (true, i), rfl⟩, ⟨some (false, i), rfl⟩]
  rw [lift_uzero]
  exact max_le (max_le (le_max_right _ _) ((lift_le_aleph0.mpr
    (mk_le_aleph0_iff.mpr inferInstance)).trans (le_max_left _ _))) (le_max_left _ _)

/-- The free algebra `k⟨z₀, z₁, …⟩ = k[FreeMonoid ℕ]` maps onto the commutative polynomial ring
`k[z₀, z₁, …]`. -/
theorem R_171.freeMonoidAlgebra_toMvPolynomial_surjective (k : Type*) [Field k] :
    Function.Surjective (MonoidAlgebra.liftNCRingHom (MvPolynomial.C : k →+* MvPolynomial ℕ k)
      (FreeMonoid.lift (MvPolynomial.X : ℕ → MvPolynomial ℕ k)) fun _ _ => Commute.all _ _) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MonoidAlgebra.single 1 a, by simp [MonoidAlgebra.liftNCRingHom_single]⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a * MonoidAlgebra.single (FreeMonoid.of i) 1,
      by simp [MonoidAlgebra.liftNCRingHom_single]⟩

/-- **DART's `DIM_000001` for `RING_000171`: `∞`.**  The corner `eSe` is the free algebra
`k⟨z₀, z₁, …⟩` on countably many generators (`R_171.cornerEquiv`), which maps onto the
commutative polynomial ring `k[z₀, z₁, …]` of infinite Krull dimension; and a corner's classical
Krull dimension is at most the ring's (`ringClassicalKrullDim_le_of_cornerOf`: a prime `Q` of
`eSe` pulls back to the prime `{r | e s r t e ∈ Q ∀ s t}` of `S`, strictly monotonically). -/
@[dart_ring_fact]
theorem R_171_krullDim_eq (prm : R_171.Param.{u}) :
    ringClassicalKrullDim (R_171 prm) = ⊤ := by
  refine top_le_iff.mp ?_
  have h1 := ringClassicalKrullDim_le_of_surjective _
    (R_171.freeMonoidAlgebra_toMvPolynomial_surjective (R_171.K prm))
  rw [ringClassicalKrullDim_eq_ringKrullDim, ringKrullDim_mvPolynomial_of_infinite,
    ringClassicalKrullDim_eq_of_ringEquiv (R_171.cornerEquiv prm)] at h1
  exact h1.trans (CornerKrull.ringClassicalKrullDim_corner_le (R_171.e_isIdempotentElem prm))

@[dart_ring_fact]
theorem R_171_krullDim_op_eq (prm : R_171.Param.{u}) :
    ringClassicalKrullDim (R_171 prm)ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]; exact R_171_krullDim_eq prm

end DartLean
