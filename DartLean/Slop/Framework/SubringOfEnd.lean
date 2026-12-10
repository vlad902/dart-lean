module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_15.Def
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Finsupp.Encodable

/-!
# Countable `ℚ`-algebras embed in `R_15 = End_ℚ(ℚ^(ℕ))`

A nontrivial countable `ℚ`-algebra `A` acts faithfully on `ℕ →₀ A`, a `ℚ`-vector space of
dimension `ℵ₀`, hence on `ℚ^(ℕ)`. -/

@[expose] public section

namespace DartLean

universe u

namespace SubringOfEnd

variable (A : Type u) [Ring A] [Algebra ℚ A] [Nontrivial A] [Countable A]

/-- `ℕ →₀ A` is (linearly) isomorphic to `ℕ →₀ ℚ`: both have `ℚ`-dimension `ℵ₀`. -/
noncomputable def finsuppEquiv : (ℕ →₀ A) ≃ₗ[ℚ] (ℕ →₀ ℚ) := by
  let b := Module.Free.chooseBasis ℚ (ℕ →₀ A)
  have hc : Countable (Module.Free.ChooseBasisIndex ℚ (ℕ →₀ A)) :=
    b.injective.countable
  have hi : Infinite (Module.Free.ChooseBasisIndex ℚ (ℕ →₀ A)) := by
    rw [← Cardinal.aleph0_le_mk_iff, b.mk_eq_rank'']
    let f : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ A) := Finsupp.mapRange.linearMap (Algebra.linearMap ℚ A)
    have hf : Function.Injective f :=
      Finsupp.mapRange_injective _ (map_zero _) (algebraMap ℚ A).injective
    have := LinearMap.lift_rank_le_of_injective f hf
    rw [rank_finsupp_self, Cardinal.mk_eq_aleph0] at this
    simpa using this
  let e := (nonempty_equiv_of_countable (α := Module.Free.ChooseBasisIndex ℚ (ℕ →₀ A))
    (β := ℕ)).some
  exact b.repr ≪≫ₗ Finsupp.domLCongr e

/-- A nontrivial countable `ℚ`-algebra is isomorphic to a subring of `R_15`. -/
theorem subringOf_R_15 : SubringOf A R_15 := by
  let φ : A →+* Module.End ℚ (ℕ →₀ A) := Module.toModuleEnd ℚ (ℕ →₀ A)
  have hφ : Function.Injective φ := by
    intro a a' h
    have := congrArg (fun T => T (Finsupp.single 0 1)) h
    simp only [φ, Module.toModuleEnd_apply] at this
    simpa using Finsupp.single_injective 0 (by simpa using this)
  exact ⟨(LinearEquiv.conjRingEquiv (finsuppEquiv A)).toRingHom.comp φ,
    (LinearEquiv.conjRingEquiv (finsuppEquiv A)).injective.comp hφ⟩

end SubringOfEnd

end DartLean
