module

public import DartLean.RingProperties.P_70.Def
public import TauCeti.RingTheory.GlobalDimension

@[expose] public section

namespace DartLean

universe u v

/-! # Left hereditary rings: submodules of free modules are projective

This file supplies the one module-theoretic fact
that `MP_2` for `P_70` (and, through `MP_1_of_MP_2_and_MP_8`, `MP_1`) needs:

* `subProjective_pi`: over a left hereditary ring **every** submodule of a finitely generated free
  module `Rⁿ` is projective.

This follows from TauCeti's `Submodule.projective_of_globalDimension_le_one` and
`globalDimension_le_one_iff_forall_projective`.
-/

section Defs

variable (R : Type u) [Ring R]

/-- `R` is **left hereditary** if every left ideal is projective.  Definitionally `P_70.left R`. -/
def IsLeftHereditaryRing : Prop :=
  ∀ I : Ideal R, Module.Projective R I

theorem isLeftHereditaryRing_iff_p70 : IsLeftHereditaryRing R ↔ P_70.left R := Iff.rfl

/-- Auxiliary predicate: every submodule of `M` is projective. -/
def SubProjective (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, Module.Projective R N

end Defs

section SubProjective

variable {R : Type u} [Ring R] {M M' : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

theorem SubProjective.congr (e : M ≃ₗ[R] M') (h : SubProjective R M) : SubProjective R M' := by
  intro N
  have h2 := h (Submodule.map (e.symm : M' →ₗ[R] M) N)
  exact Module.Projective.of_equiv (e.symm.submoduleMap N).symm

/-- **Over a left hereditary ring every submodule of `Rⁿ` is projective.** -/
theorem subProjective_pi (hR : IsLeftHereditaryRing R) (n : ℕ) :
    SubProjective R (Fin n → R) := by
  intro N
  have hR' : TauCeti.globalDimension.{u} R ≤ 1 :=
    (TauCeti.globalDimension_le_one_iff_forall_projective R).mpr hR
  exact Submodule.projective_of_globalDimension_le_one hR' N

end SubProjective

end DartLean
