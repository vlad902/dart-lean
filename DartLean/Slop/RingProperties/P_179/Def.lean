module

public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

namespace DartLean

open IdealHomExtension

/-- `PROP_000179`, "mininjective": DART states it as "a ring is right mininjective if every module
homomorphism `T_R → R_R` from a minimal right ideal `T` extends to a module homomorphism
`R_R → R_R`" (Nicholson–Yousif, *Quasi-Frobenius Rings*, Chapter 2).

A minimal left ideal is an atom of `Ideal R`. Per this project's left-handed convention we use
Mathlib's `Ideal R` (`= Submodule R R`, the lattice of *left* ideals) and left-module
homomorphisms; DART records `symmetric = false`, so this is a plain `RingProperty`. -/
@[dart_property]
def P_179 : RingProperty where
  toPred R := ∀ (T : Ideal R), IsAtom T → ∀ f : T →ₗ[R] R, Extends f
  well_defined φ h T hT f := by
    have hJ : ∀ x ∈ Ideal.comap φ T, φ x ∈ T := fun x hx => hx
    have hJ' : ∀ y ∈ T, φ.symm y ∈ Ideal.comap φ T := fun y hy => by
      change φ (φ.symm y) ∈ T
      simpa using hy
    exact Extends.transfer φ f _ hJ hJ'
      (h _ ((φ.idealComapOrderIso.isAtom_iff T).mpr hT) (pullback φ f _ hJ))

section

universe v w

theorem P_179_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_179 : RingProperty).left R) : (P_179 : RingProperty).left S := by
  change ∀ (T : Ideal S), IsAtom T → ∀ f : T →ₗ[S] S, Extends f
  have h : ∀ (T : Ideal R), IsAtom T → ∀ f : T →ₗ[R] R, Extends f := h
  intro T hT f
  have hJ : ∀ x ∈ Ideal.comap φ T, φ x ∈ T := fun x hx => hx
  have hJ' : ∀ y ∈ T, φ.symm y ∈ Ideal.comap φ T := fun y hy => by
    change φ (φ.symm y) ∈ T
    simpa using hy
  exact Extends.transfer' φ f _ hJ hJ'
    (h _ ((φ.idealComapOrderIso.isAtom_iff T).mpr hT) (pullback' φ f _ hJ))

/-- `P_179` ("mininjective") is invariant under `ULift`. -/
theorem P_179.ulift_iff : RingPropertyULifts.{v, w} P_179 P_179 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_179_transfer ULift.ringEquiv h, fun h => P_179_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
