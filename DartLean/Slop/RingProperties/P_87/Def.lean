module

public import DartLean.RingProperty
public import TauCeti.RingTheory.Coherent.Basic

@[expose] public section

universe u

namespace DartLean

/-- Spec lemma guarding `P_87`: coherence in TauCeti's sense is exactly "every finitely generated
left ideal is finitely presented". -/
theorem P_87_iff (R : Type*) [Ring R] :
    TauCeti.IsCoherentRing R ↔ ∀ I : Ideal R, I.FG → Module.FinitePresentation R I :=
  ⟨fun h _ hI => h.finitePresentation_of_fg hI, fun h => ⟨fun _ hI => h _ hI⟩⟩

/-- DART's `PROP_000087`, "coherent": every finitely generated ideal is finitely presented. -/
@[dart_property]
def P_87 : RingProperty where
  toPred R := ∀ I : Ideal R, I.FG → Module.FinitePresentation R I
  well_defined φ h :=
    (P_87_iff _).mp ((RingEquiv.isCoherentRing_iff φ).mp ((P_87_iff _).mpr h))

section

universe v w

namespace P87ULift

variable {R : Type*} {S : Type*} [Ring R] [Ring S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- The componentwise `σ`-semilinear equivalence `(Fin n → R) ≃ₛₗ[σ] (Fin n → S)` attached to a
ring isomorphism (presented as an inverse pair of ring homs). -/
def piCongr (n : ℕ) : (Fin n → R) ≃ₛₗ[σ] (Fin n → S) where
  toFun x i := σ (x i)
  invFun y i := σ' (y i)
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

/-- Transfer of "every finitely generated ideal is finitely presented" along a ring isomorphism
between rings in different universes. -/
theorem coherent_map {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) :
    ∀ J : Ideal S, J.FG → Module.FinitePresentation S J :=
  (P_87_iff S).mp ((RingEquiv.isCoherentRing_iff φ).mp ((P_87_iff R).mpr h))

end P87ULift

/-- `P_87` (coherent) is invariant under `ULift`. -/
theorem P_87.ulift_iff : RingPropertyULifts.{v, w} P_87 P_87 := fun {R : Type v} [Ring R] =>
  ⟨P87ULift.coherent_map ULift.ringEquiv, P87ULift.coherent_map ULift.ringEquiv.symm⟩

end

end DartLean
