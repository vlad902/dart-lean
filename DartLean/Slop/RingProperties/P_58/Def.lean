module

public import DartLean.RingProperty
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.InjSurj

@[expose] public section

namespace DartLean

/-- DART's "ordered field" (`commutative_only`) is a field with a linear order compatible with
the ring operations. Mathlib's `Field` bundles its own `CommRing` structure so, like `P_113`
(`EuclideanDomain`), this uses `IsField` (which asserts the field axioms about the *ambient*
ring operations directly) instead. The order itself is data (`LinearOrder`), so it is
existentially quantified, mirroring the data-carrying pattern used for `P_94`/`P_163`. -/
@[dart_property]
def P_58 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ ∃ _ : LinearOrder R, IsStrictOrderedRing R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨linOrd, hiso⟩ := h
    let := LinearOrder.lift' φ.symm φ.symm.injective
    refine ⟨this, ?_⟩
    exact Function.Injective.isStrictOrderedRing φ.symm (by simp) (by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) Iff.rfl Iff.rfl)

section

universe v w

private theorem P58.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : ∃ _ : LinearOrder R, IsStrictOrderedRing R) :
    ∃ _ : LinearOrder S, IsStrictOrderedRing S := by
  obtain ⟨linOrd, hiso⟩ := h
  let := linOrd
  let linOrdS := LinearOrder.lift' (φ.symm : S → R) φ.symm.injective
  refine ⟨linOrdS, ?_⟩
  exact Function.Injective.isStrictOrderedRing (φ.symm : S → R) (by simp) (by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) Iff.rfl Iff.rfl

/-- `P_58` (ordered field) is invariant under `ULift`. -/
theorem P_58.ulift_iff : RingPropertyULifts.{v, w} P_58 P_58 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P58.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P58.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
