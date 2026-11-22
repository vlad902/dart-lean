module

public import DartLean.Slop.RingProperties.P_170.Def

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000171`, "maximal ring": DART's definition is "`R` is commutative and linearly
compact", i.e. commutativity together with `P_170`.

DART records `commutative_only = true`, so commutativity is wrapped existentially via
`SymmetricRingProperty.ofCommRingProperty`, and `symmetric = true` comes for free from that
same helper. Note that `P_170`'s predicate makes sense for any ring, so the linear-compactness
clause is reused verbatim with no `CommRing` instance needed — `P_170.well_defined` itself only
needs `[Ring R] [Ring S]`, satisfied by the `CommRing` instances the helper supplies. -/
@[dart_property]
def P_171 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ P_170.left R)
  P_170.well_defined

section

universe v w

/-- Heterogeneous transfer of the *wrapped* `P_171` predicate (i.e. `P_171 R` itself, existential
commutativity witness included) along an arbitrary ring isomorphism `φ : R ≃+* S` (`R` and `S`
possibly living in different universes). Useful for downstream properties (e.g. `P_174`) that
reference `P_171` at a quotient ring reached via a non-`ULift` isomorphism. -/
theorem P171.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : P_171 R) :
    P_171 S := by
  obtain ⟨hc, hp⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  have hcS : IsMulCommutative S := φ.toMulEquiv.surjective.isMulCommutative
  let : CommRing S := IsMulCommutative.instCommRing
  exact ⟨hcS, P170.of_ringEquiv φ hp⟩

/-- `P_171` is invariant under `ULift`. -/
theorem P_171.ulift_iff : RingPropertyULifts.{v, w} P_171 P_171 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P_170.ulift_iff.mp hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P_170.ulift_iff.mpr hp⟩

end

end DartLean
