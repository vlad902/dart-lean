module

public import DartLean.RingMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # A generic `MP_10` (center) bridge for commutative-only properties

DART marks many properties `commutative_only: true` — they are only ever asserted of commutative
rings, and this repo formalizes them through `SymmetricRingProperty.ofCommRingProperty` or
`SymmetricRingProperty.ofFieldProperty`, both of which existentially quantify the commutativity
witness *inside* `toPred`.  For such a property the `MP_10` (center) metaproperty is automatic:
if `P.left R` holds then `R` is commutative, so `Subring.center R = ⊤ ≃+* R`, and `well_defined`
transports `P` back onto the center.

This is deliberately stated as a lemma about an arbitrary `RingProperty` with a commutativity
extraction function, rather than about `ofCommRingProperty` itself, so that it also applies to
properties whose `toPred` implies commutativity for a non-syntactic reason. -/

/-- `R ≃+* ↥(Subring.center R)` for a commutative ring `R`. -/
def centerRingEquivOfComm (R : Type u) [CommRing R] : R ≃+* ↥(Subring.center R) :=
  (Subring.topEquiv (R := R)).symm.trans
    (RingEquiv.subringCongr (Subring.center_eq_top R)).symm

/-- **`MP_10` for any property that forces commutativity.**  If `P.left R` implies `R` is
commutative, then `Subring.center R = ⊤`, so `P` transports from `R` onto its center along
`centerRingEquivOfComm`. -/
theorem MP_10_of_isMulCommutative (P : RingProperty)
    (hcomm : ∀ {R : Type u} [Ring R], P.toPred R → IsMulCommutative R) : MP_10 P := by
  dsimp [MP_10, RingProperty.left]
  intro R _ h
  have hc := hcomm h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P.well_defined (centerRingEquivOfComm R) h

/-- **`MP_10` for a property enjoyed by *every* commutative ring.**  The center of an arbitrary
ring is commutative, so a property that every commutative ring has passes to the center with the
hypothesis on `R` left completely unused.  (Degenerate as a metaproperty, but it is exactly why
`MP_10` holds for e.g. "semicommutative", "reversible", "duo" or "involutive".) -/
theorem MP_10_of_forall_isMulCommutative (P : RingProperty)
    (h : ∀ (R : Type u) [Ring R], IsMulCommutative R → P.toPred R) : MP_10 P := by
  dsimp [MP_10, RingProperty.left]
  intro R _ _
  exact h _ ⟨⟨fun a b ↦ mul_comm a b⟩⟩

/-- **`MP_10` for any property that forces `IsField`.**  The `ofFieldProperty` companion of
`MP_10_of_isMulCommutative`. -/
theorem MP_10_of_isField (P : RingProperty)
    (hfield : ∀ {R : Type u} [Ring R], P.toPred R → IsField R) : MP_10 P :=
  MP_10_of_isMulCommutative P fun h ↦ by
    let _ := (hfield h).toField
    exact CommMagma.to_isCommutative

/-- **The centre of a local ring is local.**  The inverse of a central unit is central, so a
central element is a unit of `Z(R)` as soon as it is a unit of `R`; locality of `R` then passes
to `Z(R)`. -/
theorem isLocalRing_center {R : Type*} [Ring R] [IsLocalRing R] :
    IsLocalRing (Subring.center R) := by
  have hunit : ∀ z : Subring.center R, IsUnit (z : R) → IsUnit z := by
    rintro z ⟨u, hu⟩
    have hcomm : ∀ g : R, g * (↑u⁻¹ : R) = (↑u⁻¹ : R) * g := by
      intro g
      have h1 : (u : R) * g = g * (u : R) := by
        rw [hu]; exact (Subring.mem_center_iff.mp z.property g).symm
      have h2 : (↑u⁻¹ : R) * ((u : R) * g) * (↑u⁻¹ : R)
          = (↑u⁻¹ : R) * (g * (u : R)) * (↑u⁻¹ : R) := by rw [h1]
      simpa [mul_assoc] using h2
    have hinv : (↑u⁻¹ : R) ∈ Subring.center R := Subring.mem_center_iff.mpr hcomm
    exact ⟨⟨z, ⟨(↑u⁻¹ : R), hinv⟩, Subtype.ext (by simp [← hu]),
      Subtype.ext (by simp [← hu])⟩, rfl⟩
  refine { __ := (inferInstance : Nontrivial (Subring.center R))
           isUnit_or_isUnit_of_add_one := ?_ }
  intro a b hab
  have hab' : (a : R) + (b : R) = 1 := by
    have := congrArg Subtype.val hab
    simpa using this
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab' with hu | hu
  · exact .inl (hunit a hu)
  · exact .inr (hunit b hu)

end DartLean
