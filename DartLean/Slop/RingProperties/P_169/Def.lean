module

public import DartLean.Slop.RingProperties.P_174.Def

@[expose] public section

universe u

namespace DartLean

/-- DART `PROP_000169`, "almost maximal domain": **`R` is a domain and an almost maximal ring**,
i.e. `IsDomain R` together with `P_174 R` (`R ⧸ I` is a maximal ring for every `I ≠ 0`).

Brandal's Theorem 2.9 (p. 211; verbatim again as LNM 723, Thm 2.9, p. 20) is

> **2.8 Definition.** `R` is a *locally almost maximal ring* if `R_M` is an almost maximal **ring**
> for all `M ∈ 𝔐`.
> **2.9 Theorem.** Let `R` be an integral domain.  Then `R` is an almost maximal ring if and only
> if `R` is an `h`-local locally almost maximal ring.

DaRT's definition text states the right-hand side of 2.9 (domain, `h`-local, every `R_M` an almost
maximal ring) and names "almost maximal ring + domain" as equivalent. `P_169` states the latter;
`P_169_iff` (`DartLean/Slop/Completion/AlmostMaximalDomain.lean`) proves the two agree.
-/
@[dart_property]
def P_169 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ P_174 R)
  (fun φ ⟨hdom, h174⟩ ↦ ⟨φ.isDomain_iff.mp hdom, P_174.well_defined φ h174⟩)

section

universe v w

/-- Heterogeneous transfer of `P_169`'s predicate along a ring isomorphism of commutative
rings. -/
theorem P169.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsDomain R ∧ P_174 R) : IsDomain S ∧ P_174 S :=
  ⟨φ.isDomain_iff.mp h.1, P174.wrapped_of_ringEquiv φ h.2⟩

/-- `P_169` is invariant under `ULift`. -/
theorem P_169.ulift_iff : RingPropertyULifts.{v, w} P_169 P_169 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P169.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P169.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
