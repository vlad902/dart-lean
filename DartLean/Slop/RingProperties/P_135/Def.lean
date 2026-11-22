module

public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.RingProperties.P_134.Def

@[expose] public section

namespace DartLean

universe u

/-- `PROP_000135` — **quasi-excellent**: `R` is Grothendieck (`PROP_000133`) and J-2
(`PROP_000134`).

Both conjuncts are the definitions used by the properties they name — `IsGrothendieckRing` from
`P_133` and `IsJ2` from `P_134` — so `P_135 R` is literally `P_133 R ∧ P_134 R`
(modulo the shared `IsMulCommutative` witness), and `well_defined` is just the two component
transports `IsGrothendieckRing.of_ringEquiv'` / `IsJ2.of_ringEquiv`.

Note on the Grothendieck half: this file previously restated the G-ring condition inline in the
weaker-looking *closed fibre* form (only `(R_p)^∧ ⊗_{R_p} L` for `L/κ(p)` finite).  `P_133`'s
`IsGrothendieckRing` asks for geometric regularity of *all* formal fibres of every `R_p` (over
every prime of `R_p`, not just the maximal one), which is the EGA IV 7.3.13 formulation.  The two
are classically equivalent (Stacks 07PS), and the latter is what `P_133` asserts, so it is the
right conjunct here.

DART marks this property `commutative_only` and `symmetric`, so commutativity is wrapped
existentially via `SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P_135 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ IsGrothendieckRing R ∧ IsJ2 R)
  (fun {_ _} _ _ φ h ↦ ⟨IsGrothendieckRing.of_ringEquiv' φ h.1, h.2.of_ringEquiv φ⟩)

section

universe v w

/-- `P_135` is invariant under `ULift`: `IsGrothendieckRing.of_ringEquiv'` for the Grothendieck
half, `P_134_mp`/`P_134_mpr` for the J-2 half. -/
theorem P_135.ulift_iff : RingPropertyULifts.{v, w} P_135 P_135 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hG, hJ⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, hG.of_ringEquiv' ULift.ringEquiv, P_134_mp hJ⟩
  · rintro ⟨hcomm, hG, hJ⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, hG.of_ringEquiv' ULift.ringEquiv.symm, P_134_mpr hJ⟩

end

end DartLean
