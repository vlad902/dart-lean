module

public import DartLean.RingProperties.P_68.Def
public import DartLean.RingProperties.P_123.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000295`: *"ring is Bezout domain on the left or right AND ring is commutative
`===>` ring is GCD domain."*

`P_68` (Bezout domain) is a plain `RingProperty`, and DART's side code here is 4 ("on the left
or right"), which this repo formalizes as `P_68.left R ∨ P_68.right R`.  `P_1` and `P_123` are
`SymmetricRingProperty`s.

**Proof.** Under commutativity the two sides of `P_68` coincide
(`RingProperty.left_iff_right_of_isMulCommutative`), so the disjunction collapses to
`IsDomain R ∧ IsBezout R`.  Mathlib's `IsBezout.instIsGCDMonoid` (from
`Mathlib/RingTheory/PrincipalIdealDomain.lean`, "any Bézout domain is a GCD domain") then
supplies `IsGCDMonoid R` from `IsBezout R` and `IsCancelMulZero R`. -/
@[dart_ring_theorem]
theorem T_295 : (P_68.left R ∨ P_68.right R) ∧ P_1 R → P_123 R := by
  dsimp [P_68, P_1, P_123]
  rintro ⟨h, hcomm⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have h68 : P_68.left R :=
    h.elim id fun hr ↦ (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hr
  obtain ⟨hdom, hbez⟩ := h68
  let := hdom
  let := hbez
  exact ⟨hcomm, hdom, inferInstance⟩

end DartLean
