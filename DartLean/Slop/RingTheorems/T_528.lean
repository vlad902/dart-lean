module

public import DartLean.Slop.RingTheorems.T_525

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000528` (`variety = 1`): *"ring is uniserial ring on the left and right AND ring is
commutative **<==>** ring is valuation ring."*

**This is `LOG_000525` again.** The only difference between the two DART rules is the side code
attached to `PROP_000076` (uniserial): `1` ("left **and** right") here, `4` ("left **or** right")
in `LOG_000525`. Under the commutativity hypothesis they carry the same information, since
`RingProperty.left_iff_right_of_isMulCommutative` shows `P_76.left R ↔ P_76.right R` for a
commutative `R` — via `RingEquiv.toOpposite R : R ≃+* Rᵐᵒᵖ` and `P_76.well_defined`. So the
conjunction here is stated faithfully (both sides, per side code `1`) but the second conjunct
is free.

The whole proof is therefore the shared core `T_525_core` (*commutative + ideals totally ordered
⟺ valuation ring*, i.e. Mathlib's `PreValuationRing.iff_ideal_total`) plus that collapse; no
proof content is duplicated between the two files.

**Degenerate parts** (same as `LOG_000525`): the `P_1` conjunct is definitional on the right —
`P_173` is built with `SymmetricRingProperty.ofCommRingProperty` and so already contains an
`IsMulCommutative R` witness — and the two-sidedness of `P_76` is inert. -/
@[dart_ring_theorem]
theorem T_528 : (P_76.left R ∧ P_76.right R) ∧ P_1 R ↔ P_173 R := by
  constructor
  · rintro ⟨⟨hl, _⟩, hcomm⟩
    exact T_525_core.mp ⟨hcomm, hl⟩
  · intro h
    obtain ⟨hcomm, htot⟩ := T_525_core.mpr h
    exact ⟨⟨htot, RingProperty.right_of_isMulCommutative hcomm htot⟩, hcomm⟩

end DartLean
