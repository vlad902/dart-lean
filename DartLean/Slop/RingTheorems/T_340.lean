module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingTheorems.T_259

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000340`: *"ring is commutative AND ring is principal ideal ring on the left and
right AND ring is semiprimary `===>` ring is serial on the left and right."*

`PROP_000066` (principal ideal ring) carries DART side code `1` ("on the left and right") in the
hypothesis, so it is formalized as `P_66.left R ∧ P_66.right R`; `PROP_000077` (serial) carries
side code `1` in the conclusion, giving `P_77.left R ∧ P_77.right R`. `P_1` and `P_20` (semiprimary)
are both `SymmetricRingProperty`s (side code `0`).

**Chain.** This is DART `LOG_000259`'s hypothesis with `P_66.right` thrown in unused: `T_259`
(`LOG_000259`, "commutative AND principal ideal ring **on the right** AND semiprimary ===> serial
on the left and right") already proves exactly `P_1 R ∧ P_66.left R ∧ P_20 R →
P_77.left R ∧ P_77.right R` from the `.left` half alone (commutativity makes the `.right` half of
`P_66` redundant, via `RingProperty.left_iff_right_of_isMulCommutative`, so `T_259` never actually
needs it). So `T_340` is `T_259` applied to the `.left` projection of the two-sided PIR
hypothesis, discarding `.right`. -/
@[dart_ring_theorem]
theorem T_340 : P_1 R ∧ (P_66.left R ∧ P_66.right R) ∧ P_20 R →
    P_77.left R ∧ P_77.right R :=
  fun ⟨hcomm, ⟨hpirL, _hpirR⟩, hsemi⟩ => T_259 ⟨hcomm, hpirL, hsemi⟩

end DartLean
