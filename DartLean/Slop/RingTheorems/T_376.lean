module

public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingProperties.P_146.Def
public import DartLean.Slop.RingTheorems.T_130
public import DartLean.Slop.RingTheorems.T_152
public import DartLean.Slop.RingTheorems.T_377

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000376`: "ring is Zorn ===> ring is potent".

Both `P_49` ("Zorn") and `P_146` ("potent") are `SymmetricRingProperty`s, so no sidedness enters.

Chain: `T_130` unfolds Zorn as `P_48 R ∧ P_22 R` (`I_0`/semipotent plus a nil Jacobson radical);
`T_152` upgrades the nil-radical conjunct `P_22 R` to lift/rad `P_26 R` (idempotents lift along a
nil ideal — the classical "idempotents lift modulo a nil ideal" fact); `T_377` then repackages
`P_48 R ∧ P_26 R` as potent `P_146 R`, matching Nicholson's definition of a potent ring. -/
@[dart_ring_theorem]
theorem T_376 : P_49 R → P_146 R := by
  intro h
  obtain ⟨h48, h22⟩ := T_130.mp h
  exact T_377.mpr ⟨h48, T_152 h22⟩

end DartLean
