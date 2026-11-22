module

public import DartLean.Slop.RingTheorems.T_184
public import DartLean.Slop.RingTheorems.T_269

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000342`: "ring is Artinian on the left or right AND ring is commutative AND ring is
serial on the left or right `===>` ring is Frobenius AND ring is commutative".

`P_63` (Artinian) and `P_77` (serial) carry DART side code `4` ("on the left or right"), spelled
`.left R ∨ .right R`; `P_1` (commutative) and `P_18` (Frobenius) are `SymmetricRingProperty`s
(side code `0`).

**Chain.** `T_269` (`LOG_000269`) proves exactly this rule's three hypotheses imply quasi-Frobenius
(`P_19`). `T_184` (`LOG_000184`) then upgrades "commutative AND quasi-Frobenius" to Frobenius
(`P_18`). The commutative conjunct of the conclusion is simply the (already-available) commutative
hypothesis. -/
@[dart_ring_theorem]
theorem T_342 : (P_63.left R ∨ P_63.right R) ∧ P_1 R ∧
    (P_77.left R ∨ P_77.right R) → P_18 R ∧ P_1 R := by
  intro h
  have hqf : P_19 R := T_269 h
  exact ⟨T_184 ⟨h.2.1, hqf⟩, h.2.1⟩

end DartLean
