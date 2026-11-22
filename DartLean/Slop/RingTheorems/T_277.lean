module

public import DartLean.Slop.RingTheorems.T_35
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_136

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000277`: "ring is continuous on the left or right AND ring is semiprimitive
`===>` ring is von Neumann regular".

`P_92` (continuous) carries DART side code `4` ("on the left or right"), spelled `.left R ∨
.right R`; `P_6` (semiprimitive) and `P_14` (von Neumann regular) are `SymmetricRingProperty`s
(side code `0`).

**Chain.** `T_136` (`LOG_000136`, Utumi's theorem) gives continuous on the left or right `⟹`
semiregular (`P_50`). `T_132` (`LOG_000132`)'s forward direction unpacks semiregular into
"lift/rad AND top regular" (`P_26 ∧ P_31`); only the top-regular half (`P_31`) is needed. `T_35`
(`LOG_000035`)'s backward direction then combines top regularity with the given semiprimitive
hypothesis (`P_6`) to conclude von Neumann regularity (`P_14`). -/
@[dart_ring_theorem]
theorem T_277 : (P_92.left R ∨ P_92.right R) ∧ P_6 R → P_14 R := by
  rintro ⟨hcont, h6⟩
  have h50 : P_50 R := T_136 hcont
  have h31 : P_31 R := (T_132.mp h50).2
  exact T_35.mpr ⟨h6, h31⟩

end DartLean
