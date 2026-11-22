module

public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import TauCeti.RingTheory.Henselian.Basic

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000396`: *"ring is complete local `===>` ring is Henselian local."*

Both properties are `SymmetricRingProperty`s (`ofCommRingProperty`), so no sidedness is involved.

**Proof.** A local ring complete for its maximal ideal is Henselian at it (Mathlib's
`IsAdicComplete.henselianRing`), hence a Henselian local ring
(`TauCeti.IsAdicComplete.henselianLocalRing`). -/
@[dart_ring_theorem]
theorem T_396 : P_143 R → P_150 R := by
  dsimp [P_143, P_150]
  rintro ⟨hcomm, hloc, hcomplete⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  let := hcomplete
  exact ⟨hcomm, inferInstance⟩

end DartLean
