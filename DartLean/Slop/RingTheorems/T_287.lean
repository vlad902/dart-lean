module

public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.RingProperties.P_129.Def
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Gorenstein

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000287` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is regular local `===>` ring is local complete intersection"*.

Both `PROP_000115` (regular local) and `PROP_000129` (local complete intersection) carry side
code `0` and are commutative-only `SymmetricRingProperty`s, so there is no sidedness bookkeeping.

Since `P_129` wraps mathlib PR #46236's `IsCompleteIntersectionLocalRing`
directly (see `P_129/Def.lean`) rather than the classical quotient-of-a-regular-local-ring-by-a-
regular-sequence existential, this rule is now a direct instance of that same PR's own
`IsRegularLocalRing.isCompleteIntersectionLocalRing` (mathlib PR #46236,
`MathlibPRs/PR46236/RingTheory/CompleteIntersection/Gorenstein.lean`), whose proof goes through
the Koszul complex directly (`epsilon1 R = 0` for regular local `R`) and never touches the
adic completion. -/
@[dart_ring_theorem]
theorem T_287 : P_115 R → P_129 R := by
  dsimp only [P_115, P_129, SymmetricRingProperty.ofCommRingProperty,
    SymmetricRingProperty.coe_apply]
  rintro ⟨hcomm, hreg⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hcomm, hreg.isCompleteIntersectionLocalRing _⟩

end DartLean
