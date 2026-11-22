module

public import DartLean.Slop.RingProperties.P_136.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000357`: *"ring is excellent `<==>` ring is quasi-excellent AND ring is universally
catenary."*  All three properties are `commutative_only` `SymmetricRingProperty`s, so no sidedness
is involved.

This is definitional in DART — `PROP_000136` (excellent) is *defined* there as `PROP_000135`
(quasi-excellent) together with `PROP_000132` (universally catenary) — and it is definitional
here too: `P_136`'s conjuncts are literally `IsGrothendieckRing`/`IsJ2` (which is what `P_135` is)
and `IsUniversallyCatenaryRing` (which is what `P_132` is).  As in `T_356`, the only content of the
proof is redistributing the existential `IsMulCommutative` witness that `ofCommRingProperty` wraps
around each side. -/
@[dart_ring_theorem]
theorem T_357 : P_136 R ↔ P_135 R ∧ P_132 R := by
  dsimp only [P_136, P_135, P_132, SymmetricRingProperty.coe_apply]
  exact ⟨fun ⟨hc, hgj, huc⟩ ↦ ⟨⟨hc, hgj⟩, ⟨hc, huc⟩⟩,
    fun ⟨⟨hc, hgj⟩, ⟨_, huc⟩⟩ ↦ ⟨hc, hgj, huc⟩⟩

end DartLean
