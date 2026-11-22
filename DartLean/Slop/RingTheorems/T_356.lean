module

public import DartLean.Slop.RingProperties.P_135.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000356`: "ring is quasi-excellent `<==>` ring is Grothendieck AND ring is J-2"
(`PROP_000135` ⟺ `PROP_000133` ∧ `PROP_000134`, `variety = 1`, side code `0` throughout).

This is definitional in DART, and it is definitional here too: `P_135` is
`SymmetricRingProperty.ofCommRingProperty (fun R ↦ IsGrothendieckRing R ∧ IsJ2 R)`, whose two
conjuncts are *literally* the predicates behind `P_133` (`IsGrothendieckRing`) and `P_134`
(`IsJ2`). The only content of the proof is redistributing the existential `IsMulCommutative`
witness that `ofCommRingProperty` wraps around each side (`IsMulCommutative` is a `Prop`, so the
two copies produced by splitting are propositionally — indeed definitionally — the same witness).

`T_357` (excellent ⟺ quasi-excellent ∧ universally catenary) is definitional in exactly the same
way, now that `P_136` reuses `P_132`'s `IsUniversallyCatenaryRing` rather than re-deriving a
catenary notion of its own. -/
@[dart_ring_theorem]
theorem T_356 : P_135 R ↔ P_133 R ∧ P_134 R := by
  dsimp [P_135, P_133, P_134]
  exact ⟨fun ⟨hc, hg, hj⟩ ↦ ⟨⟨hc, hg⟩, ⟨hc, hj⟩⟩, fun ⟨⟨hc, hg⟩, ⟨_, hj⟩⟩ ↦ ⟨hc, hg, hj⟩⟩

end DartLean
