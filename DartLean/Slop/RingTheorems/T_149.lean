module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_40.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000149`: a ring is *strongly connected* (`P_37`: its only idempotents are `0` and
`1`) iff it is *abelian* (`P_40`: every idempotent is central) and *directly irreducible*
(`P_38`: its only central idempotents are `0` and `1`).

Both directions are immediate from the definitions: `0` and `1` are central, so `P_37 → P_40`,
and `P_37 → P_38` is a weakening; conversely `P_40` upgrades an arbitrary idempotent to a central
one, which `P_38` then pins to `0` or `1`. -/
@[dart_ring_theorem]
theorem T_149 : P_37 R ↔ P_40 R ∧ P_38 R := by
  dsimp [P_37, P_38, P_40]
  refine ⟨fun h ↦ ⟨fun e he x ↦ ?_, fun e he _ ↦ h e he⟩, fun ⟨habel, hdi⟩ e he ↦ ?_⟩
  · rcases h e he with rfl | rfl <;> simp
  · exact hdi e he (habel e he)

end DartLean
