module

public import DartLean.Slop.RingProperties.P_82.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000105`: *"ring is perfect on the right `<==>` ring is T-nilpotent radical on the
right AND ring is semilocal."*

Sidedness in the raw rule: the hypothesis is `PROP_000082` (perfect) with side code `3`
("on the right"), and the conclusions are `PROP_000097` (T-nilpotent radical) with side code `3`
and `PROP_000024` (semilocal) with side code `0` (no side — `PROP_000024` is `symmetric: true`).
Per this repo's left-handed convention (see `DartLean/RingProperty.lean`) we formalize the
*left*-handed reading of both one-sided properties: `P_82.left R ↔ P_97.left R ∧ P_24 R`, i.e.
"`R` is left perfect iff `J(R)` is left T-nilpotent and `R` is semilocal". The right-handed
statement DART literally writes is the instantiation of this at `R := Rᵐᵒᵖ`, since `P.right R`
is *by definition* `P.left Rᵐᵒᵖ` and `P_24` is symmetric (`P_24.symmetric_iff`).

Mathematically this rule is not Bass's Theorem P — it is Bass's *definition* of a (one-sided)
perfect ring, and `DartLean/Slop/RingProperties/P_82/Def.lean` formalizes `P_82` in exactly that
way, as the conjunction of the `P_24` and `P_97` predicates. So the equivalence holds
definitionally and the proof is just commuting the two conjuncts into DART's stated order.

In particular this does **not** hit the gap that `T_99`/`T_104` are stuck on: those need the
substantive content of Bass's Theorem P (T-nilpotent Nakayama, the free-module/chain
construction, DCC on principal one-sided ideals), and `T_105` needs none
of it. -/
@[dart_ring_theorem]
theorem T_105 : P_82.left R ↔ P_97.left R ∧ P_24 R := by
  dsimp [P_24, P_82, P_97]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- The right-handed form DART literally states, obtained from `T_105` at `Rᵐᵒᵖ` together with
symmetry of `P_24`. Recorded to make explicit that the left-handed convention loses nothing here. -/
theorem T_105_right : P_82.right R ↔ P_97.right R ∧ P_24 R :=
  T_105.trans (and_congr_right fun _ ↦ (P_24.symmetric_iff R).symm)

end DartLean
