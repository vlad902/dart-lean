module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000425`: *"ring is domain AND ring is uniserial ring on the right <==> ring is
uniserial domain on the right"* (`variety 1`, an equivalence).

**Handedness.** DART tags both `PROP_000076` (uniserial) and `PROP_000154` (uniserial domain)
with side code `3` ("on the right"); `PROP_000008` (domain) is two-sided. This repo formalizes
the *left*-handed reading of every one-sided property (`P_76.left R` quantifies over
`Ideal R`, which for a noncommutative `R` is Mathlib's lattice of **left** ideals), so the
statement below is the left-handed mirror of DART's sentence. Nothing is lost: the theorem is
generic in `R`, so DART's right-handed instance for a concrete ring `S` is exactly this theorem
applied at `R := Sᵐᵒᵖ` (`P_76.right S` is by definition `P_76.left Sᵐᵒᵖ`, likewise for `P_154`, and
`P_8` is symmetric, so the transported conjunction is DART's). The two sides mirror in lockstep,
which is why the equivalence survives the flip at all.

**Content: none — this rule is definitional under our encoding.** `P_154` is *defined* in
`DartLean/Slop/RingProperties/P_154/Def.lean` as `IsDomain R ∧ P_76.left R`, which is
syntactically `P_8 R ∧ P_76.left R`, so both directions are `Iff.rfl`. The rule records the fact that
"uniserial domain" is not an independent notion but the conjunction of its two names. (If the
literature's "uniserial ring" carried a chain condition on *submodules of `R` as a module over
itself* other than the ideal-lattice one `P_76` uses, the two sides could come apart — they do
not here, because `P_154` was formalized by reusing `P_76` verbatim.) -/
@[dart_ring_theorem]
theorem T_425 : P_8 R ∧ P_76.left R ↔ P_154.left R := Iff.rfl

end DartLean
