module

public import DartLean.Slop.RingProperties.P_30.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000205`: *"ring is top simple Artinian `===>` ring is top simple."*

Raw rule: `app = "ring"`, `active = true`, `variety = 0` (implication),
`hyps = ring_deduced("has", 0, 30)`, `concs = ring_deduced("has", 0, 29)`. Both side codes are
`0`: `PROP_000029` and `PROP_000030` are `symmetric: true` in DART and are
`SymmetricRingProperty`s here, so no left/right variant is involved.

Unfolding this repo's definitions:

* `P_30 R` ("top simple Artinian") = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))`;
* `P_29 R` ("top simple") = `IsSimpleRing (R ⧸ J(R))`.

So the rule is the first projection of that conjunction — `P_30`'s `Def.lean` was written as
exactly `P_29`'s predicate conjoined with `P_24`'s ("semilocal", i.e. `R ⧸ J(R)` Artinian). This
is not a formalization artifact that trivializes a substantive rule: "top simple Artinian" is by
definition "top simple" plus an Artinian condition on the same quotient, and DART's own
`LOG_000176` (formalized here as `T_176`) treats `PROP_000030` the same way. Dropping the
Artinian conjunct is genuinely all that happens. -/
@[dart_ring_theorem]
theorem T_205 : P_30 R → P_29 R := by
  dsimp [P_29, P_30]
  exact And.left

end DartLean
