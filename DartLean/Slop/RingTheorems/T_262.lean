module

public import DartLean.Slop.RingProperties.P_30.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000262`: *"ring is top simple Artinian `===>` ring is semilocal."*

Raw rule: `app = "ring"`, `active = true`, `variety = 0` (implication),
`hyps = ring_deduced("has", 0, 30)`, `concs = ring_deduced("has", 0, 24)`. Both side codes are
`0`: `PROP_000024` and `PROP_000030` are `symmetric: true` in DART and are
`SymmetricRingProperty`s here, so no left/right variant is involved.

Unfolding this repo's definitions:

* `P_30 R` ("top simple Artinian") = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))`;
* `P_24 R` ("semilocal") = `IsArtinianRing (R ⧸ J(R))`.

So the rule is the *second* projection of that conjunction, exactly mirroring `T_205`
(`LOG_000205`, "top simple Artinian ⟹ top simple"), which is the first projection. `P_30`'s
`Def.lean` was written as `P_29`'s predicate ("top simple") conjoined with `P_24`'s ("semilocal");
that is not a formalization artifact trivializing a substantive rule — "top simple Artinian" is
by definition "top simple" plus the Artinian condition on the same quotient `R ⧸ J(R)`, and
"semilocal" in the general (noncommutative) setting DART uses *is* the statement that `R ⧸ J(R)`
is Artinian (equivalently semisimple, since `R ⧸ J(R)` is semiprimitive). DART's own
`LOG_000176` (formalized as `T_176`) treats `PROP_000030` the same way. Dropping the simplicity
conjunct is genuinely all that happens.

Once `P_30` is unfolded there is nothing left to prove.

The implication holds for arbitrary (possibly
noncommutative, possibly trivial) unital rings, with no commutativity, Noetherian-ness, or
nontriviality assumption. -/
@[dart_ring_theorem]
theorem T_262 : P_30 R → P_24 R := by
  dsimp [P_24, P_30]
  exact And.right

end DartLean
