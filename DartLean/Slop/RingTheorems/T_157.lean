module

public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000157`: "ring is quasi-continuous on the right ===> ring is CS on the right".

Both properties are stated left-handedly per this repo's convention. `P_109`
("quasi-continuous") is by definition the conjunction of `IsCSRing R` — every left ideal is
essential in a direct summand — with the extra condition on orthogonal idempotents, and `P_110`
("CS") is `IsCSRing R` restricted to nonzero left ideals. So the implication is the first
projection, discarding `P_110`'s harmless `I ≠ ⊥` hypothesis. -/
@[dart_ring_theorem]
theorem T_157 : P_109.left R → P_110.left R := fun h I _ => h.1 I

end DartLean
