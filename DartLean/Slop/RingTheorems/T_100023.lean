module

public import DartLean.RingProperties.P_60.Def
public import DartLean.Slop.RingTheorems.T_100023.CharZeroProperties

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is characteristic 0 field `===>` ring is not periodic."*

**Motivation.** DaRT's only rules touching `PROP_000151` are `LOG_000399`
(Boolean ⟹ periodic), `LOG_000400` (periodic ⟹ strongly regular) and `LOG_000401` (periodic ⟹
commutative), so no rule concludes `lacks 151`: every `PROP_000151`-LACKS cell is a hand-entered
input cell. This rule supplies one deduction covering all characteristic-zero fields.

**Proof.** `not_P_151_of_charZero`
(`DartLean/Slop/RingTheorems/T_100023/CharZeroProperties.lean`): `2 ^ n = 2` already
fails in `ℕ` for every `n > 1`, and `Nat.cast : ℕ → R` is injective in characteristic zero. (The
frequently-assumed "finite ⟹ periodic" is *false* — `2 : ZMod 4` never returns — so `PROP_000151`
really does need an argument per row.)

**The hypothesis is much stronger than the proof needs.** Only `CharZero R` is used: neither
commutativity nor invertibility plays any part, so the true statement is *"no characteristic-zero
**ring** is periodic"*. DaRT has no "characteristic 0 ring" column — `PROP_000060` is
`commutative_only: true` and carries a field wrapper (`RingProperty.ofFieldProperty`), which is
why the rule is recorded with the field hypothesis. `PROP_000058` (ordered field), which is what
DaRT's own reason on `RING_000107` appeals to, would be strictly weaker in coverage (five of the
eight rings) and is already subsumed here, since an ordered field has characteristic zero
(`T_310 : P_58 R → P_60 R`).

**Not an equivalence.** `𝔽₂(x)` has characteristic `2` and is not periodic (`x ^ n = x` fails),
so `¬PROP_000151` does not give back `PROP_000060`; `variety: 0` is right.

**Citation.** None: unfolding both definitions directly produces a contradiction — periodic demands
`2 ^ n = 2` for *some* `n > 1`, characteristic zero makes that literally false in `ℕ` — with no
independent mathematical content beyond the substitution `x = 2`. -/
@[dart_ring_theorem]
theorem T_100023 : P_60 R → ¬ P_151 R := by
  rintro ⟨hfield, hcz⟩
  let : Field R := hfield.toField
  have := hcz
  exact not_P_151_of_charZero R

end DartLean
