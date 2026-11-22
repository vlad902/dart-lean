module

public import DartLean.Slop.RingProperties.P_19.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000077` (`variety = 1`, `app = "ring"`, `active = true`):
"ring is quasi-Frobenius **<==>** ring is Noetherian on the right **AND** ring is self-injective
on the right".

Raw DART: `hyps = ring_deduced("has", 0, 19)`,
`concs = ring_deduced("has", 3, 64) AND ring_deduced("has", 3, 80)`.
Side code `0` = unspecified/non-chiral (`PROP_000019` is flagged `symmetric` in DART), side code
`3` = **right**. So both conclusions are genuinely right-handed, and this is stated here faithfully
as `P_64.right R ∧ P_80.right R` (i.e. `IsNoetherianRing Rᵐᵒᵖ ∧ Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`) rather
than being silently flipped to the left.

## Where the content lives

This repo already *defines* `P_19` (quasi-Frobenius) as the **left**-handed conjunction
`P_64.left R ∧ P_80.left R` (see `DartLean/Slop/RingProperties/P_19/Def.lean`). Consequently:

* The left-handed reading of this rule, `T_77_left` below, is `Iff.rfl` — it is exactly `P_19`'s
  definition and carries no mathematical content; the proof itself is `Iff.rfl`.
* **All** of DART's content in `LOG_000077` is therefore the left/right *symmetry* of the
  quasi-Frobenius condition: "left Noetherian + left self-injective ⟺ right Noetherian + right
  self-injective". That is the classical two-sidedness of QF rings (Lam, *Lectures on Modules and
  Rings*, §15, Thm. 15.9; Anderson–Fuller §25), and in this repo it is precisely the field
  `P_19.symmetric`.

`P_19.symmetric` is proved — Faith's theorem plus the Nakayama permutation in
`DartLean/Slop/Injectivity/NakayamaPermutation.lean`. -/
@[dart_ring_theorem]
theorem T_77 : P_19 R ↔ P_64.right R ∧ P_80.right R :=
  SymmetricRingProperty.symmetric_iff R P_19

/-- The left-handed mirror of `LOG_000077`, which under this repo's definition of `P_19` is a
definitional unfolding (`Iff.rfl`). DART also asserts this mirror,
via `PROP_000019`'s `symmetric` flag together with `ring_mirror`'s side mapping `2 ↔ 3`. -/
theorem T_77_left : P_19 R ↔ P_64.left R ∧ P_80.left R := Iff.rfl

end DartLean
