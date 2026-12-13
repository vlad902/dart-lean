module

public import DartLean.Slop.ChainConditions.CompositionLength

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is not Artinian on the left `<==>` has composition length `$\infty$` on the left."*



**Why it is worth adding.** The Hopkins–Levitzki companion to **T_100027**.  No rule in DaRT's
base concludes a composition length at all (`LOG_000545` is the only rule that mentions
`DIM_000002`, and only as a hypothesis), so the rule populates that column, on both sides, for the
rings recorded not left (resp. right) Artinian.

**One row, not two.** Both ends are sided (`PROP_000063` is `symmetric: false` and so is
`DIM_000002`), hence `symmetric: false`: the right-handed rule is this statement for `Rᵐᵒᵖ` —
`T_100028_op` below.

**Generality.** The statement is hypothesis-free over an arbitrary ring (the zero ring is Artinian
and has length `0`) and is an `⟺` (`variety: 1`). It is also maximally general in Mathlib's terms:
`Module.length R M = ⊤ ↔ ¬ IsFiniteLength R M` (`Module.length_ne_top_iff`) holds for any module,
and all the ring-specific content is Hopkins–Levitzki (`isArtinianRing_iff_isFiniteLength`), i.e.
that for a ring with `1`, left Artinian already forces left Noetherian.

In particular the hypothesis cannot be traded for `¬PROP_000064` (Noetherian): that would give
only the `⟸` half, since `ℤ` is Noetherian with infinite length. (`CompositionLength.lean`
records that one-directional version separately as `length_self_eq_top_of_not_P_64_left`.)

**Citation.** Hopkins–Levitzki is the named 1939 theorem (C. Hopkins and J. Levitzki,
independently).  F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed.,
GTM 13 (1992), pp. 136–137 define composition length with "If a module M is not of finite
length, we say it is of infinite length and write c(M) = ∞" (DaRT's `$\infty$`); Proposition 11.1
(p. 134) gives that `M` has a composition series iff it is artinian and noetherian, and
Theorem 15.20 [Hopkins] (p. 172) that a left artinian ring is left noetherian. Applied to
`M = RR` this is `IsFiniteLength R R ↔ IsArtinianRing R` (Mathlib's
`isArtinianRing_iff_isFiniteLength`). See `CITE.yaml` (`PUB_000022`, DaRT's own upstream record for
this book). -/
@[dart_ring_theorem]
theorem T_100028 : ¬ P_63.left R ↔ Module.length R R = ⊤ :=
  (length_self_eq_top_iff_not_P_63_left R).symm

/-- The right-handed row generated from `T_100028`'s `symmetric:
false`: *"ring is not Artinian on the right `<==>` has composition length `$\infty$` on the
right."* DART's *right* `DIM_000002` value is `Module.length Rᵐᵒᵖ Rᵐᵒᵖ`, and `P_63.right` is by
definition `IsArtinianRing Rᵐᵒᵖ`, so this is `T_100028` applied to `Rᵐᵒᵖ`. See `T_100028`. -/
theorem T_100028_op : ¬ P_63.right R ↔ Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  (length_op_eq_top_iff_not_P_63_right R).symm

end DartLean
