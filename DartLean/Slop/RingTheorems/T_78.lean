module

public import DartLean.Slop.Injectivity.FaithMixed
public import DartLean.Slop.RingProperties.P_19.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Faith's mixed-handed characterization of quasi-Frobenius rings: a **right** Noetherian,
**left** self-injective ring is also **left** Noetherian.

This is the one genuinely new mathematical ingredient of `LOG_000078` over `LOG_000077` — it is
*not* a consequence of `P_19.symmetric` (which only supplies `left QF ⟹ right QF`, and so cannot
be run backwards from the mixed pair `right Noetherian ∧ left self-injective`). It is classical:
Lam, *Lectures on Modules and Rings*, §15, Thm. (15.1), p. 409, lists "right Noetherian + left
self-injective" (condition (2)) among the equivalent characterizations of QF — DART's own
citation `CITE_000010`.

The whole proof lives in this repo:
`DartLean/Slop/Injectivity/FaithMixed.lean` mirrors Lam's (2) ⟹ (4) side for side. In outline,
`R` is semiprimary (the radical is nilpotent by the stabilizing chain `l(J) ⊆ l(J²) ⊆ ⋯` of
*right* ideals plus the double annihilator `r(l(T)) = T`, and `R ⧸ J` is von Neumann regular by
Utumi and right Noetherian, hence semisimple); semiprimarity plus left self-injectivity give the
left Kasch condition by the Nakayama permutation; left Kasch plus left self-injectivity give
`l(r(𝔄)) = 𝔄` for every left ideal `𝔄` (`P_91.left R`), which makes `𝔄 ↦ r(𝔄)` a strictly
antitone injection into the right ideals; so `hN` forces `R` left Artinian and Hopkins–Levitzki
returns left Noetherian-ness. -/
theorem T_78_isNoetherian_left_of_right_of_selfInjective_left
    (hN : P_64.right R) (hI : P_80.left R) : P_64.left R :=
  isNoetherianRing_of_isNoetherianRing_op_of_injective hN hI

/-- `LOG_000078` (`variety = 1`, `app = "ring"`, `active = true`):
"ring is quasi-Frobenius **<==>** ring is Noetherian on the right **AND** ring is self-injective
on the left".

Raw DART: `hyps = ring_deduced("has", 0, 19)`,
`concs = ring_deduced("has", 3, 64) AND ring_deduced("has", 2, 80)`.
Side code `0` = unspecified/non-chiral (`PROP_000019` is flagged `symmetric` in DART), side code
`3` = **right**, side code `2` = **left**. So this rule is genuinely *mixed*-handed:
`P_64.right R ∧ P_80.left R`, i.e. `IsNoetherianRing Rᵐᵒᵖ ∧ Module.Injective R R`. It is stated
here faithfully rather than being silently flipped to a uniform side.

## How this differs from `T_77`

This repo *defines* `P_19` (quasi-Frobenius) as the **left**-handed conjunction
`P_64.left R ∧ P_80.left R` (`DartLean/Slop/RingProperties/P_19/Def.lean`). Under that
definition:

* `LOG_000077` (`right`/`right`) is *exactly* `P_19.symmetric_iff`, so `T_77` is a one-liner
  reducing entirely to `P_19.symmetric`.
* `LOG_000078` (`right`/**left**) is **not** `Iff.rfl` and **not** `symmetric_iff`. It splits:
  - **Forward** (`P_19 R → P_64.right R ∧ P_80.left R`): `P_64.right R` comes from `P_19.symmetric`,
    `P_80.left R` is definitionally the second component of `P_19 R`. No new content.
  - **Backward** (`P_64.right R ∧ P_80.left R → P_19 R`): needs `P_80.left R` (immediate) *and*
    `P_64.left R`, which is a **new, independent** theorem — right Noetherian + left self-injective
    ⟹ left Noetherian (`T_78_isNoetherian_left_of_right_of_selfInjective_left` above). It cannot be
    obtained from `P_19.symmetric`, whose only direction is `left QF ⟹ right QF`; the hypotheses
    here are not a left QF pair. So `LOG_000078` is strictly stronger than `LOG_000077` relative
    to this repo's `P_19`, and needs its own development, `DartLean/Slop/Injectivity/FaithMixed.lean`. -/
@[dart_ring_theorem]
theorem T_78 : P_19 R ↔ P_64.right R ∧ P_80.left R :=
  ⟨fun h ↦ ⟨(P_19.symmetric h).1, h.2⟩,
    fun h ↦ ⟨T_78_isNoetherian_left_of_right_of_selfInjective_left h.1 h.2, h.2⟩⟩

/-- The right-handed mirror of `LOG_000078`, which DART also asserts via `PROP_000019`'s
`symmetric` flag together with `ring_mirror`'s side mapping `2 ↔ 3`: "quasi-Frobenius ⟺
Noetherian on the **left** and self-injective on the **right**". -/
theorem T_78_mirror : P_19 R ↔ P_64.left R ∧ P_80.right R :=
  ⟨fun h ↦ ⟨h.1, (P_19.symmetric h).2⟩,
    fun h ↦ (SymmetricRingProperty.symmetric_iff R P_19).mpr
      ⟨T_78_isNoetherian_left_of_right_of_selfInjective_left (R := Rᵐᵒᵖ)
        (RingProperty.right_op_of_left R h.1) h.2, h.2⟩⟩

end DartLean
