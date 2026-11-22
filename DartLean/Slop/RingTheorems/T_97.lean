module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Radicals.LocalRingBasic

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

variable {R : Type u} [Ring R]

/-- `LOG_000097`: "ring is local ===> ring is quasi-duo on the left and right" (`P_23 ⟹ P_96`).

`P_23` (`IsLocalRing`) is a `SymmetricRingProperty`. `P_96` ("maximal one-sided ideals are
two-sided") is *not* symmetric in DART, and is formalized in this repo on the **left**, over
Mathlib's `Ideal R = Submodule R R` (the left-ideal lattice); DART's conclusion here is the
two-sided "on the left and right" (side code `1`), whose right half is this same theorem
instantiated at `R := Sᵐᵒᵖ` — legitimate precisely because `P_23` is symmetric, so `P_23 Sᵐᵒᵖ`
follows from `P_23 S` by `P_23.symmetric`. So the pair of statements DART asserts is exactly this
one theorem, applied twice.

Mathlib's noncommutative `IsLocalRing` API is thin: `IsLocalRing.maximalIdeal` — the ideal of nonunits, and
the fact that it is the unique maximal ideal — exists only for `CommSemiring`. The noncommutative
version is reconstructed in `DartLean/Slop/Radicals/LocalRingBasic.lean`.

## Mathematical content

In a local ring the nonunits form a proper left ideal `N` (`nonunitsIdeal`): they are closed under
addition by `IsLocalRing.nonunits_add`, and under left multiplication because a local ring is
**Dedekind-finite** (a one-sided inverse is two-sided, since `x * s` would otherwise be a
nontrivial idempotent), so `IsUnit (c * x)` forces `IsUnit x`. Every proper left ideal consists of
nonunits, so a maximal left ideal `I` satisfies `I ≤ N`, and maximality plus `N ≠ ⊤` gives
`I = N`. `N` is then automatically two-sided: `x` a nonunit forces `x * r` a nonunit, again by
Dedekind-finiteness (`IsUnit (x * r) → IsUnit x`). Hence the unique maximal left ideal is
two-sided, which is quasi-duo.

This holds for an arbitrary, possibly noncommutative, local
ring (`IsLocalRing` extends `Nontrivial`). -/
@[dart_ring_theorem]
theorem T_97 : P_23 R → P_96.left R ∧ P_96.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_23, P_96]
  intro h I hI x hx r
  have _ : IsLocalRing R := h
  rw [eq_nonunitsIdeal_of_isMaximal hI] at hx ⊢
  exact mem_nonunitsIdeal.mpr fun hxr =>
    (mem_nonunitsIdeal.mp hx) (isUnit_left_of_isUnit_mul hxr)

end DartLean
