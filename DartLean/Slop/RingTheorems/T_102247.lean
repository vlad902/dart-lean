module

public import DartLean.Slop.FPF.FPFBezoutHull
public import DartLean.Slop.FPF.FPFExchangeCyclicHull
public import DartLean.Slop.FPF.FPFExchangeOre

@[expose] public section

/-! # T_102247 — Left Bézout left FPF rings are left CS and right Ore

Let `E` be an injective hull of `R` as a left module. By left FPF, for every `x ∈ E` some
automorphism `F` of `E` sends `1` and `x` into `R`
(`FPFBezoutHull.exists_unit_preserving`). Left Bézout makes `F(R 1 + R x) = R d` principal,
and direct finiteness of the hull endomorphism quotient (`FPFBezoutHull.isDedekindFinite`)
makes `d` left regular. So `R 1 + R x` is free cyclic (`FPFBezoutHull.exists_generator`).

*Left CS.* For a left ideal `I`, choose a hull `U` of `I` in `E` and a complement `V`, and
take `x` to be the `V`-component of `1`. The span is free cyclic, so the surjection
`R → q(R)` splits, and its kernel `R ∩ U` is a summand of `R` in which `I` is essential
(`FPFExchangeHull.isCSRing_of_cyclic_hull`).

*Right Ore.* Given a regular `s` and any `r`, extend `c s ↦ c r` to get `x ∈ E` with
`s x = r`, and write `R 1 + R x = R v` with `1 = a v`, `x = b v` and `y a + z b = 1`.
Freeness gives `s b = r a`, and `a` is regular: `c a = 0` gives `c = c a v = 0`, and
`a c = 0` gives `s b c = 0`, so `b c = 0` and `c = (y a + z b) c = 0`
(`FPFExchangeOre.P_94_right_of_cyclic_hull`).

This is this project's own argument; no published source is known.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- A left Bézout, left FPF ring is left CS and right Ore. -/
@[dart_ring_theorem]
theorem T_102247 : P_67.left R ∧ P_79.left R → P_110.left R ∧ P_94.right R := by
  rintro ⟨h67, h79⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hgen := FPFBezoutHull.exists_generator hι h67 h79
  exact ⟨P_110_of_isCSRing (FPFExchangeHull.isCSRing_of_cyclic_hull hι hgen),
    FPFExchangeOre.P_94_right_of_cyclic_hull hι (FPFBezoutHull.isDedekindFinite hι h79) hgen⟩

/-- Mirror of T_102247: a right Bézout, right FPF ring is right CS and left Ore. -/
theorem T_102247_right : P_67.right R ∧ P_79.right R → P_110.right R ∧ P_94.left R :=
  fun h =>
    let h' := T_102247 (R := Rᵐᵒᵖ) h
    ⟨h'.1, (RingProperty.left_iff_right_op R).mpr h'.2⟩

end DartLean
