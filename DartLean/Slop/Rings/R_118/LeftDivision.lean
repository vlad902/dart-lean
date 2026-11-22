module

public import DartLean.Slop.Rings.R_118.Param
public import DartLean.Slop.OreExtension.OrePolyDivision

@[expose] public section

namespace DartLean

universe u

/-! # Left division with remainder in `K[t; α, δ]`, and the left PID property

This is the **left half** of `RING_000118`'s profile, proved for every `R_118.Gen prm`
(`Param.lean`).  Proposition 3 (the left division algorithm) is the
argument formalized here.  The published statement, in our handedness, is

> L. H. Rowen, *Ring Theory, Volume I*, Academic Press 1988, **Proposition 1.6.21** (p. 94):
> for `D` a division ring, `σ` an injective endomorphism and `δ` a `σ`-derivation, `D[λ; σ, δ]`
> is a principal **left** ideal domain.

(Rowen's Def. 1.6.16, p. 93 fixes `λ r = (σ r) λ + δ r`, which is this repo's convention
`t · a = α(a) · t + δ(a)`; note the handedness: Cohn and
McConnell–Robson write the mirror image, so their "principal *right* ideal domain" is this.)

## The argument

Let `f, g ≠ 0` with `n = deg f ≥ m = deg g`, `a = lc f`, `b = lc g`.  Take

  `q₀ = (a · α^{n-m}(b)⁻¹) · t^{n-m}`   (`OrePoly.monomial δ (n - m) _`).

By `OrePoly.natDegree_monomial_mul` and `OrePoly.leadingCoeff_monomial_mul`,

  `deg (q₀ g) = (n - m) + m = n`  and  `lc (q₀ g) = (a · α^{n-m}(b)⁻¹) · α^{n-m}(b) = a`,

so `OrePoly.natDegree_sub_lt_of_leadingCoeff_eq` gives `deg (f - q₀ g) < n`
(`OrePoly.exists_leftDiv_step`).  Strong induction on `deg f` turns that into full division with
remainder (`OrePoly.exists_leftDiv`), and an element of least degree in a nonzero left ideal then
generates it (`isPrincipalIdealRing_of_leftDiv`, from `DartLean/Slop/OreExtension/SkewPolynomialPID.lean`).

## What this does *not* use

**Only invertibility of `α^{n-m}(b)` is used — never surjectivity of `α`.**  That is the whole
asymmetry of the example: `Param.alpha_not_surjective` appears nowhere below, and it is exactly
what breaks the mirror-image argument on the right (Prop. 4 in `RightOreFailure.lean`), where
one would have to *solve* `lc g · α^{m}(c) = lc f` for `c`.  Nor does anything here use
`Param.delta_not_inner`, `Param.comm` or `Param.charZero`: `δ` is completely general, contributing
only strictly-lower-degree terms.

## Generality

Everything up to `OrePoly.isPrincipalIdealRing` is stated for an arbitrary Ore extension
`K[t; σ, δ]` of an arbitrary division ring, with no reference to `R_118`; like
`OrePolyDegree.lean` it is a **hoisting candidate**, to sit next to
`DartLean/Slop/OreExtension/OrePolynomial.lean` once a second user appears.
-/

namespace R_118

variable (prm : Param.{u})

/-- **Left division with remainder in `R_118.Gen prm`.**  Specialization of
`OrePoly.exists_leftDiv`; `K` is a division ring by `Param`, and nothing beyond that is used —
in particular *not* `Param.alpha_not_surjective`, which is what fails on the right. -/
theorem exists_leftDiv {g : R_118.Gen prm} (hg : g ≠ 0) (f : R_118.Gen prm) :
    ∃ q r : R_118.Gen prm,
      f = q * g + r ∧ (r = 0 ∨ natDegree prm r < natDegree prm g) :=
  OrePoly.exists_leftDiv prm.δ hg f

/-- **`K[t; α, δ]` is a principal *left* ideal ring** (Rowen, *Ring Theory I*, Prop. 1.6.21).  With `instIsDomain` this is the "left principal" half of
DaRT's description of `RING_000118` as *"simple, left principal, right non-Noetherian domain"*. -/
instance instIsPrincipalIdealRing : IsPrincipalIdealRing (R_118.Gen prm) :=
  OrePoly.isPrincipalIdealRing prm.δ

end R_118

end DartLean
