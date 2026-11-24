module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Products.PiOre

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_94` ("Ore ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000094`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000094`).

Degenerate: *every* commutative monoid satisfies the Ore condition for any submonoid
(`OreLocalization.oreSetComm`), and the center of any ring is commutative, so the hypothesis on
`R` is never used. -/
theorem P_94_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_94.left R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨inferInstance⟩

@[dart_metaproperty]
theorem MP_10_P_94 : MP_10 P_94 :=
  MP_10_of_forall_isMulCommutative P_94 P_94_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000094`).

Degenerate, exactly as `MP_10_P_94` above: every commutative ring is Ore ring, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_94 : MP_9 P_94 :=
  MP_9_of_forall_isMulCommutative P_94 P_94_of_isMulCommutative

/-! ### Full-idempotent corners (`MP_8`) — **refuted**

The triangular Weyl-idealizer witness gives `not_MP_8_P_94` in `MetaRefutations.lean`.
The matrix ring is left Ore and the full matrix-unit corner fails left Ore.

The historical analysis below preceded the witness. DART records `MP_1` (Morita) and
`MP_2` (matrix rings) both *false* for `PROP_000094`, but with `relation` pointers and neither a
citation nor an example, so they give no usable evidence either way about the corner leg.

**What is proved and what is missing.**  Write `Λ = eRe` for a full idempotent `e`.

* *Regular elements lift.*  If `s ∈ Λ` is a non-zero-divisor of `Λ` then its Peirce completion
  `t := s + (1 − e)` is a non-zero-divisor of `R`.  Left: `Corner.eq_zero_of_mul_addOneSub_eq_zero`
  (`CornerMorita.lean`, fullness used).  Right: the mirror argument, also fullness — from
  `t y = 0` one gets `s y = 0` and `y = e y`, then `y = ∑ᵢ (y aᵢ e) bᵢ` with each `y aᵢ e ∈ Λ`
  killed by `s` on the left, hence `0`.
* *Ore data descends up to a truncation.*  Applying the Ore condition of `R` to `a ∈ Λ` and `t`
  gives a regular `u ∈ R` and `r ∈ R` with `a u = t r`; truncating with `e · − · e` and using
  `e t = s`, `a e = a` turns this into `a · (e u e) = s · (e r e)` **inside `Λ`**.
* *The gap.*  `e u e` need not be a non-zero-divisor of `Λ`, and nothing in the Peirce toolkit
  produces a regular element of `Λ` from a regular element of `R`.  Equivalently, in quotient-ring
  language: `eQe` (`Q = Q_cl(R)`) is a ring containing `Λ` in which every regular element of `Λ`
  is invertible (`Corner.isUnit_of_isUnit_addOneSub`, no fullness), but showing that *every*
  element of `eQe` is a fraction over `Λ` requires knowing that the essential left ideal
  `{x ∈ Λ : x z ∈ Λ}` contains a regular element — i.e. **Goldie's theorem**, which is exactly
  what a general Ore ring does not supply.

So the statement is classical and true for *Goldie* orders (`Q_cl(Mₙ(R)) = Mₙ(Q_cl(R))`, and
Morita invariance of "left order in a semisimple ring" — Lam, *Lectures on Modules and Rings*, GTM
**189**, §11; Goodearl–Warfield, *An Introduction to Noncommutative Noetherian Rings*, 2nd ed.,
Ch. 6), and open here in the generality DART states, where `P_94` carries no chain condition.  A
counterexample search was also run and found nothing usable: the obvious candidate `Mₙ(F)` for a
free algebra `F = k⟨x,y⟩` is **not** Ore either (for `S' · diag(y,1) = A' · diag(x,1)` one needs
`s₁₁ y = a₁₁ x` in the fir `F`, forcing the whole first column of `S'` to vanish, so `S' E₁₁ = 0`
and `S'` is a zero divisor), so it does not separate the ring from its corner.

**Remark.**  The *non-full* case (`MP_7`) is **refuted** (`not_MP_7_P_94`,
after Chatters' Example 2.2).  That witness has `(1-e)Re = 0`, so it leaves `MP_8` exactly
where it was: the only thing standing between the two is fullness, and the positive direction
still needs Small's Artinian-quotient-ring hypothesis (*Orders in Artinian rings II*, J. Algebra
**9** (1968) 266–273), i.e. Goldie's theorem.  A `MP_8` refutation would have to make the
"extra annihilators live off the corner" mechanism of Example 2.2 work with `ReR = R`, which is
a genuinely different construction: fullness forces `(1-e)Re ≠ 0`, and the Peirce completion
`x ↦ x + (1-e)` then transports the corner's regular elements up (this file's first bullet), so
the corner cannot have strictly more regular elements than `R`.

**The gap is located exactly, and it is a single
implication.**  Everything in the "*The gap*" bullet above except one step is in fact free.
Recall that `P_94` unfolds to Mathlib's `OreSet (nonZeroDivisors R)`, whose field is
`oreDenom r s * r = oreNum r s * s` — the **left** Ore condition `Sr ∩ Rs ≠ ∅`; so write
`Q = Q_cl(R)` for the ring of left fractions `s⁻¹a`, and fix `ρ ∈ Λ`, `σ ∈ nonZeroDivisors Λ`.

1. *`σ` is already invertible where it needs to be.*  `s := σ + (1-e)` is regular in `R`
   (fullness; this file's first bullet), `s` commutes with `e` (`se = es = σ`), so `s⁻¹` does too
   and `e s⁻¹ e` inverts `σ` **inside `eQe`**.  Hence `q := ρ σ⁻¹ ∈ eQe`, and `Λ` is left Ore at
   `(ρ, σ)` as soon as the left ideal `J := {λ ∈ Λ : λ q ∈ Λ}` meets `nonZeroDivisors Λ`
   (take `δ ∈ J` regular, `ν := δ q`; then `δ ρ = ν σ`).
2. *`J` is **essential** — no chain condition needed.*  Write `q = t⁻¹ a` with `t` regular in `R`;
   then `D := {x ∈ R : x q ∈ R}` is a left ideal of `R` with `R t ⊆ D`.  In a **left Ore** ring
   `R t` is essential in `R R`: for `x ≠ 0` the Ore condition gives regular `d` and `n` with
   `d x = n t`, and `d x ≠ 0` because `d` is regular.  Fullness makes `R` and `Λ` Morita
   equivalent, and the equivalence `M ↦ eM` preserves essentiality, so `eD` is essential in
   `Λ(eR)`; since `Λ = eRe ⊆ eR`, intersecting gives `D ∩ Λ` essential in `Λ Λ`.  Finally
   `D ∩ Λ ⊆ J` (for `λ = eλe ∈ D` one has `λ q ∈ R` and `λ q = e(λ q)e ∈ Λ`).
3. *What is left.*  Exactly: **an essential left ideal of `Λ` contains a regular element of `Λ`.**

So `MP_8 P_94` is equivalent, in this setting, to Goldie's regular-element theorem for the corner
— and **that is not a formalization gap**: `DartLean/Slop/ChainConditions/Goldie.lean` already proves it
(`Goldie.exists_mem_nonZeroDivisors_of_isEssential`, `Goldie.exists_ore`, Lam (11.14)), but only
from *semiprime + ACC on annihilators + finite uniform dimension*, none of which `P_94` supplies.
There is therefore no "missing Mathlib fragment" to scope here; the missing object is a
**theorem that does not exist in the literature**.  Note the hypotheses cannot simply be added:
in Chatters' Example 2.2 both `R` and `eRe` are left and right Noetherian, so Noetherian alone is
not enough — semiprimeness is what is really being asked for, and it is *not* implied by `P_94`.

**Why a refutation is at least as hard as a 1980 open problem.**  Since `e` is full, `Λ` and `R`
are Morita equivalent, and conversely every ring Morita equivalent to `Λ` is a full corner of
some `Mₙ(Λ)`.  So a witness for `¬ MP_8 P_94` is exactly *a non-Ore ring `Λ` carrying a
progenerator `P` with `End_Λ(P)` Ore*, the simplest instance being `Mₙ(Λ)` **Ore** with `Λ` not.
Unwinding step 2 for `e = E₁₁ ∈ Mₙ(Λ)` turns this into: *if `Mₙ(J)` contains a regular element of
`Mₙ(Λ)`, must the left ideal `J` contain a regular element of `Λ`?*  Chatters flags precisely
this as the obstruction in his Example 2.1, Remark (2) (p. 189) — "it is possible for a regular
element of `M₂(R)` to have entries which are all zero-divisors in `R`" — in the course of stating
his own open question (the *ascending* direction).  The descending direction asked by `MP_8` is not addressed
anywhere in that paper, and no other source settling it is known. -/

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since being an Ore ring holds for every
commutative ring (`P_94_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13` is
*not* free: the completion `NCAdicCompletion` of a noncommutative ring need not be commutative,
and it is refuted (`not_MP_13_P_94` in `MetaRefutations.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000094`).  Degenerate, exactly as `MP_9_P_94`/`MP_10_P_94`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_94 : MP_11 P_94 :=
  MP_11_of_forall_isMulCommutative P_94 P_94_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000094`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_94 : MP_15 P_94 :=
  MP_15_of_forall_isMulCommutative P_94 P_94_of_isMulCommutative

/-! ### Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000094`). -/

/-- **An arbitrary product of Ore rings is an Ore ring.**

Two observations make this work with no finiteness hypothesis at all:

* a tuple is a **non-zero-divisor of `∏ R_i` iff each coordinate is one**
  (`PiOre.mem_nonZeroDivisors_pi_iff`; the forward direction isolates a coordinate with
  `Pi.single`), so the multiplicative set `(∏ R_i)⁰` is the product of the sets `(R i)⁰` and the
  Ore condition for the product can be read coordinatewise;
* the Ore condition is **pairwise**: given one numerator `r` and one denominator `s`, it asks for
  a single common multiple.  Verifying it for tuples therefore amounts to choosing one witness
  per coordinate, independently — there is no bound to keep uniform across coordinates, unlike
  the chain conditions of the neighbouring batches, where `MP_5` holds and `MP_6` fails.  Only
  `Classical.choice` is used (to pick an `OreSet` structure per factor out of `Nonempty`), never
  `Finite ι`.

Engine: `PiOre.piOreSet` (`DartLean/Slop/Products/PiOre.lean`).  This is a genuinely general
"Ore-ness is arbitrary-product-stable" fact, reusable for any other property built on
`OreLocalization.OreSet`. -/
@[dart_metaproperty]
theorem MP_6_P_94 : MP_6.{u} P_94 := by
  dsimp [MP_6, P_94]
  intro ι _ R _ h
  exact ⟨PiOre.piOreSet R fun i => Classical.choice (h i)⟩

/-- **Finite products.**  The special case of `MP_6_P_94` via the generic bridge
`MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_94 : MP_5.{u} P_94 := MP_5_of_MP_6 MP_6_P_94


end DartLean
