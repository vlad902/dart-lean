module

public import DartLean.Slop.Rings.R_118.Param
public import DartLean.Slop.OreExtension.OrePolySimple

@[expose] public section

namespace DartLean

universe u

/-! # `K[t; σ, δ]` is simple when `δ` is not inner on any `im σᵐ`

This is the **simplicity half** of `RING_000118`'s profile, proved for every `R_118.Gen prm`
(`Param.lean`).

`OrePoly.isSimpleRing_of_not_inner` states: if `char K = 0`, `σδ = δσ`, and there is no `m ≥ 0`
and `a ∈ K` with `δ(c) = σ(c)a − ac` for all `c ∈ im σᵐ`
(i.e. `δ` is not inner on any `im σᵐ`), then `R = K[t; σ, δ]` is simple.

`P_3.lean` is the thin `PROP_000003` wrapper; everything of substance is here, stated for an
arbitrary Ore extension of an arbitrary division ring, exactly as `OrePolyDegree.lean`,
`LeftDivision.lean` and `RightOreFailure.lean` state their content.

## The proof

Let `I` be a two-sided ideal of `R = K[t; σ, δ]` with `I ≠ ⊥`.

1. **Normalize.** Pick `f ∈ I`, `f ≠ 0`, of minimal `natDegree`.  Left-multiplying by
   `(lc f)⁻¹` keeps it in `I` (ideals absorb on the left), preserves the degree, and makes it
   monic: `lc (c·f) = c · σ⁰(lc f) = c · lc f` by `OrePoly.leadingCoeff_mul`.  Call the result `g`,
   `n := deg g`.
2. **`n = 0` ⟹ `I = ⊤`.**  A monic element of degree `0` *is* `1` (`eq_C_of_natDegree_eq_zero`),
   so `1 ∈ I`.  (No units theory needed: normalizing already divided by the leading coefficient.)
3. **The commutation identity.**  For every `b ∈ K`, both `g·b` and `σⁿ(b)·g` have degree `n` and
   leading coefficient `σⁿ(b)` — the first by `lc (g · C b) = lc g · σⁿ(b) = σⁿ(b)`, the second by
   `lc (C σⁿ(b) · g) = σⁿ(b) · σ⁰(lc g) = σⁿ(b)`.  Their difference lies in `I` and has strictly
   smaller degree (`natDegree_sub_lt_of_leadingCoeff_eq`) unless it vanishes, so minimality of `n`
   forces

   > `g · C b = C (σⁿ b) · g`   for all `b ∈ K`.

   This is where two-sidedness of `I` is spent, and it is the only place.
4. **Compare the `tⁿ⁻¹`-coefficients.**  Write `n = m + 1`.  `OrePoly.coeff_mul_C_pred`
   (`OrePolyDegree.lean`, the new ingredient of this stage) evaluates the left side:

   > `coeff (g · C b) m = coeff g m · σᵐ(b) + coeff g (m+1) · (m+1)·δ(σᵐ b)`,

   and `coeff g (m+1) = lc g = 1`; `OrePoly.coeff_C_mul` evaluates the right side as
   `σ^{m+1}(b) · coeff g m`.  With `a := coeff g m` this reads

   > `(m+1) · δ(σᵐ b) + a · σᵐ(b) = σ^{m+1}(b) · a`   for all `b ∈ K`.

5. **Conclude.**  Put `c = σᵐ(b)`, so `σ^{m+1}(b) = σ(c)`, and divide by `N = (m+1 : K)`, which is
   invertible by `CharZero K` and **central** (it is `(m+1) • 1`, so `Nat.cast_commute`; hence so
   is `N⁻¹`, and the side it is divided on does not matter):

   > `δ(c) = σ(c)·e − e·c`  with `e = N⁻¹ · a`,  for every `c ∈ im σᵐ`.

   That is `δ` inner on `im σᵐ`, contradicting the hypothesis at `m` with `a := e`.

The hypothesis is stated in the `∀ m a, ∃ c, δ (σ^[m] c) ≠ …` form of `Param.delta_not_inner`
rather than with `Set.range`, precisely so that step 5 can feed it the concrete preimage `b`
produced by step 4; `Param.not_inner_on_range` is the equivalent `Set.range` phrasing.

Cohn's *Skew Fields* (1995) Ch. 2 Notes Ex. 8 states the same condition (*"`δ` is not inner on
`im αⁿ` for any `n`"*), and his 1979 *Correction* (PAMS **77**, 40) records that the hypothesis on
`α` may be replaced by *"no power of `α` is inner"*.

## Where each hypothesis is used

* `CharZero K` — only in step 5, to invert `N = (m+1 : K)`.  It is the sole reason the theorem
  needs characteristic `0`: in characteristic `p` the identity of step 4 is vacuous when `p ∣ n`.
* `σδ = δσ` — only inside `OrePoly.coeff_X_pow_mul_C_pred`, to collapse the interleaved sum
  `Σ_{j<n} σʲ δ σ^{n-1-j}` to `n · δ σⁿ⁻¹`.  See that lemma's section docstring.
* non-innerness — step 5, once.
* `σ` **not** surjective is *not* used: simplicity is independent of it (it is the right-Noetherian
  half, `RightOreFailure.lean`, that needs it).  Conversely nothing here needs `σ` injective as a
  hypothesis, since `K` is a division ring (`RingHom.injective`). -/

namespace R_118

variable (prm : Param.{u})

/-- **Every `R_118.Gen prm` is a simple ring** — `PROP_000003`.

Immediate from `OrePoly.isSimpleRing_of_not_inner` at `Param.comm`,
`Param.delta_not_inner` and the `Param.charZero` instance.  This is the **only** place in this
directory where any of those three hypotheses is used: the entire
`PROP_000064` / `PROP_000065` / `PROP_000162` profile runs on injectivity of `α` (automatic) plus
`Param.alpha_not_surjective`, which conversely plays no role here. -/
instance instIsSimpleRing : IsSimpleRing (R_118.Gen prm) :=
  OrePoly.isSimpleRing_of_not_inner prm.δ prm.comm prm.delta_not_inner

end R_118

end DartLean
