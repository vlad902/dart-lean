module

public import DartLean.RingMetaProperty

@[expose] public section

universe u v

namespace DartLean

open PowerSeries

/-!
# Power series of a product = product of power series (`MP_14` ∘ `MP_6` = `MP_6` ∘ `MP_14`)

A power series is nothing but its sequence of coefficients, and a coefficient in `∀ i, R i` is
nothing but a family of coefficients, so

`(∀ i, R i)⟦X⟧ ≃+* ∀ i, (R i)⟦X⟧`   (`DartLean.piPowerSeriesRingEquiv`)

for an **arbitrary** index type — no finiteness, no commutativity.  Multiplication matches because
`PowerSeries.coeff_mul` is a finite sum over `Finset.antidiagonal`, and both `+` and `*` on a `Pi`
type are computed coordinatewise.

This makes DART's `METAPROP_000006` (arbitrary products) and `METAPROP_000014` (power series)
**commute**, which turns any refutation in one column into a refutation in the other:

* `not_MP_14_of_pi` — if `P` holds of a product `∀ i, R i` but fails for the product of the
  factors' power series rings `∀ i, (R i)⟦X⟧`, then `MP_14 P` is false.  This is how a
  "product of DVRs" counterexample becomes a counterexample about `(∏ᵢ𝔽₂)⟦X⟧`.
* `not_MP_6_of_powerSeries` — the mirror image: if `P` holds of each `(R i)⟦X⟧` but fails for
  `(∀ i, R i)⟦X⟧`, then `MP_6 P` is false.

Both are used for the `MP_6`/`MP_14` results for `P_131` (catenary),
`P_132` (universally catenary) and `P_134` (J-2); see those properties' `Meta.lean` docstrings.
-/

section

variable {ι : Type u} (R : ι → Type u) [∀ i, Semiring (R i)]

/-- The coefficientwise identification `(∀ i, R i)⟦X⟧ ≃+* ∀ i, (R i)⟦X⟧`, for an arbitrary
index type `ι`. -/
noncomputable def piPowerSeriesRingEquiv : (∀ i, R i)⟦X⟧ ≃+* ∀ i, (R i)⟦X⟧ where
  toFun f i := mk fun n ↦ coeff n f i
  invFun g := mk fun n i ↦ coeff n (g i)
  left_inv f := by ext n i; simp
  right_inv g := by funext i; ext n; simp
  map_add' f g := by funext i; ext n; simp
  map_mul' f g := by
    funext i
    ext n
    simp only [coeff_mk, coeff_mul, Finset.sum_apply, Pi.mul_apply]

end

section

variable (P : RingProperty) {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]

/-- **Turn a `MP_6`-style counterexample into a `MP_14` one.**  If `P` holds of the product
`∀ i, R i` but fails for the product `∀ i, (R i)⟦X⟧` of the factors' power series rings, then
`P` does not pass to power series rings. -/
theorem not_MP_14_of_pi (hbase : P.left (∀ i, R i)) (hfail : ¬ P.left (∀ i, (R i)⟦X⟧)) :
    ¬ MP_14 P := fun h ↦
  hfail (P.well_defined (piPowerSeriesRingEquiv R) (h hbase))

/-- **Turn a `MP_14`-style counterexample into a `MP_6` one.**  If `P` holds of every
`(R i)⟦X⟧` but fails for `(∀ i, R i)⟦X⟧`, then `P` is not stable under arbitrary products. -/
theorem not_MP_6_of_powerSeries [Nonempty ι] (hbase : ∀ i, P.left ((R i)⟦X⟧))
    (hfail : ¬ P.left ((∀ i, R i)⟦X⟧)) : ¬ MP_6 P := fun h ↦
  hfail (P.well_defined (piPowerSeriesRingEquiv R).symm (h (fun i ↦ (R i)⟦X⟧) hbase))

end

end DartLean
