module

public import DartLean.RingMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # `R[X]` is a subring of `R⟦X⟧`: the `MP_3`-bridge from `MP_14` to `MP_12`

`Polynomial.coeToPowerSeries.ringHom : R[X] →+* R⟦X⟧` is an injective ring hom at plain
`Semiring` generality (Mathlib `Polynomial.coe_injective`), so `R[X]` is isomorphic to a subring
of `R⟦X⟧`.  Consequently, for any property that passes to subrings (`MP_3`), stability under
power series (`MP_14`) is *stronger* than stability under polynomials (`MP_12`):

`MP_14 P → MP_3 P → MP_12 P`.

The contrapositive is the useful direction in practice: **a witness refuting `MP_12` for an
`MP_3`-closed property refutes `MP_14` for free, with the same ring.**  That pays for `P_35`
(reversible) and `P_36` (symmetric), whose `MP_12` refutations come from the literature rather
than from Lean.

There is no bridge in the other direction: `R⟦X⟧` is not a subring of any `R[X]`.

`MP_12`/`MP_14` infrastructure. -/

/-- The subring of `R⟦X⟧` cut out by the polynomials, together with the isomorphism
`R[X] ≃+* ·`. -/
noncomputable def polynomialSubringOfPowerSeries (R : Type u) [Ring R] :
    Polynomial R ≃+* (Polynomial.coeToPowerSeries.ringHom (R := R)).range :=
  RingEquiv.ofBijective (Polynomial.coeToPowerSeries.ringHom (R := R)).rangeRestrict
    ⟨fun _ _ h => Polynomial.coe_injective R (congrArg Subtype.val h),
      (Polynomial.coeToPowerSeries.ringHom (R := R)).rangeRestrict_surjective⟩

/-- **`MP_14` plus `MP_3` implies `MP_12`.**  `R[X]` is (isomorphic to) a subring of `R⟦X⟧`. -/
theorem MP_12_of_MP_14_of_MP_3 {P : RingProperty} (h14 : MP_14 P) (h3 : MP_3 P) : MP_12 P := by
  intro R _ hR
  exact P.well_defined (polynomialSubringOfPowerSeries R).symm
    (h3 (Polynomial.coeToPowerSeries.ringHom (R := R)).range (h14 hR))

/-- **Contrapositive form.**  For a property closed under subrings, a counterexample to `MP_12`
is a counterexample to `MP_14`. -/
theorem not_MP_14_of_not_MP_12_of_MP_3 {P : RingProperty} (h3 : MP_3 P) (h : ¬ MP_12 P) :
    ¬ MP_14 P := fun h14 => h (MP_12_of_MP_14_of_MP_3 h14 h3)

end DartLean
