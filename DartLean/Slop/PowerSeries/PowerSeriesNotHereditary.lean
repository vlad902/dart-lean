module

public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.RingProperties.P_70.Def

@[expose] public section

universe u

namespace DartLean

open PowerSeries

/-! # `S⟦X⟧` is not hereditary when `S` is a local domain that is not a field

A packaging of `DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean` as a `P_70` refutation for an arbitrary
base, rather than only for the `MP_14` witness `PSDvrWitness = (ULift ℚ)⟦t⟧`:

* `S⟦X⟧` is local when `S` is (`isLocalRing_powerSeries`), so a finitely generated projective
  module over it is free (`Module.free_of_flat_of_isLocalRing`);
* a free ideal of a commutative domain is principal (`isPrincipal_of_free_ideal`);
* but `(C a, X)` is not principal for any nonzero nonunit `a`
  (`not_isPrincipal_span_pair_powerSeries`).

Applied through `MvPowerSeries.finSuccEquiv` this is what refutes `PROP_000070` for the factor
`ℚ[[X, Y]]` of `RING_000104`. -/

/-- **`S⟦X⟧` is not left hereditary** for a local commutative domain `S` with a nonzero
non-unit. -/
theorem not_P_70_powerSeries {S : Type u} [CommRing S] [IsDomain S] [IsLocalRing S] {a : S}
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a) : ¬ P_70.left (PowerSeries S) := by
  intro h
  set I : Ideal (PowerSeries S) := Ideal.span {(C a : S⟦X⟧), (X : S⟦X⟧)} with hI
  have hloc : IsLocalRing (PowerSeries S) := isLocalRing_powerSeries S
  have hproj : Module.Projective (PowerSeries S) I := h I
  have hfin : Module.Finite (PowerSeries S) I :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  have hflat : Module.Flat (PowerSeries S) I := Module.Flat.of_projective
  have hfree : Module.Free (PowerSeries S) I := Module.free_of_flat_of_isLocalRing
  exact not_isPrincipal_span_pair_powerSeries ha0 hau (isPrincipal_of_free_ideal I)

end DartLean
