module

public import DartLean.Slop.Excellence.TateN2
public import DartLean.Slop.CommutativeAlgebra.NormalAscent

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-!
# A Noetherian complete local ring is Nagata

**Stacks [032W](https://stacks.math.columbia.edu/tag/032W)** (Algebra, Lemma 10.162.8).  Only the
*domain* case is stated here, which is all that Stacks 032Y(4)/(5) consumes (the general case
follows from it and Stacks [0325](https://stacks.math.columbia.edu/tag/0325), which is
`DartLean.isAdicComplete_quotient`).

Stacks' proof: a Noetherian complete local domain `R` is module-finite over a power series ring
`Λ⟦X₁,…,X_e⟧` with `Λ` a field or a Cohen ring (Stacks
[032D](https://stacks.math.columbia.edu/tag/032D) — available here as
`DartLean.exists_mvPowerSeries_injective_finite`), so by `IsN2.of_moduleFinite` it suffices that
`Λ⟦X₁,…,X_e⟧` is N-2.  That ring is *regular local*, hence a normal Noetherian domain, so when its
fraction field has characteristic zero the separable trace-form argument
(`isN2_of_charZero`) finishes.  The one remaining case is `Λ = k` a field of characteristic `p`,
which is Tate's theorem.
-/

/-- **Stacks [032W](https://stacks.math.columbia.edu/tag/032W)** (Algebra, Lemma 10.162.8), the
domain case: *a Noetherian complete local domain is N-2.* -/
@[stacks 032W]
theorem isN2_of_isAdicComplete (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [IsAdicComplete (maximalIdeal R) R] : IsN2 R := by
  obtain ⟨n, Λ, _, _, _, _, F, hinj, hfin, hcase⟩ := exists_mvPowerSeries_injective_finite R
  set A := MvPowerSeries (Fin n) Λ with hA
  let _ : Algebra A R := F.toAlgebra
  have hFA : Module.Finite A R := hfin
  have hdomA : IsDomain A := hinj.isDomain F
  have hfaith : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hinj
  refine IsN2.of_moduleFinite (A := A) ?_
  by_cases hz : CharZero Λ
  · have hcz : CharZero A := by
      refine ⟨fun m₁ m₂ hm => ?_⟩
      have : Function.Injective (MvPowerSeries.C (σ := Fin n) (R := Λ)) :=
        MvPowerSeries.C_injective
      exact Nat.cast_injective (this (by simpa using hm))
    have : IsIntegrallyClosed A := IsRegularLocalRing.isIntegrallyClosed A
    exact isN2_of_charZero A
  · let := hcase.resolve_right hz |>.toField
    exact isN2_mvPowerSeries_of_field Λ n

end DartLean
