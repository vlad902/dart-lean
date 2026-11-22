module

public import DartLean.Slop.PowerSeries.PowerSeriesRegularRing

@[expose] public section

universe u

namespace DartLean

open _root_.PowerSeries

/-! # `R⟦X⟧` is a Cohen–Macaulay ring whenever `R` is (the non-local case)

Mathlib PR #28599 knows the polynomial statement (`Polynomial.isCM_of_isCM`); the power series
statement `IsNoetherianRing R → IsCohenMacaulayRing R → IsCohenMacaulayRing R⟦X⟧` is proved here
(`PowerSeries.isCohenMacaulayRing_of_isCohenMacaulayRing`).  It is DART's `METAPROP_000014` for
`PROP_000117`.

The classical proof (Matsumura, *Commutative Ring Theory*, Thm. 23.3; Bruns–Herzog,
*Cohen–Macaulay Rings*, Thm. 2.1.9) goes through the flat local criterion for `R_𝔪 → R⟦X⟧_{(𝔪,X)}`,
which needs flatness of `R → R⟦X⟧` and an identification of the closed fibre.  **Neither is
needed**, by the argument that proves the regular analogue in
`DartLean/Slop/PowerSeries/PowerSeriesRegularRing.lean` and the Gorenstein analogue in
`DartLean/Slop/PowerSeries/PowerSeriesGorenstein.lean`:

* it suffices to treat the *maximal* ideals of `R⟦X⟧` (`isCohenMacaulayRing_iff`, PR #26218), and
  every maximal ideal `M` of `R⟦X⟧` contains `X` (`X_mem_of_isMaximal`) — so the "maximal ideals of
  `R⟦X⟧` are `(𝔪, X)`" description is not needed
  either;
* for such an `M`, `S := R⟦X⟧_M` has `S ⧸ (X) ≅ R_𝔭` with `𝔭 = constantCoeff(M)`
  (`isLocalization_quotient_span_X_of_comap`), and `X` is a nonzerodivisor of `S`;
* Cohen–Macaulayness of a Noetherian local ring is equivalent to that of its quotient by a regular
  element of the maximal ideal (`quotient_span_regular_isCohenMacaulay_iff_isCohenMacaulay`,
  PR #26218; Bruns–Herzog Thm. 2.1.3), so `S` is Cohen–Macaulay local.

Only the *regular-element* form of the flat-local theorem is used, and that one is available.
-/

section Localization

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **The Cohen–Macaulay locus of `Spec R⟦X⟧` contains `V(X) ∩ π⁻¹(CM(Spec R))`.**

If `Q` is the contraction `π⁻¹(𝔭)` of a prime of `R` along `π = constantCoeff` — equivalently, a
prime of `R⟦X⟧` containing `X` — and `R_𝔭` is Cohen–Macaulay local, then any localization `S` of
`R⟦X⟧` at `Q` is Cohen–Macaulay local. -/
theorem isCohenMacaulayLocalRing_of_isLocalization_of_comap
    (p : Ideal R) [hp : p.IsPrime] (Q : Ideal R⟦X⟧) [hQ : Q.IsPrime]
    (hQp : Q = p.comap (constantCoeff (R := R)))
    (S : Type u) [CommRing S] [Algebra R⟦X⟧ S] [IsLocalization.AtPrime S Q]
    [Algebra R S] [IsScalarTower R R⟦X⟧ S]
    (hcm : IsCohenMacaulayLocalRing (Localization.AtPrime p)) :
    IsCohenMacaulayLocalRing S := by
  classical
  set x : S := algebraMap R⟦X⟧ S X with hx
  have hxnzd : x ∈ nonZeroDivisors S :=
    IsLocalization.nonZeroDivisors_le_comap (M := Q.primeCompl) (S := S)
      X_mem_nonZeroDivisors_powerSeries
  have hloc : IsLocalization p.primeCompl (S ⧸ Ideal.span {x}) :=
    isLocalization_quotient_span_X_of_comap p Q hQp S
  have : IsLocalRing (S ⧸ Ideal.span {x}) :=
    IsLocalization.AtPrime.isLocalRing (S ⧸ Ideal.span {x}) p
  have := hcm
  have hq : IsCohenMacaulayLocalRing (S ⧸ Ideal.span {x}) :=
    isCohenMacaulayLocalRing_of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        (S ⧸ Ideal.span {x})).toRingEquiv
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S Q
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing Q.primeCompl S inferInstance
  have hreg : IsSMulRegular S x := by
    intro a b hab
    simp only [smul_eq_mul] at hab
    have h0 : x * (a - b) = 0 := by rw [mul_sub, hab, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hxnzd).1 (a - b) h0)
  have hmem : x ∈ IsLocalRing.maximalIdeal S := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have htop : Ideal.span ({x} : Set S) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr (by simpa [mem_nonunits_iff] using hu)
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance)
      (Ideal.Quotient.subsingleton_iff.mpr htop)
  exact (quotient_span_regular_isCohenMacaulay_iff_isCohenMacaulay (R := S) x hreg hmem).mpr hq

end Localization

/-- **`R⟦X⟧` is a Cohen–Macaulay ring whenever `R` is** (`R` Noetherian).

Every maximal ideal `M` of `R⟦X⟧` contains `X` (Jacobson radical), hence is the contraction of the
prime `constantCoeff(M)` of `R`, so `isCohenMacaulayLocalRing_of_isLocalization_of_comap` applies to
all of them; `isCohenMacaulayRing_iff` (PR #26218) then upgrades that to Cohen–Macaulayness at
*every* prime. -/
instance PowerSeries.isCohenMacaulayRing_of_isCohenMacaulayRing (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsCohenMacaulayRing R] : IsCohenMacaulayRing R⟦X⟧ := by
  apply (isCohenMacaulayRing_iff R⟦X⟧).mpr
  intro M hM
  have : M.IsPrime := hM.isPrime
  have hker : RingHom.ker (constantCoeff (R := R)) ≤ M := by
    rw [ker_constantCoeff_powerSeries, Ideal.span_le, Set.singleton_subset_iff]
    exact X_mem_of_isMaximal hM
  have hp : (M.map (constantCoeff (R := R))).IsPrime :=
    Ideal.map_isPrime_of_surjective PowerSeries.constantCoeff_surj hker
  refine isCohenMacaulayLocalRing_of_isLocalization_of_comap (M.map (constantCoeff (R := R))) M ?_
    (Localization.AtPrime M) ((isCohenMacaulayRing_def R).mp ‹_› _ hp)
  rw [Ideal.comap_map_of_surjective' (constantCoeff (R := R)) PowerSeries.constantCoeff_surj,
    sup_eq_left.mpr hker]

end DartLean
