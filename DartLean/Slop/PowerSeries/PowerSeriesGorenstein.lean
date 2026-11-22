module

public import DartLean.Slop.CommutativeAlgebra.GorensteinQuotient
public import DartLean.Slop.PowerSeries.PowerSeriesRegularRing
public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization

@[expose] public section

universe u

namespace DartLean

open _root_.PowerSeries

/-! # `R⟦X⟧` is a Gorenstein ring whenever `R` is (the non-local case)

Mathlib PR #33377 knows the polynomial statement (`Polynomial.isGorensteinRing_of_isGorensteinRing`)
and PR #41102 the completion statement; the power series statement
`IsNoetherianRing R → IsGorensteinRing R → IsGorensteinRing R⟦X⟧` is proved here
(`PowerSeries.isGorensteinRing_of_isGorensteinRing`).  It is DART's `METAPROP_000014` for
`PROP_000121`.

The classical proof (Bass, *On the ubiquity of Gorenstein rings*, Math. Z. **82** (1963); Bruns–
Herzog, *Cohen–Macaulay Rings*, Thm. 3.3.14 / Matsumura, *Commutative Ring Theory*, Thm. 23.4) goes
through the flat local criterion for `R_𝔭 → R⟦X⟧_Q`, which needs both flatness of `R → R⟦X⟧`
(Chase's theorem: `∏_ℕ R` is `R`-flat for Noetherian `R`) and an
identification of the fibre `κ(𝔭) ⊗_R R⟦X⟧` (a localization of `(R⧸𝔭)⟦X⟧`, *not* `κ(𝔭)⟦X⟧`).
**Neither is needed**, by exactly the argument that proves the regular analogue in
`DartLean/Slop/PowerSeries/PowerSeriesRegularRing.lean`:

* it suffices to treat the *maximal* ideals of `R⟦X⟧` (`isGorensteinRing_iff`, PR #32035), and
  every maximal ideal `M` of `R⟦X⟧` contains `X` (`X_mem_of_isMaximal`);
* for such an `M`, `S := R⟦X⟧_M` has `S ⧸ (X) ≅ R_𝔭` with `𝔭 = constantCoeff(M)`
  (`isLocalization_quotient_span_X_of_comap`), and `X` is a nonzerodivisor of `S`;
* Gorensteinness lifts along a quotient by a nonzerodivisor
  (`isGorensteinLocalRing_of_quotient_span_singleton`, Bruns–Herzog Prop. 3.1.19(b), which is Rees'
  change-of-rings theorem for injective dimension), so `S` is Gorenstein local.

Only the *regular-element* form of the flat-local theorem is used, and that one is available in
Mathlib (PR #32098), which is what makes the cell tractable.
-/

section Localization

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **The Gorenstein locus of `Spec R⟦X⟧` contains `V(X) ∩ π⁻¹(Gor(Spec R))`.**

If `Q` is the contraction `π⁻¹(𝔭)` of a prime of `R` along `π = constantCoeff` — equivalently, a
prime of `R⟦X⟧` containing `X` — and `R_𝔭` is Gorenstein local, then any localization `S` of `R⟦X⟧`
at `Q` is Gorenstein local.

The Gorenstein counterpart of `isRegularLocalRing_of_isLocalization_of_comap`: identify `S ⧸ (X)`
with `R_𝔭` and apply `isGorensteinLocalRing_of_quotient_span_singleton`, `X` being a
nonzerodivisor. -/
theorem isGorensteinLocalRing_of_isLocalization_of_comap
    (p : Ideal R) [hp : p.IsPrime] (Q : Ideal R⟦X⟧) [hQ : Q.IsPrime]
    (hQp : Q = p.comap (constantCoeff (R := R)))
    (S : Type u) [CommRing S] [Algebra R⟦X⟧ S] [IsLocalization.AtPrime S Q]
    [Algebra R S] [IsScalarTower R R⟦X⟧ S]
    (hg : IsGorensteinLocalRing (Localization.AtPrime p)) :
    IsGorensteinLocalRing S := by
  classical
  set x : S := algebraMap R⟦X⟧ S X with hx
  have hxnzd : x ∈ nonZeroDivisors S :=
    IsLocalization.nonZeroDivisors_le_comap (M := Q.primeCompl) (S := S)
      X_mem_nonZeroDivisors_powerSeries
  have hloc : IsLocalization p.primeCompl (S ⧸ Ideal.span {x}) :=
    isLocalization_quotient_span_X_of_comap p Q hQp S
  have : IsLocalRing (S ⧸ Ideal.span {x}) :=
    IsLocalization.AtPrime.isLocalRing (S ⧸ Ideal.span {x}) p
  have := hg
  have hq : IsGorensteinLocalRing (S ⧸ Ideal.span {x}) :=
    IsGorensteinLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        (S ⧸ Ideal.span {x})).toRingEquiv
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S Q
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing Q.primeCompl S inferInstance
  exact isGorensteinLocalRing_of_quotient_span_singleton hxnzd hq

end Localization

/-- **`R⟦X⟧` is a Gorenstein ring whenever `R` is** (`R` Noetherian).

Every maximal ideal `M` of `R⟦X⟧` contains `X` (Jacobson radical), hence is the contraction of the
prime `constantCoeff(M)` of `R`, so `isGorensteinLocalRing_of_isLocalization_of_comap` applies to
all of them; `isGorensteinRing_iff` (PR #32035) then upgrades that to Gorensteinness at *every*
prime. -/
instance PowerSeries.isGorensteinRing_of_isGorensteinRing (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsGorensteinRing R] : IsGorensteinRing R⟦X⟧ := by
  apply (isGorensteinRing_iff R⟦X⟧).mpr
  intro M hM
  have : M.IsPrime := hM.isPrime
  have hker : RingHom.ker (constantCoeff (R := R)) ≤ M := by
    rw [ker_constantCoeff_powerSeries, Ideal.span_le, Set.singleton_subset_iff]
    exact X_mem_of_isMaximal hM
  have hp : (M.map (constantCoeff (R := R))).IsPrime :=
    Ideal.map_isPrime_of_surjective PowerSeries.constantCoeff_surj hker
  refine isGorensteinLocalRing_of_isLocalization_of_comap (M.map (constantCoeff (R := R))) M ?_
    (Localization.AtPrime M) ((isGorensteinRing_def R).mp ‹_› _ hp)
  rw [Ideal.comap_map_of_surjective' (constantCoeff (R := R)) PowerSeries.constantCoeff_surj,
    sup_eq_left.mpr hker]

end DartLean
