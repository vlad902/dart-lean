module

public import DartLean.Slop.CommutativeAlgebra.AnalyticallyUnramified
public import DartLean.Slop.Excellence.GRingFiniteType
public import DartLean.Slop.CommutativeAlgebra.NormalLocus
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import Mathlib.RingTheory.PicardGroup
public import DartLean.Slop.CommutativeAlgebra.GenericSmoothness

@[expose] public section

universe u

namespace DartLean

open scoped nonZeroDivisors

/-!
# Universal Japanese-ness of a quasi-excellent ring

This module isolates the single open obligation behind DART's `LOG_000358`
(*quasi-excellent `⟹` Nagata*, `DartLean/Slop/RingTheorems/T_358.lean`), and discharges the two
steps of the classical reduction that are reachable from Mathlib.

The classical proof (Stacks [07QV](https://stacks.math.columbia.edu/tag/07QV) = Lemma 15.53.5,
EGA IV 7.8.6) is:

1. every finite-type algebra over a quasi-excellent ring is quasi-excellent
   (Stacks [07QU](https://stacks.math.columbia.edu/tag/07QU));
2. to be universally Japanese it suffices that every finite-type algebra which is a domain is
   **N-1** (Stacks [0351](https://stacks.math.columbia.edu/tag/0351));
3. J-2 reduces N-1 to the local case, where `R → R̂` regular gives `R̂` reduced, i.e. `R` is
   analytically unramified;
4. an analytically unramified Noetherian local domain is N-1 — Rees's theorem, Stacks
   [032Y](https://stacks.math.columbia.edu/tag/032Y) (5).

**Proved here:** the J-2 half of step 1 (`IsJ2.of_finiteType`), the whole of step 2
(`P139.isJapanese_of_isN1`), the whole of step 3 (`isN1_of_forall_isMaximal`, Stacks
[0333](https://stacks.math.columbia.edu/tag/0333), from TauCeti) and the whole of
step 4 (`isN1_of_isReduced_localCompletion`, Rees's theorem).  Between them steps 2–3 remove the
inseparable-extension difficulty from the problem and localise it; step 4 then rests on Stacks
[032W](https://stacks.math.columbia.edu/tag/032W) ("a Noetherian complete local ring is Nagata"),
which is `DartLean.isN2_of_isAdicComplete` in `DartLean/Slop/Excellence/CompleteNagata.lean` and is **also proved**,
via Cohen's structure theorem (032D) and Tate's theorem
([032P](https://stacks.math.columbia.edu/tag/032P), `DartLean/Slop/CommutativeAlgebra/TateCore.lean` + `DartLean/Slop/Excellence/TateN2.lean`).

**Also proved here:** the G-ring half of step 1 — Grothendieck's theorem that a finite-type algebra
over a G-ring is a G-ring (Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV) =
Proposition 15.51.10; Matsumura, *Commutative Ring Theory*, appendix to §32, p. 260, declines to
prove it: "the proof is very hard, and we omit it").  Its leaf,
`DartLean.hasGeometricallyRegularFormalFibers_polynomial_atPrime` in `DartLean/Slop/Excellence/GRingFiniteType.lean`
(for a local G-ring `A` and a prime `Q ⊆ A[x]` over `𝔪_A`, the local ring `A[x]_Q` has
geometrically regular formal fibres), is now **fully proved**, via `DartLean/Slop/Excellence/PolynomialGRing.lean` and
`DartLean/Slop/Excellence/RegularFibreCriterion.lean`.  

Note **07PT is not the ascent theorem**: it is Lemma 15.51.7 ("a Noetherian ring is a G-ring iff
its localizations at *maximal* ideals have geometrically regular formal fibres"), one of the
inputs of 07PV.
-/

/-- **J-2 ascends along a finite-type ring map.**  If `R` is J-2 and `A` is a finite-type
`R`-algebra, then `A` is J-2.

This is immediate from the definition of `IsJ2` used in `P_134`: a finite-type `A`-algebra `B`
is, by transitivity of `Algebra.FiniteType`, a finite-type `R`-algebra, and the conclusion
"`(regularLocus B)ᶜ` is closed" mentions only the ring `B`.  It is the easy half of Stacks
[07QU](https://stacks.math.columbia.edu/tag/07QU) (ascent of quasi-excellence along finite type
maps), which says as much: "for finite type algebras the J-2 ... property follows directly from
the definitions".  The other half — ascent of the G-ring condition — is Grothendieck's hard
theorem and is *not* available. -/
@[stacks 07QU]
theorem IsJ2.of_finiteType {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (h : IsJ2 R) (hft : Algebra.FiniteType R A) : IsJ2 A := by
  intro B _ _ hftB
  let _ : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  exact h B (Algebra.FiniteType.trans hft hftB)

/-- **Stacks [0351](https://stacks.math.columbia.edu/tag/0351)** (Algebra, Lemma 10.162.3): *to
check that `R` is universally Japanese it suffices to show that every finite-type `R`-algebra
which is a domain is N-1* — i.e. N-2 for `A` follows from N-1 for all finite-type `R`-algebra
domains, no auxiliary field extension required.

Concretely: let `L` be a finite extension of `K = Frac A`.  Mathlib's
`FiniteDimensional.exists_is_basis_integral` provides a `K`-basis `b` of `L` consisting of
elements integral over `A`; put `B = A[b] ⊆ L`.  Then

* `B` is module-finite over `A` (finitely many integral generators, `fg_adjoin_of_finite`),
  hence a finite-type `R`-algebra and, by `IsJ2.of_finiteType`, J-2;
* `Frac B = L`: clearing the denominators of the `b`-coordinates of any `z : L` with a single
  `d ∈ A⁰` (`IsLocalization.exist_integer_multiples_of_finite`) puts `d • z` in the `A`-span of
  `b`, so `z = (d • z)/d` with both terms in `B`;
* the integral closure of `A` in `L` **is** the integral closure of `B` in `L`, since `B` is
  integral over `A` (`IsIntegral.tower_top` and `isIntegral_trans`).

So N-1 for `B` gives finiteness over `B`, and `Submodule.FG.restrictScalars` (with
`Module.Finite A B`) brings it down to `A`.

The J-2 hypothesis is threaded through only because the intended supplier of `hN1` needs it; it
plays no role in this argument. -/
@[stacks 0351]
theorem P139.isJapanese_of_isN1 {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsDomain A] (hft : Algebra.FiniteType R A) (hJ2 : IsJ2 A)
    (hN1 : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra R S], Algebra.FiniteType R S →
        IsJ2 S → ∀ (F : Type u) [Field F] [Algebra S F] [IsFractionRing S F],
          Module.Finite S (integralClosure S F)) :
    P138.IsJapanese A := by
  intro L _ _ _ _ hfin
  have : FiniteDimensional (FractionRing A) L := hfin
  obtain ⟨s, b, hb_int⟩ := FiniteDimensional.exists_is_basis_integral A (FractionRing A) L
  set B := Algebra.adjoin A (Set.range b) with hBdef
  have hBfg : (Subalgebra.toSubmodule B).FG :=
    fg_adjoin_of_finite (Set.finite_range b) (by rintro _ ⟨i, rfl⟩; exact hb_int i)
  have hBfin : Module.Finite A B := Module.Finite.of_fg hBfg
  have hBft : Algebra.FiniteType A B := inferInstance
  -- `L` is the fraction field of `B`.
  have hBfr : IsFractionRing B L := by
    refine IsFractionRing.of_field B L fun z => ?_
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (A⁰)
      (fun i : s => b.repr z i)
    simp only [IsLocalization.IsInteger] at hd
    choose a ha using hd
    have key : algebraMap A L (d : A) * z = ∑ i, (a i) • (b i) := by
      conv_lhs => rw [← b.sum_repr z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Algebra.smul_def, ← smul_assoc, ← ha i, algebraMap_smul]
    have hinj : Function.Injective (algebraMap A L) := by
      rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
      exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A _)
    have hdne : algebraMap A L (d : A) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.coe_ne_zero d)
    have hmem : algebraMap A L (d : A) * z ∈ B := by
      rw [key]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
      rw [hBdef]
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    have heq : z = (algebraMap A L (d : A) * z) / (algebraMap A L (d : A)) := by
      rw [mul_comm, mul_div_assoc, div_self hdne, mul_one]
    exact ⟨⟨_, hmem⟩, ⟨_, B.algebraMap_mem (d : A)⟩, heq⟩
  -- `B` is a finite-type `R`-algebra and J-2, so the N-1 hypothesis applies to it.
  let _ : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have hN1B : Module.Finite B (integralClosure B L) :=
    hN1 B (Algebra.FiniteType.trans hft hBft) (hJ2.of_finiteType hBft) L
  -- The integral closure of `A` in `L` *is* the integral closure of `B` in `L`.
  have hcarrier : integralClosure A L = Subalgebra.restrictScalars A (integralClosure B L) := by
    apply SetLike.ext
    intro x
    simp only [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans x hx⟩
  have hfgA : ((Subalgebra.toSubmodule (integralClosure B L)).restrictScalars A).FG :=
    (Module.Finite.iff_fg.mp hN1B).restrictScalars
  rw [hcarrier]
  exact Module.Finite.of_fg hfgA

/-! ## N-1 and the three theorems Stacks 07QV reduces `T_358` to

Stacks [07QV](https://stacks.math.columbia.edu/tag/07QV) (Lemma 15.53.5) reduces
`isN1_of_isGrothendieckRing_of_finiteType` to *three* independent statements, assembled at the
bottom of this file:

1. **Stacks [0333](https://stacks.math.columbia.edu/tag/0333)** (Algebra, Lemma 10.161.15),
   `isN1_of_forall_isMaximal` below — the `←` direction only; **proved**;
2. **Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)** (Proposition 15.51.10,
   Grothendieck), `IsGrothendieckRing.of_finiteType` below; **proved**, from
   `DartLean.IsGrothendieckRing.mvPolynomial_fin` in `DartLean/Slop/Excellence/GRingFiniteType.lean`, whose one
   remaining leaf is `hasGeometricallyRegularFormalFibers_polynomial_atPrime`;
3. **Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(5)** (Algebra, Lemma 10.162.10(5),
   Rees), `isN1_of_isReduced_localCompletion` below; **proved**, in
   `DartLean/Slop/CommutativeAlgebra/AnalyticallyUnramified.lean`.

Hypothesis (1) of 0333 is *proved* here (`exists_ne_zero_isNormalRing_away`), from J-2 alone.
-/

/-- **N-1** (Stacks [0331](https://stacks.math.columbia.edu/tag/0331), Algebra Definition
10.161.1(1)): the integral closure of `R` in its field of fractions is a finite `R`-module.

The fraction field is quantified rather than fixed to `FractionRing R` — that is the form
`T_358` consumes, and it costs nothing, since any two fraction fields of `R` are uniquely
`R`-isomorphic.  `IsDomain R` is not required as a hypothesis: the existence of a *field* `F`
with `IsFractionRing R F` already forces it whenever the statement has content. -/
def IsN1 (R : Type u) [CommRing R] : Prop :=
  ∀ (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F],
    Module.Finite R (integralClosure R F)

/-- For a domain, `IsN1` is TauCeti's `IsN1`.  (On a non-domain ours holds vacuously, while
TauCeti's asks about the total ring of fractions.) -/
theorem isN1_iff_tauCeti (R : Type u) [CommRing R] [IsDomain R] :
    IsN1 R ↔ TauCeti.Ring.IsN1 R :=
  ⟨fun h ↦ ⟨h (FractionRing R)⟩, fun _ _ _ _ _ ↦ inferInstance⟩

/-- **J-2 implies J-1**: apply the J-2 condition to the finite-type algebra `R` itself. -/
theorem IsJ2.isOpen_regularLocus {R : Type u} [CommRing R] (h : IsJ2 R) :
    IsOpen (regularLocus R) :=
  isClosed_compl_iff.mp (h R inferInstance)

/-- **Hypothesis (1) of Stacks [0333](https://stacks.math.columbia.edu/tag/0333) comes free from
J-2.**  A Noetherian J-2 domain `R` has a nonzero `f` with `R_f` normal.

The generic point `(0)` of `Spec R` is a regular point, because `R_{(0)}` is the fraction field
of `R`; the regular locus is open (J-2 applied to `R` itself), and the basic opens are a basis, so
some `D(f)` with `f ≠ 0` sits inside it.  Then `R_f` is a regular ring
(`DartLean.isRegularRing_away_of_basicOpen_subset_regularLocus`), hence normal (`IsRegularRing.isNormalRing`). -/
theorem exists_ne_zero_isNormalRing_away {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hJ1 : IsOpen (regularLocus R)) :
    ∃ f : R, f ≠ 0 ∧ IsNormalRing (Localization.Away f) := by
  classical
  have hfrac : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
    simpa [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal R).primeCompl)
  let _ : Field (Localization.AtPrime (⊥ : Ideal R)) := IsFractionRing.toField R
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ regularLocus R :=
    (inferInstance : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal R)))
  obtain ⟨-, ⟨f, rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hgen hJ1
  have hreg := DartLean.isRegularRing_away_of_basicOpen_subset_regularLocus f hsub
  refine ⟨f, ?_, IsRegularRing.isNormalRing (Localization.Away f)⟩
  simpa [PrimeSpectrum.mem_basicOpen] using hmem

/-- **Stacks [0333](https://stacks.math.columbia.edu/tag/0333)** (Algebra, Lemma 10.161.15):
*a Noetherian domain `R` is N-1 as soon as (1) `R_f` is normal for some nonzero `f`, and (2)
`R_𝔪` is N-1 for every maximal ideal `𝔪`* (TauCeti's
`IsN1.of_isIntegrallyClosed_localization_away_of_isN1_localization_atPrime`, read through
`isN1_iff_tauCeti`). -/
@[stacks 0333]
theorem isN1_of_forall_isMaximal {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (h1 : ∃ f : R, f ≠ 0 ∧ IsNormalRing (Localization.Away f))
    (h2 : ∀ (m : Ideal R) [m.IsMaximal], IsN1 (Localization.AtPrime m)) : IsN1 R := by
  obtain ⟨f, hf0, hfn⟩ := h1
  have hpow : Submonoid.powers f ≤ R⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hf0)
  have _ : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hpow
  exact (isN1_iff_tauCeti R).mpr
    (.of_isIntegrallyClosed_localization_away_of_isN1_localization_atPrime hf0
      hfn.isIntegrallyClosed fun m _ ↦ (isN1_iff_tauCeti _).mp (h2 m))

/-- **Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(5)** (Algebra, Lemma 10.162.10(5),
Rees): *a Noetherian local domain whose completion is reduced — i.e. which is analytically
unramified — is N-1.*

Stacks proves (4) — "the integral closure of an analytically unramified local ring in its total
ring of fractions is finite" — and gets (5) as a special case.  The proof of (4) decomposes
`Q(R^∧)` along the minimal primes `𝔭ᵢ` of `R^∧`, applies **Stacks
[032W](https://stacks.math.columbia.edu/tag/032W)** ("a Noetherian complete local ring is
Nagata", Algebra Lemma 10.162.8) to each complete local domain `R^∧/𝔭ᵢ`, and descends module
finiteness of `R' ⊗_R R^∧ ⊆ S` along the faithfully flat map `R → R^∧`.

**Proved**, as `DartLean.finite_integralClosure_of_isReduced_localCompletion` in
`DartLean/Slop/CommutativeAlgebra/AnalyticallyUnramified.lean`; the only leaf it rests on is 032W itself
(`DartLean.isN2_of_isAdicComplete`, `DartLean/Slop/Excellence/CompleteNagata.lean`). -/
@[stacks 032Y]
theorem isN1_of_isReduced_localCompletion {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] (h : IsReduced (localCompletion A)) : IsN1 A :=
  fun K _ _ _ => finite_integralClosure_of_isReduced_localCompletion h K

/-- **Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)** (Proposition 15.51.10,
Grothendieck): *a finite-type — indeed, essentially-of-finite-type — algebra over a G-ring is a
G-ring.*

(Matsumura, *Commutative Ring Theory*, appendix to §32, printed p. 260: *"A theorem proved by
Grothendieck asserts that if `A` is a G-ring, then so is `A[X]`; the proof is very hard, and we
omit it, referring only to [M], Theorem 77."*)

**Fully proved.**  Stacks' proof first writes `S` as a quotient of `R[x₁,…,x_n]` and reduces to
the polynomial ring; that reduction is in `DartLean/Slop/Excellence/GRingFiniteType.lean`
(`DartLean.IsGrothendieckRing.quotient`, `DartLean.IsGrothendieckRing.of_isLocalization`,
`DartLean.IsGrothendieckRing.mvPolynomial_fin`).  What is left is the single statement
`DartLean.IsGrothendieckRing.polynomial` — *`R` a G-ring `⟹` `R[x]` is a G-ring* — which carries
all of the mathematical content, and is proved directly for **every** prime `Q` (not just maximal
ones), so [07PT](https://stacks.math.columbia.edu/tag/07PT) and
[07NT](https://stacks.math.columbia.edu/tag/07NT) (descent) are not needed, only the composition
law [07QI](https://stacks.math.columbia.edu/tag/07QI): `DartLean/Slop/Excellence/CompleteLocalPolynomialFibre.lean`
handles the complete-local case in full, `DartLean/Slop/Completion/CompletionBaseChange.lean` +
`DartLean/Slop/Completion/PolynomialCompletionBase.lean` reduce the general case to it, and
`DartLean/Slop/CommutativeAlgebra/GeomRegularFgExtension.lean` (Stacks [0381](https://stacks.math.columbia.edu/tag/0381)) plus
`DartLean/Slop/Excellence/PolynomialGRing.lean` / `DartLean/Slop/Excellence/RegularFibreCriterion.lean` supply the composition law itself.
The equal-characteristic-`p` generic case is
[07PR](https://stacks.math.columbia.edu/tag/07PR)
(`DartLean.genericFibreGeomRegular_mvPolynomial_mvPowerSeries_charP`,
`DartLean/Slop/Excellence/GenericFibrePolynomial.lean`) and Lemma 15.51.9
([07PU](https://stacks.math.columbia.edu/tag/07PU), `DartLean/Slop/Excellence/PolynomialFormalFibre.lean`).
-/
@[stacks 07PV]
theorem IsGrothendieckRing.of_finiteType {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hG : IsGrothendieckRing R) (hft : Algebra.FiniteType R S) : IsGrothendieckRing S := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  exact (hG.mvPolynomial_fin n).of_surjective f.toRingHom hf

/-- **The weakest form of the hypothesis `T_358` actually uses.**  A Noetherian J-2 domain all of
whose localizations at *maximal* ideals are analytically unramified is N-1.

This is `isN1_of_forall_isMaximal` (Stacks [0333](https://stacks.math.columbia.edu/tag/0333))
composed with Rees's theorem (`isN1_of_isReduced_localCompletion`, Stacks
[032Y](https://stacks.math.columbia.edu/tag/032Y)(5)), and it is stated separately because it
pins down *exactly* what `isN1_of_isGrothendieckRing_of_finiteType` — and hence `T_358` — consumes
from the G-ring hypothesis on `S`:

* only the local rings at **maximal** ideals occur, never at a general prime;
* about each of them only `(S_𝔪)^∧` **reduced** is used — not regularity of the formal fibres, and
  not their geometric regularity;
* and by `DartLean.isReduced_localCompletion_of_isDomain` even that follows from reducedness of
  the **single** formal fibre over `(0)`, i.e. of `Frac(S_𝔪) ⊗_{S_𝔪} (S_𝔪)^∧`.

So `DartLean.hasGeometricallyRegularFormalFibers_polynomial_atPrime` is a strictly stronger
statement than `T_358` needs — the weaker obligation stated here would still require all of the
equal-characteristic-`p` heart of Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV), just
none of the regular-homomorphism calculus of Stacks §15.42 — but since the leaf is now proved in
full, the distinction is moot for `T_358`'s own axiom-cleanliness; it remains useful as the
precise statement of what the G-ring hypothesis is *for*. -/
theorem isN1_of_isAnalyticallyUnramified_of_isJ2 {S : Type u} [CommRing S] [IsNoetherianRing S]
    [IsDomain S] (hJ2 : IsJ2 S)
    (h : ∀ (m : Ideal S) [m.IsMaximal], IsReduced (localCompletion (Localization.AtPrime m))) :
    IsN1 S := by
  refine isN1_of_forall_isMaximal (exists_ne_zero_isNormalRing_away hJ2.isOpen_regularLocus)
    fun m _ ↦ ?_
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  exact isN1_of_isReduced_localCompletion (h m)

/-- **The obligation behind `T_358`** (see below).

*Every finite-type algebra `S` over a Noetherian ring with geometrically regular formal fibres
(a G-ring) that is a J-2 domain is **N-1***: the integral closure of `S` in its fraction field is
a finite `S`-module.

This is exactly what remains of DART's `LOG_000358` after `IsJ2.of_finiteType` (the J-2 half of
the ascent step) and `P139.isJapanese_of_isN1` (Stacks 0351, which removes the inseparable case)
have done their work — `T_358` is proved from it with no other input.  It is stated in the
weakest form the rule needs: J-2 sits on `S`, the fraction field `F` is arbitrary rather than
`FractionRing S`, and the G-ring hypothesis stays on the base `R`, because ascending it to `S` is
itself one of the missing pieces.

**It is true** (Stacks [07QV](https://stacks.math.columbia.edu/tag/07QV), EGA IV 7.8.6), and it
is genuinely deep.  Its proof needs, in Mathlib terms:

* Grothendieck's ascent of the G-ring property along finite type maps (Stacks 07PV), to make `S`
  itself a G-ring;
* the J-2 globalisation of N-1 from the local rings of `S` to `S` (Algebra Lemma 10.161.15) —
  *available*, as `isN1_of_forall_isMaximal` above;
* `S` local + G-ring `⟹` `Ŝ` reduced — this one is *available*, as
  `DartLean.isReduced_localCompletion` in `DartLean/Slop/Excellence/FormalFibers.lean` (it is what closes
  `T_365`);
* Rees's theorem, analytically unramified `⟹` N-1 (Stacks 032Y (5)) — this one is *available*, as
  `isN1_of_isReduced_localCompletion` above; it rests on "a Noetherian complete local ring is
  Nagata" (Stacks 032W), which is also available (`DartLean.isN2_of_isAdicComplete`,
  `DartLean/Slop/Excellence/CompleteNagata.lean`), via Cohen (032D) and Tate (032P).

Grothendieck's ascent was the last missing input; it is now **available in full** as
`DartLean.IsGrothendieckRing.of_finiteType`, its leaf
`DartLean.hasGeometricallyRegularFormalFibers_polynomial_atPrime`
(`DartLean/Slop/Excellence/GRingFiniteType.lean`) having been closed via `DartLean/Slop/Excellence/PolynomialGRing.lean` and
`DartLean/Slop/Excellence/RegularFibreCriterion.lean`.  So this statement, and with it `T_358`, is axiom-clean.

*How much of 07PV this proof really uses.*  The G-ring hypothesis is consumed **only** through
`isN1_of_isAnalyticallyUnramified_of_isJ2` above, i.e. only as "`(S_𝔪)^∧` is reduced for every
maximal `𝔪`", and — by `DartLean.isReduced_localCompletion_of_isDomain` — even that needs only the
*generic* formal fibre of `S_𝔪` to be **reduced**.  The proof below nevertheless routes through
the full `IsGrothendieckRing.of_finiteType` rather than that weaker statement: rerouting would not
have made `T_358` any cheaper, since the weakened obligation still needs the whole
equal-characteristic-`p` heart of 07PV (only the regular-homomorphism calculus of Stacks §15.42 is
avoided), and the general `of_finiteType` is wanted in its own right regardless. Both are now
proved in full, so the point is moot in practice.

The N-1/N-2 layer built for this file lives in
`DartLean/Slop/Excellence/N2Japanese.lean`, `DartLean/Slop/Excellence/CompleteNagata.lean`, `DartLean/Slop/Excellence/TateN2.lean`, `DartLean/Slop/CommutativeAlgebra/TateCore.lean` and
`DartLean/Slop/CommutativeAlgebra/AnalyticallyUnramified.lean`. -/
@[stacks 07QV]
theorem isN1_of_isGrothendieckRing_of_finiteType {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] (hG : IsGrothendieckRing R) (hft : Algebra.FiniteType R S)
    (hJ2 : IsJ2 S) (F : Type u) [Field F] [Algebra S F] [IsFractionRing S F] :
    Module.Finite S (integralClosure S F) := by
  have hGS : IsGrothendieckRing S := hG.of_finiteType hft
  have : IsNoetherianRing S := hGS.1
  refine isN1_of_isAnalyticallyUnramified_of_isJ2 hJ2 (fun m _ ↦ ?_) F
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  exact isReduced_localCompletion (hGS.2 m)

/-- **Quasi-excellent `⟹` universally Japanese**, in the form `T_358` consumes: every finite-type
algebra over a G-ring which is a J-2 domain is N-2.  Proved from
`isN1_of_isGrothendieckRing_of_finiteType` (the remaining obligation) by Stacks 0351,
`P139.isJapanese_of_isN1`. -/
theorem P139.isJapanese_of_isGrothendieckRing_of_finiteType {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [IsDomain A] (hG : IsGrothendieckRing R)
    (hft : Algebra.FiniteType R A) (hJ2 : IsJ2 A) : P138.IsJapanese A :=
  P139.isJapanese_of_isN1 hft hJ2 fun _ _ _ _ h1 h2 F _ _ _ =>
    isN1_of_isGrothendieckRing_of_finiteType hG h1 h2 F

end DartLean
