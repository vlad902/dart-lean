module

public import TauCeti.RingTheory.RegularLocalRing.OfQuotient
public import Mathlib.RingTheory.PowerSeries.Ideal
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization

@[expose] public section

universe u

namespace DartLean

open PowerSeries

/-! # `R⟦X⟧` is a regular ring whenever `R` is (the non-local case)

Mathlib knows that `R[X]` is regular when `R` is (`Polynomial.isRegularRing_of_isRegularRing`) and
`MathlibPRs/PR35561` knows the *local* power series statement (`R` regular local ⟹ `R⟦X⟧` regular
local).  The global power series statement — `IsRegularRing R → IsRegularRing R⟦X⟧` — is proved
here (`PowerSeries.isRegularRing_of_isRegularRing`); it is DART's `METAPROP_000014` for
`PROP_000116`.

The classical proof of this fact goes through the flat local criterion
(`isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal`) applied to `R_𝔭 → R⟦X⟧_Q`, which needs both flatness of
`R → R⟦X⟧` (Chase's theorem: `∏_ℕ R` is `R`-flat for Noetherian `R`) and an
identification of the fibre `κ(𝔭) ⊗_R R⟦X⟧` (a localization of `(R⧸𝔭)⟦X⟧`, *not* `κ(𝔭)⟦X⟧`).
**Neither is needed.**  The observation that replaces them is that it suffices to treat the
*maximal* ideals of `R⟦X⟧` (`isRegularRing_of_localization_maximal_isRegularLocalRing`, PR29802,
whose companion is Serre's theorem that a regular local ring is a regular ring), and every maximal
ideal `M` of `R⟦X⟧` contains `X`, because `X` lies in the Jacobson radical
(`DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`).  For such an ideal the situation collapses:

* `X` is a nonzerodivisor of `R⟦X⟧`, hence of `S := R⟦X⟧_M`
  (`IsLocalization.nonZeroDivisors_le_comap`);
* `S ⧸ (X)` is again a localization of `R`, namely at the prime `𝔭 = constantCoeff(M)`
  (`IsLocalization.of_surjective` applied to `constantCoeff : R⟦X⟧ ↠ R`, whose kernel is `(X)`);
* so `S ⧸ (X) ≅ R_𝔭` is regular local, and `TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor`
  (Algebra 10.106.7 / Stacks [00NU], `DartLean/Slop/CommutativeAlgebra/RegularQuotient.lean`) lifts regularity back
  to `S`.

The middle bullet is the whole trick: `R⟦X⟧_Q` is *not* a localization of `R_𝔭⟦X⟧` for a general
prime `Q`, but modulo `X` it is a localization of `R` for every prime `Q ⊇ (X)`.  The same argument
proves the stronger statement `isRegularLocalRing_localization_of_comap` below, for an arbitrary
prime containing `X` — i.e. the regular locus of `Spec R⟦X⟧` contains the image of the regular
locus of `Spec R` under the closed embedding `Spec R ≅ V(X) ↪ Spec R⟦X⟧`.
-/

section Basic

variable {R : Type u} [CommRing R]

/-- The kernel of `constantCoeff : R⟦X⟧ →+* R` is `(X)`. -/
theorem ker_constantCoeff_powerSeries :
    RingHom.ker (constantCoeff (R := R)) = Ideal.span {(X : R⟦X⟧)} := by
  ext g
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hg := PowerSeries.sub_const_eq_shift_mul_X g
    simp only [RingHom.mem_ker.mp h, map_zero, sub_zero] at hg
    rw [hg, Ideal.mem_span_singleton']
    exact ⟨mk fun p ↦ (coeff (p + 1)) g, rfl⟩
  · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h
    simp [RingHom.mem_ker, ← hw]

/-- `X` is a nonzerodivisor of `R⟦X⟧`, for any commutative ring `R`. -/
theorem X_mem_nonZeroDivisors_powerSeries : (X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ := by
  have key : ∀ f : R⟦X⟧, f * X = 0 → f = 0 := by
    intro f hf
    ext n
    have := congrArg (coeff (n + 1)) hf
    simpa using this
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun f hf ↦ key f (by rwa [mul_comm]), key⟩

/-- Every maximal ideal of `R⟦X⟧` contains `X`, since `X` lies in the Jacobson radical
(`1 + gX` has constant coefficient `1`, hence is a unit). -/
theorem X_mem_of_isMaximal {M : Ideal R⟦X⟧} (hM : M.IsMaximal) : (X : R⟦X⟧) ∈ M := by
  have hjac : (X : R⟦X⟧) ∈ Ideal.jacobson (⊥ : Ideal R⟦X⟧) := by
    rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
    intro y
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  exact (sInf_le (show M ∈ {J : Ideal R⟦X⟧ | ⊥ ≤ J ∧ J.IsMaximal} from ⟨bot_le, hM⟩)) hjac

end Basic

section Localization

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- **`S ⧸ (X)` is a localization of `R`.**

If `Q` is the contraction `π⁻¹(𝔭)` of a prime `𝔭` of `R` along `π = constantCoeff` — equivalently,
a prime of `R⟦X⟧` containing `X` — and `S` is a localization of `R⟦X⟧` at `Q`, then `S ⧸ (X)` is a
localization of `R` at `𝔭`.

This is the key step behind both `isRegularLocalRing_of_isLocalization_of_comap` and its Gorenstein
counterpart `isGorensteinLocalRing_of_isLocalization_of_comap`
(`DartLean/Slop/PowerSeries/PowerSeriesGorenstein.lean`): `R⟦X⟧_Q` is *not* a localization of `R_𝔭⟦X⟧` for a
general prime `Q`, but modulo `X` it is a localization of `R` for every prime `Q ⊇ (X)`.  It is
`IsLocalization.of_surjective` applied to the surjection `constantCoeff : R⟦X⟧ ↠ R`, whose kernel
`(X)` is contained in `Q`. -/
theorem isLocalization_quotient_span_X_of_comap
    (p : Ideal R) [hp : p.IsPrime] (Q : Ideal R⟦X⟧) [hQ : Q.IsPrime]
    (hQp : Q = p.comap (constantCoeff (R := R)))
    (S : Type u) [CommRing S] [Algebra R⟦X⟧ S] [IsLocalization.AtPrime S Q]
    [Algebra R S] [IsScalarTower R R⟦X⟧ S] :
    IsLocalization p.primeCompl (S ⧸ Ideal.span {algebraMap R⟦X⟧ S (X : R⟦X⟧)}) := by
  classical
  have hCmem : ∀ a : R, (C a : R⟦X⟧) ∈ Q ↔ a ∈ p := by
    intro a; rw [hQp]; simp [Ideal.mem_comap]
  have hX : (X : R⟦X⟧) ∈ Q := by
    rw [hQp]; simp [Ideal.mem_comap]
  have hker : RingHom.ker (constantCoeff (R := R)) ≤ Q := by
    rw [ker_constantCoeff_powerSeries, Ideal.span_le, Set.singleton_subset_iff]
    exact hX
  set x : S := algebraMap R⟦X⟧ S X with hx
  have hH : (Ideal.Quotient.mk (Ideal.span {x})).comp (algebraMap R⟦X⟧ S)
      = (algebraMap R (S ⧸ Ideal.span {x})).comp (constantCoeff (R := R)) := by
    ext f
    have halg : algebraMap R (S ⧸ Ideal.span {x})
        = (Ideal.Quotient.mk (Ideal.span {x})).comp (algebraMap R S) :=
      IsScalarTower.algebraMap_eq R S (S ⧸ Ideal.span {x})
    have halgRS : (algebraMap R S) = (algebraMap R⟦X⟧ S).comp (algebraMap R R⟦X⟧) :=
      IsScalarTower.algebraMap_eq R R⟦X⟧ S
    simp only [RingHom.coe_comp, Function.comp_apply, halg, halgRS]
    rw [Ideal.Quotient.eq, ← map_sub]
    have hsub : f - (algebraMap R R⟦X⟧) (constantCoeff f) =
        (mk fun p ↦ (coeff (p + 1)) f) * X := by
      simpa using PowerSeries.sub_const_eq_shift_mul_X f
    rw [hsub, map_mul, ← hx]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hH' : RingHom.ker (Ideal.Quotient.mk (Ideal.span {x}))
      ≤ (RingHom.ker (constantCoeff (R := R))).map (algebraMap R⟦X⟧ S) := by
    rw [Ideal.mk_ker, ker_constantCoeff_powerSeries, Ideal.map_span]
    simp [hx]
  have hloc : IsLocalization (Q.primeCompl.map (constantCoeff (R := R)))
      (S ⧸ Ideal.span {x}) :=
    IsLocalization.of_surjective (M := Q.primeCompl) S (constantCoeff (R := R))
      PowerSeries.constantCoeff_surj (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hH hH'
  have hsubm : Q.primeCompl.map (constantCoeff (R := R)) = p.primeCompl := by
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩
      intro hmem
      refine hf ?_
      have h1 : (C (constantCoeff f) : R⟦X⟧) ∈ Q := (hCmem _).2 hmem
      have h2 : f - C (constantCoeff f) ∈ Q := by
        refine hker ?_
        simp [RingHom.mem_ker]
      simpa using Q.add_mem h2 h1
    · intro ha
      exact ⟨C a, fun hmem ↦ ha ((hCmem a).1 hmem), by simp⟩
  rwa [hsubm] at hloc

/-- **The regular locus of `Spec R⟦X⟧` contains `V(X) ∩ π⁻¹(Reg(Spec R))`.**

If `Q` is the contraction `π⁻¹(𝔭)` of a prime of `R` along `π = constantCoeff` — equivalently, a
prime of `R⟦X⟧` containing `X` — and `R_𝔭` is regular local, then any localization `S` of `R⟦X⟧`
at `Q` is regular local.

The proof identifies `S ⧸ (X)` with `R_𝔭` (`IsLocalization.of_surjective`, applied to the
surjection `constantCoeff : R⟦X⟧ ↠ R` whose kernel `(X)` is contained in `Q`) and then applies
Algebra 10.106.7 (`TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor`), `X` being a nonzerodivisor. -/
theorem isRegularLocalRing_of_isLocalization_of_comap
    (p : Ideal R) [hp : p.IsPrime] (Q : Ideal R⟦X⟧) [hQ : Q.IsPrime]
    (hQp : Q = p.comap (constantCoeff (R := R)))
    (S : Type u) [CommRing S] [Algebra R⟦X⟧ S] [IsLocalization.AtPrime S Q]
    [Algebra R S] [IsScalarTower R R⟦X⟧ S]
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    IsRegularLocalRing S := by
  classical
  set x : S := algebraMap R⟦X⟧ S X with hx
  have hxnzd : x ∈ nonZeroDivisors S :=
    IsLocalization.nonZeroDivisors_le_comap (M := Q.primeCompl) (S := S)
      X_mem_nonZeroDivisors_powerSeries
  -- `S ⧸ (X)` is a localization of `R`, via `constantCoeff`
  have hloc : IsLocalization p.primeCompl (S ⧸ Ideal.span {x}) :=
    isLocalization_quotient_span_X_of_comap p Q hQp S
  have : IsLocalRing (S ⧸ Ideal.span {x}) :=
    IsLocalization.AtPrime.isLocalRing (S ⧸ Ideal.span {x}) p
  have : IsRegularLocalRing (S ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        (S ⧸ Ideal.span {x})).toRingEquiv
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S Q
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing Q.primeCompl S inferInstance
  have hxm : x ∈ IsLocalRing.maximalIdeal S :=
    IsLocalRing.le_maximalIdeal
      (Ideal.Quotient.nontrivial_iff.mp inferInstance) (Ideal.mem_span_singleton_self x)
  exact TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor S hxm hxnzd

/-- **`R⟦X⟧` is a regular ring whenever `R` is.**  (Matsumura, *Commutative Ring Theory*, Thm 19.5
gives the local case; this is the standard global statement, e.g. Bourbaki, *Commutative Algebra*
X §3, or Stacks-style "regularity ascends to power series rings".)

Every maximal ideal `M` of `R⟦X⟧` contains `X` (Jacobson radical), hence is the contraction of the
prime `constantCoeff(M)` of `R`, so `isRegularLocalRing_of_isLocalization_of_comap` applies to all
of them; `isRegularRing_of_localization_maximal_isRegularLocalRing` (PR29802) then upgrades that to
regularity at *every* prime. -/
instance PowerSeries.isRegularRing_of_isRegularRing (R : Type u) [CommRing R] [IsRegularRing R] :
    IsRegularRing R⟦X⟧ := by
  apply isRegularRing_of_localization_maximal_isRegularLocalRing
  intro M hM
  have : M.IsPrime := hM.isPrime
  have hker : RingHom.ker (constantCoeff (R := R)) ≤ M := by
    rw [ker_constantCoeff_powerSeries, Ideal.span_le, Set.singleton_subset_iff]
    exact X_mem_of_isMaximal hM
  have hp : (M.map (constantCoeff (R := R))).IsPrime :=
    Ideal.map_isPrime_of_surjective PowerSeries.constantCoeff_surj hker
  refine isRegularLocalRing_of_isLocalization_of_comap (M.map (constantCoeff (R := R))) M ?_
    (Localization.AtPrime M) (IsRegularRing.isRegularLocalRing_localization _)
  rw [Ideal.comap_map_of_surjective' (constantCoeff (R := R)) PowerSeries.constantCoeff_surj,
    sup_eq_left.mpr hker]

end Localization

end DartLean
