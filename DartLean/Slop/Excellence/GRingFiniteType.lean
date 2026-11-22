module

public import DartLean.Slop.Excellence.PolynomialGRing
public import DartLean.Slop.Excellence.FormalFibers

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct

/-!
# Ascent of the G-ring property along a finite-type ring map (Stacks 07PV)

This module reduces Grothendieck's theorem (`DartLean.IsGrothendieckRing.of_finiteType`, Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV) = Proposition 15.51.10) to the single local
statement `hasGeometricallyRegularFormalFibers_polynomial_atPrime`:

  for `A` a **local** G-ring and `Q ⊆ A[x]` a prime lying over the maximal ideal of `A`, the
  local ring `A[x]_Q` has geometrically regular formal fibres.

It does so by discharging the "bookkeeping" half of Stacks' proof:

* the G-ring property descends to quotients (`IsGrothendieckRing.quotient`, from
  `HasGeometricallyRegularFormalFibers.quotient`) and to localizations
  (`IsGrothendieckRing.of_isLocalization`);
* a finite-type algebra is a quotient of `R[x₁,…,x_n]`, and `R[x₁,…,x_n]` is built from `R[x]`
  by induction (`IsGrothendieckRing.mvPolynomial_fin`);
* for `R[x]` a prime `p ⊆ R[x]` may be replaced by its image in `R_q[x]`, where `q = p ∩ R`
  (`IsGrothendieckRing.polynomial`) — the "we may replace `R` by `R_𝔭`" step of Stacks.

-/

section Quotient

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **Geometrically regular formal fibres descend to a quotient.**  If the Noetherian local ring
`A` has geometrically regular formal fibres, so does `A ⧸ J` for any ideal `J` with `A ⧸ J`
nontrivial.

This is the surjective half of Stacks [07PN](https://stacks.math.columbia.edu/tag/07PN)
/ [07PP](https://stacks.math.columbia.edu/tag/07PP): a prime `Q` of `A ⧸ J` is a prime `q ⊇ J`
of `A` with the *same* residue field, and `L ⊗_{A ⧸ J} (A ⧸ J)^∧ = L ⊗_A A^∧`. -/
theorem HasGeometricallyRegularFormalFibers.quotient (h : HasGeometricallyRegularFormalFibers A)
    (J : Ideal A) [IsLocalRing (A ⧸ J)] : HasGeometricallyRegularFormalFibers (A ⧸ J) := by
  intro Q hQ L _ _ hfin
  let : Algebra (A ⧸ J) L :=
    ((algebraMap Q.ResidueField L).comp (algebraMap (A ⧸ J) Q.ResidueField)).toAlgebra
  have : IsScalarTower (A ⧸ J) Q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  set q : Ideal A := Q.comap (Ideal.Quotient.mk J) with hqdef
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let rho : q.ResidueField →+* Q.ResidueField :=
    Ideal.ResidueField.map q Q (Ideal.Quotient.mk J) rfl
  have hrho : Function.Bijective rho :=
    (RingHom.surjectiveOnStalks_of_surjective
      Ideal.Quotient.mk_surjective).residueFieldMap_bijective q Q rfl
  let : Algebra q.ResidueField Q.ResidueField := rho.toAlgebra
  let : Algebra q.ResidueField L := ((algebraMap Q.ResidueField L).comp rho).toAlgebra
  have : IsScalarTower q.ResidueField Q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite q.ResidueField Q.ResidueField :=
    Module.Finite.of_surjective (Algebra.linearMap q.ResidueField Q.ResidueField) hrho.surjective
  have hfin' : Module.Finite q.ResidueField L := Module.Finite.trans Q.ResidueField L
  let : Algebra A L :=
    ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
  have hreg : IsRegularRing (L ⊗[A] localCompletion A) := h q L hfin'
  have : IsScalarTower A (A ⧸ J) L := by
    refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
    change (algebraMap Q.ResidueField L) (rho (algebraMap A q.ResidueField a)) =
      (algebraMap Q.ResidueField L) (algebraMap (A ⧸ J) Q.ResidueField _)
    exact congrArg (algebraMap Q.ResidueField L)
      (Ideal.ResidueField.map_algebraMap q Q (Ideal.Quotient.mk J) rfl a)
  have := hreg
  exact IsRegularRing.of_ringEquiv (tensorLocalCompletionQuotientEquiv J L).symm

end Quotient

section Descent

/-- **A quotient of a G-ring is a G-ring.**

For a prime `P` of `R ⧸ I` lying under `p ⊆ R`, the local ring `(R ⧸ I)_P` is
`R_p ⧸ I R_p` (`IsLocalization.of_surjective` plus
`Ideal.map_primeCompl_comap_of_surjective`), and geometrically regular formal fibres descend to
quotients by `HasGeometricallyRegularFormalFibers.quotient`.

This is the special case of Stacks [07PP](https://stacks.math.columbia.edu/tag/07PP)(3) for a
surjection (which is in particular quasi-finite). -/
theorem IsGrothendieckRing.quotient {R : Type u} [CommRing R] (h : IsGrothendieckRing R)
    (I : Ideal R) : IsGrothendieckRing (R ⧸ I) := by
  have hN : IsNoetherianRing R := h.1
  refine ⟨inferInstance, fun P hP ↦ ?_⟩
  set p : Ideal R := P.comap (Ideal.Quotient.mk I) with hpdef
  have : p.IsPrime := Ideal.comap_isPrime _ _
  set A : Type u := Localization.AtPrime p with hAdef
  have hNA : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  set J : Ideal A := I.map (algebraMap R A) with hJdef
  -- `J` sits inside the maximal ideal of `A`, so `A ⧸ J` is a nontrivial local ring.
  have hJle : J ≤ IsLocalRing.maximalIdeal A := by
    rw [hJdef, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono (fun a ha ↦ Ideal.mem_comap.2
      (by rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact P.zero_mem))
  have hJtop : J ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal A).ne_top_iff_one.mp (Ideal.IsMaximal.ne_top inferInstance)
      (hJle (htop ▸ Submodule.mem_top))
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJtop
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  -- `A ⧸ J` is the localization of `R ⧸ I` at `P`.
  let _ : Algebra (R ⧸ I) (A ⧸ J) :=
    (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (algebraMap R A))
      (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha))).toAlgebra
  have hloc : IsLocalization (Submonoid.map (Ideal.Quotient.mk I) p.primeCompl) (A ⧸ J) :=
    IsLocalization.of_surjective p.primeCompl A (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (by ext r; rfl)
      (by simp [Ideal.mk_ker, hJdef])
  have hmap : Submonoid.map (Ideal.Quotient.mk I) p.primeCompl = P.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective P
  have : IsLocalization P.primeCompl (A ⧸ J) := hmap ▸ hloc
  let e : Localization.AtPrime P ≃ₐ[R ⧸ I] (A ⧸ J) :=
    IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (A ⧸ J)
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e.symm.toRingEquiv
    ((h.2 p).quotient J)

/-- **The G-ring property transports along a surjective ring map.** -/
theorem IsGrothendieckRing.of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (h : IsGrothendieckRing R) (f : R →+* S) (hf : Function.Surjective f) :
    IsGrothendieckRing S :=
  IsGrothendieckRing.of_ringEquiv' (RingHom.quotientKerEquivOfSurjective hf)
    (h.quotient (RingHom.ker f))

/-- **A localization of a G-ring is a G-ring.**

The primes of a localization `A` of `R` at a submonoid `M` are primes `P` of `A`, and
`A_P ≅ R_{P ∩ R}` (by `IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`), so
the local rings occurring in the G-ring condition for `A` already occur in the one for `R`. -/
theorem IsGrothendieckRing.of_isLocalization {R : Type u} [CommRing R]
    (h : IsGrothendieckRing R) (M : Submonoid R) (A : Type u) [CommRing A] [Algebra R A]
    [IsLocalization M A] :
    IsGrothendieckRing A := by
  have hN : IsNoetherianRing R := h.1
  refine ⟨IsLocalization.isNoetherianRing M A inferInstance, fun P hP ↦ ?_⟩
  have hPR : (P.comap (algebraMap R A)).IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime (Localization.AtPrime P) (P.comap (algebraMap R A)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (T := Localization.AtPrime P) P
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'
    (IsLocalization.algEquiv (P.comap (algebraMap R A)).primeCompl
      (Localization.AtPrime (P.comap (algebraMap R A)))
      (Localization.AtPrime P)).toRingEquiv (h.2 _)

end Descent


section Polynomial

open Polynomial in
/-- **The crux of Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)**: *for a local G-ring
`A` and a prime `Q ⊆ A[x]` lying over the maximal ideal of `A`, the local ring `A[x]_Q` has
geometrically regular formal fibres.*

This is now proved from `DartLean.hasGeometricallyRegularFormalFibers_polynomial_atPrime'`
(`DartLean/Slop/Excellence/PolynomialGRing.lean`), which assembles

* Stacks' **steps 3–6** for `A` complete
  (`DartLean.hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete`);
* Stacks' **step 2**, the reduction to `A^∧`, in two halves:
  * the completion comparison `(A[x]_Q)^∧ ≃ (A^∧[x]_{Q'})^∧` (`DartLean.locCompletionEquiv`), and
  * the composition law [07QI](https://stacks.math.columbia.edu/tag/07QI), whose only genuinely
    mathematical ingredient is Stacks Algebra 10.166.1
    ([0381](https://stacks.math.columbia.edu/tag/0381)) —
    `DartLean.isRegularRing_tensor_of_essFiniteType`, the upgrade of geometric regularity from
    *finite* to *finitely generated* residue extensions, which is needed because the residue field
    of the generic point of the closed fibre of `A[x]` is `κ(𝔭)(x)`.

Neither [07PT](https://stacks.math.columbia.edu/tag/07PT) nor
[07NT](https://stacks.math.columbia.edu/tag/07NT) is needed: no step uses maximality of `Q`, and
only the *composition* of regular maps is used, never the descent.

This last step — [07QI] applied to the one instance the leaf needs — is proved by
`DartLean.isRegularRing_tensor_localCompletion_polynomial` (`DartLean/Slop/Excellence/PolynomialGRing.lean`, via
`DartLean/Slop/Excellence/RegularFibreCriterion.lean`). -/
@[stacks 07PV]
theorem hasGeometricallyRegularFormalFibers_polynomial_atPrime {A : Type u} [CommRing A]
    [IsLocalRing A] (h : IsGrothendieckRing A) (Q : Ideal A[X]) [Q.IsPrime]
    (hQ : Q.comap (C : A →+* A[X]) = IsLocalRing.maximalIdeal A) :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime Q) := by
  have hN : IsNoetherianRing A := h.1
  refine hasGeometricallyRegularFormalFibers_polynomial_atPrime'
    h.hasGeometricallyRegularFormalFibers Q ?_
  exact Ideal.map_le_iff_le_comap.2 (le_of_eq hQ.symm)

open Polynomial Ideal IsLocalRing in
/-- **The polynomial ring over a G-ring is a G-ring**, reduced to the local case.

Given a prime `p ⊆ R[x]` with contraction `q ⊆ R`, the ring `R_q[x]` is the localization of
`R[x]` at `C(R ∖ q)` (`Polynomial.isLocalization`), `p` extends to a prime `pS` of `R_q[x]`
contracting to `p`, and `R[x]_p = R_q[x]_{pS}`
(`IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`).  Moreover `pS` lies over
the maximal ideal of `R_q`.  So the statement follows from
`hasGeometricallyRegularFormalFibers_polynomial_atPrime` applied to the local G-ring `R_q`
(`IsGrothendieckRing.of_isLocalization`).

The bookkeeping is copied from Mathlib's `Polynomial.isRegularRing_of_isRegularRing`, which
performs exactly the same reduction for regularity. -/
theorem IsGrothendieckRing.polynomial {R : Type u} [CommRing R] (h : IsGrothendieckRing R) :
    IsGrothendieckRing R[X] := by
  have hN : IsNoetherianRing R := h.1
  refine ⟨inferInstance, fun p hp ↦ ?_⟩
  let q := p.comap (C : R →+* R[X])
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map (C : R →+* R[X]) q.primeCompl
  let _ : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have heq : comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime pS)
      (Localization.AtPrime p)).toRingEquiv
    (hasGeometricallyRegularFormalFibers_polynomial_atPrime
      (h.of_isLocalization q.primeCompl (Localization.AtPrime q)) pS heq)

/-- **A polynomial ring in finitely many variables over a G-ring is a G-ring**, by induction on
the number of variables from `IsGrothendieckRing.polynomial`. -/
theorem IsGrothendieckRing.mvPolynomial_fin {R : Type u} [CommRing R] (h : IsGrothendieckRing R) :
    ∀ n : ℕ, IsGrothendieckRing (MvPolynomial (Fin n) R)
  | 0 => IsGrothendieckRing.of_ringEquiv'
      (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv h
  | n + 1 => IsGrothendieckRing.of_ringEquiv'
      (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv (h.mvPolynomial_fin n).polynomial

end Polynomial

end DartLean
