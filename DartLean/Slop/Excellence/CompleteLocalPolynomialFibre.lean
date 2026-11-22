module

public import DartLean.Slop.Excellence.GenericFibrePolynomial
public import DartLean.Slop.Excellence.PolynomialFormalFibre

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct
open Polynomial IsLocalRing

/-!
# The polynomial ring over a complete local ring has geometrically regular formal fibres

This file assembles steps 3–6 of Stacks' proof of
[07PV](https://stacks.math.columbia.edu/tag/07PV) (Proposition 15.51.10) — everything *after* the
reduction of the coefficient ring to a complete local ring:

* replace `A` by `A ⧸ (A ∩ 𝔯)`, so that `A` is a complete local **domain** and `𝔯 ∩ A = (0)`
  (Stacks 15.51.2 = [07PN], available as `DartLean.IsGeomRegularFibre.of_quotient`);
* Cohen ([032D], `DartLean.exists_mvPowerSeries_injective_finite`): `A` is finite over a power
  series ring `A₀ = Λ⟦x₁,…,x_e⟧`, hence `A[x] ⧸ 𝔯` is finite over `A₀[x] ⧸ 𝔯₀`, and Stacks
  15.51.3(1) = [07PP] (`DartLean.GenericFibreGeomRegular.of_finite`) descends the statement;
* for `A₀[x] ⧸ 𝔯₀` split on the characteristic and on whether `𝔯₀ = (0)`:
  * characteristic zero — `A₀[x]` is regular, so its localizations and their completions are, and
    every finite extension of a characteristic-zero field is separable;
  * characteristic `p` and `𝔯₀ = (0)` — Stacks 15.51.5 = [07PR] with one polynomial variable
    (`DartLean.genericFibreGeomRegular_polynomial_mvPowerSeries_charP`);
  * characteristic `p` and `𝔯₀ ≠ (0)` — Stacks 15.51.9 = [07PU]
    (`DartLean.isRegularRing_tensorE_polynomial_fibre`).

The upshot is `DartLean.hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete`: for a
Noetherian complete local ring `A` and **any** prime `Q ⊆ A[x]`, the local ring `A[x]_Q` has
geometrically regular formal fibres.  (Stacks first restricts to `Q` maximal using
[07PT](https://stacks.math.columbia.edu/tag/07PT); that restriction is not needed here.)
-/

/-! ## The formal fibre of a quotient -/

section QuotientFibre

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **The formal fibre of a quotient is a formal fibre.**  For `L` any algebra over `A ⧸ J`,
`L ⊗_{A ⧸ J} (A ⧸ J)^∧ ≅ L ⊗_A A^∧`, because `A^∧ ⧸ J A^∧ = (A ⧸ J)^∧`.

This is the isomorphism underlying Stacks [07PN](https://stacks.math.columbia.edu/tag/07PN); it
is extracted here so that it can be used in *both* directions (`IsGeomRegularFibre.of_quotient`
uses it only from `A ⧸ J` to `A`). -/
noncomputable def tensorLocalCompletionQuotientEquiv (J : Ideal A) [IsLocalRing (A ⧸ J)]
    (L : Type u) [CommRing L] [Algebra A L] [Algebra (A ⧸ J) L] [IsScalarTower A (A ⧸ J) L] :
    (L ⊗[A ⧸ J] localCompletion (A ⧸ J)) ≃+* (L ⊗[A] localCompletion A) :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := A ⧸ J) (A₁ := L))
    ((localQuotientAdicCompletionAlgEquiv J).symm.trans
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (localCompletion A)
        J))).toRingEquiv).trans
    (Algebra.TensorProduct.cancelBaseChange A (A ⧸ J) (A ⧸ J) L (localCompletion A)).toRingEquiv

end QuotientFibre

/-! ## Transport lemmas -/

section Transport

/-- **Geometric regularity of a formal fibre transports along a ring isomorphism** of the local
ring, keeping the residue-field-like algebra `K` fixed.

This is the local-ring half of `DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'`, extracted so
that it can be applied to a single fibre. -/
theorem IsGeomRegularFibre.of_ringEquiv {D D' : Type u} [CommRing D] [CommRing D'] [IsLocalRing D]
    [IsLocalRing D'] (e : D ≃+* D') (K : Type u) [Field K] [Algebra D K] [Algebra D' K]
    (he : ∀ d : D, algebraMap D K d = algebraMap D' K (e d))
    (h : IsGeomRegularFibre D K) : IsGeomRegularFibre D' K := by
  intro L _ _ _ _ hfin
  let _ : Algebra D L := ((algebraMap D' L).comp (e : D →+* D')).toAlgebra
  have hDL : ∀ d : D, algebraMap D L d = algebraMap D' L (e d) := fun _ ↦ rfl
  have : IsScalarTower D K L := by
    refine IsScalarTower.of_algebraMap_eq fun d ↦ ?_
    rw [hDL d, he d, ← IsScalarTower.algebraMap_apply D' K L]
  have hreg : IsRegularRing (L ⊗[D] localCompletion D) := h L hfin
  -- `localCompletion D` as a `D'`-algebra, restricting scalars along `e.symm`
  let _ : Algebra D' (localCompletion D) :=
    ((algebraMap D (localCompletion D)).comp (e.symm : D' →+* D)).toAlgebra
  have hsmulL : ∀ (d : D) (l : L), d • l = e d • l := fun d l ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, hDL d]
  have hsmulC : ∀ (d : D) (x : localCompletion D), d • x = e d • x := fun d x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
    change algebraMap D (localCompletion D) d =
      algebraMap D (localCompletion D) (e.symm (e d))
    rw [e.symm_apply_apply]
  have : SMulCommClass D' D L := ⟨fun b a l ↦ by
    simp only [Algebra.smul_def]
    rw [mul_left_comm]⟩
  have : TensorProduct.CompatibleSMul D' D L (localCompletion D) := ⟨fun a l x ↦ by
    rw [hsmulL a l, hsmulC a x, TensorProduct.smul_tmul]⟩
  have : TensorProduct.CompatibleSMul D D' L (localCompletion D) := ⟨fun b l x ↦ by
    rw [← e.apply_symm_apply b, ← hsmulL (e.symm b) l, ← hsmulC (e.symm b) x,
      TensorProduct.smul_tmul]⟩
  let f : localCompletion D ≃+* localCompletion D' := maximalAdicCompletionCongr e
  let fₐ : localCompletion D ≃ₐ[D'] localCompletion D' := AlgEquiv.ofRingEquiv (f := f) fun b ↦
    (maximalAdicCompletionCongr_of e (e.symm b)).trans
      (congrArg (AdicCompletion.of (IsLocalRing.maximalIdeal D') D') (e.apply_symm_apply b))
  let E1 := Algebra.TensorProduct.equivOfCompatibleSMul D' D ℕ L (localCompletion D)
  let E2 := Algebra.TensorProduct.congr (R := D') (AlgEquiv.refl (R := D') (A₁ := L)) fₐ
  have := hreg
  exact IsRegularRing.of_ringEquiv (E1.toRingEquiv.trans E2.toRingEquiv)

/-- **Geometric regularity of the generic formal fibre transports along a ring isomorphism of the
base.**  Cheap, because `GenericFibreGeomRegular` quantifies over all models of the localization:
a model for `A'` at `𝔭'` is literally a model for `A` at `𝔭`. -/
theorem GenericFibreGeomRegular.of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A']
    (e : A ≃+* A') (𝔭 : Ideal A) [𝔭.IsPrime] (𝔭' : Ideal A') [𝔭'.IsPrime]
    (h𝔭 : ∀ a : A, e a ∈ 𝔭' ↔ a ∈ 𝔭) (h : GenericFibreGeomRegular A 𝔭) :
    GenericFibreGeomRegular A' 𝔭' := by
  intro D _ _ _ _ K _ _ _
  let _ : Algebra A D := ((algebraMap A' D).comp (e : A →+* A')).toAlgebra
  have hAD : ∀ a : A, algebraMap A D a = algebraMap A' D (e a) := fun _ ↦ rfl
  have hM : Submonoid.map (e : A →+* A') 𝔭.primeCompl = 𝔭'.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun hc ↦ ha ((h𝔭 a).1 hc)
    · intro hx
      exact ⟨e.symm x, fun hc ↦ hx (by rw [← e.apply_symm_apply x]; exact (h𝔭 _).2 hc), by
        simp⟩
  have : IsLocalization 𝔭.primeCompl D :=
    IsLocalization.of_ringEquiv_left (K := D) e hM hAD
  exact h D K

/-- The form of `GenericFibreGeomRegular.of_ringEquiv` used at the call sites: the ideal on the
source side is never named, which matters when the source is an `Ideal.Quotient` (whose
`Semiring` instances do not match the ones derived from its `CommRing` instance). -/
theorem GenericFibreGeomRegular.of_ringEquiv' {A A' : Type u} [CommRing A] [CommRing A']
    (e : A ≃+* A') (𝔭' : Ideal A') [𝔭'.IsPrime]
    (h : ∀ (𝔭 : Ideal A) [𝔭.IsPrime], GenericFibreGeomRegular A 𝔭) :
    GenericFibreGeomRegular A' 𝔭' := by
  have : (𝔭'.comap (e : A →+* A')).IsPrime := Ideal.comap_isPrime _ _
  exact GenericFibreGeomRegular.of_ringEquiv e (𝔭'.comap (e : A →+* A')) 𝔭'
    (fun _ ↦ Iff.rfl) (h _)

/-- Transport along the canonical isomorphism `R ⧸ ker f ≅ T` for a surjection `f : R → T`.
Stated with `R` and `T` variable rings so that the `RingEquiv` is built in a context where the
`Ideal.Quotient` instances still reduce. -/
theorem GenericFibreGeomRegular.of_quotient_ker {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h : ∀ (𝔭 : Ideal (R ⧸ RingHom.ker f)) [𝔭.IsPrime],
        GenericFibreGeomRegular (R ⧸ RingHom.ker f) 𝔭) :
    GenericFibreGeomRegular T 𝔮 :=
  GenericFibreGeomRegular.of_ringEquiv' (RingHom.quotientKerEquivOfSurjective hf) 𝔮 h

end Transport

/-! ## The residue field of a nonzero prime of `A[x]` lying over `(0)` is finite over `Frac A` -/

section Finiteness

/-- Let `A` be a domain with fraction field `F` and let `𝔯 ⊆ A[x]` be a **nonzero** prime.  If `K`
is a fraction field of `A[x] ⧸ 𝔯` whose `A`-algebra structure factors through `F` — which forces
`𝔯 ∩ A = (0)` — then `K` is a *finite* extension of `F`.

Indeed `K` is generated over `F` by the image `θ` of `x`, and `θ` is a root of any nonzero
element of `𝔯`, hence integral over `F`.

This is the dichotomy behind Stacks' split of the last step of
[07PV](https://stacks.math.columbia.edu/tag/07PV) into `𝔯 = (0)` ([07PR]) and `𝔯 ≠ (0)`
([07PU]): in the second case the residue field `κ(𝔯)` is finite over `Frac A`, which is exactly
the hypothesis of `DartLean.isRegularRing_tensorE_polynomial_fibre`. -/
theorem module_finite_of_isFractionRing_polynomial_quotient
    {A : Type u} [CommRing A] [IsDomain A] {𝔯 : Ideal A[X]} [𝔯.IsPrime] (hne : 𝔯 ≠ ⊥)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (K : Type u) [Field K] [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    [Algebra (A[X] ⧸ 𝔯) K] [IsFractionRing (A[X] ⧸ 𝔯) K]
    (hcompat : ∀ a : A, algebraMap A K a = algebraMap (A[X] ⧸ 𝔯) K (Ideal.Quotient.mk 𝔯 (C a))) :
    Module.Finite F K := by
  classical
  set θ : K := algebraMap (A[X] ⧸ 𝔯) K (Ideal.Quotient.mk 𝔯 X) with hθdef
  -- the composite `A[x] → A[x] ⧸ 𝔯 → K` is evaluation at `θ`
  have hmk : ∀ f : A[X], algebraMap (A[X] ⧸ 𝔯) K (Ideal.Quotient.mk 𝔯 f) =
      Polynomial.eval₂ (algebraMap A K) θ f := by
    have hext : ((algebraMap (A[X] ⧸ 𝔯) K).comp (Ideal.Quotient.mk 𝔯)) =
        Polynomial.eval₂RingHom (algebraMap A K) θ :=
      Polynomial.ringHom_ext (fun a ↦ by simpa using (hcompat a).symm) (by simp [hθdef])
    intro f
    exact congrFun (congrArg (fun h : A[X] →+* K ↦ (h : A[X] → K)) hext) f
  -- `θ` is integral over `F`
  obtain ⟨g, hg𝔯, hg0⟩ : ∃ g ∈ 𝔯, g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm (fun x hx ↦ by simpa using hcon x hx) bot_le)
  have hAF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hgeval : Polynomial.eval₂ (algebraMap A K) θ g = 0 := by
    rw [← hmk g, Ideal.Quotient.eq_zero_iff_mem.2 hg𝔯, map_zero]
  have hg'0 : g.map (algebraMap A F) ≠ 0 := by
    simpa [Polynomial.map_eq_zero_iff hAF] using hg0
  have haeval : Polynomial.aeval θ (g.map (algebraMap A F)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq A F K]
    exact hgeval
  have halg : IsAlgebraic F θ := ⟨g.map (algebraMap A F), hg'0, haeval⟩
  have hint : IsIntegral F θ := halg.isIntegral
  -- `K = F(θ)`
  set S : IntermediateField F K := IntermediateField.adjoin F {θ} with hSdef
  have hfd : FiniteDimensional F S := IntermediateField.adjoin.finiteDimensional hint
  have hmem : ∀ f : A[X], Polynomial.eval₂ (algebraMap A K) θ f ∈ S := by
    intro f
    have h1 : Polynomial.eval₂ (algebraMap A K) θ f =
        Polynomial.aeval θ (f.map (algebraMap A F)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq A F K]
    rw [h1]
    have h2 : Polynomial.aeval θ (f.map (algebraMap A F)) ∈ Algebra.adjoin F ({θ} : Set K) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin F ({θ} : Set K) h2
  have htop : S = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A[X] ⧸ 𝔯) (K := K) z
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hmk x', hmk y']
    exact S.div_mem (hmem x') (hmem y')
  have : FiniteDimensional F ((⊤ : IntermediateField F K)) := htop ▸ hfd
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := K)).toLinearEquiv

end Finiteness

/-! ## Step 6: the generic formal fibre of `(A[x] ⧸ 𝔯)_𝔮` for a regular base `A` -/

section Base

variable {A : Type u} [CommRing A] [IsDomain A] [IsRegularRing A]

/-- **The case `𝔯 ≠ (0)` of step 6 of Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV).**

`E` is a model of `A[x]_Q`, where `Q ⊆ A[x]` is the prime under `𝔮`; the hypothesis `hpos` is
Stacks 15.51.9 = [07PU] for `E`, in the form "`A[x]_Q^∧ ⊗_{A[x]} L` is regular for every
`A[x]`-algebra field `L` finite over `Frac A`".  The conclusion is the corresponding statement
for the quotient `(A[x] ⧸ 𝔯)_𝔮`, obtained from the [07PN] isomorphism
`tensorLocalCompletionQuotientEquiv`.

The reason `hpos` applies at all is `module_finite_of_isFractionRing_polynomial_quotient`: for
`𝔯 ≠ (0)` lying over `(0)`, the residue field `κ(𝔯)` is *finite* over `Frac A`. -/
theorem genericFibreGeomRegular_polynomial_quotient_ne_bot
    (𝔯 : Ideal A[X]) [𝔯.IsPrime] (hne : 𝔯 ≠ ⊥) (h0 : 𝔯.comap (C : A →+* A[X]) = ⊥)
    (𝔮 : Ideal (A[X] ⧸ 𝔯)) [𝔮.IsPrime]
    (E : Type u) [CommRing E] [IsLocalRing E] [Algebra A[X] E]
      [IsLocalization (𝔮.comap (Ideal.Quotient.mk 𝔯)).primeCompl E]
    (hpos : ∀ (L : Type u) [Field L] [Algebra A[X] L] [Algebra A L] [IsScalarTower A A[X] L]
        [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
        [Module.Finite (FractionRing A) L] [Algebra E L] [IsScalarTower A[X] E L],
        IsRegularRing (L ⊗[E] localCompletion E)) :
    GenericFibreGeomRegular (A[X] ⧸ 𝔯) 𝔮 := by
  classical
  set Q : Ideal A[X] := 𝔮.comap (Ideal.Quotient.mk 𝔯) with hQdef
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have h𝔯Q : 𝔯 ≤ Q := fun x hx ↦ by
    change Ideal.Quotient.mk 𝔯 x ∈ 𝔮
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact 𝔮.zero_mem
  have hNE : IsNoetherianRing E := IsLocalization.isNoetherianRing Q.primeCompl E inferInstance
  set J : Ideal E := 𝔯.map (algebraMap A[X] E) with hJdef
  have hJle : J ≤ IsLocalRing.maximalIdeal E := by
    rw [hJdef, ← IsLocalization.AtPrime.map_eq_maximalIdeal (R := A[X]) (p := Q) (Rₚ := E)]
    exact Ideal.map_mono h𝔯Q
  have hJtop : J ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal E).ne_top_iff_one.mp (Ideal.IsMaximal.ne_top inferInstance)
      (hJle (htop ▸ Submodule.mem_top))
  have : Nontrivial (E ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJtop
  have : IsLocalRing (E ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let _ : Algebra (A[X] ⧸ 𝔯) (E ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hq : ∀ f : A[X], algebraMap (A[X] ⧸ 𝔯) (E ⧸ J) (Ideal.Quotient.mk 𝔯 f) =
      Ideal.Quotient.mk J (algebraMap A[X] E f) := fun _ ↦ Ideal.quotientMap_mk
  have hloc : IsLocalization (Submonoid.map (Ideal.Quotient.mk 𝔯) Q.primeCompl) (E ⧸ J) :=
    IsLocalization.of_surjective Q.primeCompl E (Ideal.Quotient.mk 𝔯)
      Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      (RingHom.ext fun f ↦ (hq f).symm)
      (by simp only [Ideal.mk_ker]; exact le_of_eq hJdef)
  have hmapQ : Submonoid.map (Ideal.Quotient.mk 𝔯) Q.primeCompl = 𝔮.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk 𝔯)
      Ideal.Quotient.mk_surjective 𝔮
  have hlocEJ : IsLocalization 𝔮.primeCompl (E ⧸ J) := hmapQ ▸ hloc
  -- now the arbitrary model `D` of `(A[x] ⧸ 𝔯)_𝔮` and its fraction field `K`
  intro D _ _ _ _ K _ _ _
  have hDdom : IsDomain D :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := 𝔮.primeCompl) D
      𝔮.primeCompl_le_nonZeroDivisors
  have hQD : Function.Injective (algebraMap (A[X] ⧸ 𝔯) D) :=
    IsLocalization.injective D 𝔮.primeCompl_le_nonZeroDivisors
  let eD : (E ⧸ J) ≃ₐ[A[X] ⧸ 𝔯] D := IsLocalization.algEquiv 𝔮.primeCompl (E ⧸ J) D
  let _ : Algebra (E ⧸ J) K := ((algebraMap D K).comp (eD : (E ⧸ J) →+* D)).toAlgebra
  let _ : Algebra (A[X] ⧸ 𝔯) K :=
    ((algebraMap D K).comp (algebraMap (A[X] ⧸ 𝔯) D)).toAlgebra
  have hstQDK : IsScalarTower (A[X] ⧸ 𝔯) D K := IsScalarTower.of_algebraMap_eq' rfl
  have hstQEK : IsScalarTower (A[X] ⧸ 𝔯) (E ⧸ J) K :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      change algebraMap D K (algebraMap (A[X] ⧸ 𝔯) D z) =
        algebraMap D K (eD (algebraMap (A[X] ⧸ 𝔯) (E ⧸ J) z))
      rw [eD.commutes z]
  -- `K` is a fraction field of `A[x] ⧸ 𝔯`
  have hfracQ : IsFractionRing (A[X] ⧸ 𝔯) K := by
    have h1 : IsLocalization ((nonZeroDivisors D).comap (algebraMap (A[X] ⧸ 𝔯) D)) K :=
      IsLocalization.localization_localization_isLocalization_of_has_all_units
        𝔮.primeCompl (nonZeroDivisors D) K (fun x hx ↦
          mem_nonZeroDivisors_of_ne_zero (fun hxz ↦ by simp [hxz] at hx))
    have h2 : (nonZeroDivisors D).comap (algebraMap (A[X] ⧸ 𝔯) D) =
        nonZeroDivisors (A[X] ⧸ 𝔯) := by
      ext b
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
        map_eq_zero_iff _ hQD]
    rwa [h2] at h1
  -- `K` as an `A`-algebra, and the fraction field of `A` inside it
  let _ : Algebra A K :=
    ((algebraMap (A[X] ⧸ 𝔯) K).comp
      ((Ideal.Quotient.mk 𝔯).comp (algebraMap A A[X]))).toAlgebra
  have hAKinj : Function.Injective (algebraMap A K) := by
    have hmkC : Function.Injective ((Ideal.Quotient.mk 𝔯).comp (algebraMap A A[X])) := by
      intro x y hxy
      have hxy' : (Ideal.Quotient.mk 𝔯) (C x) = (Ideal.Quotient.mk 𝔯) (C y) := hxy
      have hx : x - y ∈ 𝔯.comap (C : A →+* A[X]) := by
        rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hxy',
          sub_self]
      rw [h0] at hx
      simpa [sub_eq_zero] using hx
    exact (IsFractionRing.injective (A[X] ⧸ 𝔯) K).comp hmkC
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 hAKinj
  let _ : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  have hstAFK : IsScalarTower A (FractionRing A) K :=
    FractionRing.isScalarTower_liftAlgebra A K
  have hfinFK : Module.Finite (FractionRing A) K :=
    module_finite_of_isFractionRing_polynomial_quotient hne (FractionRing A) K (fun _ ↦ rfl)
  -- transport the fibre statement from the model `E ⧸ J` to `D`
  refine IsGeomRegularFibre.of_ringEquiv eD.toRingEquiv K (fun _ ↦ rfl) ?_
  intro L _ _ _ _ hfinKL
  let _ : Algebra E L := ((algebraMap (E ⧸ J) L).comp (algebraMap E (E ⧸ J))).toAlgebra
  have hstEEJL : IsScalarTower E (E ⧸ J) L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A[X] L := ((algebraMap E L).comp (algebraMap A[X] E)).toAlgebra
  have hstAXEL : IsScalarTower A[X] E L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have hstAKL : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (FractionRing A) L :=
    ((algebraMap K L).comp (algebraMap (FractionRing A) K)).toAlgebra
  have hstFKL : IsScalarTower (FractionRing A) K L := IsScalarTower.of_algebraMap_eq' rfl
  have hstAFL : IsScalarTower A (FractionRing A) L :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change algebraMap K L (algebraMap A K a) =
        algebraMap K L (algebraMap (FractionRing A) K (algebraMap A (FractionRing A) a))
      rw [← IsScalarTower.algebraMap_apply A (FractionRing A) K]
  have : Module.Finite K L := hfinKL
  have hfinFL : Module.Finite (FractionRing A) L := Module.Finite.trans K L
  -- the two routes `A → A[x] → L` and `A → K → L` agree
  have hstAAXL : IsScalarTower A A[X] L := by
    refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
    change algebraMap K L (algebraMap (A[X] ⧸ 𝔯) K (Ideal.Quotient.mk 𝔯 (algebraMap A A[X] a))) =
      algebraMap (E ⧸ J) L (Ideal.Quotient.mk J (algebraMap A[X] E (algebraMap A A[X] a)))
    rw [← hq, IsScalarTower.algebraMap_apply (E ⧸ J) K L,
      ← IsScalarTower.algebraMap_apply (A[X] ⧸ 𝔯) (E ⧸ J) K]
  have hreg : IsRegularRing (L ⊗[E] localCompletion E) := hpos L
  exact IsRegularRing.of_ringEquiv (tensorLocalCompletionQuotientEquiv J L).symm

/-- **Step 6 of Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)**, both cases.

`hzero` is Stacks 15.51.5 = [07PR] with one polynomial variable (the case `𝔯 = (0)`) and `hpos`
is Stacks 15.51.9 = [07PU] (the case `𝔯 ≠ (0)`). -/
theorem genericFibreGeomRegular_polynomial_quotient
    (hzero : ∀ (Q : Ideal A[X]) [Q.IsPrime], GenericFibreGeomRegular A[X] Q)
    (hpos : ∀ (Q : Ideal A[X]) [Q.IsPrime] (E : Type u) [CommRing E] [IsLocalRing E]
        [Algebra A[X] E] [IsLocalization Q.primeCompl E] [Algebra A E]
        [IsScalarTower A A[X] E]
      (L : Type u) [Field L] [Algebra A[X] L] [Algebra A L] [IsScalarTower A A[X] L]
        [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
        [Module.Finite (FractionRing A) L] [Algebra E L] [IsScalarTower A[X] E L],
      IsRegularRing (L ⊗[E] localCompletion E))
    (𝔯 : Ideal A[X]) [𝔯.IsPrime] (h0 : 𝔯.comap (C : A →+* A[X]) = ⊥)
    (𝔮 : Ideal (A[X] ⧸ 𝔯)) [𝔮.IsPrime] :
    GenericFibreGeomRegular (A[X] ⧸ 𝔯) 𝔮 := by
  rcases eq_or_ne 𝔯 ⊥ with rfl | hne
  · have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal A[X])) := fun x y hxy ↦ by
      have h : x - y ∈ (⊥ : Ideal A[X]) := Ideal.Quotient.eq.1 hxy
      simpa [sub_eq_zero] using h
    let e : A[X] ≃+* (A[X] ⧸ (⊥ : Ideal A[X])) :=
      RingEquiv.ofBijective (Ideal.Quotient.mk _) ⟨hinj, Ideal.Quotient.mk_surjective⟩
    exact GenericFibreGeomRegular.of_ringEquiv e _ 𝔮 (fun _ ↦ Iff.rfl)
      (hzero (𝔮.comap (Ideal.Quotient.mk (⊥ : Ideal A[X]))))
  · exact genericFibreGeomRegular_polynomial_quotient_ne_bot 𝔯 hne h0 𝔮
      (Localization.AtPrime (𝔮.comap (Ideal.Quotient.mk 𝔯)))
      (hpos (𝔮.comap (Ideal.Quotient.mk 𝔯)) _)

/-- **Step 6 in characteristic zero.**  `A[x]` is regular, so `A[x]_Q` and its completion are
regular local, and every finite extension of `Frac A` is separable. -/
theorem genericFibreGeomRegular_polynomial_quotient_charZero [CharZero A]
    (𝔯 : Ideal A[X]) [𝔯.IsPrime] (h0 : 𝔯.comap (C : A →+* A[X]) = ⊥)
    (𝔮 : Ideal (A[X] ⧸ 𝔯)) [𝔮.IsPrime] :
    GenericFibreGeomRegular (A[X] ⧸ 𝔯) 𝔮 := by
  have hAX : IsRegularRing A[X] := Polynomial.isRegularRing_of_isRegularRing A
  have hCZ : CharZero (FractionRing A) :=
    (RingHom.charZero_iff (IsFractionRing.injective A (FractionRing A))).mp inferInstance
  refine genericFibreGeomRegular_polynomial_quotient ?_ ?_ 𝔯 h0 𝔮
  · intro Q hQ
    exact genericFibreGeomRegular_of_charZero_of_isRegularRing A[X] Q
  · intro Q hQ E _ _ _ _ _ _ L _ _ _ _ _ _ _ _ _
    have : IsRegularLocalRing E :=
      IsRegularLocalRing.of_ringEquiv
        (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) E).toRingEquiv
    have : IsRegularLocalRing (localCompletion E) := isRegularLocalRing_localCompletion _
    have : IsRegularRing (localCompletion E) := isRegularRing_of_isRegularLocalRing _
    have := hCZ
    exact isRegularRing_tensorE_polynomial_fibre_of_separable A Q E (FractionRing A) L

/-- **Step 6 in characteristic `p`**, for a base carrying a `p`-descent family (Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH)) — in particular for `A = Λ⟦x₁,…,x_e⟧` with `Λ`
a field of characteristic `p`. -/
theorem genericFibreGeomRegular_polynomial_quotient_charP {p : ℕ} [Fact p.Prime] [CharP A p]
    {ι : Type v} (F : PDescentFamily A p ι)
    (𝔯 : Ideal A[X]) [𝔯.IsPrime] (h0 : 𝔯.comap (C : A →+* A[X]) = ⊥)
    (𝔮 : Ideal (A[X] ⧸ 𝔯)) [𝔮.IsPrime] :
    GenericFibreGeomRegular (A[X] ⧸ 𝔯) 𝔮 := by
  refine genericFibreGeomRegular_polynomial_quotient ?_ ?_ 𝔯 h0 𝔮
  · intro Q hQ
    exact genericFibreGeomRegular_polynomial_charP F Q
  · intro Q hQ E _ _ _ _ _ _ L _ _ _ _ _ _ _ _ _
    exact isRegularRing_tensorE_polynomial_fibre A p Q E (FractionRing A) L
      F.hasDerivationDetectingNonPow

end Base

/-! ## Steps 3–4: reduction to a domain, and Cohen's structure theorem -/

section Complete

attribute [local instance] Polynomial.algebra

/-- **A ring map factors as a surjection followed by an injection**, with the intermediate ring
packaged inside an existential.

Stating it this way is not decoration: the intermediate ring is a quotient `R ⧸ ker f`, and the
`CommSemiring`/`Semiring` instances Lean finds for an `Ideal.Quotient` do not agree syntactically
with the ones coming from its `CommRing` instance, which makes an `Algebra (R ⧸ ker f) S`
declared in the ambient context unusable by lemmas stated for `[CommRing _]`.  Hiding the
construction behind an `∃` produces opaque instances and sidesteps the clash entirely. -/
theorem exists_factorization {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra T S),
      Function.Surjective (algebraMap R T) ∧ Function.Injective (algebraMap T S) ∧
        ∀ r : R, algebraMap T S (algebraMap R T r) = f r := by
  let : Algebra (R ⧸ RingHom.ker f) S := (RingHom.kerLift f).toAlgebra
  have hmk : ∀ r : R, algebraMap (R ⧸ RingHom.ker f) S (Ideal.Quotient.mk _ r) = f r := by
    intro r
    rw [RingHom.algebraMap_toAlgebra]
    exact RingHom.kerLift_mk _ r
  refine ⟨R ⧸ RingHom.ker f, inferInstance, inferInstance, inferInstance,
    Ideal.Quotient.mk_surjective, ?_, fun r ↦ hmk r⟩
  rw [RingHom.algebraMap_toAlgebra]
  exact RingHom.kerLift_injective _

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]

/-- **Step 4 of Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)**: Cohen's structure
theorem.  `A` is a Noetherian complete local **domain** and `𝔯 ⊆ A[x]` is a prime lying over
`(0) ⊆ A`; then `A` is module-finite over a power series ring `A₀ = Λ⟦x₁,…,x_e⟧` ([032D]), so the
image of `A₀[x]` in `A[x] ⧸ 𝔯` is a Noetherian domain over which `A[x] ⧸ 𝔯` is module-finite, and
Stacks 15.51.3(1) = [07PP] reduces the statement to step 6 for the regular base `A₀`. -/
theorem genericFibreGeomRegular_polynomial_quotient_of_isDomain [IsDomain A]
    (𝔯 : Ideal A[X]) [𝔯.IsPrime] (h0 : 𝔯.comap (C : A →+* A[X]) = ⊥)
    (𝔮 : Ideal (A[X] ⧸ 𝔯)) [𝔮.IsPrime] :
    GenericFibreGeomRegular (A[X] ⧸ 𝔯) 𝔮 := by
  classical
  obtain ⟨e, Λ, _, _, _, _, F, hFinj, hFfin, hcase⟩ := exists_mvPowerSeries_injective_finite A
  let _ : Algebra (MvPowerSeries (Fin e) Λ) A := F.toAlgebra
  have hFA : ∀ a, algebraMap (MvPowerSeries (Fin e) Λ) A a = F a := fun _ ↦ rfl
  have hFfin' : Module.Finite (MvPowerSeries (Fin e) Λ) A := hFfin
  have hA₀dom : IsDomain (MvPowerSeries (Fin e) Λ) := inferInstance
  have hA₀reg : IsRegularRing (MvPowerSeries (Fin e) Λ) := isRegularRing_of_isRegularLocalRing _
  have hfinPoly : Module.Finite (MvPowerSeries (Fin e) Λ)[X] A[X] :=
    Module.Finite.polynomial (MvPowerSeries (Fin e) Λ) A
  have hfinq : Module.Finite (MvPowerSeries (Fin e) Λ)[X] (A[X] ⧸ 𝔯) :=
    Module.Finite.of_surjective
      (IsScalarTower.toAlgHom (MvPowerSeries (Fin e) Λ)[X] A[X] (A[X] ⧸ 𝔯)).toLinearMap
      Ideal.Quotient.mk_surjective
  -- the image `T` of `A₀[x]` in `A[x] ⧸ 𝔯`
  obtain ⟨T, _, _, _, hTsurj, hTinj, hTcomp⟩ :=
    exists_factorization (algebraMap (MvPowerSeries (Fin e) Λ)[X] (A[X] ⧸ 𝔯))
  have hstT : IsScalarTower (MvPowerSeries (Fin e) Λ)[X] T (A[X] ⧸ 𝔯) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (hTcomp r).symm
  have hTnoeth : IsNoetherianRing T :=
    isNoetherianRing_of_surjective (MvPowerSeries (Fin e) Λ)[X] T _ hTsurj
  have hTdom : IsDomain T := Function.Injective.isDomain (algebraMap T (A[X] ⧸ 𝔯)) hTinj
  have hTfin : Module.Finite T (A[X] ⧸ 𝔯) :=
    Module.Finite.of_restrictScalars_finite (MvPowerSeries (Fin e) Λ)[X] T (A[X] ⧸ 𝔯)
  -- `T = A₀[x] ⧸ 𝔯₀` with `𝔯₀` lying over `(0) ⊆ A₀`
  set 𝔯₀ : Ideal (MvPowerSeries (Fin e) Λ)[X] :=
    RingHom.ker (algebraMap (MvPowerSeries (Fin e) Λ)[X] T) with h𝔯₀def
  have h𝔯₀p : 𝔯₀.IsPrime := RingHom.ker_isPrime _
  have h0' : 𝔯₀.comap (C : MvPowerSeries (Fin e) Λ →+* (MvPowerSeries (Fin e) Λ)[X]) = ⊥ := by
    ext a
    simp only [Ideal.mem_comap, h𝔯₀def, RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro ha
      have h1 : algebraMap (MvPowerSeries (Fin e) Λ)[X] (A[X] ⧸ 𝔯) (C a) = 0 := by
        rw [← hTcomp, ha, map_zero]
      have h2 : (C (F a) : A[X]) ∈ 𝔯 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        rw [show Ideal.Quotient.mk 𝔯 (C (F a)) =
            algebraMap (MvPowerSeries (Fin e) Λ)[X] (A[X] ⧸ 𝔯) (C a) from ?_]
        · exact h1
        · change _ = Ideal.Quotient.mk 𝔯 (Polynomial.map (algebraMap _ A) (C a))
          rw [Polynomial.map_C, hFA]
      have h3 : F a ∈ 𝔯.comap (C : A →+* A[X]) := h2
      rw [h0, Ideal.mem_bot] at h3
      exact hFinj (by rw [h3, map_zero])
    · rintro rfl
      simp
  refine GenericFibreGeomRegular.of_finite hTinj 𝔮 ?_
  refine GenericFibreGeomRegular.of_quotient_ker
    (algebraMap (MvPowerSeries (Fin e) Λ)[X] T) hTsurj _ ?_
  intro 𝔭 h𝔭
  -- step 6 for the regular base `A₀`
  by_cases hz : CharZero Λ
  · have := hz
    have : CharZero (MvPowerSeries (Fin e) Λ) :=
      (RingHom.charZero_iff (MvPowerSeries.C_injective (σ := Fin e) (R := Λ))).mp hz
    exact genericFibreGeomRegular_polynomial_quotient_charZero 𝔯₀ h0' 𝔭
  · have hfield : IsField Λ := hcase.resolve_right hz
    let _ : Field Λ := hfield.toField
    obtain ⟨p, hp, hcp⟩ : ∃ p : ℕ, p.Prime ∧ CharP Λ p := by
      rcases CharP.exists' Λ with h | ⟨p, hp, hcp⟩
      · exact absurd h hz
      · exact ⟨p, hp.out, hcp⟩
    have := hcp
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPowerSeries (Fin e) Λ) p :=
      charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin e) (R := Λ)) p
    obtain ⟨G⟩ := exists_pDescentFamily_mvPowerSeries e Λ p
    exact genericFibreGeomRegular_polynomial_quotient_charP G 𝔯₀ h0' 𝔭

/-- **Steps 3–6 of Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV).**  For a Noetherian
complete local ring `A`, a prime `𝔯 ⊆ A[x]` and a prime `𝔮 ⊆ A[x] ⧸ 𝔯`, the generic formal fibre
of `(A[x] ⧸ 𝔯)_𝔮` is geometrically regular.

Step 3 is here: replacing `A` by the complete local **domain** `A ⧸ (A ∩ 𝔯)` does not change
`A[x] ⧸ 𝔯`, and makes `𝔯` lie over `(0)`. -/
theorem genericFibreGeomRegular_polynomial_quotient_of_isAdicComplete
    (𝔯 : Ideal A[X]) [𝔯.IsPrime] (𝔮 : Ideal (A[X] ⧸ 𝔯)) [𝔮.IsPrime] :
    GenericFibreGeomRegular (A[X] ⧸ 𝔯) 𝔮 := by
  classical
  set 𝔭 : Ideal A := 𝔯.comap (C : A →+* A[X]) with h𝔭def
  have h𝔭p : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have hA₁loc : IsLocalRing (A ⧸ 𝔭) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  have hA₁cpl : IsAdicComplete (maximalIdeal (A ⧸ 𝔭)) (A ⧸ 𝔭) := isAdicComplete_quotient _
  -- `g : A ⧸ 𝔭 → A[x] ⧸ 𝔯` and `φ : (A ⧸ 𝔭)[x] → A[x] ⧸ 𝔯`
  let g : (A ⧸ 𝔭) →+* (A[X] ⧸ 𝔯) :=
    Ideal.Quotient.lift 𝔭 ((Ideal.Quotient.mk 𝔯).comp (C : A →+* A[X]))
      (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 ha)
  have hg : ∀ a : A, g (Ideal.Quotient.mk 𝔭 a) = Ideal.Quotient.mk 𝔯 (C a) := fun _ ↦ rfl
  let φ : (A ⧸ 𝔭)[X] →+* (A[X] ⧸ 𝔯) :=
    Polynomial.eval₂RingHom g (Ideal.Quotient.mk 𝔯 X)
  have hφC : ∀ a : A, φ (Polynomial.C (Ideal.Quotient.mk 𝔭 a)) =
      Ideal.Quotient.mk 𝔯 (Polynomial.C a) := fun a ↦ by
    change Polynomial.eval₂ g (Ideal.Quotient.mk 𝔯 X) (Polynomial.C (Ideal.Quotient.mk 𝔭 a)) = _
    rw [Polynomial.eval₂_C, hg]
  have hφX : φ X = Ideal.Quotient.mk 𝔯 X := by
    change Polynomial.eval₂ g (Ideal.Quotient.mk 𝔯 X) X = _
    rw [Polynomial.eval₂_X]
  have hcomp : φ.comp (Polynomial.mapRingHom (Ideal.Quotient.mk 𝔭)) =
      (Ideal.Quotient.mk 𝔯 : A[X] →+* A[X] ⧸ 𝔯) :=
    Polynomial.ringHom_ext (fun a ↦ by simpa using hφC a) (by simpa using hφX)
  have hφsurj : Function.Surjective φ := by
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Polynomial.mapRingHom (Ideal.Quotient.mk 𝔭) f,
      congrFun (congrArg (fun h : A[X] →+* A[X] ⧸ 𝔯 ↦ (h : A[X] → A[X] ⧸ 𝔯)) hcomp) f⟩
  refine GenericFibreGeomRegular.of_quotient_ker φ hφsurj 𝔮 ?_
  intro 𝔮₁ h𝔮₁
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  refine genericFibreGeomRegular_polynomial_quotient_of_isDomain _ ?_ 𝔮₁
  ext a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
  rw [hφC a', Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

/-- **The polynomial ring over a Noetherian complete local ring is a G-ring at every prime.**

For every prime `Q ⊆ A[x]` the local ring `A[x]_Q` has geometrically regular formal fibres.  This
is Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV) for a complete local coefficient
ring — the part of the proof that carries all of the mathematical content.  Note that no
maximality assumption on `Q` is needed, so Stacks'
[07PT](https://stacks.math.columbia.edu/tag/07PT) is nowhere used. -/
@[stacks 07PV "complete local case"]
theorem hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete
    (Q : Ideal A[X]) [Q.IsPrime] :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime Q) := by
  classical
  refine hasGeometricallyRegularFormalFibers_of_fibres fun q hq ↦ ?_
  have := hq
  have : Nontrivial (Localization.AtPrime Q ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have : IsLocalRing (Localization.AtPrime Q ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  refine IsGeomRegularFibre.of_quotient q q.ResidueField ?_
  let _ := LocQuot.algebra (A := A[X]) q
  have := LocQuot.isLocalization Q q
  exact genericFibreGeomRegular_polynomial_quotient_of_isAdicComplete
    (LocQuot.con (A := A[X]) q) (LocQuot.img Q q) _ q.ResidueField

/-- **`A[x]` is a G-ring for `A` a Noetherian complete local ring.** -/
theorem IsGrothendieckRing.polynomial_of_isAdicComplete : IsGrothendieckRing A[X] :=
  ⟨inferInstance, fun Q _ ↦ hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete Q⟩

end Complete

end DartLean
