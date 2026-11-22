module

public import DartLean.Slop.CommutativeAlgebra.GeomRegularFgExtension
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

open scoped TensorProduct

/-!
# The fibre criterion for regularity, and one consequence for formal fibres

Two general-purpose statements that Stacks' composition law for regular ring maps
([07QI](https://stacks.math.columbia.edu/tag/07QI)) needs in the concrete form used by
[07PV](https://stacks.math.columbia.edu/tag/07PV):

* `DartLean.isRegularRing_of_flat_of_isRegularRing_fiber` — the fibre criterion in terms of the
  *fibre rings* `κ(p) ⊗_C N` rather than of the local quotients `N_𝔫 ⧸ p N_𝔫` used by
  `DartLean.isRegularRing_of_flat_of_regular_fibres`.  The translation is Mathlib's
  `Ideal.Fiber.localizationAlgEquivQuotient` (`N_𝔫 ⧸ p N_𝔫` is a localization of `κ(p) ⊗_C N`),
  exactly as in `DartLean.IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing`.
* `DartLean.isRegularRing_tensor_localCompletion_of_isLocalization` — if `E` is a localization of
  `S` which is local with geometrically regular formal fibres, then `F ⊗[S] E^∧` is regular for
  *every* field `F` which is an `S`-algebra essentially of finite type over `S`.  The point is
  that no compatibility between `F` and `E` is assumed: either some element of the localizing
  submonoid dies in `F` (and the tensor product is the zero ring) or `F` is automatically an
  `E`-algebra and Stacks [0381] (`DartLean.isRegularRing_tensor_localCompletion_essFiniteType`)
  applies.
-/

section Fibre

variable (C N : Type u) [CommRing C] [CommRing N] [Algebra C N]

/-- `N_Q ⧸ p N_Q` is a localization of the fibre `κ(p) ⊗_C N`, so a regular fibre makes it a
regular local ring. -/
theorem isRegularLocalRing_quotient_of_isRegularRing_fiber
    (p : Ideal C) [p.IsPrime] (hfib : IsRegularRing (p.Fiber N))
    (Q : Ideal N) [hQ : Q.IsPrime] [hlo : Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [IsScalarTower C (Localization.AtPrime p) (Localization.AtPrime Q)] :
    IsRegularLocalRing
      (Localization.AtPrime Q ⧸ p.map (algebraMap C (Localization.AtPrime Q))) := by
  obtain ⟨q, hq, rfl⟩ : ∃ (q : Ideal (p.Fiber N)) (_ : q.IsPrime),
      q.comap (Algebra.TensorProduct.includeRight : N →ₐ[C] p.Fiber N) = Q := by
    refine ⟨(PrimeSpectrum.primesOverOrderIsoFiber C N p ⟨Q, hQ, hlo⟩).asIdeal, inferInstance, ?_⟩
    have h1 := PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply (R := C) (S := N) (p := p)
      (PrimeSpectrum.primesOverOrderIsoFiber C N p ⟨Q, hQ, hlo⟩)
    rw [(PrimeSpectrum.primesOverOrderIsoFiber C N p).symm_apply_apply] at h1
    exact h1.symm
  have := hq
  have := hfib
  have : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q)
    (Ideal.Fiber.localizationAlgEquivQuotient p q).toRingEquiv

/-- **The fibre criterion for regularity**, in terms of the fibre rings `κ(p) ⊗_C N`: a flat
algebra with regular fibres over a regular ring is regular.  (Stacks Algebra Lemma 10.112.8,
globalized; this is the form of `DartLean.isRegularRing_of_flat_of_regular_fibres` that is
actually usable.) -/
theorem isRegularRing_of_flat_of_isRegularRing_fiber [IsRegularRing C] [IsNoetherianRing N]
    [Module.Flat C N]
    (hfib : ∀ (p : Ideal C) (_ : p.IsPrime), IsRegularRing (p.ResidueField ⊗[C] N)) :
    IsRegularRing N := by
  exact TauCeti.IsRegularRing.of_flat_of_isRegularRing_fiber (R := C) (S := N)
    fun p hp ↦ hfib p hp

end Fibre

section GeomRegular

/-- Let `E` be a localization of `S` which is a local ring with geometrically regular formal
fibres, and let `F` be a field which is an `S`-algebra, essentially of finite type over `S`.
Then `F ⊗[S] E^∧` is regular.

If some element of `W` maps to `0` in `F` then `F ⊗[S] E^∧` is the zero ring; otherwise `F` is an
`E`-algebra, `F ⊗[S] E^∧ = F ⊗[E] E^∧`, and the statement is Stacks [0381]
(`DartLean.isRegularRing_tensor_localCompletion_essFiniteType`) for the prime
`ker (E → F)` of `E`. -/
theorem isRegularRing_tensor_localCompletion_of_isLocalization
    (S : Type u) [CommRing S] (W : Submonoid S) (E : Type u) [CommRing E]
    [Algebra S E] [IsLocalization W E] [IsLocalRing E]
    (h : HasGeometricallyRegularFormalFibers E)
    (F : Type u) [Field F] [Algebra S F] [Algebra.EssFiniteType S F] :
    IsRegularRing (F ⊗[S] localCompletion E) := by
  by_cases hW : ∃ w : W, algebraMap S F (w : S) = 0
  · -- degenerate case: the tensor product is the zero ring
    obtain ⟨w, hw⟩ := hW
    have h0 : algebraMap S (F ⊗[S] localCompletion E) (w : S) = 0 := by
      rw [Algebra.TensorProduct.algebraMap_apply, hw, TensorProduct.zero_tmul]
    have hu : IsUnit (algebraMap S (F ⊗[S] localCompletion E) (w : S)) := by
      rw [← (Algebra.TensorProduct.includeRight (R := S) (A := F)
        (B := localCompletion E)).commutes (w : S), IsScalarTower.algebraMap_apply S E]
      exact ((IsLocalization.map_units E w).map (algebraMap E (localCompletion E))).map _
    have : Subsingleton (F ⊗[S] localCompletion E) :=
      subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (h0 ▸ hu))
    exact isRegularRing_of_subsingleton _
  · simp only [not_exists] at hW
    have hu : ∀ w : W, IsUnit (algebraMap S F (w : S)) := fun w ↦ isUnit_iff_ne_zero.mpr (hW w)
    let instEF : Algebra E F := (IsLocalization.lift (M := W) (g := algebraMap S F) hu).toAlgebra
    have : IsScalarTower S E F :=
      IsScalarTower.of_algebraMap_eq fun s ↦ (IsLocalization.lift_eq hu s).symm
    have hp : (RingHom.ker (algebraMap E F)).IsPrime := RingHom.ker_isPrime _
    let instKF : Algebra (RingHom.ker (algebraMap E F)).ResidueField F :=
      (Ideal.ResidueField.lift (RingHom.ker (algebraMap E F)) (algebraMap E F) le_rfl
        (fun x hx ↦ isUnit_iff_ne_zero.mpr hx)).toAlgebra
    have : IsScalarTower E (RingHom.ker (algebraMap E F)).ResidueField F :=
      IsScalarTower.of_algebraMap_eq fun e ↦
        (Ideal.ResidueField.lift_algebraMap _ _ _ _ e).symm
    have : IsScalarTower S (RingHom.ker (algebraMap E F)).ResidueField F := by
      refine IsScalarTower.of_algebraMap_eq fun s ↦ ?_
      rw [IsScalarTower.algebraMap_apply S E (RingHom.ker (algebraMap E F)).ResidueField,
        ← IsScalarTower.algebraMap_apply E (RingHom.ker (algebraMap E F)).ResidueField F,
        ← IsScalarTower.algebraMap_apply S E F]
    have : Algebra.EssFiniteType (RingHom.ker (algebraMap E F)).ResidueField F :=
      Algebra.EssFiniteType.of_comp S _ F
    have key : IsRegularRing (F ⊗[E] localCompletion E) :=
      isRegularRing_tensor_localCompletion_essFiniteType h (RingHom.ker (algebraMap E F)) F
    exact IsRegularRing.of_ringEquiv (R := F ⊗[E] localCompletion E)
      (tensorLocalizationEquiv S W E (localCompletion E) F).toRingEquiv

/-- **Stacks [07QI] in the form that [07PV] consumes.**

Let `P → P'` be a ring map, `E = W⁻¹P'` a localization of `P'` which is local with geometrically
regular formal fibres, and `L` a field which is essentially of finite type over `P`.  If
`Z = P' ⊗[P] L` is regular then so is `E^∧ ⊗[P] L`.

The proof is the composition law: `Z → Z ⊗[P'] E^∧` is flat (base change of the flat
`P' → E → E^∧`), its fibres `κ(𝔷) ⊗[P'] E^∧` are regular by
`DartLean.isRegularRing_tensor_localCompletion_of_isLocalization`, so
`DartLean.isRegularRing_of_flat_of_isRegularRing_fiber` applies; finally
`Z ⊗[P'] E^∧ ≅ E^∧ ⊗[P] L`. -/
@[stacks 07QI]
theorem isRegularRing_localCompletion_tensor_of_essFiniteType
    (P P' : Type u) [CommRing P] [CommRing P'] [Algebra P P'] [IsNoetherianRing P']
    (W : Submonoid P') (E : Type u) [CommRing E] [Algebra P' E] [IsLocalization W E]
    [IsLocalRing E] [IsNoetherianRing E] [Algebra P E] [IsScalarTower P P' E]
    (h : HasGeometricallyRegularFormalFibers E)
    (L : Type u) [Field L] [Algebra P L] [Algebra.EssFiniteType P L]
    (hZ : IsRegularRing (P' ⊗[P] L)) :
    IsRegularRing (localCompletion E ⊗[P] L) := by
  have := hZ
  have : Module.Flat P' E := IsLocalization.flat E W
  have : Module.Flat P' (localCompletion E) := Module.Flat.trans P' E (localCompletion E)
  have : IsNoetherianRing (localCompletion E ⊗[P'] (P' ⊗[P] L)) :=
    Algebra.EssFiniteType.isNoetherianRing (localCompletion E) _
  have : IsNoetherianRing ((P' ⊗[P] L) ⊗[P'] localCompletion E) :=
    isNoetherianRing_of_ringEquiv _
      (Algebra.TensorProduct.comm P' (localCompletion E) (P' ⊗[P] L)).toRingEquiv
  have hreg : IsRegularRing ((P' ⊗[P] L) ⊗[P'] localCompletion E) := by
    refine isRegularRing_of_flat_of_isRegularRing_fiber (P' ⊗[P] L)
      ((P' ⊗[P] L) ⊗[P'] localCompletion E) fun 𝔷 h𝔷 ↦ ?_
    have := h𝔷
    have : Algebra.EssFiniteType P' 𝔷.ResidueField :=
      Algebra.EssFiniteType.comp P' (P' ⊗[P] L) _
    have hfib : IsRegularRing (𝔷.ResidueField ⊗[P'] localCompletion E) :=
      isRegularRing_tensor_localCompletion_of_isLocalization P' W E h 𝔷.ResidueField
    exact IsRegularRing.of_ringEquiv (R := 𝔷.ResidueField ⊗[P'] localCompletion E)
      (Algebra.TensorProduct.cancelBaseChange P' (P' ⊗[P] L) (P' ⊗[P] L) 𝔷.ResidueField
        (localCompletion E)).symm.toRingEquiv
  exact IsRegularRing.of_ringEquiv (R := (P' ⊗[P] L) ⊗[P'] localCompletion E)
    ((Algebra.TensorProduct.comm P' (P' ⊗[P] L) (localCompletion E)).trans
      (Algebra.TensorProduct.cancelBaseChange P P' P' (localCompletion E) L)).toRingEquiv

end GeomRegular

end DartLean
