module

public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Completion.AdicCompletionProduct
public import DartLean.Slop.Completion.RegularCompletion
public import DartLean.Slop.Completion.CohenFiniteSubring
public import DartLean.Slop.Excellence.GenericFibreDerivation
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.Tactic.Linter.HaveILetI
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization
public import TauCeti.RingTheory.RegularLocalRing.Basic

@[expose] public section

namespace DartLean

universe u v w

open scoped TensorProduct
open IsLocalRing

/-! # Geometrically regular formal fibres: the reduction machinery behind Stacks 07PS

This file collects the *assembly* steps of Grothendieck's theorem that a Noetherian complete
local ring is a G-ring (Stacks [07PS](https://stacks.math.columbia.edu/tag/07PS)).  The
mathematical inputs — 07NY, 07N9, 032D, 07PF/07PG, 07PH — live in
`DartLean/Slop/Completion/RegularCompletion.lean`, `CompletionQuotient.lean`, `AdicCompletionProduct.lean`,
`CohenFiniteSubring.lean`, `RegularityDerivations.lean` and `DerivationExistence*.lean`.
-/

/-! ## A regularity toolkit -/

section PiFactor

variable {ι : Type*} [DecidableEq ι] (C : ι → Type u) [∀ i, CommRing (C i)] (j : ι)

/-- The projection `∏ᵢ Cᵢ → C j` realises `C j` as the localization of `∏ᵢ Cᵢ` at the idempotent
`e j = Pi.single j 1`. -/
theorem isLocalization_pi_eval :
    letI : Algebra (∀ i, C i) (C j) := (Pi.evalRingHom C j).toAlgebra
    IsLocalization (Submonoid.powers (Pi.single j (1 : C j))) (C j) := by
  let : Algebra (∀ i, C i) (C j) := (Pi.evalRingHom C j).toAlgebra
  have hmap : ∀ x : ∀ i, C i, algebraMap (∀ i, C i) (C j) x = x j := fun _ ↦ rfl
  have hsingle : ∀ (c : C j) (x : ∀ i, C i), (Pi.single j c * x) = Pi.single j (c * x j) := by
    intro c x
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    have h1 : algebraMap (∀ i, C i) (C j) ((Pi.single j (1 : C j)) ^ n) = 1 := by
      rw [hmap]; simp
    rw [h1]
    exact isUnit_one
  · intro z
    refine ⟨⟨Pi.single j z, 1⟩, ?_⟩
    simp [hmap]
  · intro x y hxy
    rw [hmap, hmap] at hxy
    refine ⟨⟨Pi.single j (1 : C j), 1, pow_one _⟩, ?_⟩
    change Pi.single j (1 : C j) * x = Pi.single j (1 : C j) * y
    rw [hsingle, hsingle, hxy]

omit [DecidableEq ι] in
/-- **A factor of a regular ring is regular.**  Each `C j` is a localization of `∏ᵢ Cᵢ`. -/
theorem isRegularRing_pi_factor [IsRegularRing (∀ i, C i)] : IsRegularRing (C j) := by
  classical
  let : Algebra (∀ i, C i) (C j) := (Pi.evalRingHom C j).toAlgebra
  have := isLocalization_pi_eval C j
  exact TauCeti.IsRegularRing.of_isLocalization (Submonoid.powers (Pi.single j (1 : C j))) (C j)

end PiFactor

/-! ## Finite separable base change -/

section Separable

open Polynomial

/-- Adjoining a root transports along an isomorphism of the coefficient ring. -/
noncomputable def adjoinRootCongr {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (q : A[X]) : AdjoinRoot q ≃+* AdjoinRoot (q.map (e : A →+* B)) :=
  Ideal.quotientEquiv _ _ (Polynomial.mapEquiv e) <| by
    rw [Ideal.map_span, Set.image_singleton]; rfl

/-- **Adjoining a root commutes with base change.**  `T ⊗_K K[x]/(g) = T[x]/(g)`. -/
noncomputable def adjoinRootTensorEquiv {K : Type u} [CommRing K] (T : Type u) [CommRing T]
    [Algebra K T] (g : K[X]) :
    T ⊗[K] AdjoinRoot g ≃+* AdjoinRoot (g.map (algebraMap K T)) := by
  refine (AdjoinRoot.tensorAlgEquiv g
      (g.map (Algebra.TensorProduct.includeRight (R := K) (A := T) (B := K)).toRingHom)
      rfl).toRingEquiv.trans ?_
  refine (adjoinRootCongr (Algebra.TensorProduct.rid K T T).toRingEquiv _).trans ?_
  have h : (g.map (Algebra.TensorProduct.includeRight (R := K) (A := T) (B := K)).toRingHom).map
      ((Algebra.TensorProduct.rid K T T).toRingEquiv : (T ⊗[K] K) →+* T) =
      g.map (algebraMap K T) := by
    rw [Polynomial.map_map]
    congr 1
    ext k
    simp [Algebra.TensorProduct.includeRight, Algebra.smul_def]
  rw [h]

/-- **Base change of a regular ring along a finite separable field extension.**  If `X` is a
regular `K`-algebra and `L / K` is finite separable, then `L ⊗[K] X` is regular.

By the primitive element theorem `L = K[x] ⧸ (g)` with `g = minpoly K α` separable, so
`L ⊗[K] X = X[x] ⧸ (g)` and the Jacobian criterion
`isRegularRing_quotient_map_of_separable` (Stacks 07PF run with `d/dx`) applies. -/
theorem isRegularRing_tensor_of_finite_separable {K : Type u} [Field K] {L : Type u} [Field L]
    [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    (T : Type u) [CommRing T] [IsRegularRing T] [Algebra K T] :
    IsRegularRing (L ⊗[K] T) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  set g : K[X] := minpoly K α with hg
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable K α
  have e : AdjoinRoot g ≃ₐ[K] L :=
    (IntermediateField.adjoinRootEquivAdjoin K hint).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have hreg : IsRegularRing (AdjoinRoot (g.map (algebraMap K T))) :=
    isRegularRing_quotient_map_of_separable (R := T) hsep
  refine IsRegularRing.of_ringEquiv
    (R := AdjoinRoot (g.map (algebraMap K T))) ?_
  refine ((adjoinRootTensorEquiv T g).symm.trans ?_)
  exact ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := K) (A₁ := T)) e).trans
    (Algebra.TensorProduct.comm K T L)).toRingEquiv

end Separable

/-! ## Geometric regularity of a single formal fibre -/

/-- **Geometric regularity of one formal fibre.**  `D` is a Noetherian local ring and `K` a field
which is a `D`-algebra — in practice the residue field `κ(q)` of a prime `q ⊆ D`, so that
`K ⊗_D D^∧` is the formal fibre of `D` over `q`.  The condition says that this fibre is
*geometrically* regular: base changing along every finite extension `L / K` gives a regular ring.

As in `HasGeometricallyRegularFormalFibers` the base change is written `L ⊗[D] D^∧` rather than
`(κ(q) ⊗_D D^∧) ⊗_{κ(q)} L`; the two agree. -/
def IsGeomRegularFibre (D : Type u) [CommRing D] [IsLocalRing D] (K : Type u) [Field K]
    [Algebra D K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra D L] [Algebra K L] [IsScalarTower D K L],
    Module.Finite K L → IsRegularRing (L ⊗[D] localCompletion D)

/-- `HasGeometricallyRegularFormalFibers` is exactly `IsGeomRegularFibre` at every prime. -/
theorem hasGeometricallyRegularFormalFibers_of_fibres {R : Type u} [CommRing R] [IsLocalRing R]
    (h : ∀ (q : Ideal R) (_ : q.IsPrime), IsGeomRegularFibre R q.ResidueField) :
    HasGeometricallyRegularFormalFibers R := by
  intro q hq L _ _ hfin
  let : Algebra R L :=
    ((algebraMap q.ResidueField L).comp (algebraMap R q.ResidueField)).toAlgebra
  have : IsScalarTower R q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  exact h q hq L hfin

/-! ## Stacks 07PN: reduction to the generic fibre of `R ⧸ q` -/

section Reduction07PN

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The completion of the quotient, upgraded to an `R ⧸ q`-algebra isomorphism. -/
noncomputable def localQuotientAdicCompletionAlgEquiv (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    ((localCompletion R) ⧸ (J.map (algebraMap R (localCompletion R)))) ≃ₐ[R ⧸ J]
      (localCompletion (R ⧸ J)) :=
  AlgEquiv.ofRingEquiv (f := localQuotientAdicCompletionEquiv J) <| by
    intro d
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    change localQuotientAdicCompletionEquiv J
      (Ideal.Quotient.mk _ (algebraMap R (localCompletion R) r)) = _
    rw [show localQuotientAdicCompletionEquiv J
        (Ideal.Quotient.mk _ (algebraMap R (localCompletion R) r)) =
        congrIdeal (map_maximalIdeal_quotient J)
          (quotientAdicCompletionEquiv (IsLocalRing.maximalIdeal R) J
            (Ideal.Quotient.mk _ (algebraMap R (localCompletion R) r))) from rfl,
      quotientAdicCompletionEquiv_mk, AlgHom.commutes, congrIdeal,
      AdicCompletion.algebraMap_apply, AdicCompletionCofinal.equiv_of,
      ← AdicCompletion.algebraMap_apply]
    exact IsScalarTower.algebraMap_apply R (R ⧸ J) _ r

/-- **Stacks [07PN](https://stacks.math.columbia.edu/tag/07PN)**, one prime at a time
(Lemma 15.51.2).  The formal fibre of `R` over a prime `q` *is* the generic formal fibre of the
local domain `R ⧸ q`:
`R^∧ ⊗_R κ(q) = (R ⧸ q)^∧ ⊗_{R ⧸ q} κ(q)`,
because `R^∧ ⧸ q R^∧ = (R ⧸ q)^∧` and `κ(q)` is killed by `q`. -/
@[stacks 07PN]
theorem IsGeomRegularFibre.of_quotient (q : Ideal R) [IsLocalRing (R ⧸ q)]
    (K : Type u) [Field K] [Algebra R K] [Algebra (R ⧸ q) K] [IsScalarTower R (R ⧸ q) K]
    (h : IsGeomRegularFibre (R ⧸ q) K) : IsGeomRegularFibre R K := by
  intro L _ _ _ _ hfin
  let : Algebra (R ⧸ q) L := ((algebraMap K L).comp (algebraMap (R ⧸ q) K)).toAlgebra
  have hst : IsScalarTower (R ⧸ q) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (R ⧸ q) L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [IsScalarTower.algebraMap_eq (R ⧸ q) K L, IsScalarTower.algebraMap_eq R K L,
      RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R (R ⧸ q) K]
  have hreg := h L hfin
  refine IsRegularRing.of_ringEquiv (R := L ⊗[(R ⧸ q)] localCompletion (R ⧸ q)) ?_
  refine RingEquiv.trans ?_
    (Algebra.TensorProduct.cancelBaseChange R (R ⧸ q) (R ⧸ q) L
      (localCompletion R)).toRingEquiv
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl (R := R ⧸ q) (A₁ := L))
    ((localQuotientAdicCompletionAlgEquiv q).symm.trans
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (localCompletion R) q))).toRingEquiv

end Reduction07PN

/-! ## Quotients of a complete local ring -/

section QuotientComplete

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- A quotient of a Noetherian complete local ring is again complete: the completion map of
`A ⧸ J` is surjective because it factors the surjection `A^∧ ↠ (A ⧸ J)^∧`
(`AdicCompletion.map_surjective_of_mkQ_comp_surjective`), and Hausdorffness is automatic for a
finite module over a Noetherian local ring. -/
theorem isAdicComplete_quotient [IsAdicComplete (maximalIdeal A) A] (J : Ideal A)
    [IsLocalRing (A ⧸ J)] : IsAdicComplete (maximalIdeal (A ⧸ J)) (A ⧸ J) := by
  have hprec : IsPrecomplete (maximalIdeal A) (A ⧸ J) := by
    rw [← AdicCompletion.of_surjective_iff]
    have hh : Function.Surjective
        ((Submodule.mkQ ((maximalIdeal A) • (⊤ : Submodule A (A ⧸ J)))).comp
          (J.mkQ : A →ₗ[A] A ⧸ J)) :=
      Submodule.mkQ_surjective _ |>.comp (Submodule.mkQ_surjective _)
    intro y
    obtain ⟨x, hx⟩ := AdicCompletion.map_surjective_of_mkQ_comp_surjective
      (I := maximalIdeal A) hh y
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A x
    exact ⟨J.mkQ a, by rw [← AdicCompletion.map_of]; exact hx⟩
  have : IsAdicComplete (maximalIdeal A) (A ⧸ J) := ⟨⟩
  rw [← map_maximalIdeal_quotient J,
    IsAdicComplete.map_algebraMap_iff (R := A) (S := A ⧸ J) (M := A ⧸ J)]
  infer_instance

end QuotientComplete

/-! ## `R_p ⧸ q` is a localization of `A ⧸ (q ∩ A)` -/

namespace LocQuot

/-- The contraction to `A` of a prime `q` of a localization of `A`. -/
def con {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R] (q : Ideal R) :
    Ideal A := q.comap (algebraMap A R)

instance con_isPrime {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R]
    (q : Ideal R) [q.IsPrime] : (con (A := A) q).IsPrime := Ideal.comap_isPrime _ _

theorem con_le {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] {R : Type u} [CommRing R]
    [Algebra A R] [IsLocalization.AtPrime R p] (q : Ideal R) [q.IsPrime] :
    con (A := A) q ≤ p := by
  intro a ha
  by_contra hap
  have hu : IsUnit (algebraMap A R a) := IsLocalization.map_units (M := p.primeCompl) R ⟨a, hap⟩
  exact (Ideal.IsPrime.ne_top ‹q.IsPrime›) (q.eq_top_of_isUnit_mem ha hu)

/-- The image of `p` in `A ⧸ (q ∩ A)`. -/
def img {A : Type u} [CommRing A] (p : Ideal A) {R : Type u} [CommRing R] [Algebra A R]
    (q : Ideal R) : Ideal (A ⧸ con (A := A) q) := p.map (Ideal.Quotient.mk (con (A := A) q))

theorem mem_img_iff {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] {R : Type u} [CommRing R]
    [Algebra A R] [IsLocalization.AtPrime R p] (q : Ideal R) [q.IsPrime] (a : A) :
    Ideal.Quotient.mk (con (A := A) q) a ∈ img p q ↔ a ∈ p := by
  constructor
  · intro h
    rw [img, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h
    obtain ⟨b, hb, hab⟩ := h
    have h1 : a - b ∈ con (A := A) q := Ideal.Quotient.eq.1 hab.symm
    have h2 := con_le p q h1
    simpa using p.add_mem h2 hb
  · exact fun h ↦ Ideal.mem_map_of_mem _ h

instance img_isPrime {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] {R : Type u} [CommRing R]
    [Algebra A R] [IsLocalization.AtPrime R p] (q : Ideal R) [q.IsPrime] :
    (img p q).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by simpa using con_le p q)

/-- The `A ⧸ (q ∩ A)`-algebra structure on `R ⧸ q`. -/
@[instance_reducible]
noncomputable def algebra {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R]
    (q : Ideal R) : Algebra (A ⧸ con (A := A) q) (R ⧸ q) :=
  (Ideal.Quotient.lift (con (A := A) q) ((Ideal.Quotient.mk q).comp (algebraMap A R))
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 ha)).toAlgebra

attribute [local instance] LocQuot.algebra

theorem algebraMap_mk {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R]
    (q : Ideal R) (a : A) :
    algebraMap (A ⧸ con (A := A) q) (R ⧸ q) (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk q (algebraMap A R a) := rfl

/-- **`R_p ⧸ q` is the localization of `A ⧸ (q ∩ A)` at the image of `p`.** -/
theorem isLocalization {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] {R : Type u}
    [CommRing R] [Algebra A R] [IsLocalization.AtPrime R p] (q : Ideal R) [q.IsPrime] :
    IsLocalization.AtPrime (R ⧸ q) (img p q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hap : a ∉ p := fun h ↦ hs ((mem_img_iff p q a).2 h)
    rw [algebraMap_mk]
    exact (IsLocalization.map_units (M := p.primeCompl) R ⟨a, hap⟩).map (Ideal.Quotient.mk q)
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl x
    refine ⟨⟨Ideal.Quotient.mk _ a, ⟨Ideal.Quotient.mk _ (s : A), ?_⟩⟩, ?_⟩
    · simpa [Ideal.primeCompl] using fun h ↦ s.property ((mem_img_iff p q (s : A)).1 h)
    · rw [algebraMap_mk, algebraMap_mk, ← map_mul, hs]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [algebraMap_mk, algebraMap_mk] at hxy
    refine ⟨1, ?_⟩
    have h1 : algebraMap A R a - algebraMap A R b ∈ q := Ideal.Quotient.eq.1 hxy
    have h2 : a - b ∈ con (A := A) q := by simpa [con, Ideal.mem_comap] using h1
    simp only [OneMemClass.coe_one, one_mul]
    exact (Ideal.Quotient.eq).2 h2

end LocQuot

/-! ## Tensoring over a localization -/

section TensorLocalization

variable (S : Type u) [CommRing S] (W : Submonoid S) (E : Type u) [CommRing E] [Algebra S E]
  [IsLocalization W E] (M : Type u) [CommRing M] [Algebra E M] [Algebra S M]
  [IsScalarTower S E M]

/-- If `E` is a localization of `S` and `M` is an `E`-algebra, then `E ⊗[S] M = M`. -/
noncomputable def tensorLocalizationSelf : E ⊗[S] M ≃ₐ[E] M := by
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid M W) M := by
    refine IsLocalization.of_le_isUnit ?_
    rintro x ⟨y, hy, rfl⟩
    rw [IsScalarTower.algebraMap_apply S E M]
    exact (IsLocalization.map_units E ⟨y, hy⟩).map (algebraMap E M)
  haveI : Algebra.IsPushout S E M M :=
    Algebra.IsPushout.symm ((Algebra.isLocalization_iff_isPushout W E).mp hloc)
  exact Algebra.IsPushout.equiv S E M M

/-- If `E` is a localization of `S` and both `M` and `N` are `E`-algebras, then the two possible
base changes agree: `N ⊗[E] M = N ⊗[S] M`. -/
noncomputable def tensorLocalizationEquiv (N : Type u) [CommRing N] [Algebra E N] [Algebra S N]
    [IsScalarTower S E N] : N ⊗[E] M ≃ₐ[E] N ⊗[S] M :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := E) (A₁ := N))
      (tensorLocalizationSelf S W E M).symm).trans
    (Algebra.TensorProduct.cancelBaseChange S E E N M)

end TensorLocalization

/-! ## The generic formal fibre of a Noetherian domain -/

/-- **Geometric regularity of the generic formal fibre of `A_𝔭`**, for `A` a Noetherian domain
and `𝔭` a prime.  Stated for an arbitrary model `D` of `A_𝔭` and an arbitrary fraction field `K`
of `D` (which is also a fraction field of `A`), so that no transport is ever needed downstream.

In Stacks' notation this says that `A_𝔭^∧ ⊗_A κ((0)) = A_𝔭^∧ ⊗_A K` is geometrically regular
over `K`; it is the condition appearing in Stacks
[07PN](https://stacks.math.columbia.edu/tag/07PN) after reduction to a domain. -/
def GenericFibreGeomRegular (A : Type u) [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] : Prop :=
  ∀ (D : Type u) [CommRing D] [IsLocalRing D] [Algebra A D] [IsLocalization 𝔭.primeCompl D]
    (K : Type u) [Field K] [Algebra D K] [IsFractionRing D K],
    IsGeomRegularFibre D K

/-- **The separable half of geometric regularity of the generic fibre.**  If `D^∧` is a regular
ring and `K = Frac D`, then base change along any finite *separable* extension `L / K` stays
regular: `K ⊗_D D^∧` is a localization of `D^∧` (`IsLocalization.tensorRight`), hence regular, and
`L ⊗_D D^∧ = L ⊗_K (K ⊗_D D^∧)` is handled by `isRegularRing_tensor_of_finite_separable`. -/
theorem isRegularRing_tensor_localCompletion_of_separable
    (D : Type u) [CommRing D] [IsLocalRing D] [IsRegularRing (localCompletion D)]
    (K : Type u) [Field K] [Algebra D K] [IsFractionRing D K]
    (L : Type u) [Field L] [Algebra D L] [Algebra K L] [IsScalarTower D K L]
    [Module.Finite K L] [Algebra.IsSeparable K L] :
    IsRegularRing (L ⊗[D] localCompletion D) := by
  have : IsRegularRing (localCompletion D ⊗[D] K) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (localCompletion D) (nonZeroDivisors D))
      (localCompletion D ⊗[D] K)
  have : IsRegularRing (K ⊗[D] localCompletion D) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm D (localCompletion D) K).toRingEquiv
  have h := isRegularRing_tensor_of_finite_separable (K := K) (L := L) (K ⊗[D] localCompletion D)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange D K K L (localCompletion D)).toRingEquiv

/-- **The characteristic-zero base case of Stacks
[07PS](https://stacks.math.columbia.edu/tag/07PS).**  For a regular local ring `A` of
characteristic zero the generic formal fibre of every localization `A_𝔭` is geometrically regular:
`A_𝔭` is regular local (Serre), hence so is its completion (Stacks
[07NY](https://stacks.math.columbia.edu/tag/07NY)), and every finite extension of the
characteristic-zero field `K = Frac A` is separable.

This covers both branches of Stacks [032D](https://stacks.math.columbia.edu/tag/032D) in which
`Λ⟦x⟧` has characteristic zero: `Λ` a field of characteristic zero (equal characteristic) and `Λ`
a Cohen ring (mixed characteristic). -/
theorem genericFibreGeomRegular_of_charZero (A : Type u) [CommRing A] [IsRegularLocalRing A]
    [CharZero A] (𝔭 : Ideal A) [𝔭.IsPrime] : GenericFibreGeomRegular A 𝔭 := by
  intro D _ _ _ _ K _ _ _ L _ _ _ _ hfin
  have : IsRegularLocalRing D := IsRegularLocalRing.of_isLocalization A 𝔭 D
  have : IsRegularLocalRing (localCompletion D) := isRegularLocalRing_localCompletion D
  have : IsRegularRing (localCompletion D) := isRegularRing_of_isRegularLocalRing _
  have hAD : Function.Injective (algebraMap A D) :=
    IsLocalization.injective D (𝔭.primeCompl_le_nonZeroDivisors)
  have : CharZero D := (RingHom.charZero_iff hAD).mp inferInstance
  have : CharZero K :=
    (RingHom.charZero_iff (IsFractionRing.injective D K)).mp inferInstance
  have : Module.Finite K L := hfin
  exact isRegularRing_tensor_localCompletion_of_separable D K L

/-- **The characteristic-zero case for a regular ring that need not be local.**  The same argument
as `genericFibreGeomRegular_of_charZero`, with `IsRegularLocalRing A` weakened to `IsRegularRing A`
(plus `IsDomain A`, which is automatic in the local case): the only use of the hypothesis is that
`A_𝔭` is a regular local ring, and that holds for every localization of a regular ring at a prime
(`IsRegularRing.isRegularLocalRing_localization`).

This is the form needed for a **polynomial ring** over a regular local ring, e.g.
`A = Λ⟦x₁,…,x_e⟧[y]`, which is regular (Mathlib's `Polynomial.isRegularRing_of_isRegularRing`) but
never local.  That is exactly the base ring occurring in Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV) step 5 and in Stacks 15.51.5
([07PR](https://stacks.math.columbia.edu/tag/07PR)) with `m ≥ 1` polynomial variables; so it
discharges the characteristic-zero half of that step.  (The equal-characteristic-`p` half is
`genericFibreGeomRegular_charP` below, instantiated at `m` polynomial variables by
`DartLean.genericFibreGeomRegular_mvPolynomial_mvPowerSeries_charP` in
`DartLean/Slop/Excellence/GenericFibrePolynomial.lean`.) -/
theorem genericFibreGeomRegular_of_charZero_of_isRegularRing (A : Type u) [CommRing A]
    [IsRegularRing A] [IsDomain A] [CharZero A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    GenericFibreGeomRegular A 𝔭 := by
  intro D _ _ _ _ K _ _ _ L _ _ _ _ hfin
  have : IsRegularLocalRing (Localization.AtPrime 𝔭) :=
    IsRegularRing.isRegularLocalRing_localization 𝔭
  have : IsRegularLocalRing D :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) D).toRingEquiv
  have : IsRegularLocalRing (localCompletion D) := isRegularLocalRing_localCompletion D
  have : IsRegularRing (localCompletion D) := isRegularRing_of_isRegularLocalRing _
  have hAD : Function.Injective (algebraMap A D) :=
    IsLocalization.injective D (𝔭.primeCompl_le_nonZeroDivisors)
  have : CharZero D := (RingHom.charZero_iff hAD).mp inferInstance
  have : CharZero K :=
    (RingHom.charZero_iff (IsFractionRing.injective D K)).mp inferInstance
  have : Module.Finite K L := hfin
  exact isRegularRing_tensor_localCompletion_of_separable D K L

/-! ## Stacks 07PR: the equal-characteristic-`p` base case -/

section CharP

open Polynomial

/-- If `L / M` is finite of degree one then `M → L` is onto. -/
theorem surjective_algebraMap_of_finrank_one {M L : Type u} [Field M] [Field L] [Algebra M L]
    [Module.Finite M L] (h : Module.finrank M L = 1) : Function.Surjective (algebraMap M L) := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h
  intro y
  obtain ⟨c, hc⟩ := hv 1
  obtain ⟨e, he⟩ := hv y
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  refine ⟨e * c⁻¹, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, ← he, ← hc, smul_smul]
  congr 1
  field_simp

/-- **One step down a purely inseparable tower.**  If `L / M` is purely inseparable of exponential
characteristic `p` and `α ∈ L` is not in `M`, then some `γ ∈ L \ M` has `γ ^ p ∈ M`: take the
smallest `N` with `α ^ (p ^ N) ∈ M` and set `γ = α ^ (p ^ (N - 1))`. -/
theorem exists_pow_notMem_range {M L : Type u} [Field M] [Field L] [Algebra M L] (p : ℕ)
    [ExpChar M p] [IsPurelyInseparable M L] {α : L} (hα : α ∉ (algebraMap M L).range) :
    ∃ γ : L, γ ∉ (algebraMap M L).range ∧ γ ^ p ∈ (algebraMap M L).range := by
  classical
  have hex : ∃ N : ℕ, α ^ p ^ N ∈ (algebraMap M L).range := IsPurelyInseparable.pow_mem M p α
  have hN := Nat.find_spec hex
  have hN0 : Nat.find hex ≠ 0 := by
    intro h
    refine hα ?_
    rw [h] at hN
    simpa using hN
  refine ⟨α ^ p ^ (Nat.find hex - 1), Nat.find_min hex (by omega), ?_⟩
  rw [← pow_mul, ← pow_succ, show Nat.find hex - 1 + 1 = Nat.find hex from by omega]
  exact hN

/-- **The purely inseparable induction of Stacks
[07PR](https://stacks.math.columbia.edu/tag/07PR), over a general base.**  Let `A` be a domain of
characteristic `p` with fraction field `K`, `E` an `A`-algebra inside `K` and `R` an `E`-algebra.
Suppose that for every finite `M / K` and every `f ∈ M` integral over `A` which is not a `p`-th
power, `M ⊗[E] R` carries a derivation sending `f` to a unit (`hD`).  If `L / K` is finite, `M` is
an intermediate field over which `L` is purely inseparable and `M ⊗[E] R` is regular, then so is
`L ⊗[E] R`.

The induction is on `[L : M]`.  In the inductive step one adjoins a `p`-th root `β` of a suitable
`f ∈ M` — rescaled so that `f` is *integral over `A`*, which is what makes `hD` applicable — and
`M⟮β⟯ ⊗[E] R = (M ⊗[E] R)[z] ⧸ (z ^ p - f)` is regular by Stacks
[07PG](https://stacks.math.columbia.edu/tag/07PG). -/
theorem isRegularRing_tensor_purelyInseparable_of_derivation
    (A : Type u) [CommRing A] [IsDomain A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]
    (E : Type u) [CommRing E] [Algebra A E] (R : Type u) [CommRing R] [Algebra E R]
    (K : Type u) [Field K] [Algebra E K] [Algebra A K] [IsFractionRing A K] [IsScalarTower A E K]
    (hD : ∀ (M : Type u) [Field M] [Algebra E M] [Algebra K M] [IsScalarTower E K M]
      [Algebra A M] [IsScalarTower A E M] [Module.Finite K M] (f : M), IsIntegral A f →
      (∀ u : M, u ^ p ≠ f) →
      ∃ Dt : Derivation ℤ (M ⊗[E] R) (M ⊗[E] R), IsUnit (Dt (algebraMap M (M ⊗[E] R) f)))
    (L : Type u) [Field L] [Algebra E L] [Algebra K L] [IsScalarTower E K L]
    [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A E L] [Module.Finite K L] :
    ∀ (d : ℕ) (M : Type u) [Field M] [Algebra E M] [Algebra K M] [IsScalarTower E K M]
      [Algebra A M] [IsScalarTower A E M]
      [Algebra M L] [IsScalarTower K M L] [IsScalarTower E M L],
      IsPurelyInseparable M L → Module.finrank M L ≤ d →
      IsRegularRing (M ⊗[E] R) → IsRegularRing (L ⊗[E] R) := by
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have : CharP K p := charP_of_injective_ringHom hAK p
  have : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  intro d
  induction d with
  | zero =>
      intro M _ _ _ _ _ _ _ _ _ hpi hle _
      have : Module.Finite M L := Module.Finite.of_restrictScalars_finite K M L
      have := Module.finrank_pos (R := M) (M := L)
      omega
  | succ d ih =>
      intro M _ _ _ _ _ _ _ _ _ hpi hle hreg
      have := hpi
      have : Module.Finite M L := Module.Finite.of_restrictScalars_finite K M L
      have : Module.Finite K M := Module.Finite.of_injective
        ((Algebra.linearMap M L).restrictScalars K) (algebraMap M L).injective
      have : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
      have : ExpChar M p := ExpChar.prime hp.out
      have : IsScalarTower A K M := by
        refine IsScalarTower.of_algebraMap_eq' ?_
        rw [IsScalarTower.algebraMap_eq A E K, ← RingHom.comp_assoc,
          ← IsScalarTower.algebraMap_eq E K M,
          ← IsScalarTower.algebraMap_eq A E M]
      have : IsScalarTower A M L := by
        refine IsScalarTower.of_algebraMap_eq' ?_
        rw [IsScalarTower.algebraMap_eq A K M, ← RingHom.comp_assoc,
          ← IsScalarTower.algebraMap_eq K M L,
          ← IsScalarTower.algebraMap_eq A K L]
      by_cases h1 : Module.finrank M L = 1
      · have hbij : Function.Bijective (algebraMap M L) :=
          ⟨(algebraMap M L).injective, surjective_algebraMap_of_finrank_one h1⟩
        have e : M ≃ₐ[E] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom E M L) hbij
        have := hreg
        exact IsRegularRing.of_ringEquiv (R := M ⊗[E] R)
          (Algebra.TensorProduct.congr e
            (AlgEquiv.refl (R := E) (A₁ := R))).toRingEquiv
      · -- `L ≠ M`: adjoin a `p`-th root
        have hns : ¬ Function.Surjective (algebraMap M L) := by
          intro hs
          refine h1 ?_
          have e : M ≃ₐ[M] L := AlgEquiv.ofBijective (Algebra.ofId M L)
            ⟨(algebraMap M L).injective, hs⟩
          rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
        obtain ⟨α, hα⟩ : ∃ α : L, α ∉ (algebraMap M L).range := by
          by_contra hcon
          push Not at hcon
          exact hns fun y ↦ hcon y
        obtain ⟨γ, hγ, f₁, hf₁⟩ := exists_pow_notMem_range p hα
        -- rescale so that the `p`-th power is integral over `A`
        have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
        obtain ⟨a, ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
          (R := A) (Rₘ := K) (S := M) (nonZeroDivisors _) f₁
          (Algebra.IsIntegral.isIntegral f₁)
        have ha0 : (a : A) ≠ 0 := nonZeroDivisors.ne_zero a.property
        have hAM : Function.Injective (algebraMap A M) := by
          rw [IsScalarTower.algebraMap_eq A K M]
          exact (algebraMap K M).injective.comp hAK
        have haM0 : algebraMap A M (a : A) ≠ 0 :=
          fun h ↦ ha0 (hAM (by rw [h, map_zero]))
        set aM : M := algebraMap A M (a : A) with haMdef
        set f : M := aM ^ p * f₁ with hfdef
        have hfint : IsIntegral A f := by
          have h2 : IsIntegral A (aM ^ (p - 1)) :=
            (isIntegral_algebraMap (x := (a : A))).pow _
          have h3 : IsIntegral A (aM * f₁) := by
            rw [haMdef, ← Algebra.smul_def]
            exact ha
          have h4 : aM ^ (p - 1) * (aM * f₁) = f := by
            rw [hfdef, ← mul_assoc, ← pow_succ]
            congr 2
            have := hp.out.pos
            omega
          exact h4 ▸ h2.mul h3
        set β : L := algebraMap M L aM * γ with hβdef
        have hβp : β ^ p = algebraMap M L f := by
          rw [hβdef, mul_pow, ← hf₁, ← map_pow, ← map_mul, hfdef]
        have hβ : β ∉ (algebraMap M L).range := by
          rintro ⟨m, hm⟩
          refine hγ ⟨m * aM⁻¹, ?_⟩
          have hne : algebraMap M L aM ≠ 0 := fun h ↦ haM0 ((algebraMap M L).injective (by
            rw [h, map_zero]))
          rw [map_mul, map_inv₀]
          have : algebraMap M L m = algebraMap M L aM * γ := hm.trans hβdef
          rw [this]
          field_simp
        have hnp : ∀ u : M, u ^ p ≠ f := by
          intro u hu
          have hz : (β - algebraMap M L u) ^ p = 0 := by
            rw [sub_pow_char, hβp, ← map_pow, hu, sub_self]
          have hz2 : β - algebraMap M L u = 0 := pow_eq_zero_iff hp.out.ne_zero |>.mp hz
          exact hβ ⟨u, (sub_eq_zero.mp hz2).symm⟩
        -- the derivation on `M ⊗[E] R`
        obtain ⟨Dt, hDt⟩ := hD M f hfint hnp
        -- `β` generates a degree-`p` purely inseparable extension of `M`
        have hmon : ((X : M[X]) ^ p - C f).Monic := Polynomial.monic_X_pow_sub_C f hp.out.ne_zero
        have haeval : (Polynomial.aeval β) ((X : M[X]) ^ p - C f) = 0 := by
          simp [hβp]
        have hintβ : IsIntegral M β := ⟨_, hmon, by simpa [Polynomial.aeval_def] using haeval⟩
        have hminp : (X : M[X]) ^ p - C f = minpoly M β :=
          minpoly.eq_of_irreducible_of_monic
            (irreducible_X_pow_sub_C_of_prime hp.out hnp) haeval hmon
        have hfr : Module.finrank M ↥(IntermediateField.adjoin M {β}) = p := by
          rw [IntermediateField.adjoin.finrank hintβ, ← hminp, Polynomial.natDegree_X_pow_sub_C]
        -- scalar towers for `M(β)`
        have : IsScalarTower E K ↥(IntermediateField.adjoin M {β}) :=
          IsScalarTower.of_algebraMap_eq fun x ↦
            Subtype.ext (IsScalarTower.algebraMap_apply E K L x)
        have : IsScalarTower A E ↥(IntermediateField.adjoin M {β}) :=
          IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext
            (IsScalarTower.algebraMap_apply A E L x)
        have : IsScalarTower E ↥(IntermediateField.adjoin M {β}) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have : IsScalarTower K ↥(IntermediateField.adjoin M {β}) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have := hreg
        -- `M(β) ⊗[E] R = (M ⊗[E] R)[z] ⧸ (z ^ p - f)` is regular (Stacks 07PG)
        have hregM' : IsRegularRing (↥(IntermediateField.adjoin M {β}) ⊗[E] R) := by
          have hquot : IsRegularRing (AdjoinRoot
              (((X : M[X]) ^ p - C f).map (algebraMap M (M ⊗[E] R)))) := by
            have h5 := isRegularRing_quotient_X_pow_sub_of_derivation
              (R := M ⊗[E] R) Dt
              (algebraMap M (M ⊗[E] R) f) hDt p
            rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
            exact h5
          have e2 : AdjoinRoot ((X : M[X]) ^ p - C f) ≃ₐ[M] ↥(IntermediateField.adjoin M {β}) := by
            rw [hminp]
            exact IntermediateField.adjoinRootEquivAdjoin M hintβ
          refine IsRegularRing.of_ringEquiv (R := AdjoinRoot
            (((X : M[X]) ^ p - C f).map (algebraMap M (M ⊗[E] R)))) ?_
          refine (adjoinRootTensorEquiv (M ⊗[E] R)
            ((X : M[X]) ^ p - C f)).symm.trans ?_
          refine RingEquiv.trans ?_ (Algebra.TensorProduct.cancelBaseChange E M M
            ↥(IntermediateField.adjoin M {β}) R).toRingEquiv
          exact ((Algebra.TensorProduct.congr
            (AlgEquiv.refl (R := M) (A₁ := M ⊗[E] R)) e2).trans
              (Algebra.TensorProduct.comm M (M ⊗[E] R) ↥(IntermediateField.adjoin M {β}))).toRingEquiv
        -- recurse on the smaller degree `[L : M(β)]`
        have : Module.Finite ↥(IntermediateField.adjoin M {β}) L := Module.Finite.of_restrictScalars_finite K ↥(IntermediateField.adjoin M {β}) L
        refine ih ↥(IntermediateField.adjoin M {β}) (IntermediateField.isPurelyInseparable_tower_top M L (IntermediateField.adjoin M {β})) ?_ hregM'
        have hmul := Module.finrank_mul_finrank M ↥(IntermediateField.adjoin M {β}) L
        have hpos : 0 < Module.finrank ↥(IntermediateField.adjoin M {β}) L := Module.finrank_pos
        have h2p : 2 * Module.finrank ↥(IntermediateField.adjoin M {β}) L ≤ p * Module.finrank ↥(IntermediateField.adjoin M {β}) L :=
          Nat.mul_le_mul_right _ hp.out.two_le
        rw [hfr] at hmul
        omega


/-- **Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR)** (Lemma 15.51.5), the
equal-characteristic-`p` case, for a general base.

Let `A` be a Noetherian regular domain of characteristic `p` over which Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH) holds (`HasDerivationDetectingNonPow`), and let
`𝔭 ⊆ A` be a prime.  Then the generic formal fibre `A_𝔭^∧ ⊗_A K` is geometrically regular over
`K = Frac A`.

`A_𝔭` is regular local, hence so is its completion (Stacks
[07NY](https://stacks.math.columbia.edu/tag/07NY)).  A finite extension `L / K` factors as
`K ⊆ K_s ⊆ L` with `K_s / K` separable and `L / K_s` purely inseparable; the separable half is
`isRegularRing_tensor_localCompletion_of_separable` and the purely inseparable half is
`isRegularRing_tensor_purelyInseparable_of_derivation`, the derivation input being
`DartLean.exists_derivation_isUnit_tensor_localCompletion` (Stacks 07PH + 07PE).

Stacks states 15.51.5 for `A = k⟦x₁,…,x_n⟧[y₁,…,y_m]`; both `m = 0`
(`genericFibreGeomRegular_mvPowerSeries_charP`) and `m ≥ 1`
(`DartLean.genericFibreGeomRegular_polynomial_charP`, `DartLean/Slop/Excellence/GenericFibrePolynomial.lean`) are
instances of this statement, the latter because `A` is **not** assumed local. -/
@[stacks 07PR]
theorem genericFibreGeomRegular_charP (A : Type u) [CommRing A] [IsDomain A]
    [IsRegularRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (hA : HasDerivationDetectingNonPow A p)
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    GenericFibreGeomRegular A 𝔭 := by
  intro E _ _ _ _ K _ _ _ L _ _ _ _ hfin
  have : Module.Finite K L := hfin
  let : Algebra A K := ((algebraMap E K).comp (algebraMap A E)).toAlgebra
  have : IsScalarTower A E K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A E L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [IsScalarTower.algebraMap_eq A K L, IsScalarTower.algebraMap_eq A E K,
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq E K L]
  have : IsRegularLocalRing (Localization.AtPrime 𝔭) :=
    IsRegularRing.isRegularLocalRing_localization 𝔭
  have : IsRegularLocalRing E :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) E).toRingEquiv
  have : IsRegularLocalRing (localCompletion E) := isRegularLocalRing_localCompletion E
  have : IsRegularRing (localCompletion E) := isRegularRing_of_isRegularLocalRing _
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : IsPurelyInseparable ↥(separableClosure K L) L :=
    separableClosure.isPurelyInseparable K L
  have : Algebra.IsSeparable K ↥(separableClosure K L) := separableClosure.isSeparable K L
  have : Module.Finite K ↥(separableClosure K L) :=
    Module.Finite.of_injective ((separableClosure K L).val.toLinearMap)
      (separableClosure K L).val.injective
  have : IsScalarTower E K ↥(separableClosure K L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply E K L x)
  have : IsScalarTower A E ↥(separableClosure K L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext
      (IsScalarTower.algebraMap_apply A E L x)
  have : IsScalarTower E ↥(separableClosure K L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K ↥(separableClosure K L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsep : IsRegularRing (↥(separableClosure K L) ⊗[E] localCompletion E) :=
    isRegularRing_tensor_localCompletion_of_separable E K ↥(separableClosure K L)
  have hAE : Function.Injective (algebraMap A E) :=
    IsLocalization.injective E 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDomain E :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := 𝔭.primeCompl) E
      𝔭.primeCompl_le_nonZeroDivisors
  have : IsFractionRing A K := by
    have h1 : IsLocalization ((nonZeroDivisors E).comap
        (algebraMap A E)) K :=
      IsLocalization.localization_localization_isLocalization_of_has_all_units
        𝔭.primeCompl (nonZeroDivisors E) K (fun x hx ↦
          mem_nonZeroDivisors_of_ne_zero (fun hxz ↦ by simp [hxz] at hx))
    have h2 : (nonZeroDivisors E).comap (algebraMap A E) =
        nonZeroDivisors A := by
      ext b
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
        map_eq_zero_iff _ hAE]
    rwa [h2] at h1
  exact isRegularRing_tensor_purelyInseparable_of_derivation A p E (localCompletion E) K
    (fun M _ _ _ _ _ _ _ f hf hnp ↦
      exists_derivation_isUnit_tensor_localCompletion A p hA 𝔭 E K M f hf hnp) L
    (Module.finrank ↥(separableClosure K L) L) ↥(separableClosure K L) ‹_› le_rfl hsep

/-- **Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR)** (Lemma 15.51.5) with `m = 0`
polynomial variables: for `A = k⟦x₁,…,x_n⟧` with `k` a field of characteristic `p` and `𝔭 ⊆ A` a
prime, the generic formal fibre `A_𝔭^∧ ⊗_A K` is geometrically regular over `K = Frac A`. -/
@[stacks 07PR]
theorem genericFibreGeomRegular_mvPowerSeries_charP (n : ℕ) (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (𝔭 : Ideal (MvPowerSeries (Fin n) k)) [𝔭.IsPrime] :
    GenericFibreGeomRegular (MvPowerSeries (Fin n) k) 𝔭 := by
  have : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  have : CharP (MvPowerSeries (Fin n) k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin n) (R := k)) p
  have : IsRegularRing (MvPowerSeries (Fin n) k) := isRegularRing_of_isRegularLocalRing _
  exact genericFibreGeomRegular_charP (MvPowerSeries (Fin n) k) p
    (hasDerivationDetectingNonPow_mvPowerSeries n k p) 𝔭


end CharP

/-! ## The 07N9 core of Stacks 07PP -/

section Descend

open MaximalSpectrum

/-- The product decomposition of Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9) as an
`S`-algebra isomorphism. -/
noncomputable def tensorEquivPi' (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S] :
    (S ⊗[R] localCompletion R) ≃ₐ[S]
      ∀ i : MaximalSpectrum S, localCompletion (Localization.AtPrime i.asIdeal) :=
  AlgEquiv.ofRingEquiv
    (f := ((Algebra.TensorProduct.comm R S (localCompletion R)).trans
      (tensorEquivPi (R := R) S)).toRingEquiv)
    (fun s ↦ by
      funext i
      change (tensorEquivPi (R := R) S) ((1 : localCompletion R) ⊗ₜ[R] s) i = _
      rw [show ((tensorEquivPi (R := R) S) ((1 : localCompletion R) ⊗ₜ[R] s)) =
            tensorRingEquivPi (R := R) S ((1 : localCompletion R) ⊗ₜ[R] s) from rfl,
        tensorRingEquivPi_one_tmul]
      rw [Pi.algebraMap_apply,
        IsScalarTower.algebraMap_apply S (Localization.AtPrime i.asIdeal)
          (localCompletion (Localization.AtPrime i.asIdeal)) s,
        AdicCompletion.algebraMap_apply]
      simp)

/-- **The 07N9 core of Stacks [07PP](https://stacks.math.columbia.edu/tag/07PP).**  Let `R` be a
Noetherian local ring, `S` a finite `R`-algebra, `𝔫` a maximal ideal of `S` and `E = S_𝔫`.  Then
`N ⊗_E E^∧` is a direct factor of `N ⊗_R R^∧`, so regularity of the latter descends. -/
theorem isRegularRing_tensor_localCompletion_descend
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    (𝔫 : Ideal S) [h𝔫 : 𝔫.IsMaximal]
    (E : Type u) [CommRing E] [IsLocalRing E] [Algebra S E] [IsLocalization 𝔫.primeCompl E]
    (N : Type u) [CommRing N] [Algebra R N] [Algebra S N] [Algebra E N]
    [IsScalarTower R S N] [IsScalarTower S E N]
    (hreg : IsRegularRing (N ⊗[R] localCompletion R)) :
    IsRegularRing (N ⊗[E] localCompletion E) := by
  classical
  have : Finite (MaximalSpectrum S) := finite_maximalSpectrum R S
  have : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  have : 𝔫.IsPrime := h𝔫.isPrime
  set i₀ : MaximalSpectrum S := ⟨𝔫, h𝔫⟩ with hi₀
  -- `N ⊗[R] R^∧ ≃ ∏ᵢ (N ⊗[S] (S_𝔭ᵢ)^∧)`
  have hprod : IsRegularRing
      (∀ i : MaximalSpectrum S, N ⊗[S] localCompletion (Localization.AtPrime i.asIdeal)) := by
    refine IsRegularRing.of_ringEquiv (R := N ⊗[R] localCompletion R) ?_
    refine RingEquiv.trans ?_
      (Algebra.TensorProduct.piRight S S N
        (fun i : MaximalSpectrum S ↦
          localCompletion (Localization.AtPrime i.asIdeal))).toRingEquiv
    refine RingEquiv.trans ?_
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := N))
        (tensorEquivPi' R S)).toRingEquiv
    exact (Algebra.TensorProduct.cancelBaseChange R S S N (localCompletion R)).toRingEquiv.symm
  have hfac : IsRegularRing (N ⊗[S] localCompletion (Localization.AtPrime i₀.asIdeal)) :=
    isRegularRing_pi_factor
      (fun i : MaximalSpectrum S ↦
        N ⊗[S] localCompletion (Localization.AtPrime i.asIdeal)) i₀
  -- identify `S_𝔫` with `E`
  have eE : Localization.AtPrime i₀.asIdeal ≃ₐ[S] E :=
    IsLocalization.algEquiv 𝔫.primeCompl _ E
  have eC : localCompletion (Localization.AtPrime i₀.asIdeal) ≃ₐ[S] localCompletion E :=
    AlgEquiv.ofRingEquiv (f := maximalAdicCompletionCongr eE.toRingEquiv) (fun s ↦ by
      rw [IsScalarTower.algebraMap_apply S (Localization.AtPrime i₀.asIdeal)
          (localCompletion (Localization.AtPrime i₀.asIdeal)),
        AdicCompletion.algebraMap_apply, maximalAdicCompletionCongr_of,
        IsScalarTower.algebraMap_apply S E (localCompletion E),
        AdicCompletion.algebraMap_apply]
      exact congrArg (AdicCompletion.of (IsLocalRing.maximalIdeal E) E) (eE.commutes s))
  have hSE : IsRegularRing (N ⊗[S] localCompletion E) :=
    IsRegularRing.of_ringEquiv
      (R := N ⊗[S] localCompletion (Localization.AtPrime i₀.asIdeal))
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := N)) eC).toRingEquiv
  exact IsRegularRing.of_ringEquiv (R := N ⊗[S] localCompletion E)
    (tensorLocalizationEquiv S 𝔫.primeCompl E (localCompletion E) N).symm.toRingEquiv

end Descend

/-- **Stacks [07PP](https://stacks.math.columbia.edu/tag/07PP)** (Lemma 15.51.3(1)): geometric
regularity of the generic formal fibre descends along a finite injective map of Noetherian
domains.

The proof is Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9) — in
this repo `DartLean.tensorEquivPi`, applied to the Noetherian local ring `(A₀)_{𝔭₀}` and the
finite algebra `B ⊗_{A₀} (A₀)_{𝔭₀}` — which exhibits `(B_𝔭)^∧ ⊗_B L` as a *direct factor* of
`(A₀)_{𝔭₀}^∧ ⊗_{A₀} L`; `isRegularRing_pi_factor` then finishes. -/
@[stacks 07PP]
theorem GenericFibreGeomRegular.of_finite {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀]
    [IsDomain A₀] {B : Type u} [CommRing B] [IsDomain B] [Algebra A₀ B] [Module.Finite A₀ B]
    (hinj : Function.Injective (algebraMap A₀ B)) (𝔭 : Ideal B) [𝔭.IsPrime]
    (h : GenericFibreGeomRegular A₀ (𝔭.comap (algebraMap A₀ B))) :
    GenericFibreGeomRegular B 𝔭 := by
  classical
  intro D _ _ _ _ K _ _ _ L _ _ _ _ hfinKL
  have : 𝔭.IsPrime := ‹_›
  have : FaithfulSMul A₀ B := (faithfulSMul_iff_algebraMap_injective A₀ B).2 hinj
  have : Algebra.IsAlgebraic A₀ B := Algebra.IsAlgebraic.of_finite A₀ B
  have hBD : Function.Injective (algebraMap B D) :=
    IsLocalization.injective D 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDomain D :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := 𝔭.primeCompl) D
      𝔭.primeCompl_le_nonZeroDivisors
  -- `K` and `L` as `B`-algebras
  let : Algebra B K := ((algebraMap D K).comp (algebraMap B D)).toAlgebra
  have : IsScalarTower B D K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra B L := ((algebraMap K L).comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B D L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [IsScalarTower.algebraMap_eq B K L, IsScalarTower.algebraMap_eq B D K,
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq D K L]
  -- `K` is a fraction field of `B`
  have hBK : IsFractionRing B K := by
    have h1 : IsLocalization ((nonZeroDivisors D).comap (algebraMap B D)) K :=
      IsLocalization.localization_localization_isLocalization_of_has_all_units
        𝔭.primeCompl (nonZeroDivisors D) K (fun x hx ↦
          mem_nonZeroDivisors_of_ne_zero (fun hxz ↦ by simp [hxz] at hx))
    have h2 : (nonZeroDivisors D).comap (algebraMap B D) = nonZeroDivisors B := by
      ext b
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
        map_eq_zero_iff _ hBD]
    rwa [h2] at h1
  let : Algebra A₀ K := ((algebraMap B K).comp (algebraMap A₀ B)).toAlgebra
  have : IsScalarTower A₀ B K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A₀ L := ((algebraMap B L).comp (algebraMap A₀ B)).toAlgebra
  have : IsScalarTower A₀ B L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A₀ K L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [show (algebraMap A₀ K) = (algebraMap B K).comp (algebraMap A₀ B) from rfl,
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq B K L]
    rfl
  have : FaithfulSMul A₀ K := (faithfulSMul_iff_algebraMap_injective A₀ K).2
    ((IsFractionRing.injective B K).comp hinj)
  have : FaithfulSMul A₀ L := (faithfulSMul_iff_algebraMap_injective A₀ L).2
    ((algebraMap K L).injective.comp ((IsFractionRing.injective B K).comp hinj))
  -- the fraction field `K₀ = Frac A₀` of `A₀`, sitting inside `K` and inside `L`
  let : Algebra (FractionRing A₀) K := FractionRing.liftAlgebra A₀ K
  let : Algebra (FractionRing A₀) L := FractionRing.liftAlgebra A₀ L
  have : IsScalarTower A₀ (FractionRing A₀) K := FractionRing.isScalarTower_liftAlgebra A₀ K
  have : IsScalarTower A₀ (FractionRing A₀) L := FractionRing.isScalarTower_liftAlgebra A₀ L
  have hKKL : IsScalarTower (FractionRing A₀) K L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine IsLocalization.ringHom_ext (nonZeroDivisors A₀) ?_
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq A₀ (FractionRing A₀) K,
      ← IsScalarTower.algebraMap_eq A₀ (FractionRing A₀) L, IsScalarTower.algebraMap_eq A₀ K L]
  -- `K / K₀` is finite because `B / A₀` is
  have : Module.Finite (FractionRing A₀) K :=
    Module.Finite.of_surjective
      (Algebra.IsPushout.equiv A₀ (FractionRing A₀) B K).toLinearMap
      (Algebra.IsPushout.equiv A₀ (FractionRing A₀) B K).surjective
  have : Module.Finite K L := hfinKL
  have : Module.Finite (FractionRing A₀) L := Module.Finite.trans K L
  -- the local ring `D₀ = (A₀)_{𝔭₀}` and the finite `D₀`-algebra `B' = S⁻¹B`
  set 𝔭₀ : Ideal A₀ := 𝔭.comap (algebraMap A₀ B) with h𝔭₀
  have : 𝔭₀.IsPrime := Ideal.comap_isPrime _ _
  have hnotmem : ∀ a ∈ 𝔭₀.primeCompl, algebraMap A₀ B a ∉ 𝔭 := fun _ ha hb ↦ ha hb
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl : Set B) (𝔭 : Set B) := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ hx
    exact hnotmem a ha hx
  have hWle : Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl ≤ 𝔭.primeCompl := by
    rintro x ⟨a, ha, rfl⟩
    exact hnotmem a ha
  -- `L` as an algebra over `D₀` and over `B'`
  let : Algebra (Localization.AtPrime 𝔭₀) L :=
    ((algebraMap (FractionRing A₀) L).comp
      (algebraMap (Localization.AtPrime 𝔭₀) (FractionRing A₀))).toAlgebra
  have : IsScalarTower (Localization.AtPrime 𝔭₀) (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hst0 : IsScalarTower A₀ (Localization.AtPrime 𝔭₀) L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [show algebraMap (Localization.AtPrime 𝔭₀) L =
        (algebraMap (FractionRing A₀) L).comp
          (algebraMap (Localization.AtPrime 𝔭₀) (FractionRing A₀)) from rfl,
      RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A₀ (Localization.AtPrime 𝔭₀) (FractionRing A₀),
      ← IsScalarTower.algebraMap_eq A₀ (FractionRing A₀) L]
  have hBLinj : Function.Injective (algebraMap B L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective B K)
  have hunitL : ∀ y : Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl, IsUnit (algebraMap B L y) := by
    rintro ⟨x, a, ha, rfl⟩
    refine isUnit_iff_ne_zero.2 fun hz ↦ ?_
    have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ 𝔭₀.zero_mem)
    exact ha0 (hinj (by
      have := hBLinj (by rw [hz, map_zero] : algebraMap B L (algebraMap A₀ B a) = algebraMap B L 0)
      simpa using this))
  let : Algebra (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) L :=
    (IsLocalization.lift (S := Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl))
      hunitL).toAlgebra
  have hstBB' : IsScalarTower B (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) L :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hunitL).symm
  have hst0B' : IsScalarTower (Localization.AtPrime 𝔭₀)
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) L := by
    refine IsScalarTower.of_algebraMap_eq' (IsLocalization.ringHom_ext 𝔭₀.primeCompl ?_)
    rw [RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A₀ (Localization.AtPrime 𝔭₀)
        (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)),
      ← IsScalarTower.algebraMap_eq A₀ (Localization.AtPrime 𝔭₀) L,
      IsScalarTower.algebraMap_eq A₀ B
        (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)),
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq B
        (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) L,
      ← IsScalarTower.algebraMap_eq A₀ B L]
  have : Module.Finite (Localization.AtPrime 𝔭₀)
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) :=
    Module.Finite.of_isLocalization A₀ B 𝔭₀.primeCompl
  -- the maximal ideal `𝔫 = 𝔭 B'` of `B'` and the identification `B'_𝔫 = D`
  have hnprime : (𝔭.map (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ 𝔭 ‹_› hdisj
  have hcomap : (𝔭.map (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))).comap
        (algebraMap B (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl))) = 𝔭 :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hdisj
  have hnmax : (𝔭.map (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))).IsMaximal := by
    refine isMaximal_of_map_maximalIdeal_le (R := Localization.AtPrime 𝔭₀) _ hnprime ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    refine Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A₀ B]
    exact Ideal.mem_map_of_mem _ ha
  -- `D` as a `B'`-algebra
  have hunitD : ∀ y : Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl, IsUnit (algebraMap B D y) :=
    fun y ↦ IsLocalization.map_units (M := 𝔭.primeCompl) D ⟨y, hWle y.property⟩
  let : Algebra (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) D :=
    (IsLocalization.lift (S := Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl))
      hunitD).toAlgebra
  have hstBD : IsScalarTower B (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) D :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hunitD).symm
  have : IsLocalization ((𝔭.primeCompl).map (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))) D :=
    IsLocalization.isLocalization_of_submonoid_le _ D _ _ hWle
  have hlocD : IsLocalization ((𝔭.map (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))).primeCompl) D := by
    refine IsLocalization.of_le ((𝔭.primeCompl).map (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))) _ ?_ ?_
    · rintro x ⟨b, hb, rfl⟩ hx
      exact hb (by rw [← hcomap]; exact hx)
    · intro x hx
      obtain ⟨⟨b, w⟩, hbw⟩ := IsLocalization.mk'_surjective
        (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)
        (S := Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) x
      have hspec : x * algebraMap B
          (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) (w : B) =
          algebraMap B (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) b := by
        rw [← hbw]; exact IsLocalization.mk'_spec _ _ _
      have hbp : b ∉ 𝔭 := by
        intro hb
        refine hx ?_
        change x ∈ Ideal.map (algebraMap B
          (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl))) 𝔭
        rw [IsLocalization.mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)]
        exact ⟨⟨⟨b, hb⟩, w⟩, hspec⟩
      refine isUnit_of_mul_isUnit_left (y := algebraMap B D (w : B)) ?_
      have h2 := congrArg (algebraMap (Localization
        (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) D) hspec
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
      rw [h2]
      exact IsLocalization.map_units (M := 𝔭.primeCompl) D ⟨b, hbp⟩
  have hstB'D : IsScalarTower (Localization
      (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)) D L := by
    refine IsScalarTower.of_algebraMap_eq'
      (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl) ?_)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq B _ D,
      ← IsScalarTower.algebraMap_eq B _ L, IsScalarTower.algebraMap_eq B D L]
  -- apply the 07N9 descent
  have hreg : IsRegularRing (L ⊗[Localization.AtPrime 𝔭₀]
      localCompletion (Localization.AtPrime 𝔭₀)) :=
    h (Localization.AtPrime 𝔭₀) (FractionRing A₀) L inferInstance
  exact isRegularRing_tensor_localCompletion_descend (Localization.AtPrime 𝔭₀)
    (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl))
    (𝔭.map (algebraMap B (Localization (Algebra.algebraMapSubmonoid B 𝔭₀.primeCompl)))) D L hreg

/-! ## Stacks 07PS: the complete local case -/

/-- **The deep case: the generic formal fibre of a localization of a complete local domain.**

This is the heart of Stacks [07PS](https://stacks.math.columbia.edu/tag/07PS): let `B` be a
Noetherian complete local *domain*, `𝔭 ⊆ B` a prime, `D = B_𝔭` and `K = Frac B = Frac D`.  Then
the generic formal fibre `D^∧ ⊗_D K` is geometrically regular over `K`.

By Stacks [032D](https://stacks.math.columbia.edu/tag/032D) `B` is finite over a power series
ring `A₀ = Λ⟦x₁,…,x_e⟧` with `Λ` a field or a Cohen ring; Stacks
[07PP](https://stacks.math.columbia.edu/tag/07PP) descends the statement from `A₀` to `B`; and
for `A₀` itself the characteristic-zero case (`Λ` a Cohen ring, or a field of characteristic
zero) is `genericFibreGeomRegular_of_charZero` while the equal-characteristic-`p` case is Stacks
[07PR](https://stacks.math.columbia.edu/tag/07PR). -/
@[stacks 07PS]
theorem genericFibreGeomRegular_of_isAdicComplete
    (B : Type u) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (𝔭 : Ideal B) [𝔭.IsPrime] :
    GenericFibreGeomRegular B 𝔭 := by
  obtain ⟨e, Λ, _, _, _, _, F, hinj, hfin, hcase⟩ := exists_mvPowerSeries_injective_finite B
  let : Algebra (MvPowerSeries (Fin e) Λ) B := F.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin e) Λ) B := hfin
  have hinj' : Function.Injective (algebraMap (MvPowerSeries (Fin e) Λ) B) := hinj
  refine GenericFibreGeomRegular.of_finite hinj' 𝔭 ?_
  by_cases hz : CharZero Λ
  · have := hz
    have : CharZero (MvPowerSeries (Fin e) Λ) :=
      (RingHom.charZero_iff (MvPowerSeries.C_injective (σ := Fin e) (R := Λ))).mp hz
    exact genericFibreGeomRegular_of_charZero _ _
  · have hfield : IsField Λ := hcase.resolve_right hz
    let : Field Λ := hfield.toField
    obtain ⟨p, hp, hcp⟩ : ∃ p : ℕ, p.Prime ∧ CharP Λ p := by
      rcases CharP.exists' Λ with h | ⟨p, hp, hcp⟩
      · exact absurd h hz
      · exact ⟨p, hp.out, hcp⟩
    have := hcp
    have : Fact p.Prime := ⟨hp⟩
    exact genericFibreGeomRegular_mvPowerSeries_charP e Λ p _

/-- **A Noetherian complete local ring is a G-ring, at every prime** (Stacks
[07PS](https://stacks.math.columbia.edu/tag/07PS) = Proposition 15.51.6; Matsumura, *Commutative
Ring Theory*, Theorem 32.3).

By `hasGeometricallyRegularFormalFibers_of_fibres` and Stacks 07PN
(`IsGeomRegularFibre.of_quotient`) the statement reduces, prime by prime, to the *generic* formal
fibre of `R_p ⧸ q`; and `R_p ⧸ q` is the localization of the Noetherian complete local domain
`A ⧸ (q ∩ A)` at the image of `p`. -/
theorem hasGeometricallyRegularFormalFibers_atPrime (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (p : Ideal A) [p.IsPrime] :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime p) := by
  classical
  refine hasGeometricallyRegularFormalFibers_of_fibres fun q hq ↦ ?_
  have := hq
  have : Nontrivial (Localization.AtPrime p ⧸ q) :=
    Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have : IsLocalRing (Localization.AtPrime p ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  refine IsGeomRegularFibre.of_quotient q q.ResidueField ?_
  -- the complete local domain `B = A ⧸ (q ∩ A)` and its prime `p / (q ∩ A)`
  set B : Type u := A ⧸ LocQuot.con (A := A) q with hB
  have : IsLocalRing B := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal B) B := isAdicComplete_quotient _
  let := LocQuot.algebra (A := A) q
  have := LocQuot.isLocalization p q
  exact genericFibreGeomRegular_of_isAdicComplete B (LocQuot.img p q) _ q.ResidueField

end DartLean
