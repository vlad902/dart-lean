module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.Radicals.LocalRingBasic
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.Algebra.Module.Injective.Bidual
public import TauCeti.Algebra.Module.Injective.Cogenerator.LocalRing
public import TauCeti.LinearAlgebra.Submodule.DirectedUnion
public import TauCeti.RingTheory.MatlisDuality.FiniteLength

@[expose] public section

/-! # Scalar actions and retractions on residue-field hulls
-/

/-! ## Scalar action on the injective hull of a residue field

The hull cogenerates modules over the local ring. When its endomorphisms commute,
they preserve all submodules and their actions on finitely many vectors agree with a single
scalar from the original ring.
-/

namespace DartLean.T102199.ScalarHull

open IsLocalRing

universe u v

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}

/-- An endomorphism preserves all submodules when the endomorphism ring is commutative. -/
theorem end_apply_mem (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End A E, f * g = g * f)
    (f : Module.End A E) {M : Submodule A E} {x : E} (hx : x ∈ M) : f x ∈ M := by
  have : Module.Injective A E := hι.injective_module
  by_contra hy
  obtain ⟨g, hg, hz⟩ := TauCeti.exists_apply_ne_zero_of_notMem
    (TauCeti.nontrivial_quotient_linearMap_of_injective hι.injective_map) hy
  exact hg (calc g (f x) = f (g x) := LinearMap.congr_fun (hcomm g f) x
                _ = 0 := by rw [hz x hx, map_zero])

omit [IsLocalRing A] in
private theorem sum_comp_single {I : Type v} [Fintype I] [DecidableEq I]
    (g : (I → E) →ₗ[A] E) (x : I → E) :
    g x = ∑ i, (g.comp (LinearMap.single A (fun _ : I => E) i)) (x i) := by
  conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : I => E) x, map_sum]
  rfl

/-- A finite family of values of an endomorphism of the hull agrees with the action of one
scalar. A functional separating the family of values from the cyclic submodule of scalar
values would be a sum of coordinate endomorphisms. Commutativity prevents that sum from
separating the values. -/
theorem exists_smul_eq_on_finite_family (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End A E, f * g = g * f)
    {I : Type v} [Finite I] (x : I → E) (f : Module.End A E) :
    ∃ a : A, ∀ i, a • x i = f (x i) := by
  classical
  let := Fintype.ofFinite I
  have : Module.Injective A E := hι.injective_module
  let y (i : I) := f (x i)
  by_contra h
  have hy : y ∉ A ∙ x := fun hm =>
    h ((Submodule.mem_span_singleton.mp hm).imp fun _ ha => congrFun ha)
  obtain ⟨g, hg, hz⟩ := TauCeti.exists_apply_ne_zero_of_notMem
    (TauCeti.nontrivial_quotient_linearMap_of_injective hι.injective_map) hy
  let e (i : I) : Module.End A E := g.comp (LinearMap.single A (fun _ : I => E) i)
  have he (z : I → E) : g z = ∑ i, e i (z i) := sum_comp_single g z
  have hcomm' (i : I) : e i (f (x i)) = f (e i (x i)) :=
    LinearMap.congr_fun (hcomm (e i) f) (x i)
  apply hg
  rw [he y]
  change ∑ i, e i (f (x i)) = 0
  simp_rw [hcomm']
  rw [← map_sum, ← he, hz x (Submodule.mem_span_singleton_self x), map_zero]

omit [IsLocalRing A] in
private theorem exists_generators {M : Submodule A E} (hM : M.FG) :
    ∃ (n : ℕ) (g : Fin n → M), Submodule.span A (Set.range g) = ⊤ := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hM
  let g (i : Fin n) : M := ⟨x i, hx ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨n, g, Submodule.map_injective_of_injective M.subtype_injective ?_⟩
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  exact hx

/-- A finitely generated submodule of the hull is reflexive for the hull dual.
After evaluation on generators embeds its dual into a finite product of hulls,
every functional on that dual extends to a sum of coordinate endomorphisms.
Their commutation with extended functionals gives the representing vector. -/
theorem bijective_applyₗ_of_fg (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End A E, f * g = g * f) {M : Submodule A E} (hM : M.FG) :
    Function.Bijective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E) := by
  classical
  have : Module.Injective A E := hι.injective_module
  refine ⟨TauCeti.injective_applyₗ_of_injective hι.injective_map, ?_⟩
  intro φ
  obtain ⟨n, g, hg⟩ := exists_generators hM
  let ev : (M →ₗ[A] E) →ₗ[A] (Fin n → E) := LinearMap.pi fun i => LinearMap.applyₗ (g i)
  have hev : Function.Injective ev := fun f₁ f₂ h => LinearMap.ext_on hg (by
    rintro _ ⟨i, rfl⟩
    exact congrFun h i)
  obtain ⟨Φ, hΦ⟩ := hι.injective_module.out ev hev φ
  let e (i : Fin n) : Module.End A E := Φ.comp (LinearMap.single A (fun _ : Fin n => E) i)
  let y (i : Fin n) : M := ⟨e i (g i), end_apply_mem hι hcomm (e i) (g i).property⟩
  refine ⟨∑ i, y i, LinearMap.ext fun ψ => ?_⟩
  obtain ⟨f, hf⟩ := hι.injective_module.out M.subtype M.subtype_injective ψ
  rw [← hΦ ψ, sum_comp_single]
  change ψ (∑ i, y i) = ∑ i, e i (ψ (g i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hf (y i), ← hf (g i)]
  exact LinearMap.congr_fun (hcomm f (e i)) (g i : E)

section Subquotients

variable {M : Type u} [AddCommGroup M] [Module A M] (N : Submodule A M)

/-- Submodules of reflexive modules are reflexive for the hull dual. -/
theorem bijective_applyₗ_submodule (hι : IsInjectiveHull ι)
    (hM : Function.Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E)) :
    Function.Bijective (LinearMap.applyₗ : N →ₗ[A] (N →ₗ[A] E) →ₗ[A] E) := by
  have : Module.Injective A E := hι.injective_module
  refine ⟨TauCeti.injective_applyₗ_of_injective hι.injective_map, ?_⟩
  intro φ
  let res : (M →ₗ[A] E) →ₗ[A] (N →ₗ[A] E) := LinearMap.lcomp A _ N.subtype
  obtain ⟨x, hx⟩ := hM (φ.comp res)
  have hxN : x ∈ N := by
    by_contra hn
    obtain ⟨g, hg, hz⟩ := TauCeti.exists_apply_ne_zero_of_notMem
      (TauCeti.nontrivial_quotient_linearMap_of_injective hι.injective_map) hn
    have hg' : res g = 0 := LinearMap.ext fun y => hz y y.property
    apply hg
    change (LinearMap.applyₗ (R := A) (M₂ := E) x) g = 0
    rw [hx, LinearMap.comp_apply, hg', map_zero]
  refine ⟨⟨x, hxN⟩, LinearMap.ext fun ψ => ?_⟩
  obtain ⟨g, hg⟩ := hι.injective_module.out N.subtype N.subtype_injective ψ
  have hres : res g = ψ := LinearMap.ext hg
  calc ψ ⟨x, hxN⟩ = g x := (hg _).symm
    _ = φ ψ := by
      have he := LinearMap.congr_fun hx g
      change g x = φ (res g) at he
      rwa [hres] at he

/-- Quotients of reflexive modules are reflexive for the hull dual. -/
theorem bijective_applyₗ_quotient (hι : IsInjectiveHull ι)
    (hM : Function.Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E)) :
    Function.Bijective (LinearMap.applyₗ : (M ⧸ N) →ₗ[A] ((M ⧸ N) →ₗ[A] E) →ₗ[A] E) := by
  have : Module.Injective A E := hι.injective_module
  exact ⟨TauCeti.injective_applyₗ_of_injective hι.injective_map,
    N.mkQ.surjective_applyₗ_of_surjective N.mkQ_surjective hM⟩

end Subquotients

section Residue

local notation "𝔪" => maximalIdeal A
local notation "K" => A ⧸ 𝔪

noncomputable local instance : Module K K := Semiring.toModule

local instance : IsScalarTower A K K := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- In the residue field hull, the submodule killed by the maximal ideal is the residue field. -/
noncomputable def residueEquivTorsion (hι : IsInjectiveHull ι) :
    K ≃ₗ[K] Submodule.torsionBySet A E (𝔪 : Set A) :=
  let e : K ≃ₗ[A] (K →ₗ[A] E) :=
    TauCeti.residueFieldLinearMapEquiv hι.injective_map hι.essential_range.to_tc
  (e.trans (Ideal.quotientLinearMapEquivTorsionBySet 𝔪 E)).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

@[simp]
theorem coe_residueEquivTorsion_apply (hι : IsInjectiveHull ι) (x : K) :
    (residueEquivTorsion hι x : E) = ι x := by
  let e : K →ₗ[A] E :=
    TauCeti.residueFieldLinearMapEquiv hι.injective_map hι.essential_range.to_tc x
  calc
    _ = e 1 := Ideal.coe_quotientLinearMapEquivTorsionBySet_apply 𝔪 E e
    _ = ι x := by
      have he := TauCeti.residueFieldLinearMapEquiv_apply_apply
        hι.injective_map hι.essential_range.to_tc (x : ResidueField A) 1
      exact he.trans (congrArg ι (mul_one (show ResidueField A from x)))

variable {M : Type u} [AddCommGroup M] [Module A M]
  [Module (A ⧸ maximalIdeal A) M] [IsScalarTower A (A ⧸ maximalIdeal A) M]

/-- The hull dual of a residue vector space is its ordinary vector space dual. -/
noncomputable def residueDualEquiv (hι : IsInjectiveHull ι) :
    (M →ₗ[A] E) ≃ₗ[A] (M →ₗ[K] K) :=
  (Ideal.linearMapEquivLinearMapTorsionBySet 𝔪 M E).trans
    (((LinearEquiv.refl K M).arrowCongr (residueEquivTorsion hι).symm).restrictScalars A)

@[simp]
theorem residueDualEquiv_symm_apply (hι : IsInjectiveHull ι) (f : M →ₗ[K] K) (x : M) :
    (residueDualEquiv hι).symm f x = ι (f x) := by
  simp only [residueDualEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_symm_apply, Ideal.linearMapEquivLinearMapTorsionBySet_symm_apply,
    LinearEquiv.arrowCongr_symm_apply, LinearEquiv.refl_apply, LinearEquiv.symm_symm,
    coe_residueEquivTorsion_apply]

/-- Reflexivity for the hull dual forces a residue vector space to have finite dimension.
In infinite dimension, the Erdős–Kaplansky theorem makes both dualizations strictly increase
dimension. -/
theorem finite_of_surjective_applyₗ (hι : IsInjectiveHull ι)
    (hM : Function.Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E)) :
    Module.Finite K M := by
  let : Field K := Ideal.Quotient.field 𝔪
  let d := residueDualEquiv (M := M) hι
  have hs : Function.Surjective (LinearMap.applyₗ : M →ₗ[K] (M →ₗ[K] K) →ₗ[K] K) := by
    intro ψ
    obtain ⟨x, hx⟩ := hM ((ι.comp (ψ.restrictScalars A)).comp d.toLinearMap)
    refine ⟨x, LinearMap.ext fun f => hι.injective_map ?_⟩
    have he := LinearMap.congr_fun hx (d.symm f)
    change (d.symm f) x = ι (ψ (d (d.symm f))) at he
    rwa [d.apply_symm_apply, residueDualEquiv_symm_apply] at he
  have heq := (LinearEquiv.ofBijective _ ⟨Module.eval_apply_injective K, hs⟩).rank_eq
  have hlt : Module.rank K M < Cardinal.aleph0 := by
    by_contra hn
    have h₁ := rank_lt_rank_dual (not_lt.mp hn)
    have h₂ := rank_lt_rank_dual (le_trans (not_lt.mp hn) h₁.le)
    exact (h₁.trans h₂).ne heq
  let : Finite (Module.Basis.ofVectorSpaceIndex K M) :=
    (Module.Basis.finite_ofVectorSpaceIndex_of_rank_lt_aleph0 hlt).to_subtype
  exact Module.Finite.of_basis (Module.Basis.ofVectorSpace K M)

end Residue

end DartLean.T102199.ScalarHull

/-! ## Injective hulls in the scalar tower

A surjection of commutative local rings embeds the target residue-field hull into the
source hull as the submodule killed by the kernel. Endomorphisms restrict to this submodule
and all endomorphisms there extend.
-/

namespace DartLean.T102199.ScalarHull

open IsLocalRing

universe u

/-- A residue-field hull together with its module and structural map. -/
structure Hull (A : Type u) [CommRing A] [IsLocalRing A] where
  Carrier : Type u
  [addCommGroup : AddCommGroup Carrier]
  [module : Module A Carrier]
  residueEmbedding : ResidueField A →ₗ[A] Carrier
  isHull : IsInjectiveHull residueEmbedding

attribute [instance] Hull.addCommGroup Hull.module

namespace Hull

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]

/-- Every commutative local ring has a residue-field hull. -/
theorem nonempty : Nonempty (Hull A) := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := A) (ResidueField A)
  exact ⟨⟨E, ι, hι⟩⟩

/-- Choose a residue-field hull. -/
noncomputable def choose (A : Type u) [CommRing A] [IsLocalRing A] : Hull A :=
  Classical.choice nonempty

/-- The hull is nontrivial because its residue field embeds. -/
instance (E : Hull A) : Nontrivial E.Carrier :=
  E.isHull.injective_map.nontrivial

/-- The endomorphism ring of a residue-field hull. -/
abbrev End (E : Hull A) := Module.End A E.Carrier

/-- Endomorphisms commute when the endomorphism ring is the image of the ring. -/
theorem end_comm (E : Hull A) (g : A →+* E.End) (hg : Function.Surjective g) :
    IsMulCommutative E.End := by
  refine ⟨⟨?_⟩⟩
  rintro x y
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [← map_mul, ← map_mul, mul_comm a b]

omit [IsLocalRing B] in
/-- The injective target extends a twisted module map through an injective module map. -/
theorem exists_extend_twisted (E : Hull A) (g : A →+* B)
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (j : N →ₗ[B] M) (hj : Function.Injective j) (f : N →+ E.Carrier)
    (hf : ∀ a n, f (g a • n) = a • f n) :
    ∃ F : M →+ E.Carrier, (∀ a m, F (g a • m) = a • F m) ∧ ∀ n, F (j n) = f n := by
  let : Module A M := Module.compHom M g
  let : Module A N := Module.compHom N g
  let j' : N →ₗ[A] M := { j.toAddMonoidHom with map_smul' := fun a n => j.map_smul (g a) n }
  let f' : N →ₗ[A] E.Carrier := { f with map_smul' := hf }
  obtain ⟨F, hF⟩ := E.isHull.injective_module.out j' hj f'
  exact ⟨F.toAddMonoidHom, F.map_smul, hF⟩

omit [IsLocalRing A] in
/-- A twisted additive map from the hull is injective if it is injective there on the residue
field. -/
theorem injective_of_twisted_residue (D : Hull B) (g : A →+* B)
    (hg : Function.Surjective g) {M : Type u} [AddCommGroup M] [Module A M]
    (F : D.Carrier →+ M) (hF : ∀ a x, F (g a • x) = a • F x)
    (hι : Function.Injective (F ∘ D.residueEmbedding)) : Function.Injective F := by
  let K : Submodule B D.Carrier :=
    { carrier := {x | F x = 0}
      zero_mem' := map_zero F
      add_mem' := by
        rintro x y (hx : F x = 0) (hy : F y = 0)
        change F (x + y) = 0
        rw [map_add, hx, hy, add_zero]
      smul_mem' := by
        rintro b x (hx : F x = 0)
        obtain ⟨a, rfl⟩ := hg b
        change F (g a • x) = 0
        rw [hF, hx, smul_zero] }
  have hK : K = ⊥ := by
    by_contra hne
    obtain ⟨x, ⟨⟨v, rfl⟩, hv⟩, hx⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (D.isHull.essential_range K hne)
    have hz : v = 0 := hι (by
      change F (D.residueEmbedding v) = F (D.residueEmbedding 0)
      rw [map_zero, map_zero]
      exact hv)
    exact hx (by simp [hz])
  intro x y heq
  have hm : x - y ∈ K := show F (x - y) = 0 by rw [map_sub, heq, sub_self]
  rw [hK, Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

/-- An induced identification of residue fields for a surjective local map. -/
noncomputable def residueEquiv (g : A →+* B) (hg : Function.Surjective g) :
    ResidueField A ≃+* ResidueField B :=
  (TauCeti.residueFieldAlgEquivOfSurjective
    (ψ := ((residue B).comp g).toIntAlgHom) (residue_surjective.comp hg)).toRingEquiv

@[simp]
theorem residueEquiv_apply_residue (g : A →+* B) (hg : Function.Surjective g) (a : A) :
    residueEquiv g hg (residue A a) = residue B (g a) :=
  TauCeti.residueFieldAlgEquivOfSurjective_residue (residue_surjective.comp hg) a

/-- The target hull embeds in the source hull along a surjection. -/
theorem exists_twisted_embedding (E : Hull A) (D : Hull B) (g : A →+* B)
    (hg : Function.Surjective g) :
    ∃ F : D.Carrier →+ E.Carrier, Function.Injective F ∧
      ∀ a x, F (g a • x) = a • F x := by
  let k := residueEquiv g hg
  let ρ := E.residueEmbedding.toAddMonoidHom.comp k.symm.toAddMonoidHom
  have hρ (a : A) (x : ResidueField B) : ρ (g a • x) = a • ρ x := by
    change E.residueEmbedding (k.symm (g a • x)) = a • E.residueEmbedding (k.symm x)
    rw [← map_smul, Algebra.smul_def (g a), ResidueField.algebraMap_eq,
      map_mul, ← residueEquiv_apply_residue g hg a, k.symm_apply_apply,
      ← ResidueField.algebraMap_eq, ← Algebra.smul_def]
  obtain ⟨F, hF, hFι⟩ := E.exists_extend_twisted g D.residueEmbedding
    D.isHull.injective_map ρ hρ
  exact ⟨F, D.injective_of_twisted_residue g hg F hF
    (fun x y hxy => k.symm.injective (E.isHull.injective_map (by
      change ρ x = ρ y
      rw [← hFι, ← hFι]
      exact hxy))), hF⟩

/-- Every injective twisted map from the target hull takes its residue field onto the residue
field in the source hull. -/
theorem range_residueEmbedding_le_twisted (E : Hull A) (D : Hull B) (g : A →+* B)
    (hg : Function.Surjective g) (F : D.Carrier →+ E.Carrier) (hF : Function.Injective F)
    (hs : ∀ a x, F (g a • x) = a • F x) :
    (LinearMap.range E.residueEmbedding : Set E.Carrier) ⊆ Set.range F := by
  let k := residueEquiv g hg
  let ρ : ResidueField A →ₗ[A] E.Carrier :=
    { F.comp (D.residueEmbedding.toAddMonoidHom.comp k.toAddMonoidHom) with
      map_smul' := fun a x => by
        change F (D.residueEmbedding (k (a • x))) = a • F (D.residueEmbedding (k x))
        rw [← hs, ← map_smul, Algebra.smul_def a, ResidueField.algebraMap_eq,
          map_mul, residueEquiv_apply_residue g hg a, ← ResidueField.algebraMap_eq,
          ← Algebra.smul_def] }
  obtain ⟨c, hc⟩ := (TauCeti.residueFieldLinearMapEquiv E.isHull.injective_map
    E.isHull.essential_range.to_tc).surjective ρ
  have hr (x : ResidueField A) : F (D.residueEmbedding (k x)) = E.residueEmbedding (c * x) :=
    (LinearMap.congr_fun hc x).symm.trans
      (TauCeti.residueFieldLinearMapEquiv_apply_apply _ _ c x)
  have hc0 : c ≠ 0 := fun h =>
    one_ne_zero (k.injective (D.isHull.injective_map (hF (by
      rw [hr 1, h, zero_mul, map_zero, map_zero, map_zero, map_zero]))))
  rintro _ ⟨x, rfl⟩
  refine ⟨D.residueEmbedding (k (c⁻¹ * x)), ?_⟩
  rw [hr, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

/-- The source hull vectors killed by the kernel of a quotient map. -/
abbrev quotientTorsion (E : Hull A) (g : A →+* B) :=
  Submodule.torsionBySet A E.Carrier (RingHom.ker g : Set A)

@[instance_reducible]
noncomputable def quotientTorsionModule (E : Hull A) (g : A →+* B)
    (hg : Function.Surjective g) : Module B (E.quotientTorsion g) :=
  Module.compHom _ (g.quotientKerEquivOfSurjective hg).symm.toRingHom

omit [IsLocalRing B] in
theorem quotientTorsion_smul (E : Hull A) (g : A →+* B) (hg : Function.Surjective g)
    (a : A) (x : E.quotientTorsion g) :
    let _ := E.quotientTorsionModule g hg
    g a • x = a • x := by
  let := E.quotientTorsionModule g hg
  change ((g.quotientKerEquivOfSurjective hg).symm (g a)) • x = a • x
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply hg, Submodule.torsionBySet.mk_smul]

/-- An injective twisted map fills the whole source submodule annihilated by the kernel. -/
theorem range_twisted_eq_quotientTorsion (E : Hull A) (D : Hull B) (g : A →+* B)
    (hg : Function.Surjective g) (F : D.Carrier →+ E.Carrier) (hF : Function.Injective F)
    (hs : ∀ a x, F (g a • x) = a • F x) :
    Set.range F = (E.quotientTorsion g : Set E.Carrier) := by
  let U := E.quotientTorsion g
  let : Module B U := E.quotientTorsionModule g hg
  let : Algebra A B := g.toAlgebra
  let : IsScalarTower A B U := IsScalarTower.of_algebraMap_smul (E.quotientTorsion_smul g hg)
  have hm (x : D.Carrier) : F x ∈ U := by
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    change g a = 0 at ha
    rw [← hs, ha, zero_smul, map_zero]
  let j : D.Carrier →ₗ[B] U :=
    { toFun := fun x => ⟨F x, hm x⟩
      map_add' := fun x y => Subtype.ext (F.map_add x y)
      map_smul' := by
        intro b x
        obtain ⟨a, rfl⟩ := hg b
        rw [RingHom.id_apply, E.quotientTorsion_smul g hg]
        exact Subtype.ext (hs a x) }
  obtain ⟨p, hp⟩ := D.isHull.injective_module.out j
    (fun x y h => hF (congrArg Subtype.val h)) LinearMap.id
  let Z : Submodule A E.Carrier := ((LinearMap.ker p).restrictScalars A).map U.subtype
  have hZ : Z = ⊥ := by
    by_contra hn
    obtain ⟨z, ⟨hzE, hzZ⟩, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (E.isHull.essential_range Z hn)
    obtain ⟨x, rfl⟩ := E.range_residueEmbedding_le_twisted D g hg F hF hs hzE
    obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.mp hzZ
    have hwe : w = j x := Subtype.ext hwx
    have hpx : p (j x) = 0 := hwe ▸ hw
    have hx : x = 0 := (hp x).symm.trans hpx
    exact hz0 (hx ▸ F.map_zero)
  refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hm x) fun z hz => ?_
  let w : U := ⟨z, hz⟩
  have hw : w - j (p w) ∈ (LinearMap.ker p).restrictScalars A := by
    change p (w - j (p w)) = 0
    rw [map_sub, hp (p w), LinearMap.id_apply, sub_self]
  have hz0 : (w - j (p w) : U).val = 0 := by
    have he : U.subtype (w - j (p w)) ∈ Z := Submodule.mem_map.mpr ⟨_, hw, rfl⟩
    rwa [hZ, Submodule.mem_bot] at he
  exact ⟨p w, (sub_eq_zero.mp hz0).symm⟩

/-- A twisted embedding of hulls along a scalar map. -/
structure Twist (E : Hull A) (D : Hull B) (g : A →+* B) where
  toAddMonoidHom : D.Carrier →+ E.Carrier
  injective : Function.Injective toAddMonoidHom
  map_smul : ∀ a x, toAddMonoidHom (g a • x) = a • toAddMonoidHom x

namespace Twist

variable {E : Hull A} {D : Hull B} {H : Hull C} {g : A →+* B} {j : B →+* C}

instance : CoeFun (Twist E D g) (fun _ => D.Carrier → E.Carrier) :=
  ⟨fun h => h.toAddMonoidHom⟩

/-- Choose the embedding associated to a surjective scalar map. -/
noncomputable def choose (E : Hull A) (D : Hull B) (g : A →+* B)
    (hg : Function.Surjective g) : Twist E D g :=
  Classical.choice (by
    obtain ⟨F, hF, hs⟩ := E.exists_twisted_embedding D g hg
    exact ⟨⟨F, hF, hs⟩⟩)

theorem range_eq (h : Twist E D g) (hg : Function.Surjective g) :
    Set.range h = (E.quotientTorsion g : Set E.Carrier) :=
  E.range_twisted_eq_quotientTorsion D g hg h.toAddMonoidHom h.injective h.map_smul

/-- The twisted hull embedding viewed as an isomorphism onto the torsion submodule. -/
noncomputable def equivTorsion (h : Twist E D g) (hg : Function.Surjective g) :
    let _ := E.quotientTorsionModule g hg
    D.Carrier ≃ₗ[B] E.quotientTorsion g := by
  letI := E.quotientTorsionModule g hg
  have hm (x : D.Carrier) : h x ∈ E.quotientTorsion g := by
    change h x ∈ (E.quotientTorsion g : Set E.Carrier)
    rw [← h.range_eq hg]
    exact Set.mem_range_self x
  let h' : D.Carrier →ₗ[B] E.quotientTorsion g :=
    { toFun := fun x => ⟨h x, hm x⟩
      map_add' := fun x y => Subtype.ext (h.toAddMonoidHom.map_add x y)
      map_smul' := by
        intro b x
        obtain ⟨a, rfl⟩ := hg b
        rw [RingHom.id_apply, E.quotientTorsion_smul g hg]
        exact Subtype.ext (h.map_smul a x) }
  refine LinearEquiv.ofBijective h' ⟨fun x y hxy => h.injective (congrArg Subtype.val hxy), ?_⟩
  intro y
  have hy : (y : E.Carrier) ∈ Set.range h := by rw [h.range_eq hg]; exact y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

@[simp] theorem coe_equivTorsion_apply (h : Twist E D g) (hg : Function.Surjective g)
    (x : D.Carrier) : (h.equivTorsion hg x : E.Carrier) = h x := rfl

end Twist

section Restriction

variable {E : Hull A} {D : Hull B} {g : A →+* B}

omit [IsLocalRing B] in
theorem end_apply_mem_quotientTorsion (a : E.End) (x : E.quotientTorsion g) :
    a x ∈ E.quotientTorsion g := by
  rw [Submodule.mem_torsionBySet_iff]
  intro r
  rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.property r, map_zero]

/-- Restrict an endomorphism to the torsion submodule. -/
noncomputable def restrictTorsion (E : Hull A) (g : A →+* B) (hg : Function.Surjective g) :
    let _ := E.quotientTorsionModule g hg
    E.End →+* Module.End B (E.quotientTorsion g) := by
  letI := E.quotientTorsionModule g hg
  letI : Algebra A B := g.toAlgebra
  letI : IsScalarTower A B (E.quotientTorsion g) :=
    IsScalarTower.of_algebraMap_smul (E.quotientTorsion_smul g hg)
  let res (a : E.End) : Module.End B (E.quotientTorsion g) :=
    (a.restrict fun x hx => end_apply_mem_quotientTorsion a ⟨x, hx⟩).extendScalarsOfSurjective hg
  exact
    { toFun := res
      map_one' := LinearMap.ext fun _ => rfl
      map_zero' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl }

omit [IsLocalRing B] in
@[simp] theorem coe_restrictTorsion_apply (E : Hull A) (g : A →+* B) (hg : Function.Surjective g)
    (a : E.End) (x : E.quotientTorsion g) : (E.restrictTorsion g hg a x : E.Carrier) = a x := rfl

omit [IsLocalRing B] in
theorem restrictTorsion_surjective (E : Hull A) (g : A →+* B) (hg : Function.Surjective g) :
    Function.Surjective (E.restrictTorsion g hg) := by
  let : Module B (E.quotientTorsion g) := E.quotientTorsionModule g hg
  let : Algebra A B := g.toAlgebra
  let : IsScalarTower A B (E.quotientTorsion g) :=
    IsScalarTower.of_algebraMap_smul (E.quotientTorsion_smul g hg)
  intro a
  let U := E.quotientTorsion g
  obtain ⟨F, hF⟩ := E.isHull.injective_module.out U.subtype U.subtype_injective
    (U.subtype.comp (a.restrictScalars A))
  exact ⟨F, LinearMap.ext fun x => Subtype.ext (hF x)⟩

/-- The endomorphism-ring map induced by a chosen twisted embedding. -/
noncomputable def Twist.mapEnd (h : Twist E D g) (hg : Function.Surjective g) :
    E.End →+* D.End :=
  letI := E.quotientTorsionModule g hg
  (h.equivTorsion hg).symm.conjRingEquiv.toRingHom.comp (E.restrictTorsion g hg)

@[simp] theorem Twist.intertwine (h : Twist E D g) (hg : Function.Surjective g)
    (a : E.End) (x : D.Carrier) : h (h.mapEnd hg a x) = a (h x) := by
  let := E.quotientTorsionModule g hg
  rw [← h.coe_equivTorsion_apply hg, ← h.coe_equivTorsion_apply hg x]
  change (((h.equivTorsion hg) ((h.equivTorsion hg).symm
    (E.restrictTorsion g hg a (h.equivTorsion hg x)))) : E.Carrier) = _
  rw [LinearEquiv.apply_symm_apply, coe_restrictTorsion_apply]

theorem Twist.mapEnd_surjective (h : Twist E D g) (hg : Function.Surjective g) :
    Function.Surjective (h.mapEnd hg) :=
  let := E.quotientTorsionModule g hg
  (h.equivTorsion hg).symm.conjRingEquiv.surjective.comp (E.restrictTorsion_surjective g hg)

theorem Twist.mapEnd_algebraMap (h : Twist E D g) (hg : Function.Surjective g) (a : A) :
    h.mapEnd hg (algebraMap A E.End a) = algebraMap B D.End (g a) := by
  ext x
  apply h.injective
  rw [h.intertwine]
  exact (h.map_smul a x).symm

end Restriction

end Hull

end DartLean.T102199.ScalarHull

/-! ## Retractions between successive hull endomorphism rings

The simple essential residue submodule remains simple and essential under the action
of the commuting endomorphisms. The hull embeds into the injective hull over its endomorphism
ring. Restricting endomorphisms of the latter hull along the embedding gives a retraction of
the scalar inclusion.
-/

namespace DartLean.T102199.ScalarHull.Hull

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] (E : Hull A)
  [IsMulCommutative E.End] [IsLocalRing E.End]

local instance : CommRing E.End := IsMulCommutative.instCommRing

/-- The residue submodule regarded as a module over the commuting endomorphisms. -/
noncomputable def residueOverEnd : Submodule E.End E.Carrier where
  carrier := LinearMap.range E.residueEmbedding
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  smul_mem' := fun f _ hx =>
    end_apply_mem E.isHull (fun g h => mul_comm g h) f hx

omit [IsLocalRing E.End] in
@[simp] theorem restrictScalars_residueOverEnd :
    E.residueOverEnd.restrictScalars A = LinearMap.range E.residueEmbedding := rfl

omit [IsLocalRing E.End] in
theorem isAtom_residueOverEnd : IsAtom E.residueOverEnd := by
  have hs : IsSimpleModule A (ResidueField A) :=
    Module.length_eq_one_iff.mp TauCeti.length_residueField_eq_one
  have ha := IsSimpleModule.congr
    (LinearEquiv.ofInjective E.residueEmbedding E.isHull.injective_map).symm
  have hA : IsAtom (E.residueOverEnd.restrictScalars A) :=
    isSimpleModule_iff_isAtom.mp ha
  refine ⟨fun h => hA.ne_bot (by rw [h, Submodule.restrictScalars_bot]), fun M hM => ?_⟩
  have hlt : M.restrictScalars A < E.residueOverEnd.restrictScalars A :=
    (Submodule.restrictScalarsEmbedding A E.End E.Carrier).strictMono hM
  exact (Submodule.restrictScalars_eq_bot_iff A E.End E.Carrier).mp (hA.lt_iff.mp hlt)

/-- The hull embeds in the residue-field hull over its own endomorphism ring. -/
theorem exists_endLinearEmbedding (D : Hull E.End) :
    ∃ j : E.Carrier →ₗ[E.End] D.Carrier, Function.Injective j := by
  let S := E.residueOverEnd
  have hS : IsSimpleModule E.End S := isSimpleModule_iff_isAtom.mpr E.isAtom_residueOverEnd
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
  let τ := e.trans (TauCeti.quotientEquivResidueField hI)
  let f : S →ₗ[E.End] D.Carrier := D.residueEmbedding.comp τ.toLinearMap
  have hf : Function.Injective f := D.isHull.injective_map.comp τ.injective
  obtain ⟨j, hj⟩ := D.isHull.injective_module.out S.subtype S.subtype_injective f
  refine ⟨j, LinearMap.ker_eq_bot.mp ?_⟩
  by_contra hn
  have hK : (LinearMap.ker j).restrictScalars A ≠ ⊥ := fun h =>
    hn ((Submodule.restrictScalars_eq_bot_iff A E.End E.Carrier).mp h)
  obtain ⟨x, ⟨hxS, hxK⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (E.isHull.essential_range _ hK)
  let xS : S := ⟨x, hxS⟩
  have he : f xS = 0 := (hj xS).symm.trans hxK
  exact hx0 (congrArg Subtype.val (hf (he.trans (map_zero f).symm)))

section Retraction

variable {D : Hull E.End} [IsMulCommutative D.End]
  (j : E.Carrier →ₗ[E.End] D.Carrier) (hj : Function.Injective j)

/-- An endomorphism of the higher hull restricts to the embedded submodule. -/
noncomputable def retraction : D.End →+* E.End := by
  let U := LinearMap.range j
  let e := LinearEquiv.ofInjective j hj
  let res (f : D.End) : Module.End E.End U :=
    f.restrict fun _ hx => end_apply_mem D.isHull (fun a b => mul_comm a b) f hx
  let resHom : D.End →+* Module.End E.End U :=
    { toFun := res
      map_one' := LinearMap.ext fun _ => rfl
      map_zero' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl }
  let forget : Module.End E.End E.Carrier →+* E.End :=
    { toFun := LinearMap.restrictScalars A
      map_one' := LinearMap.ext fun _ => rfl
      map_zero' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl }
  exact forget.comp (e.symm.conjRingEquiv.toRingHom.comp resHom)

@[simp] theorem retraction_apply (f : D.End) (x : E.Carrier) :
    j (E.retraction j hj f x) = f (j x) := by
  let e := LinearEquiv.ofInjective j hj
  change (e (e.symm ⟨f (e x), _⟩) : D.Carrier) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem retraction_algebraMap (b : E.End) :
    E.retraction j hj (algebraMap E.End D.End b) = b := by
  ext x
  apply hj
  rw [retraction_apply]
  exact (j.map_smul b x).symm

omit [IsMulCommutative D.End] in
include hj in
/-- Every embedding over the endomorphism ring contains the new hull's residue submodule. -/
theorem range_residueEmbedding_le_endLinearEmbedding :
    LinearMap.range D.residueEmbedding ≤ LinearMap.range j := by
  let S := E.residueOverEnd
  let U := S.map j
  have hS : IsSimpleModule E.End S := isSimpleModule_iff_isAtom.mpr E.isAtom_residueOverEnd
  have hU : IsSimpleModule E.End U :=
    IsSimpleModule.congr (S.equivMapOfInjective j hj).symm
  have hUa := isSimpleModule_iff_isAtom.mp hU
  have hle : U ≤ LinearMap.range D.residueEmbedding := D.isHull.essential_range.to_tc.atom_le hUa
  have hD : IsSimpleModule E.End (ResidueField E.End) :=
    Module.length_eq_one_iff.mp TauCeti.length_residueField_eq_one
  have hDa : IsAtom (LinearMap.range D.residueEmbedding) :=
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
      (LinearEquiv.ofInjective D.residueEmbedding D.isHull.injective_map).symm)
  have he : U = LinearMap.range D.residueEmbedding :=
    (hDa.le_iff_eq hUa.ne_bot).mp hle
  rw [← he]
  rintro x ⟨z, _, rfl⟩
  exact LinearMap.mem_range_self j z

omit [IsMulCommutative D.End] in
include hj in
/-- A twisted self-embedding of the lower hull extends to a twisted self-embedding of the
higher hull along the same surjective scalar endomorphism. -/
theorem exists_twist_extending (r : E.End →+* E.End) (hr : Function.Surjective r)
    (l : E.Carrier →+ E.Carrier) (hl : Function.Injective l)
    (hs : ∀ a x, l (r a • x) = a • l x) :
    ∃ k : Twist D D r, ∀ x, k (j x) = j (l x) := by
  let g := j.toAddMonoidHom.comp l
  obtain ⟨k, hk, hkj⟩ := D.exists_extend_twisted r j hj g (fun a x => by
    change j (l (r a • x)) = a • j (l x)
    rw [hs, map_smul])
  have hik : Function.Injective (k ∘ D.residueEmbedding) := by
    intro x y he
    obtain ⟨u, hu⟩ := E.range_residueEmbedding_le_endLinearEmbedding j hj
      (LinearMap.mem_range_self D.residueEmbedding x)
    obtain ⟨v, hv⟩ := E.range_residueEmbedding_le_endLinearEmbedding j hj
      (LinearMap.mem_range_self D.residueEmbedding y)
    apply D.isHull.injective_map
    change k (D.residueEmbedding x) = k (D.residueEmbedding y) at he
    rw [← hu, ← hv, hkj u, hkj v] at he
    rw [← hu, ← hv, hl (hj he)]
  exact ⟨⟨k, D.injective_of_twisted_residue r hr k hk hik, hk⟩, hkj⟩

/-- The twist on the higher hull commutes with the retraction when it extends the lower
twist. -/
theorem retraction_mapEnd_comm (r : E.End →+* E.End) (hr : Function.Surjective r)
    (l : E.Carrier →+ E.Carrier)
    (hs : ∀ a x, l (r a • x) = a • l x)
    (k : Twist D D r) (hk : ∀ x, k (j x) = j (l x)) (a : D.End) :
    E.retraction j hj (k.mapEnd hr a) = r (E.retraction j hj a) := by
  ext x
  apply hj
  apply k.injective
  rw [E.retraction_apply, k.intertwine, hk x, ← E.retraction_apply j hj]
  rw [hk]
  congr 1
  exact (hs (E.retraction j hj a) x).symm

end Retraction

end DartLean.T102199.ScalarHull.Hull

/-! ## Compatibility of the scalar shift with both retractions

The composite scalar quotient embeds the third hull into the first. Its restriction
to the embedded first hull extends to a twist of the second, and that twist extends
to the third. The induced ring maps commute with the corresponding restrictions.
-/

namespace DartLean.T102199.ScalarHull.Hull

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] (E : Hull A)
  [IsMulCommutative E.End] [IsLocalRing E.End]

local instance : CommRing E.End := IsMulCommutative.instCommRing

variable (D : Hull E.End) [IsMulCommutative D.End] [IsLocalRing D.End]

local instance : CommRing D.End := IsMulCommutative.instCommRing

/-- The first shift, acting on the endomorphisms of the second hull. -/
structure FirstShift (p : D.End →+* E.End) where
  q : E.End →+* D.End
  q_surjective : Function.Surjective q
  T : D.End →+* D.End
  T_surjective : Function.Surjective T
  embed : D.Carrier →+ D.Carrier
  embed_injective : Function.Injective embed
  intertwine : ∀ a z, embed (T a z) = a (embed z)
  retraction : ∀ d, p (T d) = p (q (p d))
  natural : ∀ b, T (algebraMap E.End D.End b) = algebraMap E.End D.End (p (q b))

omit [IsLocalRing D.End] in
/-- The first shift is obtained by restricting the quotient twist to the first hull
and extending it on the second hull. -/
theorem exists_firstShift
    (j : E.Carrier →ₗ[E.End] D.Carrier) (hj : Function.Injective j)
    (β : A →+* E.End) (hβ : Function.Surjective β) :
    Nonempty (FirstShift E D (E.retraction j hj)) := by
  let p := E.retraction j hj
  let k := Twist.choose E D β hβ
  let q := k.mapEnd hβ
  have hq : Function.Surjective q := k.mapEnd_surjective hβ
  have hp : Function.Surjective p := fun b =>
    ⟨algebraMap E.End D.End b, E.retraction_algebraMap j hj b⟩
  let r := p.comp q
  have hr : Function.Surjective r := hp.comp hq
  let l := k.toAddMonoidHom.comp j.toAddMonoidHom
  have hl : Function.Injective l := k.injective.comp hj
  have hls (b : E.End) (x : E.Carrier) : l (r b • x) = b • l x := by
    change k (j (p (q b) x)) = b (k (j x))
    rw [E.retraction_apply j hj, k.intertwine]
  obtain ⟨τ, hτ⟩ := E.exists_twist_extending j hj r hr l hl hls
  exact ⟨
    { q := q
      q_surjective := hq
      T := τ.mapEnd hr
      T_surjective := τ.mapEnd_surjective hr
      embed := τ.toAddMonoidHom
      embed_injective := τ.injective
      intertwine := τ.intertwine hr
      retraction := E.retraction_mapEnd_comm j hj r hr l hls τ hτ
      natural := τ.mapEnd_algebraMap hr }⟩

variable (H : Hull D.End) [IsMulCommutative H.End]

/-- The compatible shifts on the second and third endomorphism rings. -/
structure CompatibleShift (p : D.End →+* E.End) (p' : H.End →+* D.End) where
  q : E.End →+* H.End
  q_surjective : Function.Surjective q
  R : D.End →+* D.End
  R_surjective : Function.Surjective R
  T : H.End →+* H.End
  T_surjective : Function.Surjective T
  embed : H.Carrier →+ H.Carrier
  embed_injective : Function.Injective embed
  intertwine : ∀ a z, embed (T a z) = a (embed z)
  first_retraction : ∀ d, p (R d) = p (p' (q (p d)))
  second_retraction : ∀ a, p' (T a) = R (p' a)
  first_natural : ∀ b, R (algebraMap E.End D.End b) =
    algebraMap E.End D.End (p (p' (q b)))
  second_natural : ∀ d, T (algebraMap D.End H.End d) = algebraMap D.End H.End (R d)

/-- Surjectivity of the composite scalar quotient gives the compatible shifts on the tower. -/
theorem exists_compatibleShift
    (j : E.Carrier →ₗ[E.End] D.Carrier) (hj : Function.Injective j)
    (j' : D.Carrier →ₗ[D.End] H.Carrier) (hj' : Function.Injective j')
    (g : A →+* D.End) (hg : Function.Surjective g) :
    Nonempty (CompatibleShift E D H (E.retraction j hj) (D.retraction j' hj')) := by
  let p := E.retraction j hj
  let p' := D.retraction j' hj'
  let k := Twist.choose E H g hg
  let q := k.mapEnd hg
  have hq : Function.Surjective q := k.mapEnd_surjective hg
  have hp : Function.Surjective p := fun b =>
    ⟨algebraMap E.End D.End b, E.retraction_algebraMap j hj b⟩
  have hp' : Function.Surjective p' := fun d =>
    ⟨algebraMap D.End H.End d, D.retraction_algebraMap j' hj' d⟩
  let r := p.comp (p'.comp q)
  have hr : Function.Surjective r := hp.comp (hp'.comp hq)
  let l := k.toAddMonoidHom.comp (j'.toAddMonoidHom.comp j.toAddMonoidHom)
  have hl : Function.Injective l := k.injective.comp (hj'.comp hj)
  have hls (b : E.End) (x : E.Carrier) : l (r b • x) = b • l x := by
    change k (j' (j (p (p' (q b)) x))) = b (k (j' (j x)))
    rw [E.retraction_apply j hj, D.retraction_apply j' hj', k.intertwine]
  obtain ⟨τ, hτ⟩ := E.exists_twist_extending j hj r hr l hl hls
  let R := τ.mapEnd hr
  have hR : Function.Surjective R := τ.mapEnd_surjective hr
  obtain ⟨σ, hσ⟩ := D.exists_twist_extending j' hj' R hR τ.toAddMonoidHom
    τ.injective (τ.intertwine hr)
  let T := σ.mapEnd hR
  exact ⟨
    { q := q
      q_surjective := hq
      R := R
      R_surjective := hR
      T := T
      T_surjective := σ.mapEnd_surjective hR
      embed := σ.toAddMonoidHom
      embed_injective := σ.injective
      intertwine := σ.intertwine hR
      first_retraction := E.retraction_mapEnd_comm j hj r hr l hls τ hτ
      second_retraction := D.retraction_mapEnd_comm j' hj' R hR τ.toAddMonoidHom
        (τ.intertwine hr) σ hσ
      first_natural := τ.mapEnd_algebraMap hr
      second_natural := σ.mapEnd_algebraMap hR }⟩

end DartLean.T102199.ScalarHull.Hull

/-! ## Mixed products in a commutative local ring with commuting hull endomorphisms

A diagonal pairing of products into the residue field would give an infinite independent
family in a semisimple section of a cyclic hull module.
-/

namespace DartLean.T102199.ScalarHull

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}

local notation "𝔪" => maximalIdeal A
local notation "K" => A ⧸ 𝔪

/-- A residue-vector-space quotient of a submodule of a hull-reflexive module has finite
dimension. -/
theorem finite_residue_section_of_reflexive {M : Type u} [AddCommGroup M] [Module A M]
    (hι : IsInjectiveHull ι)
    (hM : Function.Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E))
    (P : Submodule A M) (Q : Submodule A P)
    (hQ : Module.IsTorsionBySet A (P ⧸ Q) (𝔪 : Set A)) :
    let _ := hQ.module
    Module.Finite K (P ⧸ Q) := by
  let : Module K (P ⧸ Q) := hQ.module
  let : IsScalarTower A K (P ⧸ Q) := hQ.isScalarTower
  exact finite_of_surjective_applyₗ hι
    (bijective_applyₗ_quotient Q hι (bijective_applyₗ_submodule P hι hM).surjective).surjective

/-- If a map on a submodule of a reflexive module has residue-vector-space values, its range
has finite dimension. -/
private theorem finite_range_residue_map {M N : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module (A ⧸ maximalIdeal A) N] [IsScalarTower A (A ⧸ maximalIdeal A) N]
    (hι : IsInjectiveHull ι)
    (hM : Function.Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E))
    (P : Submodule A M) (f : P →ₗ[A] N) :
    let htor : Module.IsTorsionBySet A (LinearMap.range f) (𝔪 : Set A) :=
      fun z a => Subtype.ext ((show Module.IsTorsionBySet A N (𝔪 : Set A) from
        Ideal.isTorsionBySet_of_isScalarTower 𝔪 N) (x := (z : N)) (a := a))
    let _ := htor.module
    Module.Finite K (LinearMap.range f) := by
  let htor : Module.IsTorsionBySet A (LinearMap.range f) (𝔪 : Set A) :=
    fun z a => Subtype.ext ((show Module.IsTorsionBySet A N (𝔪 : Set A) from
        Ideal.isTorsionBySet_of_isScalarTower 𝔪 N) (x := (z : N)) (a := a))
  let : Module K (LinearMap.range f) := htor.module
  let : IsScalarTower A K (LinearMap.range f) := htor.isScalarTower
  have : Module.Injective A E := hι.injective_module
  exact finite_of_surjective_applyₗ hι
    (f.rangeRestrict.surjective_applyₗ_of_surjective f.surjective_rangeRestrict
      (bijective_applyₗ_submodule P hι hM).surjective)

/-- An infinite diagonal pairing cannot be obtained by evaluating products on a hull vector. -/
theorem not_exists_diagonal_products (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End A E, f * g = g * f)
    (x y : ℕ → A) :
    ¬ ∃ e : E, ∀ i j, (x i * y j) • e = ι (if i = j then 1 else 0) := by
  classical
  rintro ⟨e, he⟩
  let C := A ∙ e
  let z (i : ℕ) : C := ⟨x i • e, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)⟩
  let P := Submodule.span A (Set.range z)
  let p (i : ℕ) : P := ⟨z i, Submodule.subset_span (Set.mem_range_self i)⟩
  let v (j : ℕ) : C →ₗ[A] E := y j • C.subtype
  let U := Submodule.torsionBySet A E (𝔪 : Set A)
  have hv (j : ℕ) (u : P) : v j u ∈ U := by
    refine (Submodule.span_le.mpr ?_ : P ≤ U.comap (v j)) u.property
    rintro _ ⟨i, rfl⟩
    change y j • (x i • e) ∈ U
    rw [← mul_smul, mul_comm, he i j]
    have h := (residueEquivTorsion hι (if i = j then (1 : K) else 0)).property
    rw [coe_residueEquivTorsion_apply] at h
    exact h
  let coord (j : ℕ) : P →ₗ[A] K :=
    ((residueEquivTorsion hι).symm.restrictScalars A).toLinearMap.comp
      (((v j).comp P.subtype).codRestrict U (hv j))
  let f : P →ₗ[A] (ℕ → K) := LinearMap.pi coord
  have hf (i : ℕ) : f (p i) = Pi.single i 1 := by
    funext j
    change (residueEquivTorsion hι).symm _ = Pi.single (M := fun _ : ℕ => K) i (1 : K) j
    apply (residueEquivTorsion hι).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [coe_residueEquivTorsion_apply]
    change y j • (x i • e) = _
    rw [← mul_smul, mul_comm, he i j]
    congr 1
    by_cases hij : i = j
    · subst j
      (simp; rfl)
    · (simp [hij, Ne.symm hij]; rfl)
  have hC := (bijective_applyₗ_of_fg hι hcomm (Submodule.fg_span_singleton e)).surjective
  let htor : Module.IsTorsionBySet A (LinearMap.range f) (𝔪 : Set A) :=
    fun z a => Subtype.ext ((show Module.IsTorsionBySet A (ℕ → K) (𝔪 : Set A) from
      Ideal.isTorsionBySet_of_isScalarTower 𝔪 (ℕ → K)) (x := (z : ℕ → K)) (a := a))
  let : Module K (LinearMap.range f) := htor.module
  let : IsScalarTower A K (LinearMap.range f) := htor.isScalarTower
  have : Module.Finite K (LinearMap.range f) := finite_range_residue_map hι hC P f
  let iₗ : (LinearMap.range f) →ₗ[K] (ℕ → K) :=
    (LinearMap.range f).subtype.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hli : LinearIndependent K (fun i => f.rangeRestrict (p i)) := by
    apply LinearIndependent.of_comp iₗ
    change LinearIndependent K (fun i => f (p i))
    simpa only [hf] using Pi.linearIndependent_single_one ℕ K
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- Every finite relation among the products would have to respect the diagonal prescription.
That prescription would extend from the product ideal into the injective hull. -/
theorem not_diagonal_prescription (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End A E, f * g = g * f)
    (x y : ℕ → A) :
    ¬ LinearMap.ker (Finsupp.linearCombination A (fun ij : ℕ × ℕ => x ij.1 * y ij.2)) ≤
      LinearMap.ker (Finsupp.linearCombination A
        (fun ij : ℕ × ℕ => if ij.1 = ij.2 then (1 : ResidueField A) else 0)) := by
  intro h
  let μ := Finsupp.linearCombination A (fun ij : ℕ × ℕ => x ij.1 * y ij.2)
  let δ := Finsupp.linearCombination A
    (fun ij : ℕ × ℕ => if ij.1 = ij.2 then (1 : ResidueField A) else 0)
  let J := LinearMap.ker μ
  let φ : (ℕ × ℕ →₀ A) ⧸ J →ₗ[A] A := J.liftQ μ le_rfl
  let ψ : (ℕ × ℕ →₀ A) ⧸ J →ₗ[A] E :=
    ι.comp (J.liftQ δ h)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨f, hf⟩ := hι.injective_module.out φ hφ ψ
  apply not_exists_diagonal_products hι hcomm x y
  refine ⟨f 1, fun i j => ?_⟩
  have he := hf (J.mkQ (Finsupp.single (i, j) 1))
  simp only [φ, ψ, μ, δ, Submodule.liftQ_apply, Submodule.mkQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul] at he
  have hf1 : f (x i * y j) = (x i * y j) • f 1 := by
    rw [← f.map_smul, smul_eq_mul, mul_one]
  exact hf1.symm.trans he

end DartLean.T102199.ScalarHull

/-! ## Local vanishing in the scalar tower

If a product in the retraction kernel survived every iterate, recursively lifting both
factors would prescribe a diagonal pairing on an infinite product family.
-/

namespace DartLean.T102199.ScalarHull

open IsLocalRing

universe u

variable {B G : Type u} [CommRing B] [IsLocalRing B] [CommRing G]
  {E : Type u} [AddCommGroup E] [Module B E] {ι : ResidueField B →ₗ[B] E}

/-- The iterate of a ring endomorphism, bundled as a ring homomorphism. -/
def homIterate {S : Type u} [Semiring S] (r : S →+* S) : ℕ → S →+* S
  | 0 => RingHom.id S
  | n + 1 => (homIterate r n).comp r

theorem homIterate_apply {S : Type u} [Semiring S] (r : S →+* S) (n : ℕ) (b : S) :
    homIterate r n b = r^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (r b)

theorem homIterate_surjective {S : Type u} [Semiring S] {r : S →+* S}
    (hr : Function.Surjective r) (n : ℕ) : Function.Surjective (homIterate r n) := by
  intro x
  obtain ⟨y, hy⟩ := hr.iterate n x
  exact ⟨y, (homIterate_apply r n y).trans hy⟩

omit [IsLocalRing B] in
private theorem iterate_eq_zero_of_lt (r : B →+* B) (a : ℕ → B) (ha0 : r (a 0) = 0)
    (ha : ∀ k, r (a (k + 1)) = a k) {n k : ℕ} (h : k < n) :
    homIterate r n (a k) = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rw [homIterate, RingHom.comp_apply, ha0, map_zero]
    | succ k => rw [homIterate, RingHom.comp_apply, ha, ih (Nat.lt_of_succ_lt_succ h)]

omit [IsLocalRing B] in
private theorem iterate_apply_add (r : B →+* B) (a : ℕ → B)
    (ha : ∀ k, r (a (k + 1)) = a k) (n k : ℕ) :
    homIterate r n (a (k + n)) = a k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [homIterate, RingHom.comp_apply, show k + (n + 1) = k + n + 1 by omega, ha, ih]

/-- Every pair in the kernel of the retraction is killed in product by some iterate of the
compatible shift, provided the first ring has a hull with commuting endomorphisms. -/
theorem exists_iterate_mul_eq_zero (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End B E, f * g = g * f)
    (f : G →+* B) (q : B →+* G) (s : B →+* G)
    (T : G →+* G) (hq : Function.Surjective q)
    (hfs : Function.LeftInverse f s)
    (hs : Function.Semiconj s (f.comp q) T)
    {x y : G} (hx : f x = 0) (hy : f y = 0) : ∃ n : ℕ, T^[n] (x * y) = 0 := by
  classical
  by_contra! h
  let r := f.comp q
  let lift (a : G) : B := (hq a).choose
  have hlift (a : G) : q (lift a) = a := (hq a).choose_spec
  let a (z : G) : ℕ → B := fun n => (lift ∘ s)^[n] (lift z)
  have ha0 (z : G) : q (a z 0) = z := hlift z
  have hasucc (z : G) (k : ℕ) : q (a z (k + 1)) = s (a z k) := by
    change q ((lift ∘ s)^[k + 1] (lift z)) = s (a z k)
    rw [Function.iterate_succ_apply']
    exact hlift _
  have har0 {z : G} (hz : f z = 0) : r (a z 0) = 0 := by
    change f (q (a z 0)) = 0
    rw [ha0, hz]
  have har (z : G) (k : ℕ) : r (a z (k + 1)) = a z k := by
    change f (q (a z (k + 1))) = a z k
    rw [hasucc, hfs]
  -- A finite relation determines which terms can survive the selected shift.
  refine not_diagonal_prescription hι hcomm (a x) (a y) fun t ht => ?_
  rw [LinearMap.mem_ker, Finsupp.linearCombination_apply] at ht ⊢
  let N := t.support.sup (fun ij => max ij.1 ij.2) + 1
  have hdiag (k : ℕ) : t (k, k) ∈ maximalIdeal B := by
    let F : B →+* G := (homIterate T N).comp (q.comp (homIterate r k))
    have eval_diag (z : G) : F (a z k) = homIterate T N z := by
      change homIterate T N (q (homIterate r k (a z k))) = _
      have he := iterate_apply_add r (a z) (har z) k 0
      rw [zero_add] at he
      rw [he, ha0]
    have eval_off {z : G} (hz : f z = 0) {j : ℕ} (hjk : j ≠ k) (hj : j < N) : F (a z j) = 0 := by
      change homIterate T N (q (homIterate r k (a z j))) = 0
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [iterate_eq_zero_of_lt r (a z) (har0 hz) (har z) hlt, map_zero, map_zero]
      · let l := j - k - 1
        have hkl : j = (l + 1) + k := by dsimp [l]; omega
        have hl : l < N := by dsimp [l]; omega
        rw [hkl, iterate_apply_add r (a z) (har z), hasucc, homIterate_apply]
        rw [← hs.iterate_right N (a z l), ← homIterate_apply,
          iterate_eq_zero_of_lt r (a z) (har0 hz) (har z) hl, map_zero]
    have hsum : F (t (k, k)) * homIterate T N (x * y) = 0 := by
      have hh := congrArg F ht
      simp only [Finsupp.sum, smul_eq_mul, map_sum, map_mul, map_zero] at hh
      rw [Finset.sum_eq_single (k, k)] at hh
      · rw [eval_diag x, eval_diag y, ← map_mul] at hh
        exact hh
      · rintro ⟨i, j⟩ hij hne
        have hN : max i j < N := Nat.lt_succ_of_le
          (Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2) hij)
        by_cases hi : i = k
        · have hj : j ≠ k := fun hj => hne (Prod.ext hi hj)
          simp only [eval_off hy hj ((le_max_right i j).trans_lt hN), mul_zero]
        · rw [eval_off hx hi ((le_max_left i j).trans_lt hN), zero_mul, mul_zero]
      · intro hh
        rw [Finsupp.notMem_support_iff.mp hh, map_zero, zero_mul]
    rw [mem_maximalIdeal]
    intro hu
    exact h N (by simpa only [homIterate_apply] using (hu.map F).mul_right_eq_zero.mp hsum)
  refine Finset.sum_eq_zero fun ij _ => ?_
  rcases ij with ⟨i, j⟩
  change t (i, j) • (if i = j then (1 : ResidueField B) else 0) = 0
  by_cases hij : i = j
  · subst j
    have hzero : residue B (t (i, i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hdiag i)
    rw [ite_eq_left rfl, Algebra.smul_def, ResidueField.algebraMap_eq,
      hzero, zero_mul]
  · rw [ite_eq_right hij, smul_zero]

end DartLean.T102199.ScalarHull

/-! ## Finite tests for the shift on the scalar retraction kernel

Injectivity glues increasing compatible finite prescriptions on the hull. A nonzero
iterated product is witnessed by finitely many evaluations of its factors. Together
these give one finite set whose annihilator in the retraction kernel has square zero
after a suitable iterate.
-/

namespace DartLean.T102199.ScalarHull

open Function

universe u

variable {D : Type u} [CommRing D] {E : Type u} [AddCommGroup E] [Module D E]

/-- Compatible prescriptions on an increasing sequence of finite test sets extend together
with the zero prescription on a fixed set. -/
theorem exists_agree_on_increasing_finite_sets (hi : Module.Injective D E) (W : Set E)
    (F : ℕ → Finset E) (hF : Monotone F) (a : ℕ → Module.End D E)
    (haW : ∀ n z, z ∈ W → a n z = 0)
    (hstep : ∀ n z, z ∈ F n → a (n + 1) z = a n z) :
    ∃ b : Module.End D E, (∀ z ∈ W, b z = 0) ∧ ∀ n, ∀ z ∈ F n, b z = a n z := by
  let K (n : ℕ) := Submodule.span D ((F n : Set E) ∪ W)
  have hK : Monotone K := fun n m hnm => Submodule.span_mono
    (Set.union_subset_union_left W (hF hnm))
  have hs (n : ℕ) (z : E) (hz : z ∈ K n) : a (n + 1) z = a n z := by
    have hker : K n ≤ LinearMap.ker (a (n + 1) - a n) :=
      Submodule.span_le.mpr (by
        intro x hx
        change x ∈ LinearMap.ker (a (n + 1) - a n)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        exact hx.elim (hstep n x) (fun hw => (haW (n + 1) x hw).trans (haW n x hw).symm))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hz))
  have hcompat₀ (n m : ℕ) (hnm : n ≤ m) (z : E) (hz : z ∈ K n) : a m z = a n z := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hs m z (hK hm hz)).trans ih
  let ψ (n : ℕ) := (a n).comp (K n).subtype
  have hcompat (n m : ℕ) (hnm : K n ≤ K m) :
      ψ n = (ψ m).comp (Submodule.inclusion hnm) := by
    ext z
    change a n z = a m z
    rcases le_total n m with h | h
    · exact (hcompat₀ n m h z z.property).symm
    · exact hcompat₀ m n h z (hnm z.property)
  let L := ⨆ n, K n
  let ψL : L →ₗ[D] E := Submodule.iSupLift K hK.directed_le ψ hcompat L le_rfl
  obtain ⟨b, hb⟩ := hi.out L.subtype L.subtype_injective ψL
  have hb' (n : ℕ) (z : E) (hz : z ∈ K n) : b z = a n z := by
    let x : L := ⟨z, le_iSup K n hz⟩
    exact (hb x).trans (Submodule.iSupLift_of_mem x hz)
  exact ⟨b, fun z hz => (hb' 0 z (Submodule.subset_span (Or.inr hz))).trans
    (haW 0 z hz), fun n z hz => hb' n z (Submodule.subset_span (Or.inl hz))⟩

private structure Prescription (W : Set E) where
  tests : Finset E
  a : Module.End D E
  b : Module.End D E
  ha : ∀ z ∈ W, a z = 0
  hb : ∀ z ∈ W, b z = 0

/-- If every pair vanishing on a fixed set has eventually-zero shifted product, finitely many
additional evaluations suffice for a uniform iterate. -/
theorem exists_finite_tests_of_iterate_mul_eq_zero (hi : Module.Injective D E)
    (W : Set E) (T : Module.End D E →+* Module.End D E) (h : E → E)
    (hh : Function.Injective h)
    (hT : ∀ a z, h (T a z) = a (h z))
    (hvan : ∀ a b : Module.End D E, (∀ z ∈ W, a z = 0) → (∀ z ∈ W, b z = 0) →
      ∃ n : ℕ, T^[n] (a * b) = 0) :
    ∃ (F : Finset E) (n : ℕ), ∀ a b : Module.End D E,
      (∀ z ∈ W, a z = 0) → (∀ z ∈ W, b z = 0) →
      (∀ z ∈ F, a z = 0) → (∀ z ∈ F, b z = 0) → T^[n] (a * b) = 0 := by
  classical
  by_contra! hfail
  have hTi (n : ℕ) (a : Module.End D E) (z : E) : h^[n] (T^[n] a z) = a (h^[n] z) := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply h, Function.iterate_succ_apply' T, hT, ih,
        ← Function.iterate_succ_apply h]
  have hstep (n : ℕ) (P : Prescription (D := D) W) :
      ∃ Q : Prescription (D := D) W, P.tests ⊆ Q.tests ∧
        (∀ z ∈ P.tests, Q.a z = P.a z ∧ Q.b z = P.b z) ∧
        ∀ a b : Module.End D E, (∀ z ∈ Q.tests, a z = Q.a z ∧ b z = Q.b z) →
          T^[n] (a * b) ≠ 0 := by
    obtain ⟨u, v, huW, hvW, huF, hvF, huv⟩ := hfail P.tests n
    have hex : ∃ a b : Module.End D E, (∀ z ∈ W, a z = 0) ∧ (∀ z ∈ W, b z = 0) ∧
        (∀ z ∈ P.tests, a z = P.a z ∧ b z = P.b z) ∧ T^[n] (a * b) ≠ 0 := by
      by_contra! hn
      let S := homIterate T n
      have hh₀ : S (P.a * P.b) = 0 := by
        simpa only [S, homIterate_apply] using hn P.a P.b P.ha P.hb (fun _ _ => ⟨rfl, rfl⟩)
      have hh₁ : S ((P.a + u) * P.b) = 0 := by
        simpa only [S, homIterate_apply] using hn (P.a + u) P.b
          (fun z hz => by rw [LinearMap.add_apply, P.ha z hz, huW z hz, add_zero]) P.hb
          (fun z hz => ⟨by rw [LinearMap.add_apply, huF z hz, add_zero], rfl⟩)
      have hh₂ : S (P.a * (P.b + v)) = 0 := by
        simpa only [S, homIterate_apply] using hn P.a (P.b + v) P.ha
          (fun z hz => by rw [LinearMap.add_apply, P.hb z hz, hvW z hz, add_zero])
          (fun z hz => ⟨rfl, by rw [LinearMap.add_apply, hvF z hz, add_zero]⟩)
      have hh₃ : S ((P.a + u) * (P.b + v)) = 0 := by
        simpa only [S, homIterate_apply] using hn (P.a + u) (P.b + v)
          (fun z hz => by rw [LinearMap.add_apply, P.ha z hz, huW z hz, add_zero])
          (fun z hz => by rw [LinearMap.add_apply, P.hb z hz, hvW z hz, add_zero])
          (fun z hz => ⟨by rw [LinearMap.add_apply, huF z hz, add_zero],
            by rw [LinearMap.add_apply, hvF z hz, add_zero]⟩)
      apply huv
      rw [← homIterate_apply]
      change S (u * v) = 0
      have he : u * v = (P.a + u) * (P.b + v) -
          (P.a + u) * P.b - P.a * (P.b + v) + P.a * P.b := by noncomm_ring
      rw [he, map_add, map_sub, map_sub, hh₃, hh₁, hh₂, hh₀, sub_zero, sub_zero, add_zero]
    obtain ⟨a, b, haW, hbW, hF, hab⟩ := hex
    obtain ⟨z, hz⟩ : ∃ z, T^[n] (a * b) z ≠ 0 := by
      by_contra! hob
      exact hab (LinearMap.ext hob)
    let w := h^[n] z
    let Q : Prescription (D := D) W := ⟨insert w (insert (b w) P.tests), a, b, haW, hbW⟩
    refine ⟨Q, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _), hF, ?_⟩
    intro a' b' hh'
    have hb' : b' w = b w := (hh' w (Finset.mem_insert_self _ _)).2
    have ha' : a' (b w) = a (b w) := (hh' (b w) (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _))).1
    have he : T^[n] (a' * b') z = T^[n] (a * b) z := by
      apply hh.iterate n
      rw [hTi, hTi]
      change a' (b' w) = a (b w)
      rw [hb', ha']
    exact fun hz' => hz (he ▸ (LinearMap.congr_fun hz' z))
  let P (n : ℕ) : Prescription (D := D) W :=
    Nat.rec ⟨∅, 0, 0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun n P => (hstep n P).choose) n
  have hP (n : ℕ) :
      (P n).tests ⊆ (P (n + 1)).tests ∧
        (∀ z ∈ (P n).tests, (P (n + 1)).a z = (P n).a z ∧ (P (n + 1)).b z = (P n).b z) ∧
        ∀ a b : Module.End D E,
          (∀ z ∈ (P (n + 1)).tests, a z = (P (n + 1)).a z ∧ b z = (P (n + 1)).b z) →
          T^[n] (a * b) ≠ 0 := (hstep n (P n)).choose_spec
  have hF : Monotone (fun n => (P n).tests) := monotone_nat_of_le_succ (fun n => (hP n).1)
  obtain ⟨a, haW, ha⟩ := exists_agree_on_increasing_finite_sets hi W _ hF _
    (fun n => (P n).ha) (fun n z hz => ((hP n).2.1 z hz).1)
  obtain ⟨b, hbW, hb⟩ := exists_agree_on_increasing_finite_sets hi W _ hF _
    (fun n => (P n).hb) (fun n z hz => ((hP n).2.1 z hz).2)
  obtain ⟨n, hn⟩ := hvan a b haW hbW
  exact (hP n).2.2 a b (fun z hz => ⟨ha (n + 1) z hz, hb (n + 1) z hz⟩) hn

end DartLean.T102199.ScalarHull

/-! ## Ideals coming from finite hull tests

The images of the finite test ideals give multiplication identities in the
retraction kernels. Using the first and second twists separately lets each finite
test live in the hull on which its ambient endomorphisms act.
-/

namespace DartLean.T102199.ScalarHull

open Function

universe u

variable {X Y S : Type u} [CommRing X] [Ring Y] [Ring S]
  {E : Type u} [AddCommGroup E] [Module X E]

/-- Endomorphisms fixing a finite list to zero form a left ideal. -/
def endAnn (F : Finset E) : Ideal (Module.End X E) where
  carrier := {a | ∀ z ∈ F, a z = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    rintro a b (ha : ∀ z ∈ F, a z = 0) (hb : ∀ z ∈ F, b z = 0) z hz
    rw [LinearMap.add_apply, ha z hz, hb z hz, add_zero]
  smul_mem' := by
    rintro a b (hb : ∀ z ∈ F, b z = 0) z hz
    change a (b z) = 0
    rw [hb z hz, map_zero]

theorem mem_endAnn (F : Finset E) (a : Module.End X E) :
    a ∈ endAnn F ↔ ∀ z ∈ F, a z = 0 := Iff.rfl

/-- A surjective shift commuting with a retraction and its section is surjective on the
retraction kernel. -/
theorem exists_preimage_in_ker (p : S →+* Y) (s : Y →+* S) (T : S →+* S) (r : Y →+* Y)
    (hT : Surjective T) (hps : LeftInverse p s) (hp : Semiconj p T r) (hs : Semiconj s r T)
    (n : ℕ) {x : S} (hx : p x = 0) :
    ∃ z, p z = 0 ∧ homIterate T n z = x := by
  obtain ⟨z, hz⟩ := homIterate_surjective hT n x
  have hpz : homIterate r n (p z) = 0 := by
    simpa only [homIterate_apply] using (hp.iterate_right n z).symm.trans
      ((homIterate_apply T n z) ▸ congrArg p hz |>.trans hx)
  refine ⟨z - s (p z), by rw [map_sub, hps, sub_self], ?_⟩
  have hsz : homIterate T n (s (p z)) = 0 := by
    rw [homIterate_apply, ← hs.iterate_right n, ← homIterate_apply, hpz, map_zero]
  rw [map_sub, hz, hsz, sub_zero]

/-- Transfer a finite vanishing test through the shift to an ideal of the coefficient ring. -/
theorem exists_mapped_test_ideal
    (hi : Module.Injective X E) (W : Set E)
    (p : Module.End X E →+* Y) (s : Y →+* Module.End X E)
    (T : Module.End X E →+* Module.End X E) (r : Y →+* Y)
    (i : S →+* Module.End X E) (R : S →+* S)
    (hT : Surjective T) (hR : Surjective R)
    (hps : LeftInverse p s) (hp : Semiconj p T r) (hs : Semiconj s r T)
    (hRi : Semiconj i R T)
    (hW : ∀ a : Module.End X E, p a = 0 ↔ ∀ z ∈ W, a z = 0)
    (hcomm : ∀ a b : Module.End X E, a * b = b * a)
    (h : E → E) (hh : Injective h) (hTi : ∀ a z, h (T a z) = a (h z))
    (hvan : ∀ a b : Module.End X E, p a = 0 → p b = 0 → ∃ n : ℕ, T^[n] (a * b) = 0) :
    ∃ (F : Finset E) (n : ℕ),
      let U := ((endAnn F).comap i).map (homIterate R n)
      ∀ a ∈ U, ∀ b ∈ U, ∀ x y : Module.End X E,
        p x = 0 → p y = 0 → i a * i b * x * y = 0 := by
  obtain ⟨F, n, hF⟩ := exists_finite_tests_of_iterate_mul_eq_zero hi W T h hh hTi
    (fun a b ha hb => hvan a b ((hW a).mpr ha) ((hW b).mpr hb))
  refine ⟨F, n, ?_⟩
  dsimp only
  intro a ha b hb x y hx hy
  obtain ⟨a₀, ha₀, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (homIterate_surjective hR n)).mp ha
  obtain ⟨b₀, hb₀, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (homIterate_surjective hR n)).mp hb
  obtain ⟨x₀, hx₀, rfl⟩ := exists_preimage_in_ker p s T r hT hps hp hs n hx
  obtain ⟨y₀, hy₀, rfl⟩ := exists_preimage_in_ker p s T r hT hps hp hs n hy
  have fact₀ {c : S} (hc : c ∈ (endAnn F).comap i) (z : Module.End X E) :
      ∀ t ∈ F, (i c * z) t = 0 := by
    intro t ht
    rw [hcomm, mul_apply_eq_comp, (mem_endAnn F (i c)).mp hc t ht, map_zero]
  have fact₁ {c : S} {z : Module.End X E} (hz : p z = 0) :
      ∀ t ∈ W, (i c * z) t = 0 :=
    (hW _).mp (by rw [map_mul, hz, mul_zero])
  have he := hF (i a₀ * x₀) (i b₀ * y₀) (fact₁ hx₀) (fact₁ hy₀)
    (fact₀ ha₀ x₀) (fact₀ hb₀ y₀)
  rw [← homIterate_apply, map_mul, map_mul, map_mul] at he
  have heq (c : S) : homIterate T n (i c) = i (homIterate R n c) := by
    rw [homIterate_apply, homIterate_apply, ← hRi.iterate_right n]
  rw [heq, heq] at he
  calc
    _ = (i (homIterate R n a₀) * homIterate T n x₀) *
        (i (homIterate R n b₀) * homIterate T n y₀) := by
          rw [mul_assoc, mul_assoc, mul_assoc]
          congr 1
          rw [← mul_assoc, hcomm (i (homIterate R n b₀)) (homIterate T n x₀), mul_assoc]
    _ = 0 := he

end DartLean.T102199.ScalarHull

/-! ## The two scalar tests on the retraction kernel

Run the finite test one level lower to obtain a quotient on which the lower scalar
action is surjective. Independently run the higher test to control cyclic biduality
at the bottom. The two test ideals act on the same retraction kernel.
-/

namespace DartLean.T102199.ScalarHull.Hull

open IsLocalRing Function

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] (E : Hull A)
  [IsMulCommutative E.End] [IsLocalRing E.End]

local instance : CommRing E.End := IsMulCommutative.instCommRing

variable (D : Hull E.End) [IsMulCommutative D.End] [IsLocalRing D.End]

local instance : CommRing D.End := IsMulCommutative.instCommRing

variable (H : Hull D.End) [IsMulCommutative H.End]

local instance : CommRing H.End := IsMulCommutative.instCommRing

/-- The two tests and their multiplication identities. -/
structure KernelTests (p : D.End →+* E.End) (p' : H.End →+* D.End) where
  lowerSet : Finset D.Carrier
  upperSet : Finset H.Carrier
  lowerMap : D.End →+* D.End
  upperMap : D.End →+* D.End
  lowerMap_surjective : Surjective lowerMap
  upperMap_surjective : Surjective upperMap
  lowerUp : E.End →+* E.End
  lower_natural : Semiconj (algebraMap E.End D.End) lowerUp lowerMap
  lower_vanish :
    let U := (endAnn lowerSet).map lowerMap
    ∀ a ∈ U, ∀ b ∈ U, ∀ x y, p x = 0 → p y = 0 → a * b * x * y = 0
  upper_vanish :
    let i := algebraMap D.End H.End
    let U := ((endAnn upperSet).comap i).map upperMap
    ∀ a ∈ U, ∀ b ∈ U, ∀ x y, p (p' x) = 0 → p (p' y) = 0 → i a * i b * x * y = 0

/-- The two compatible shifts give the lower and upper finite tests. -/
theorem exists_kernelTests
    (j : E.Carrier →ₗ[E.End] D.Carrier) (hj : Injective j)
    (j' : D.Carrier →ₗ[D.End] H.Carrier) (hj' : Injective j')
    (β : A →+* E.End) (hβ : Surjective β) :
    Nonempty (KernelTests E D H (E.retraction j hj) (D.retraction j' hj')) := by
  let p := E.retraction j hj
  let p' := D.retraction j' hj'
  let i := algebraMap E.End D.End
  let i' := algebraMap D.End H.End
  let f := p.comp p'
  let s := i'.comp i
  have hp : LeftInverse p i := E.retraction_algebraMap j hj
  have hp' : LeftInverse p' i' := D.retraction_algebraMap j' hj'
  have hf : LeftInverse f s := fun b => by
    change p (p' (i' (i b))) = b
    rw [hp', hp]
  obtain ⟨L⟩ := E.exists_firstShift D j hj β hβ
  obtain ⟨M⟩ := E.exists_compatibleShift D H j hj j' hj' (L.q.comp β)
    (L.q_surjective.comp hβ)
  have hloW (a : D.End) : p a = 0 ↔ ∀ z ∈ Set.range j, a z = 0 := by
    constructor
    · rintro ha _ ⟨x, rfl⟩
      rw [← E.retraction_apply j hj, show E.retraction j hj a = 0 from ha, LinearMap.zero_apply,
        map_zero]
    · intro ha
      ext x
      apply hj
      change j (E.retraction j hj a x) = j 0
      rw [map_zero, E.retraction_apply j hj]
      exact ha _ (Set.mem_range_self x)
  have hhiW (a : H.End) : f a = 0 ↔ ∀ z ∈ Set.range (j' ∘ j), a z = 0 := by
    constructor
    · rintro ha _ ⟨x, rfl⟩
      change a (j' (j x)) = 0
      rw [← D.retraction_apply j' hj', ← E.retraction_apply j hj]
      change j' (j (f a x)) = 0
      rw [ha, LinearMap.zero_apply, map_zero, map_zero]
    · intro ha
      ext x
      apply hj'.comp hj
      change j' (j (f a x)) = j' (j 0)
      change j' (j (E.retraction j hj (D.retraction j' hj' a) x)) = _
      rw [E.retraction_apply j hj, D.retraction_apply j' hj', map_zero, map_zero]
      exact ha _ (Set.mem_range_self x)
  let r := p.comp L.q
  have hpT : Semiconj p L.T r := L.retraction
  have hiT : Semiconj i r L.T := fun x => (L.natural x).symm
  have hlowvan (x y : D.End) (hx : p x = 0) (hy : p y = 0) : ∃ n, L.T^[n] (x * y) = 0 :=
    exists_iterate_mul_eq_zero D.isHull (fun x y => mul_comm x y)
      p L.q i L.T L.q_surjective hp hiT hx hy
  obtain ⟨Fl, nl, hl⟩ := exists_mapped_test_ideal D.isHull.injective_module (Set.range j) p i
    L.T r (RingHom.id _) L.T L.T_surjective L.T_surjective hp hpT hiT (fun _ => rfl)
    hloW (fun x y => mul_comm x y) L.embed L.embed_injective L.intertwine hlowvan
  let r' := f.comp M.q
  have hfT : Semiconj f M.T r' := fun a => by
    change p (p' (M.T a)) = r' (p (p' a))
    rw [M.second_retraction, M.first_retraction]
    rfl
  have hi'T : Semiconj i' M.R M.T := fun d => (M.second_natural d).symm
  have hsT : Semiconj s r' M.T := fun b => by
    change i' (i (r' b)) = M.T (i' (i b))
    rw [M.second_natural, M.first_natural]
    rfl
  have hhighvan (x y : H.End) (hx : f x = 0) (hy : f y = 0) : ∃ n, M.T^[n] (x * y) = 0 :=
    exists_iterate_mul_eq_zero D.isHull (fun x y => mul_comm x y)
      f M.q s M.T M.q_surjective hf hsT hx hy
  obtain ⟨Fu, nu, hu⟩ := exists_mapped_test_ideal H.isHull.injective_module
    (Set.range (j' ∘ j)) f s M.T r' i' M.R M.T_surjective M.R_surjective hf hfT hsT hi'T
    hhiW (fun x y => mul_comm x y) M.embed M.embed_injective M.intertwine hhighvan
  refine ⟨
    { lowerSet := Fl
      upperSet := Fu
      lowerMap := homIterate L.T nl
      upperMap := homIterate M.R nu
      lowerMap_surjective := homIterate_surjective L.T_surjective nl
      upperMap_surjective := homIterate_surjective M.R_surjective nu
      lowerUp := homIterate r nl
      lower_natural := fun b => by simpa only [homIterate_apply] using hiT.iterate_right nl b
      lower_vanish := ?_
      upper_vanish := hu }⟩
  have he : (endAnn Fl).comap (RingHom.id D.End) = endAnn Fl := rfl
  simpa only [he, RingHom.id_apply] using hl

end DartLean.T102199.ScalarHull.Hull
