module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.RingTheory.SimpleModule.Basic

@[expose] public section

/-! # Finite generation of semisimple sections -/

namespace DartLean.T102199

universe u v w

/-- Every semisimple subquotient of the module is finitely generated. -/
def FiniteSemisimpleSections (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (C : Submodule R M) (D : Submodule R C),
    IsSemisimpleModule R (C ⧸ D) → Module.Finite R (C ⧸ D)

/-- A module is a section of another if it is isomorphic to a subquotient. -/
def IsModuleSection (R : Type u) (N : Type w) (M : Type v) [Ring R]
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (C : Submodule R M) (D : Submodule R C), Nonempty (N ≃ₗ[R] C ⧸ D)

theorem isModuleSection_of_injective_surjective {R : Type u} [Ring R]
    {L M N : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (hf : Function.Injective f) (g : L →ₗ[R] N)
    (hg : Function.Surjective g) : IsModuleSection R N M := by
  let e := LinearEquiv.ofInjective f hf
  let D := (LinearMap.ker g).map e.toLinearMap
  exact ⟨f.range, D, ⟨(g.quotKerEquivOfSurjective hg).symm.trans
    (Submodule.Quotient.equiv _ _ e rfl)⟩⟩

/-- Cutting a section along a submodule gives a section of the submodule and
a section of the quotient. -/
theorem exists_moduleSection_cut {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] (A C : Submodule R M) (D : Submodule R C) :
    ∃ E : Submodule R (C ⧸ D), IsModuleSection R E A ∧ IsModuleSection R ((C ⧸ D) ⧸ E) (M ⧸ A) := by
  let P := A.comap C.subtype
  let E := P.map D.mkQ
  let i : P →ₗ[R] A := LinearMap.codRestrict A (C.subtype.domRestrict P) fun x => x.property
  have hi : Function.Injective i := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : M)) hxy))
  let p : P →ₗ[R] E := LinearMap.codRestrict E (D.mkQ.domRestrict P) fun x =>
    Submodule.mem_map_of_mem x.property
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let f : C →ₗ[R] M ⧸ A := A.mkQ.comp C.subtype
  let pQ : C →ₗ[R] (C ⧸ D) ⧸ E := E.mkQ.comp D.mkQ
  have hker : LinearMap.ker f ≤ LinearMap.ker pQ := by
    intro x hx
    have hx' : x ∈ P := (Submodule.Quotient.mk_eq_zero A).mp hx
    exact (Submodule.Quotient.mk_eq_zero E).mpr (Submodule.mem_map_of_mem hx')
  let g : f.range →ₗ[R] (C ⧸ D) ⧸ E :=
    ((LinearMap.ker f).liftQ pQ hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hg : Function.Surjective g := by
    have hpQ : Function.Surjective pQ := E.mkQ_surjective.comp D.mkQ_surjective
    intro y
    obtain ⟨x, rfl⟩ := hpQ y
    refine ⟨⟨f x, LinearMap.mem_range_self f x⟩, ?_⟩
    change (LinearMap.ker f).liftQ pQ hker
      (f.quotKerEquivRange.symm ⟨f x, _⟩) = pQ x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  exact ⟨E, isModuleSection_of_injective_surjective i hi p hp,
    isModuleSection_of_injective_surjective f.range.subtype f.range.subtype_injective g hg⟩

namespace FiniteSemisimpleSections

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

theorem finite_of_isSemisimpleModule (hM : FiniteSemisimpleSections R M)
    [IsSemisimpleModule R M] : Module.Finite R M := by
  let e : (↥(⊤ : Submodule R M) ⧸ (⊥ : Submodule R ↥(⊤ : Submodule R M))) ≃ₗ[R] M :=
    (Submodule.quotEquivOfEqBot _ rfl).trans Submodule.topEquiv
  have := hM ⊤ ⊥ (e.isSemisimpleModule_iff.mpr inferInstance)
  exact Module.Finite.equiv e

theorem of_injective (hN : FiniteSemisimpleSections R N)
    (f : M →ₗ[R] N) (hf : Function.Injective f) : FiniteSemisimpleSections R M := by
  intro C D h
  let e := C.equivMapOfInjective f hf
  let eQ := Submodule.Quotient.equiv D (D.map e.toLinearMap) e rfl
  have := hN _ _ (eQ.isSemisimpleModule_iff.mp h)
  exact Module.Finite.equiv eQ.symm

theorem of_surjective (hM : FiniteSemisimpleSections R M)
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : FiniteSemisimpleSections R N := by
  intro C D h
  let A := C.comap f
  let g : A →ₗ[R] C := LinearMap.codRestrict C (f.domRestrict A) fun x => x.property
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hf x
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change f y ∈ C
    rw [hy]
    exact x.property
  let q := D.mkQ.comp g
  let e := q.quotKerEquivOfSurjective (D.mkQ_surjective.comp hg)
  have := hM _ _ (e.isSemisimpleModule_iff.mpr h)
  exact Module.Finite.equiv e

theorem of_submodule_quotient {A : Submodule R M}
    (hA : FiniteSemisimpleSections R A) (hQ : FiniteSemisimpleSections R (M ⧸ A)) :
    FiniteSemisimpleSections R M := by
  intro C D h
  let P := A.comap C.subtype
  let E := P.map D.mkQ
  let i : P →ₗ[R] A := LinearMap.codRestrict A (C.subtype.domRestrict P) fun x => x.property
  have hi : Function.Injective i := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : M)) hxy))
  let p : P →ₗ[R] E := LinearMap.codRestrict E (D.mkQ.domRestrict P) fun x =>
    Submodule.mem_map_of_mem x.property
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hE : Module.Finite R E :=
    ((hA.of_injective i hi).of_surjective p hp).finite_of_isSemisimpleModule
  let f : C →ₗ[R] M ⧸ A := A.mkQ.comp C.subtype
  let pQ : C →ₗ[R] (C ⧸ D) ⧸ E := E.mkQ.comp D.mkQ
  have hker : LinearMap.ker f ≤ LinearMap.ker pQ := by
    intro x hx
    have hx' : x ∈ P := by
      exact (Submodule.Quotient.mk_eq_zero A).mp hx
    exact (Submodule.Quotient.mk_eq_zero E).mpr (Submodule.mem_map_of_mem hx')
  let g : f.range →ₗ[R] (C ⧸ D) ⧸ E :=
    ((LinearMap.ker f).liftQ pQ hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hg : Function.Surjective g := by
    have hpQ : Function.Surjective pQ := E.mkQ_surjective.comp D.mkQ_surjective
    intro y
    obtain ⟨x, rfl⟩ := hpQ y
    refine ⟨⟨f x, LinearMap.mem_range_self f x⟩, ?_⟩
    change (LinearMap.ker f).liftQ pQ hker
      (f.quotKerEquivRange.symm ⟨f x, _⟩) = pQ x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hCf : Module.Finite R ((C ⧸ D) ⧸ E) :=
    ((hQ.of_injective f.range.subtype f.range.subtype_injective).of_surjective g
      hg).finite_of_isSemisimpleModule
  exact Module.Finite.of_submodule_quotient E

/-- Finiteness of semisimple sections passes from the restricted module
to the module over a quotient ring. -/
theorem of_quotientScalars (I : Ideal R) [I.IsTwoSided]
    [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
    (hM : FiniteSemisimpleSections R M) : FiniteSemisimpleSections (R ⧸ I) M := by
  intro C D h
  let e : (C.restrictScalars R) ≃ₗ[R] C := (C.restrictScalarsEquiv R).restrictScalars R
  let D' := (D.restrictScalars R).comap e.toLinearMap
  let eQ : ((C.restrictScalars R) ⧸ D') ≃ₗ[R] C ⧸ D :=
    Submodule.Quotient.equiv D' (D.restrictScalars R) e
      (Submodule.map_comap_eq_of_surjective e.surjective _)
  have hr : IsSemisimpleModule R (C ⧸ D) :=
    ((Ideal.Quotient.mk I).isSemisimpleModule_iff_of_surjective Ideal.Quotient.mk_surjective
      (fun r x => TauCeti.quotient_mk_smul_of_isScalarTower r x)).mpr h
  have := hM _ _ (eQ.isSemisimpleModule_iff.mpr hr)
  have : Module.Finite R (C ⧸ D) := Module.Finite.equiv eQ
  exact Module.Finite.of_restrictScalars_finite R (R ⧸ I) _

/-- Two submodules with the finite-section property have a sum with that
property. -/
theorem sup {A B : Submodule R M} (hA : FiniteSemisimpleSections R A)
    (hB : FiniteSemisimpleSections R B) :
    FiniteSemisimpleSections R (A ⊔ B : Submodule R M) := by
  let C := A ⊔ B
  let A' := A.comap C.subtype
  have hAC : A ≤ C := le_sup_left
  have hBC : B ≤ C := le_sup_right
  let e := Submodule.comapSubtypeEquivOfLe hAC
  have hA' := hA.of_injective e.toLinearMap e.injective
  let j := Submodule.inclusion hBC
  let q := A'.mkQ.comp j
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨y, rfl⟩ := A'.mkQ_surjective x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp y.property
    refine ⟨⟨b, hb⟩, ?_⟩
    change (Submodule.Quotient.mk (⟨b, hBC hb⟩ : C) : C ⧸ A') = Submodule.Quotient.mk y
    apply (Submodule.Quotient.eq A').mpr
    change b - y.val ∈ A
    rw [← hab, sub_add_cancel_right]
    exact neg_mem ha
  exact of_submodule_quotient hA' (hB.of_surjective q hq)

theorem span_finset (hM : ∀ x : M, FiniteSemisimpleSections R (Submodule.span R {x}))
    (s : Finset M) : FiniteSemisimpleSections R (Submodule.span R (s : Set M)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty, ← Submodule.span_singleton_eq_bot.mpr (rfl : (0 : M) = 0)]
    exact hM 0
  | insert x s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    exact (hM x).sup ih

/-- Semisimple-section finiteness passes through a surjective semilinear map over a
surjective change of scalars. -/
theorem of_surjective_semilinear {R S M N : Type u} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ] (hM : FiniteSemisimpleSections R M)
    (f : M →ₛₗ[σ] N) (hf : Function.Surjective f) : FiniteSemisimpleSections S N := by
  intro C D hs
  let A := C.comap f
  let g : A →ₛₗ[σ] C := LinearMap.codRestrict C (f.domRestrict A) fun x => x.property
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hf x
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change f y ∈ C
    rw [hy]
    exact x.property
  let q := D.mkQ.comp g
  let e := q.ker.liftQ q le_rfl
  have he : Function.Bijective e := ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), by
    intro x
    obtain ⟨y, hy⟩ := D.mkQ_surjective.comp hg x
    exact ⟨q.ker.mkQ y, hy⟩⟩
  have := hM _ _ ((e.isSemisimpleModule_iff_of_bijective he).mpr hs)
  exact Module.Finite.of_surjective e he.surjective

end FiniteSemisimpleSections
end DartLean.T102199
