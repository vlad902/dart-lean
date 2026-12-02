module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
public import TauCeti.RingTheory.Semisimple.EndAlgebra
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

/-! # Simple constituents of one-sided Noetherian bimodules

A simple left constituent of a one-sided Noetherian bimodule is finite over its endomorphism
division ring. For a simple module finite over its endomorphism ring, the annihilator is maximal
among two-sided ideals, the quotient is semisimple, and the annihilator is finitely generated when
the module is finitely presented.
-/

namespace DartLean.SimpleModuleDensity

/-- A simple left constituent of a right Noetherian bimodule is finite over its
endomorphism division ring. Density separates the right spans of distinct
basis vectors, so an infinite basis would give a strictly ascending chain. -/
theorem finite_end_of_bimodule {A B U N : Type*} [Ring A] [Ring B]
    [AddCommGroup U] [Module A U] [IsSimpleModule A U]
    [AddCommGroup N] [Module A N] [Module B N] [SMulCommClass A B N]
    [IsNoetherian B N] (f : U →ₗ[A] N) (hf : Function.Injective f) :
    Module.Finite (Module.End A U) U := by
  classical
  let D := Module.End A U
  let : DivisionRing D := Module.End.instDivisionRing
  let b := Module.Free.chooseBasis D U
  by_contra h
  have : Infinite (Module.Free.ChooseBasisIndex D U) := by
    refine not_finite_iff_infinite.mp fun hf => h ?_
    exact Module.Finite.of_surjective b.repr.symm.toLinearMap b.repr.symm.surjective
  let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex D U)
  let v : ℕ → U := b ∘ e
  have hv : LinearIndependent D v := b.linearIndependent.comp e e.injective
  let c : ℕ →o Submodule B N :=
    ⟨fun n => Submodule.span B (f '' v '' Set.Iio n),
      fun _ _ hmn => Submodule.span_mono (Set.image_mono (Set.image_mono (Set.Iio_subset_Iio hmn)))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian B N) c
  have hm : f (v n) ∈ c n := by
    rw [hn (n + 1) n.le_succ]
    exact Submodule.subset_span ⟨v n, ⟨n, Nat.lt_succ_self n, rfl⟩, rfl⟩
  have hi : LinearIndependent D (fun i : Fin (n + 1) => v i) :=
    hv.comp Fin.val Fin.val_injective
  obtain ⟨r, hr⟩ := hi.exists_smul_eq (R := A)
    (fun i => if i = Fin.last n then v n else 0)
  let l : N →ₗ[B] N :=
    { toFun := (r • ·)
      map_add' := smul_add r
      map_smul' := fun a x => smul_comm r a x }
  have hk : c n ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hne : (⟨j, hj.trans (Nat.lt_succ_self n)⟩ : Fin (n + 1)) ≠ Fin.last n := fun h =>
      (Nat.ne_of_lt hj) (congrArg Fin.val h)
    have h0 := hr ⟨j, hj.trans (Nat.lt_succ_self n)⟩
    simp only [ite_eq_right hne] at h0
    change r • f (v j) = 0
    rw [← map_smul, show r • v j = 0 from h0, map_zero]
  have h0 : r • f (v n) = 0 := hk hm
  rw [← map_smul, show r • v n = v n from (hr (Fin.last n)).trans (ite_eq_left rfl)] at h0
  exact hv.ne_zero n (hf (h0.trans f.map_zero.symm))

section Annihilator

variable {A U : Type*} [Ring A] [AddCommGroup U] [Module A U] [IsSimpleModule A U]
  [Module.Finite (Module.End A U) U]

/-- The simple module's primitive quotient is a double centralizer. -/
noncomputable def annihilatorQuotientRingEquiv :
    (A ⧸ Module.annihilator A U) ≃+* Module.End (Module.End A U) U := by
  let g : A →+* Module.End (Module.End A U) U := Module.toModuleEnd (Module.End A U) U
  have hg : Function.Surjective g := Module.Finite.toModuleEnd_moduleEnd_surjective
  have hker : RingHom.ker g = Module.annihilator A U := by
    ext x
    rw [RingHom.mem_ker, Module.mem_annihilator]
    exact ⟨fun h y => LinearMap.congr_fun h y, fun h => LinearMap.ext h⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (g.quotientKerEquivOfSurjective hg)

/-- The annihilator of a simple module finite over its endomorphism ring is
maximal two-sided, by the finite-dimensional form of density. -/
theorem annihilator_isMaximal {J : Ideal A} [J.IsTwoSided]
    (hJ : Module.annihilator A U < J) : J = ⊤ := by
  let D := Module.End A U
  let : DivisionRing D := Module.End.instDivisionRing
  let : Nontrivial U := IsSimpleModule.nontrivial A U
  have hsimple : IsSimpleRing (A ⧸ Module.annihilator A U) :=
    .of_ringEquiv (annihilatorQuotientRingEquiv (A := A) (U := U)).symm IsSimpleRing.moduleEnd
  let p := Ideal.Quotient.mk (Module.annihilator A U)
  have hp := Ideal.Quotient.mk_surjective (I := Module.annihilator A U)
  have hmap : (J.map p).IsTwoSided := by
    refine ⟨fun {x} y hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective p hp).mp hx
    obtain ⟨b, rfl⟩ := hp y
    rw [← map_mul]
    exact Ideal.mem_map_of_mem p (J.mul_mem_right b ha)
  have hker : RingHom.ker p = Module.annihilator A U := Ideal.mk_ker
  have hcomap : (J.map p).comap p = J := by
    rw [Ideal.comap_map_of_surjective _ hp, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.mpr hJ.le]
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hsimple).2 _ hmap with h | h
  · rw [h, ← RingHom.ker_eq_comap_bot, hker] at hcomap
    exact (hJ.ne hcomap).elim
  · rw [h, Ideal.comap_top] at hcomap
    exact hcomap.symm

private noncomputable def annihilatorQuotientEquiv :
    (A ⧸ Module.annihilator A U) ≃ₗ[A] (Module.Free.ChooseBasisIndex (Module.End A U) U → U) := by
  classical
  let D := Module.End A U
  let : DivisionRing D := Module.End.instDivisionRing
  let b := Module.Free.chooseBasis D U
  let ι := Module.Free.ChooseBasisIndex D U
  let f : A →ₗ[A] ι → U := LinearMap.pi fun i => LinearMap.toSpanSingleton A U (b i)
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨r, hr⟩ := b.linearIndependent.exists_smul_eq (R := A) w
    exact ⟨r, funext hr⟩
  have hker : LinearMap.ker f = Module.annihilator A U := by
    ext a
    rw [LinearMap.mem_ker, Module.mem_annihilator]
    constructor
    · intro h y
      have hh : Module.toModuleEnd D U a = 0 := b.ext fun i => congrFun h i
      exact LinearMap.congr_fun hh y
    · intro h
      funext i
      exact h (b i)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hf)

/-- If the simple module is also finitely presented over the acting ring,
its annihilator is a finitely generated left ideal. -/
theorem fg_annihilator [Module.FinitePresentation A U] : (Module.annihilator A U).FG := by
  let D := Module.End A U
  let : DivisionRing D := Module.End.instDivisionRing
  let M := Module.annihilator A U
  have : Module.FinitePresentation A (A ⧸ M) :=
    Module.FinitePresentation.of_equiv (annihilatorQuotientEquiv (A := A) (U := U)).symm
  change Submodule.FG (M : Submodule A A)
  simpa only [Submodule.ker_mkQ] using Module.FinitePresentation.fg_ker M.mkQ M.mkQ_surjective

/-- The finite-dimensional primitive quotient is semisimple, since it is a
finite direct sum of copies of the given simple module. -/
theorem isSemisimpleRing_annihilatorQuotient : IsSemisimpleRing (A ⧸ Module.annihilator A U) := by
  let D := Module.End A U
  let : DivisionRing D := Module.End.instDivisionRing
  let M := Module.annihilator A U
  let : IsSemisimpleModule A (A ⧸ M) :=
    (annihilatorQuotientEquiv (A := A) (U := U)).isSemisimpleModule_iff.mpr inferInstance
  let f : A ⧸ M →ₛₗ[Ideal.Quotient.mk M] A ⧸ M := ⟨.id _, fun _ _ => rfl⟩
  have : RingHomSurjective (Ideal.Quotient.mk M) := ⟨Ideal.Quotient.mk_surjective⟩
  exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance

end Annihilator

end DartLean.SimpleModuleDensity
