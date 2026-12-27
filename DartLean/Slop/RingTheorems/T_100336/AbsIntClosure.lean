module

public import DartLean.Slop.Valuation.PruferIntegralClosure

@[expose] public section

/-!
# The absolute integral closure of an N-2 Prüfer domain

Reference: Lyu 2025 §3.5.

`D∞ = integralClosure D (AlgebraicClosure (FractionRing D))`: a Prüfer domain
(`isPrufer_integralClosure`) with
algebraically closed fraction field (`Frac D∞ = F̄`), and every finite subset lies in the
integral closure `Dᵢ` of `D` in a finite subextension `Fᵢ ⊆ F̄`, which is Prüfer
(`isPrufer_integralClosure`) and
finite over `D` (N-2).
-/

universe u

namespace DartLean

namespace T100336

/-- Primitive transport: `IsPrufer` is invariant under ring isomorphism. -/
theorem isPrufer_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsPrufer A) : IsPrufer B := by
  intro J hJ
  have hI : (J.comap e.toRingHom).FG := by
    have := Ideal.FG.map hJ (e.symm : B →+* A)
    rwa [Ideal.map_comap_of_equiv] at this
  have hP := h _ hI
  let : Module A J := Module.compHom J (e : A →+* B)
  let : Algebra B A := (e.symm : B →+* A).toAlgebra
  have : IsScalarTower B A J := ⟨fun b a j => by
    change (e (e.symm b * a)) • j = b • (e a • j)
    simp [mul_smul]⟩
  have hl : Module.Projective A J := by
    let f : (J.comap e.toRingHom) →ₗ[A] J :=
      { toFun := fun x => ⟨e x, x.property⟩
        map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
        map_smul' := fun a x => Subtype.ext (by
          change e ((a : A) * (x : A)) = e a * e (x : A)
          rw [map_mul]) }
    have hb : Function.Bijective f := by
      constructor
      · intro x y hxy
        apply Subtype.ext
        have h : (f x : B) = (f y : B) := congrArg Subtype.val hxy
        change e (x : A) = e (y : A) at h
        exact e.injective h
      · rintro ⟨y, hy⟩
        exact ⟨⟨e.symm y, Ideal.mem_comap.mpr (by simpa using hy)⟩, by
          apply Subtype.ext
          change e (e.symm y) = y
          exact e.apply_symm_apply y⟩
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hb)
  have : Module.Free B A := Module.Free.of_equiv
    ({ toFun := e.symm, map_add' := map_add _, invFun := e,
       map_smul' := fun b x => by simp [Algebra.smul_def]; rfl,
       left_inv := e.apply_symm_apply, right_inv := e.symm_apply_apply } : B ≃ₗ[B] A)
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hl
  exact Module.Projective.of_split (s.restrictScalars B)
    ((Finsupp.linearCombination A (id : J → J)).restrictScalars B)
    (LinearMap.ext fun x => by simpa using LinearMap.congr_fun hs x)

/-- An N-2 Prüfer domain `D` embeds in an absolutely integrally closed Prüfer domain `E`
which is the directed union of finite Prüfer `D`-subalgebras. -/
theorem exists_absIntClosure {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (hN2 : IsN2 D) :
    ∃ (E : Type u) (_ : CommRing E) (_ : IsDomain E) (_ : Algebra D E),
      Function.Injective (algebraMap D E) ∧ IsPrufer E ∧ IsAlgClosed (FractionRing E) ∧
      ∀ s : Finset E, ∃ A : Subalgebra D E, (s : Set E) ⊆ A ∧ Module.Finite D A ∧ IsPrufer A := by
  classical
  let K := FractionRing D
  let L := AlgebraicClosure K
  have hinj : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  have hE := isPrufer_integralClosure hpr L hinj
  have : Algebra.IsAlgebraic D L :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff D K L).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have : IsFractionRing (integralClosure D L) L :=
    integralClosure.isFractionRing_of_algebraic (fun x hx => hinj (by simpa using hx))
  refine ⟨integralClosure D L, inferInstance, inferInstance, inferInstance, ?_, hE, ?_, ?_⟩
  · intro a b hab
    exact hinj (congrArg Subtype.val hab)
  · exact IsAlgClosed.of_ringEquiv L _ (IsLocalization.algEquiv
      (nonZeroDivisors (integralClosure D L)) L (FractionRing (integralClosure D L))).toRingEquiv
  intro s
  let K := FractionRing D
  let L := AlgebraicClosure K
  have hinj : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  let Fi : IntermediateField K L := IntermediateField.adjoin K (Subtype.val '' (s : Set (integralClosure D L)))
  have hfd : FiniteDimensional K Fi := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    exact Algebra.IsIntegral.isIntegral x
  have hST : IsScalarTower D Fi L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_eq D K L]; rfl
  have hinjF : Function.Injective (algebraMap D Fi) := by
    intro a b hab
    apply hinj
    have := congrArg (fun x : Fi => (x : L)) hab
    simpa [IsScalarTower.algebraMap_apply D Fi L] using this
  have hPF : IsPrufer (integralClosure D Fi) := isPrufer_integralClosure hpr Fi hinjF
  have hFin : Module.Finite D (integralClosure D Fi) := hN2 K Fi hfd
  let g : integralClosure D Fi →ₐ[D] integralClosure D L :=
    AlgHom.codRestrict ((IsScalarTower.toAlgHom D Fi L).comp (integralClosure D Fi).val)
      (integralClosure D L) (fun x => by
        have := x.property
        exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom D Fi L) Subtype.val_injective).mpr this)
  have hg : Function.Injective g := by
    intro x y hxy
    have h : (((x : Fi)) : L) = (((y : Fi)) : L) :=
      congrArg (fun z : integralClosure D L => (z : L)) hxy
    exact Subtype.ext (Subtype.ext h)
  let e : integralClosure D Fi ≃ₐ[D] g.range := AlgEquiv.ofInjective g hg
  refine ⟨g.range, ?_, Module.Finite.equiv e.toLinearEquiv, isPrufer_of_ringEquiv e.toRingEquiv hPF⟩
  intro x hx
  have hxF : (x : L) ∈ Fi := IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
  have hxi : IsIntegral D (⟨(x : L), hxF⟩ : Fi) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom D Fi L) Subtype.val_injective]
    exact x.property
  exact ⟨⟨_, hxi⟩, by ext; rfl⟩

end T100336

end DartLean
