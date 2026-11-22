module

public import DartLean.Slop.Completion.PolynomialCompletionBase
public import DartLean.Slop.Excellence.CompleteLocalPolynomialFibre
public import DartLean.Slop.Excellence.RegularFibreCriterion

@[expose] public section

universe u

namespace DartLean

open Polynomial IsLocalRing

open scoped TensorProduct

/-!
# Stacks' step 2 of [07PV]: replacing `A` by `A^∧`

`DartLean.hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete`
(`DartLean/Slop/Excellence/CompleteLocalPolynomialFibre.lean`) settles `A[x]_Q` for `A` Noetherian **complete** local.
This module performs Stacks' step 2, which reduces the general local case to that one along

  `A[x]_Q → A^∧[x]_{Q'} → (A^∧[x]_{Q'})^∧ = (A[x]_Q)^∧`,  `Q' = Q·A^∧[x]`.

The completion comparison is `DartLean.locCompletionEquiv` fed by
`DartLean.isQuotientIso_polyCompletionMap` (`DartLean/Slop/Completion/PolynomialCompletionBase.lean`); the composition
law [07QI] is `DartLean.isRegularRing_localCompletion_tensor_of_essFiniteType`
(`DartLean/Slop/Excellence/RegularFibreCriterion.lean`), applied here in
`isRegularRing_tensor_localCompletion_polynomial`.
-/

/-! ## Transport of geometrically regular formal fibres along a completion comparison -/

/-- If `D → D'` is a ring map inducing an isomorphism of completions, then the geometrically
regular formal fibres of `D` can be computed on `D'`. -/
theorem hasGeometricallyRegularFormalFibers_of_completionEquiv
    {D D' : Type u} [CommRing D] [CommRing D'] [IsLocalRing D] [IsLocalRing D']
    (g : D →+* D') (I : Ideal D) (I' : Ideal D')
    (hI : I = maximalIdeal D) (hI' : I' = maximalIdeal D')
    (e : AdicCompletion I D ≃+* AdicCompletion I' D')
    (he : ∀ a : D, e (AdicCompletion.of I D a) = AdicCompletion.of I' D' (g a))
    (H : ∀ (q : Ideal D) [q.IsPrime] (L : Type u) [Field L] [Algebra q.ResidueField L],
      Module.Finite q.ResidueField L →
      letI : Algebra D L :=
        ((algebraMap q.ResidueField L).comp (algebraMap D q.ResidueField)).toAlgebra
      letI : Algebra D (localCompletion D') :=
        ((algebraMap D' (localCompletion D')).comp g).toAlgebra
      IsRegularRing (L ⊗[D] localCompletion D')) :
    HasGeometricallyRegularFormalFibers D := by
  subst hI
  subst hI'
  intro q hq L _ _ hfin
  let : Algebra D L :=
    ((algebraMap q.ResidueField L).comp (algebraMap D q.ResidueField)).toAlgebra
  let : Algebra D (localCompletion D') :=
    ((algebraMap D' (localCompletion D')).comp g).toAlgebra
  have hreg := H q L hfin
  have ealg : localCompletion D ≃ₐ[D] localCompletion D' :=
    AlgEquiv.ofRingEquiv (f := e) (fun a ↦ he a)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := D) (A₁ := L)) ealg).symm.toRingEquiv

/-! ## Essential finite type of a finite extension of a residue field -/

/-- The residue field of a prime, and any finite extension of it, is essentially of finite type
over the base ring. -/
theorem essFiniteType_of_finite_residueField {R : Type u} [CommRing R] (q : Ideal R) [q.IsPrime]
    (L : Type u) [Field L] [Algebra q.ResidueField L] (hfin : Module.Finite q.ResidueField L) :
    letI : Algebra R L :=
      ((algebraMap q.ResidueField L).comp (algebraMap R q.ResidueField)).toAlgebra
    Algebra.EssFiniteType R L := by
  let : Algebra R L :=
    ((algebraMap q.ResidueField L).comp (algebraMap R q.ResidueField)).toAlgebra
  have h1 : Algebra.EssFiniteType R q.ResidueField := by
    have : Algebra.EssFiniteType R (Localization.AtPrime q) := inferInstance
    have : Algebra.EssFiniteType R (Localization.AtPrime q ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime q)) := inferInstance
    exact this
  have : IsScalarTower R q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have h2 : Algebra.EssFiniteType q.ResidueField L := by
    have : Module.Finite q.ResidueField L := hfin
    have : Algebra.FiniteType q.ResidueField L := Module.Finite.finiteType L
    exact Algebra.EssFiniteType.of_finiteType q.ResidueField L
  exact Algebra.EssFiniteType.comp R q.ResidueField L

attribute [local instance] Polynomial.algebra

/-- **The half of item (β) that consumes Stacks 0381.**  Let `A` be a local ring with
geometrically regular formal fibres, `E` an essentially-finite-type `A[x]`-algebra which is local
(in practice `E = A[x]_Q`), `q ⊆ E` a prime and `L / κ(q)` a finite extension.  Then
`A^∧[x] ⊗_{A[x]} L` is regular.

This is where the G-ring hypothesis on `A` is used, and where the *finitely generated* (rather
than finite) form of geometric regularity — `DartLean.isRegularRing_tensor_of_essFiniteType`,
Stacks [0381] — is needed: `L` is only essentially of finite type over `κ(q ∩ A)`. -/
theorem isRegularRing_polynomialCompletion_tensor_residueField
    {A : Type u} [CommRing A] [IsLocalRing A] (h : HasGeometricallyRegularFormalFibers A)
    (E : Type u) [CommRing E] [Algebra (Polynomial A) E] [Algebra.EssFiniteType (Polynomial A) E]
    (q : Ideal E) [q.IsPrime] (L : Type u) [Field L] [Algebra q.ResidueField L]
    (hfin : Module.Finite q.ResidueField L) :
    letI : Algebra E L :=
      ((algebraMap q.ResidueField L).comp (algebraMap E q.ResidueField)).toAlgebra
    letI : Algebra (Polynomial A) L :=
      ((algebraMap E L).comp (algebraMap (Polynomial A) E)).toAlgebra
    IsRegularRing (Polynomial (localCompletion A) ⊗[Polynomial A] L) := by
  let instEL : Algebra E L :=
    ((algebraMap q.ResidueField L).comp (algebraMap E q.ResidueField)).toAlgebra
  let instPL : Algebra (Polynomial A) L :=
    ((algebraMap E L).comp (algebraMap (Polynomial A) E)).toAlgebra
  have : IsScalarTower (Polynomial A) E L := IsScalarTower.of_algebraMap_eq' rfl
  let instAL : Algebra A L :=
    ((algebraMap (Polynomial A) L).comp (Polynomial.C : A →+* Polynomial A)).toAlgebra
  have : IsScalarTower A (Polynomial A) L := IsScalarTower.of_algebraMap_eq' rfl
  -- the primes underneath `q`
  have h𝔮 : (q.comap (algebraMap (Polynomial A) E)).IsPrime := Ideal.comap_isPrime _ _
  have h𝔭 : ((q.comap (algebraMap (Polynomial A) E)).comap
      (Polynomial.C : A →+* Polynomial A)).IsPrime := Ideal.comap_isPrime _ _
  -- the residue field tower `κ(𝔭) → κ(𝔮) → κ(q) → L`
  let instKL : Algebra ((q.comap (algebraMap (Polynomial A) E)).comap
      (Polynomial.C : A →+* Polynomial A)).ResidueField L :=
    ((algebraMap q.ResidueField L).comp
      ((Ideal.ResidueField.map _ q (algebraMap (Polynomial A) E) rfl).comp
        (Ideal.ResidueField.map _ _ (Polynomial.C : A →+* Polynomial A) rfl))).toAlgebra
  have : IsScalarTower A (((q.comap (algebraMap (Polynomial A) E)).comap
      (Polynomial.C : A →+* Polynomial A)).ResidueField) L := by
    refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
    change algebraMap (Polynomial A) L (Polynomial.C a) = _
    change algebraMap E L (algebraMap (Polynomial A) E (Polynomial.C a)) = _
    change algebraMap q.ResidueField L (algebraMap E q.ResidueField _) = _
    change _ = algebraMap q.ResidueField L
      ((Ideal.ResidueField.map _ q (algebraMap (Polynomial A) E) rfl)
        ((Ideal.ResidueField.map _ _ (Polynomial.C : A →+* Polynomial A) rfl)
          (algebraMap A _ a)))
    rw [Ideal.ResidueField.map_algebraMap, Ideal.ResidueField.map_algebraMap]
  -- `L` is essentially of finite type over `κ(𝔭)`
  have : Algebra.EssFiniteType E L := essFiniteType_of_finite_residueField q L hfin
  have : Algebra.EssFiniteType (Polynomial A) L :=
    Algebra.EssFiniteType.comp (Polynomial A) E L
  have : Algebra.EssFiniteType A (Polynomial A) :=
    Algebra.EssFiniteType.of_finiteType A (Polynomial A)
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A (Polynomial A) L
  have : Algebra.EssFiniteType (((q.comap (algebraMap (Polynomial A) E)).comap
      (Polynomial.C : A →+* Polynomial A)).ResidueField) L :=
    Algebra.EssFiniteType.of_comp A _ L
  exact isRegularRing_polynomial_tensor_localCompletion_essFiniteType h
    ((q.comap (algebraMap (Polynomial A) E)).comap (Polynomial.C : A →+* Polynomial A)) L

/-! ## The remaining composition step -/

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **Item (β) of Stacks' step 2 of [07PV]: the composition law [07QI].**

`D = A[x]_Q`, `D' = A^∧[x]_{Q'}`, and `Λ = (D')^∧` (which is `D^∧` by
`DartLean.locCompletionEquiv`).  For a prime `q ⊆ D` and a finite extension `L / κ(q)`, the ring
`L ⊗_D Λ` is regular.

The half that carries the mathematical content is
`hZ : IsRegularRing (A^∧[x] ⊗_{A[x]} L)`
(`isRegularRing_polynomialCompletion_tensor_residueField`), which is where the G-ring hypothesis
on `A` and the *finitely generated* form of geometric regularity
(`DartLean.isRegularRing_tensor_of_essFiniteType`, Stacks [0381]) are used.  The rest is the
[07QI] bookkeeping packaged as
`DartLean.isRegularRing_localCompletion_tensor_of_essFiniteType`: with `Z = A^∧[x] ⊗_{A[x]} L`
(regular, by `hZ`) the map `Z → Z ⊗_{A^∧[x]} Λ` is flat (base change of the flat
`A^∧[x] → D' → Λ`) and its fibres `κ(𝔷) ⊗_{A^∧[x]} Λ` are regular, because `D'` has
geometrically regular formal fibres
(`hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete`) and every residue field of
`Z` is essentially of finite type over `A^∧[x]`; `Z ⊗_{A^∧[x]} Λ ≅ Λ ⊗_{A[x]} L ≅ L ⊗_D Λ`. -/
theorem isRegularRing_tensor_localCompletion_polynomial
    (h : HasGeometricallyRegularFormalFibers A) (Q : Ideal A[X]) [Q.IsPrime]
    (hQle : ((maximalIdeal A).map (C : A →+* A[X])) ≤ Q)
    [(Q.map (polyCompletionMap (A := A))).IsPrime]
    (q : Ideal (Localization.AtPrime Q)) [q.IsPrime] (L : Type u) [Field L]
    [Algebra q.ResidueField L] (hfin : Module.Finite q.ResidueField L) :
    letI : Algebra (Localization.AtPrime Q) L :=
      ((algebraMap q.ResidueField L).comp
        (algebraMap (Localization.AtPrime Q) q.ResidueField)).toAlgebra
    letI : Algebra (Localization.AtPrime Q)
        (localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))) :=
      ((algebraMap (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
        (localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A)))))).comp
        (locMap polyCompletionMap Q (Localization.AtPrime Q)
          (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
          (isQuotientIso_polyCompletionMap_one Q hQle))).toAlgebra
    IsRegularRing (L ⊗[Localization.AtPrime Q]
      localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))) := by
  let instEL : Algebra (Localization.AtPrime Q) L :=
    ((algebraMap q.ResidueField L).comp
      (algebraMap (Localization.AtPrime Q) q.ResidueField)).toAlgebra
  let instLam : Algebra (Localization.AtPrime Q)
      (localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))) :=
    ((algebraMap (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
      (localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A)))))).comp
      (locMap polyCompletionMap Q (Localization.AtPrime Q)
        (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
        (isQuotientIso_polyCompletionMap_one Q hQle))).toAlgebra
  let instPL : Algebra (Polynomial A) L :=
    ((algebraMap (Localization.AtPrime Q) L).comp
      (algebraMap (Polynomial A) (Localization.AtPrime Q))).toAlgebra
  -- The (γ)-half: `A^∧[x] ⊗_{A[x]} L` is regular.
  have hZ : IsRegularRing (Polynomial (localCompletion A) ⊗[Polynomial A] L) :=
    isRegularRing_polynomialCompletion_tensor_residueField h (Localization.AtPrime Q) q L hfin
  -- `L` is essentially of finite type over `A[x]`.
  have : IsScalarTower (Polynomial A) (Localization.AtPrime Q) L :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType (Localization.AtPrime Q) L :=
    essFiniteType_of_finite_residueField q L hfin
  have : Algebra.EssFiniteType (Polynomial A) L :=
    Algebra.EssFiniteType.comp (Polynomial A) (Localization.AtPrime Q) L
  -- The composition law [07QI]: `Λ ⊗_{A[x]} L` is regular.
  have key : IsRegularRing (localCompletion
      (Localization.AtPrime (Q.map (polyCompletionMap (A := A)))) ⊗[Polynomial A] L) :=
    isRegularRing_localCompletion_tensor_of_essFiniteType (Polynomial A)
      (Polynomial (localCompletion A)) (Q.map (polyCompletionMap (A := A))).primeCompl
      (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
      (hasGeometricallyRegularFormalFibers_polynomial_of_isAdicComplete
        (Q.map (polyCompletionMap (A := A)))) L hZ
  -- Finally rewrite `Λ ⊗_{A[x]} L` as `L ⊗_D Λ`.
  have : IsScalarTower (Polynomial A) (Localization.AtPrime Q)
      (localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))) := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    have hmap : locMap (polyCompletionMap (A := A)) Q (Localization.AtPrime Q)
        (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
        (isQuotientIso_polyCompletionMap_one Q hQle)
        (algebraMap (Polynomial A) (Localization.AtPrime Q) x) =
        algebraMap (Polynomial A)
          (Localization.AtPrime (Q.map (polyCompletionMap (A := A)))) x := by
      have hcomp : (locMap (polyCompletionMap (A := A)) Q (Localization.AtPrime Q)
          (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
          (isQuotientIso_polyCompletionMap_one Q hQle)).comp
          (algebraMap (Polynomial A) (Localization.AtPrime Q)) =
          (algebraMap (Polynomial (localCompletion A))
            (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))).comp
            (polyCompletionMap (A := A)) := IsLocalization.map_comp _
      have hx := DFunLike.congr_fun hcomp x
      simp only [RingHom.coe_comp, Function.comp_apply] at hx
      rw [hx, IsScalarTower.algebraMap_apply (Polynomial A)
        (Polynomial (localCompletion A))
        (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))]
      rfl
    exact congrArg (AdicCompletion.of _ _) hmap.symm
  exact IsRegularRing.of_ringEquiv (R := localCompletion
      (Localization.AtPrime (Q.map (polyCompletionMap (A := A)))) ⊗[Polynomial A] L)
    ((Algebra.TensorProduct.comm (Polynomial A) _ L).toRingEquiv.trans
      (tensorLocalizationEquiv (Polynomial A) Q.primeCompl (Localization.AtPrime Q)
        (localCompletion (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))) L
        ).symm.toRingEquiv)

/-! ## The leaf of [07PV] -/

open Ideal in
/-- **Stacks [07PV], the local polynomial case**: for a local G-ring `A` and a prime `Q ⊆ A[x]`
containing `𝔪 A[x]`, the local ring `A[x]_Q` has geometrically regular formal fibres. -/
theorem hasGeometricallyRegularFormalFibers_polynomial_atPrime'
    (h : HasGeometricallyRegularFormalFibers A) (Q : Ideal A[X]) [Q.IsPrime]
    (hQle : ((maximalIdeal A).map (C : A →+* A[X])) ≤ Q) :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime Q) := by
  have : (Q.map (polyCompletionMap (A := A))).IsPrime := isPrime_map_polyCompletionMap Q hQle
  refine hasGeometricallyRegularFormalFibers_of_completionEquiv
    (locMap polyCompletionMap Q (Localization.AtPrime Q)
      (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
      (isQuotientIso_polyCompletionMap_one Q hQle))
    (Q.map (algebraMap A[X] (Localization.AtPrime Q)))
    ((Q.map (polyCompletionMap (A := A))).map
      (algebraMap (localCompletion A)[X]
        (Localization.AtPrime (Q.map (polyCompletionMap (A := A))))))
    (Localization.AtPrime.map_eq_maximalIdeal (I := Q))
    (Localization.AtPrime.map_eq_maximalIdeal (I := Q.map (polyCompletionMap (A := A))))
    (locCompletionEquiv (D := Localization.AtPrime Q)
      (D' := Localization.AtPrime (Q.map (polyCompletionMap (A := A))))
      (isQuotientIso_polyCompletionMap_one Q hQle) (isQuotientIso_polyCompletionMap Q hQle))
    (fun a ↦ locCompletionEquiv_of _ _ a)
    (fun q hq L _ _ hfin ↦
      isRegularRing_tensor_localCompletion_polynomial h Q hQle q L hfin)

end DartLean
