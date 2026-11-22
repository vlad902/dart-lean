module

public import DartLean.Slop.CommutativeAlgebra.SeparablyGeneratedRegular
public import DartLean.Slop.CommutativeAlgebra.SeparatingBasisDescent

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct

/-!
# Stacks Algebra Lemma 10.166.1 ([0381]): finitely generated base change

`DartLean.isRegularRing_tensor_of_essFiniteType` is the implication that Grothendieck's ascent
theorem needs:

> Let `K` be a field and `T` a `K`-algebra such that `K' ⊗[K] T` is regular for **every finite**
> field extension `K' / K`.  Then `L ⊗[K] T` is regular for every **finitely generated** field
> extension `L / K`.

This is exactly the gap between the definition of `HasGeometricallyRegularFormalFibers` (which
quantifies over *finite* residue field extensions) and what Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV) consumes in the polynomial case, where the
residue field of the generic point of the closed fibre of `A[x]` is `κ(𝔭)(x)` — finitely
generated of transcendence degree one, not finite.

The proof is Stacks' own, with the MacLane rectification [04KM] supplied by
`DartLean.exists_finiteDimensional_separatingBasis`:

1. choose a finite `K' / K` inside `Ω = AlgebraicClosure L` such that the compositum `L ⬝ K'` is
   finite separable over a purely transcendental extension `K'(v)` of `K'`;
2. `K' ⊗[K] T` is regular by hypothesis (`K'/K` is finite!), hence so is
   `(L ⬝ K') ⊗[K'] (K' ⊗[K] T) = (L ⬝ K') ⊗[K] T`, by
   `DartLean.isRegularRing_tensor_of_separatingBasis`;
3. `L ⬝ K'` is finite over `L`, so `(L ⊗[K] T) ⊗[L] (L ⬝ K')` is finite free and faithfully flat
   over `L ⊗[K] T`, and `DartLean.IsRegularRing.of_basis` descends regularity.

No characteristic hypothesis is needed: in characteristic zero (or over a perfect field) step 1
returns `K' = K`.
-/

/-- The zero ring is regular (it has no primes). -/
theorem isRegularRing_of_subsingleton (R : Type u) [CommRing R] [Subsingleton R] :
    IsRegularRing R := by
  have : IsNoetherianRing R := inferInstance
  rw [isRegularRing_iff]
  intro p hp
  exact absurd (Subsingleton.elim p ⊤) hp.ne_top

/-- A finitely generated algebraic field extension is finite. -/
private theorem finiteDimensional_of_essFiniteType_of_isIntegral (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.EssFiniteType F E] [Algebra.IsIntegral F E] : FiniteDimensional F E := by
  obtain ⟨sC, hsC⟩ := IntermediateField.fg_top F E
  have h : FiniteDimensional F (IntermediateField.adjoin F (sC : Set E)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral (R := F) x)
  rw [hsC] at h
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv

open IntermediateField in
/-- **Stacks Algebra Lemma 10.166.1 ([0381]), the implication used by [07PV]**: if `T` is a
`K`-algebra whose base change to every *finite* extension of `K` is regular, then its base change
to every *finitely generated* field extension of `K` is regular. -/
@[stacks 0381]
theorem isRegularRing_tensor_of_essFiniteType (K : Type u) [Field K] (L : Type u) [Field L]
    [Algebra K L] [Algebra.EssFiniteType K L] (T : Type u) [CommRing T] [Algebra K T]
    (hT : ∀ (K' : Type u) (_ : Field K') (_ : Algebra K K'), Module.Finite K K' →
      IsRegularRing (K' ⊗[K] T)) :
    IsRegularRing (L ⊗[K] T) := by
  classical
  rcases subsingleton_or_nontrivial (L ⊗[K] T) with hsub | hnt
  · exact isRegularRing_of_subsingleton _
  obtain ⟨K', ι, hι, v, hK'fin, hAI, hsub, hsepz⟩ := exists_finiteDimensional_separatingBasis K L
  have := hι
  have := hK'fin
  set KS : IntermediateField ↥K' (AlgebraicClosure L) :=
    IntermediateField.adjoin ↥K' (Set.range v) with hKSdef
  -- `KS = K'(v)` sits inside the compositum `C = L ⬝ K'`.
  let : Algebra ↥KS ↥(compositum K') :=
    ((algebraMap ↥KS (AlgebraicClosure L)).codRestrict (compositum K') (fun x => hsub x.property)).toAlgebra
  have : IsScalarTower ↥K' ↥KS ↥(compositum K') := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : IsScalarTower ↥KS ↥(compositum K') (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsepA : Algebra.IsSeparable ↥KS ↥(compositum K') := by
    refine ⟨fun z => ?_⟩
    have h1 : minpoly ↥KS ((z : AlgebraicClosure L)) = minpoly ↥KS z :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom ↥KS ↥(compositum K') (AlgebraicClosure L))
        Subtype.coe_injective z
    change (minpoly ↥KS z).Separable
    rw [← h1]
    exact hsepz (z : AlgebraicClosure L) z.property
  -- `C` is finite over `KS`: it is a finitely generated, algebraic extension.
  have : Algebra.EssFiniteType ↥KS ↥(compositum K') := Algebra.EssFiniteType.of_comp ↥K' ↥KS ↥(compositum K')
  have hfinKS : FiniteDimensional ↥KS ↥(compositum K') :=
    finiteDimensional_of_essFiniteType_of_isIntegral ↥KS ↥(compositum K')
  -- the transcendence basis, viewed inside `KS`
  set v' : ι → ↥KS := fun i => ⟨v i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ with hv'def
  have hcomp : (algebraMap ↥KS (AlgebraicClosure L)) ∘ v' = v := rfl
  have hAI' : AlgebraicIndependent ↥K' v' :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ↥K' ↥KS (AlgebraicClosure L))
      (by rw [show ⇑(IsScalarTower.toAlgHom ↥K' ↥KS (AlgebraicClosure L)) ∘ v' = v from hcomp]
          exact hAI)
  have htop : IntermediateField.adjoin ↥K' (Set.range v') = ⊤ := by
    apply IntermediateField.map_injective KS.val
    have himg : KS.val '' (Set.range v') = Set.range v := by
      ext y; simp [hv'def]
    rw [IntermediateField.adjoin_map, himg, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  -- Step 2: regularity of `C ⊗[K] T`
  have hregT' : IsRegularRing (↥K' ⊗[K] T) := hT ↥K' inferInstance inferInstance inferInstance
  have hreg1 :=
    isRegularRing_tensor_of_separatingBasis ↥K' ↥KS ↥(compositum K') v' hAI' htop (↥K' ⊗[K] T)
  have hreg2 : IsRegularRing (↥(compositum K') ⊗[K] T) :=
    IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange K ↥K' ↥K' ↥(compositum K') T).toRingEquiv
  -- Step 3: descend along the finite free extension `L ⊗[K] T → (L ⊗[K] T) ⊗[L] C`
  have hCfinL : FiniteDimensional L ↥(compositum K') := finiteDimensional_compositum K'
  have hreg3 : IsRegularRing ((L ⊗[K] T) ⊗[L] ↥(compositum K')) :=
    IsRegularRing.of_ringEquiv (R := ↥(compositum K') ⊗[K] T)
      (((Algebra.TensorProduct.cancelBaseChange K L L ↥(compositum K') T).symm).trans
        (Algebra.TensorProduct.comm L ↥(compositum K') (L ⊗[K] T))).toRingEquiv
  have hne : Nonempty (Module.Free.ChooseBasisIndex L ↥(compositum K')) :=
    (Module.Free.chooseBasis L ↥(compositum K')).index_nonempty
  exact IsRegularRing.of_basis (L ⊗[K] T) ((L ⊗[K] T) ⊗[L] ↥(compositum K'))
    ((Module.Free.chooseBasis L ↥(compositum K')).baseChange (L ⊗[K] T))

/-! ## Consequence: geometrically regular formal fibres for *finitely generated* extensions -/

/-- **The G-ring condition automatically upgrades from finite to finitely generated residue
extensions.**  If the Noetherian local ring `A` has geometrically regular formal fibres and `L` is
a field which is *essentially of finite type* over the residue field `κ(𝔭)` of a prime `𝔭`, then
`L ⊗[A] A^∧` is still regular.

This is Stacks Algebra Lemma 10.166.1 ([0381]) transported through
`Algebra.TensorProduct.cancelBaseChange`; it is what Stacks' proof of
[07PV](https://stacks.math.columbia.edu/tag/07PV) needs, since the residue field of the generic
point of the closed fibre of `A[x]` is `κ(𝔭)(x)`. -/
theorem isRegularRing_tensor_localCompletion_essFiniteType
    {A : Type u} [CommRing A] [IsLocalRing A]
    (h : HasGeometricallyRegularFormalFibers A) (𝔭 : Ideal A) [𝔭.IsPrime]
    (L : Type u) [Field L] [Algebra 𝔭.ResidueField L] [Algebra A L]
    [IsScalarTower A 𝔭.ResidueField L] [Algebra.EssFiniteType 𝔭.ResidueField L] :
    IsRegularRing (L ⊗[A] localCompletion A) := by
  have key : IsRegularRing (L ⊗[𝔭.ResidueField] (𝔭.ResidueField ⊗[A] localCompletion A)) := by
    refine isRegularRing_tensor_of_essFiniteType 𝔭.ResidueField L
      (𝔭.ResidueField ⊗[A] localCompletion A) ?_
    intro k' _ _ hfin
    let : Algebra A k' :=
      ((algebraMap 𝔭.ResidueField k').comp (algebraMap A 𝔭.ResidueField)).toAlgebra
    have : IsScalarTower A 𝔭.ResidueField k' := IsScalarTower.of_algebraMap_eq' rfl
    have hreg : IsRegularRing (k' ⊗[A] localCompletion A) := h 𝔭 k' hfin
    exact IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange A 𝔭.ResidueField 𝔭.ResidueField k'
        (localCompletion A)).symm.toRingEquiv
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A 𝔭.ResidueField 𝔭.ResidueField L
      (localCompletion A)).toRingEquiv

attribute [local instance] Polynomial.algebra

/-- The polynomial form of `isRegularRing_tensor_localCompletion_essFiniteType`:
`A^∧[x] ⊗_{A[x]} L` is regular, because `A^∧[x] = A[x] ⊗_A A^∧`
(`Algebra.IsPushout A A[x] A^∧ A^∧[x]`), so the ring in question is `L ⊗_A A^∧`. -/
theorem isRegularRing_polynomial_tensor_localCompletion_essFiniteType
    {A : Type u} [CommRing A] [IsLocalRing A]
    (h : HasGeometricallyRegularFormalFibers A) (𝔭 : Ideal A) [𝔭.IsPrime]
    (L : Type u) [Field L] [Algebra 𝔭.ResidueField L] [Algebra A L]
    [IsScalarTower A 𝔭.ResidueField L] [Algebra.EssFiniteType 𝔭.ResidueField L]
    [Algebra (Polynomial A) L] [IsScalarTower A (Polynomial A) L] :
    IsRegularRing (Polynomial (localCompletion A) ⊗[Polynomial A] L) := by
  have hreg : IsRegularRing (L ⊗[A] localCompletion A) :=
    isRegularRing_tensor_localCompletion_essFiniteType h 𝔭 L
  refine IsRegularRing.of_ringEquiv (R := L ⊗[A] localCompletion A) ?_
  refine RingEquiv.trans (RingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange A (Polynomial A) (Polynomial A) L
      (localCompletion A)).symm.toRingEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := Polynomial A) (A₁ := L))
      (Algebra.IsPushout.equiv A (Polynomial A) (localCompletion A)
        (Polynomial (localCompletion A)))).toRingEquiv)
    (Algebra.TensorProduct.comm (Polynomial A) L (Polynomial (localCompletion A))).toRingEquiv

end DartLean
