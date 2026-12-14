module

public import DartLean.Slop.RingTheorems.T_102172.Certificate
public import DartLean.Slop.RingTheorems.T_102172.SectionLocalization

@[expose] public section

/-! # Integrality from height-one orders -/

section

/-! ## Integrality of glued sections over a Krull base -/

namespace DartLean.J2JapaneseDenominators

open Polynomial

variable {A C : Type*} [CommRing A] [IsDomain A] [CommRing C] [Algebra A C]
  [Algebra (FractionRing A) C] [IsScalarTower A (FractionRing A) C]
  [Module.Finite (FractionRing A) C] [IsReduced C]

/-- Integrality can be tested at the height-one orders in a finite reduced generic algebra. -/
theorem isIntegral_of_heightOneOrders_reduced (hA : IsKrullDomainPred A)
    {x : C} (hx : ∀ P : KrullSections.HeightOne A, IsIntegral (heightOneOrder P) x) :
    IsIntegral A x := by
  classical
  let K := FractionRing A
  let : IsArtinianRing C := isArtinian_of_tower K inferInstance
  let (m : MaximalSpectrum C) : Field (C ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let : Fintype (MaximalSpectrum C) := Fintype.ofFinite _
  have hi (m : MaximalSpectrum C) : IsIntegral A (Ideal.Quotient.mk m.asIdeal x) := by
    let j := IsScalarTower.toAlgHom (FractionRing A) C (C ⧸ m.asIdeal)
    let : Module.Finite K (C ⧸ m.asIdeal) :=
      Module.Finite.of_surjective j.toLinearMap Ideal.Quotient.mk_surjective
    apply isIntegral_of_heightOneOrders hA
    intro P
    exact (hx P).map (IsScalarTower.toAlgHom (heightOneOrder P) C (C ⧸ m.asIdeal))
  choose p hp ha using hi
  refine ⟨∏ m, p m, monic_prod_of_monic _ p fun m _ => hp m, ?_⟩
  apply (IsArtinianRing.equivPi C).injective
  apply _root_.funext
  intro m
  rw [IsArtinianRing.equivPi_apply, map_zero]
  let j := IsScalarTower.toAlgHom A C (C ⧸ m.asIdeal)
  change j.toRingHom ((∏ m, p m).eval₂ (algebraMap A C) x) = 0
  rw [hom_eval₂]
  change eval₂ ((algebraMap C (C ⧸ m.asIdeal)).comp (algebraMap A C)) _ _ = 0
  rw [← IsScalarTower.algebraMap_eq A C (C ⧸ m.asIdeal)]
  change eval₂RingHom (algebraMap A (C ⧸ m.asIdeal)) (j x) (∏ m, p m) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (ha m)

end DartLean.J2JapaneseDenominators

namespace DartLean.J2JapaneseSection

open J2JapaneseDenominators LaurentPolynomial

variable {A : Type*} [CommRing A] [IsDomain A]

private theorem integral_finite_image {V U W : Type*} [CommRing V] [CommRing U] [CommRing W]
    [Algebra V U] [Algebra V W] [Module.Finite V U]
    (q : U →+* W) (hq : q.comp (algebraMap V U) = algebraMap V W) (x : U) :
    IsIntegral V (q x) := by
  have hx : (algebraMap V U).IsIntegralElem x := IsIntegral.of_finite V x
  have h := hx.map q
  rw [hq] at h
  exact h

omit [IsDomain A] in
private theorem isIntegral_specialize_of_noetherian_order
    {V K : Type*} [CommRing V] [CommRing K] [IsNoetherianRing V]
    [Algebra A V] [Algebra A K] [Algebra V K] [IsScalarTower A V K]
    {n : ℤ} (s : CoverSection A n) :
    let u := s.map (algebraMap A V)
    let t := s.map (algebraMap A K)
    letI : Algebra V t.Sections := Algebra.compHom _ (algebraMap V K)
    Function.Injective (mulSection u.ε u.c u.g u.h) →
      ∀ x : s.Sections, IsIntegral V (s.specialize (algebraMap A K) x) := by
  intro u t hi x
  let U : Type _ := u.Sections
  let W : Type _ := t.Sections
  let ringU : CommRing U := SubringClass.toCommRing u.Sections
  let ringW : CommRing W := SubringClass.toCommRing t.Sections
  let algVU : Algebra V U := Subalgebra.algebra u.Sections
  let finVU := finite_sectionAlgebra u.ε u.c u.g u.h u.c_nonneg u.c_degree n
    u.finite_le u.infinity_le hi
  let i := algebraMap A V
  let y : U := s.specialize i x
  let j := algebraMap V K
  have hji : j.comp i = algebraMap A K := (IsScalarTower.algebraMap_eq A V K).symm
  have he : u.map j = t := (s.map_comp i j).trans (congrArg (fun f => s.map f) hji)
  let e := CoverSection.congrSections he
  let algVW : Algebra V W := Algebra.compHom _ j
  let q : U →+* W := e.toRingHom.comp (u.specialize j)
  have hq : q.comp (algebraMap V U) = algebraMap V W := by
    apply RingHom.ext
    intro a
    change e (u.specialize j (algebraMap V u.Sections a)) = algebraMap K t.Sections (j a)
    rw [u.specialize_algebraMap, e.commutes]
  have hx := @integral_finite_image V U W _ ringU ringW algVU algVW finVU q hq y
  have h : q y = s.specialize (algebraMap A K) x := s.specialize_comp_of_eq j (algebraMap A K) hji x
  change IsIntegral V (s.specialize (algebraMap A K) x)
  rw [← h]
  exact hx

private theorem isIntegral_specialize_of_finite_order {n : ℤ} (s : CoverSection A n)
    (hA : IsKrullDomainPred A) (P : KrullSections.HeightOne A) :
    let V := heightOneOrder P
    let u := s.map (algebraMap A V)
    let K := FractionRing A
    let t := s.map (algebraMap A K)
    letI : Algebra V t.Sections := Algebra.compHom _ (algebraMap V K)
    Function.Injective (mulSection u.ε u.c u.g u.h) →
      ∀ x : s.Sections, IsIntegral V (s.specialize (algebraMap A K) x) := by
  intro V u K t hi x
  let : IsPrincipalIdealRing V := isPrincipalIdealRing_heightOneOrder hA P
  exact isIntegral_specialize_of_noetherian_order (A := A) (V := V) (K := K) s hi x

/-- Every glued section is integral after embedding it in the finite reduced generic fibre.
Finiteness at each height-one order suffices even if the global row kernel is not finite. -/
theorem CoverSection.isIntegral_specialize_generic {n : ℤ} (s : CoverSection A n)
    (hA : IsKrullDomainPred A)
    (hlocal : ∀ P : KrullSections.HeightOne A,
      let t := s.map (algebraMap A (heightOneOrder P))
      Function.Injective (mulSection t.ε t.c t.g t.h)) :
    let K := FractionRing A
    let t := s.map (algebraMap A K)
    letI : Algebra A t.Sections := Algebra.compHom _ (algebraMap A K)
    Module.Finite K t.Sections → IsReduced t.Sections →
    ∀ x : s.Sections, IsIntegral A (s.specialize (algebraMap A K) x) := by
  intro K t hfinite hred x
  let G : Type _ := t.Sections
  let : CommRing G := SubringClass.toCommRing t.Sections
  let : Algebra K G := Subalgebra.algebra t.Sections
  let : Algebra A G := Algebra.compHom _ (algebraMap A K)
  let : IsScalarTower A K G := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite K G := hfinite
  let : IsReduced G := hred
  let w : G := s.specialize (algebraMap A K) x
  change IsIntegral A w
  refine isIntegral_of_heightOneOrders_reduced (C := G) hA ?_
  intro P
  exact isIntegral_specialize_of_finite_order s hA P (hlocal P) x

end DartLean.J2JapaneseSection

end
