module

public import DartLean.Slop.RingTheorems.T_102172.SectionLocalization
public import DartLean.Slop.RingTheorems.T_102172.ChartOrders
public import DartLean.Slop.RingTheorems.T_102172.PencilOrders
public import DartLean.Slop.RingTheorems.T_102172.PencilProjection

@[expose] public section

/-! # Recovering specialized coordinates from normal local orders -/

section

/-! ## Recover integral points from the section order -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

private theorem exists_of_integral_normal_localization
    (V U E : Type*) [CommRing V] [IsDomain V] [CommRing U] [CommRing E]
    [Algebra V U] [Algebra V E] [Algebra U E] [IsScalarTower V U E]
    [Module.IsTorsionFree V U]
    [IsLocalization (Algebra.algebraMapSubmonoid U (nonZeroDivisors V)) E]
    (hN : NormalMaximalLocalizations U) (x : E) (hx : IsIntegral V x) :
    ∃ y : U, algebraMap U E y = x := by
  let M := Algebra.algebraMapSubmonoid U (nonZeroDivisors V)
  have hM : M ≤ nonZeroDivisors U := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_iff_left.mpr fun y hy => ?_
    exact (smul_eq_zero_iff_right (mem_nonZeroDivisors_iff_ne_zero.mp hr)).mp
      (by rwa [Algebra.smul_def])
  let : IsIntegrallyClosedIn U E :=
    isIntegrallyClosedIn_of_normal_maximal_localizations M hM hN
  exact IsIntegrallyClosedIn.isIntegral_iff.mp (hx.tower_top (A := U))

variable {V F : Type*} [CommRing V] [IsDomain V] [Field F] [Algebra V F] [IsFractionRing V F]

/-- A section order with normal maximal local rings contains every integral point of its
generic fibre. -/
theorem CoverSection.exists_specialize_of_isIntegral {n : ℤ} (s : CoverSection V n)
    (hn : 0 < n) (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    (hN : NormalMaximalLocalizations (↥s.Sections)) :
    let j := algebraMap V F
    let t := s.map j
    letI : Algebra V t.Sections := Algebra.compHom _ j
    Function.Injective (mulSection t.ε t.c t.g t.h) →
    Function.Injective (algebraMap F t.Sections) →
    ∀ x : t.Sections, IsIntegral V x → ∃ y : s.Sections, s.specialize j y = x := by
  intro j t hj hF x hx
  let U : Type _ := s.Sections
  let E : Type _ := t.Sections
  let ringU : CommRing U := inferInstanceAs (CommRing s.Sections)
  let ringE : CommRing E := inferInstanceAs (CommRing t.Sections)
  let algVU : Algebra V U := inferInstanceAs (Algebra V s.Sections)
  let algVE : Algebra V E := Algebra.compHom E j
  let algUE : Algebra U E := (s.specialize j).toAlgebra' (fun r x => mul_comm (s.specialize j r) x)
  let tower := @IsScalarTower.of_algebraMap_eq V U E _ _ _ algVU algUE algVE fun r =>
    (s.specialize_algebraMap j r).symm
  have loc := s.isLocalization_specialize (nonZeroDivisors V) (IsFractionRing.injective _ _) hi hj hF
  have tor := torsionFree_sectionAlgebra s.ε s.c s.g s.h s.c_nonneg s.c_degree n
    s.finite_le s.infinity_le hn hi
  exact @exists_of_integral_normal_localization V U E _ _ ringU ringE
    algVU algVE algUE tower tor loc hN x hx

/-- The selected coordinates of an integral point of a normal order take values in the
image of the valuation ring in the generic field. -/
theorem CoverSection.pencilPairCoordinates_mem_range {n : ℕ} (hn : 0 < n)
    (s : CoverSection V (n : ℤ)) (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    (hN : NormalMaximalLocalizations (↥s.Sections)) :
    let j := algebraMap V F
    let t := s.map j
    letI : Algebra V t.Sections := Algebra.compHom _ j
    ∀ (hj : Function.Injective (mulSection t.ε t.c t.g t.h)),
    Function.Injective (algebraMap F t.Sections) →
    ∀ x : t.Sections, IsIntegral V x →
      let p := pencilPairCoordinates n (t.coordinates hj x)
      p.1 ∈ j.range ∧ p.2 ∈ j.range := by
  intro j t hj hF x hx
  obtain ⟨y, rfl⟩ := s.exists_specialize_of_isIntegral (by exact_mod_cast hn) hi hN hj hF x hx
  rw [pencilPairCoordinates_specialize j n s hi hj]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end DartLean.J2JapaneseSection

end

section

/-! ## Integral specialized coordinates lie in the height-one orders -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial J2JapaneseDenominators

variable {A T : Type*} [CommRing A] [CommRing T] [IsDomain T] [Algebra A T]

section NormalOrder

variable {V F : Type*} [CommRing V] [IsDomain V] [Field F] [Algebra V F] [IsFractionRing V F]

private theorem coordinates_mem_range_of_normal_order {n : ℕ} (hn : 0 < n)
    (u : CoverSection V (n : ℤ)) (t : CoverSection F (n : ℤ))
    (i : A →+* V) (f : A →+* F) (hf : (algebraMap V F).comp i = f)
    (ht : u.map (algebraMap V F) = t)
    (hi : Function.Injective (mulSection u.ε u.c u.g u.h))
    (hj : Function.Injective (mulSection t.ε t.c t.g t.h))
    (hN : NormalMaximalLocalizations (↥u.Sections)) (x : t.Sections)
    (hx : ((algebraMap F t.Sections).comp f).IsIntegralElem x) :
    let p := pencilPairCoordinates n (t.coordinates hj x)
    p.1 ∈ (algebraMap V F).range ∧ p.2 ∈ (algebraMap V F).range := by
  subst t
  let t := u.map (algebraMap V F)
  let W : Type _ := t.Sections
  let : CommRing W := inferInstanceAs (CommRing t.Sections)
  let : Algebra V W := Algebra.compHom _ (algebraMap V F)
  have he : (algebraMap V W).comp i = (algebraMap F t.Sections).comp f := by
    change ((algebraMap F t.Sections).comp (algebraMap V F)).comp i =
      (algebraMap F t.Sections).comp f
    rw [RingHom.comp_assoc, hf]
  have hxV : IsIntegral V (show W from x) :=
    RingHom.IsIntegralElem.of_comp (he.symm ▸ hx)
  have hinj := t.algebraMap_injective (by exact_mod_cast hn) hj
  exact u.pencilPairCoordinates_mem_range hn hi hN hj hinj x hxV

end NormalOrder

/-- Over a height-one DVR where the actual section order is normal, the coordinates of an
integral point in the generic section lie in the height-one coefficient order. -/
theorem CoverSection.coordinates_mem_heightOne {n : ℕ} (hn : 0 < n)
    (s : CoverSection A (n : ℤ)) (P : KrullSections.HeightOne T) :
    let V := KrullSections.Loc P
    let j := algebraMap T V
    let i := j.comp (algebraMap A T)
    let u := s.map i
    let F := FractionRing T
    let f := algebraMap A F
    let t := s.map f
    letI : Algebra A t.Sections := Algebra.compHom _ f
    ∀ (_hi : Function.Injective (mulSection u.ε u.c u.g u.h))
      (hj : Function.Injective (mulSection t.ε t.c t.g t.h)),
      (NormalMaximalLocalizations (↥u.Sections)) →
      ∀ x : t.Sections, IsIntegral A x →
        let p := pencilPairCoordinates n (t.coordinates hj x)
        p.1 ∈ heightOneOrder P ∧ p.2 ∈ heightOneOrder P := by
  intro V j i u F f t hi hj hN x hx
  let : Algebra V F := IsLocalization.localizationAlgebraOfSubmonoidLe V F P.val.primeCompl
    (nonZeroDivisors T) P.val.primeCompl_le_nonZeroDivisors
  let : IsScalarTower T V F := IsLocalization.localization_isScalarTower_of_submonoid_le
    V F P.val.primeCompl (nonZeroDivisors T) P.val.primeCompl_le_nonZeroDivisors
  let : IsFractionRing V F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.val.primeCompl V F
  let g := algebraMap V F
  let v := u.map g
  have heq : g.comp i = f := by
    ext a
    change g (j (algebraMap A T a)) = f a
    rw [← IsScalarTower.algebraMap_apply T V F]
    rfl
  have he : v = t := (s.map_comp i g).trans (congrArg (fun h => s.map h) heq)
  exact coordinates_mem_range_of_normal_order hn u t i f heq he hi hj hN x hx

end DartLean.J2JapaneseSection

end
