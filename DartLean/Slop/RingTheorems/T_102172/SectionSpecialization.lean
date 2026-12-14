module

public import DartLean.Slop.RingTheorems.T_102172.SectionAlgebra
public import TauCeti.RingTheory.Regular.RegularSequence

@[expose] public section

/-! # Coefficient specialization of section algebras -/

section

/-! ## Specialization of the glued chart rings -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

/-- Apply the base ring map to the coefficients of a Laurent polynomial. -/
noncomputable abbrev mapLaurent : LaurentPolynomial A →+* LaurentPolynomial B :=
  AddMonoidAlgebra.mapRingHom ℤ f

theorem mapLaurent_C (a : A) : mapLaurent f (C a) = C (f a) :=
  AddMonoidAlgebra.mapRingHom_single f 0 a

theorem mapLaurent_T (i : ℤ) : mapLaurent f (T i) = T i := by
  change mapLaurent f (AddMonoidAlgebra.single i 1) = AddMonoidAlgebra.single i 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

private theorem mapLaurent_smul (a : A) (p : LaurentPolynomial A) :
    mapLaurent f (a • p) = f a • mapLaurent f p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change mapLaurent f (C a) * _ = C (f a) * _
  rw [mapLaurent_C]

theorem mapLaurent_supported {U : Set ℤ} {p : LaurentPolynomial A}
    (hp : p ∈ supported A U) : mapLaurent f p ∈ supported B U := by
  rw [mem_supported] at hp ⊢
  intro k hk
  rw [AddMonoidAlgebra.coeff_mapRingHom, hp k hk, map_zero]

/-- Apply the coefficient map on the quadratic overlap. -/
noncomputable def mapCoverOverlap (ε : A) (c : LaurentPolynomial A) :
    Overlap ε c →+* Overlap (f ε) (mapLaurent f c) where
  toFun x := ⟨mapLaurent f x.re, mapLaurent f x.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_add' x y := QuadraticAlgebra.ext (map_add _ x.re y.re) (map_add _ x.im y.im)
  map_mul' _ _ := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul]
    · simp only [QuadraticAlgebra.im_mul, map_add, map_mul, map_neg]
      change _ + -mapLaurent f (C ε) * _ * _ = _ + -C (f ε) * _ * _
      rw [mapLaurent_C]

private theorem mapCoverOverlap_re (ε : A) (c : LaurentPolynomial A) (x : Overlap ε c) :
    (mapCoverOverlap f ε c x).re = mapLaurent f x.re := rfl

private theorem mapCoverOverlap_im (ε : A) (c : LaurentPolynomial A) (x : Overlap ε c) :
    (mapCoverOverlap f ε c x).im = mapLaurent f x.im := rfl

private theorem mapCoverOverlap_section (ε : A) (c g h : LaurentPolynomial A) :
    mapCoverOverlap f ε c (sectionEquation ε c g h) =
      sectionEquation (f ε) (mapLaurent f c) (mapLaurent f g) (mapLaurent f h) := by
  apply QuadraticAlgebra.ext
  · rw [mapCoverOverlap_re]
    change mapLaurent f (h + ε • g) = mapLaurent f h + f ε • mapLaurent f g
    rw [map_add, mapLaurent_smul]
  · exact mapCoverOverlap_im f ε c _


/-- The Laurent presentation of a section in twist `n`. -/
structure CoverSection (A : Type*) [CommRing A] (n : ℤ) where
  ε : A
  c : LaurentPolynomial A
  g : LaurentPolynomial A
  h : LaurentPolynomial A
  c_nonneg : c ∈ supported A (Set.Ici 0)
  c_degree : c ∈ supported A (Set.Iic 3)
  g_nonneg : g ∈ supported A (Set.Ici 0)
  g_degree : g ∈ supported A (Set.Iic (n - 2))
  h_nonneg : h ∈ supported A (Set.Ici 0)
  h_degree : h ∈ supported A (Set.Iic n)

namespace CoverSection

variable {n : ℤ} (s : CoverSection A n)

theorem finite_le : finiteChart A ≤ (finiteChart A).comap (mulSection s.ε s.c s.g s.h) :=
  finiteChart_le_comap s.ε s.c_nonneg s.g_nonneg s.h_nonneg

theorem infinity_le :
    infinityChart A n ≤ (infinityChart A 0).comap (mulSection s.ε s.c s.g s.h) :=
  infinityChart_le_comap s.ε s.c_degree s.g_degree s.h_degree

/-- Apply the base change to the equations, preserving their support bounds. -/
noncomputable abbrev map : CoverSection B n where
  ε := f s.ε
  c := mapLaurent f s.c
  g := mapLaurent f s.g
  h := mapLaurent f s.h
  c_nonneg := mapLaurent_supported f s.c_nonneg
  c_degree := mapLaurent_supported f s.c_degree
  g_nonneg := mapLaurent_supported f s.g_nonneg
  g_degree := mapLaurent_supported f s.g_degree
  h_nonneg := mapLaurent_supported f s.h_nonneg
  h_degree := mapLaurent_supported f s.h_degree

/-- The glued section ring for these equations. -/
noncomputable abbrev Sections :=
  sectionAlgebra s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le

private noncomputable abbrev finiteRing := finiteChartAlgebra s.ε s.c s.c_nonneg
private noncomputable abbrev infinityRing := infinityChartAlgebra s.ε s.c s.c_degree
private noncomputable abbrev finiteIdeal := Ideal.span {finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le}
private noncomputable abbrev infinityIdeal :=
  Ideal.span {infinityEquation s.ε s.c s.g s.h s.c_degree n s.infinity_le}
private noncomputable abbrev overlapIdeal := Ideal.span {sectionEquation s.ε s.c s.g s.h}

private noncomputable def finiteMap : s.finiteRing →+* (s.map f).finiteRing :=
  (mapCoverOverlap f s.ε s.c).comp s.finiteRing.val.toRingHom |>.codRestrict _ fun x => by
    have hx : (x.val.re ∈ supported A (Set.Ici 0)) ∧ (x.val.im ∈ supported A (Set.Ici 0)) :=
      x.property
    exact ⟨mapLaurent_supported f hx.1, mapLaurent_supported f hx.2⟩

private noncomputable def infinityMap : s.infinityRing →+* (s.map f).infinityRing :=
  (mapCoverOverlap f s.ε s.c).comp s.infinityRing.val.toRingHom |>.codRestrict _ fun x => by
    have hx : (x.val.re ∈ supported A (Set.Iic 0)) ∧ (x.val.im ∈ supported A (Set.Iic (-0 - 2))) :=
      x.property
    exact ⟨mapLaurent_supported f hx.1, mapLaurent_supported f hx.2⟩

private theorem finiteMap_ideal : s.finiteIdeal ≤ (s.map f).finiteIdeal.comap (s.finiteMap f) := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change _ ∈ (s.map f).finiteIdeal
  convert Ideal.mem_span_singleton_self (finiteEquation _ _ _ _ (s.map f).c_nonneg (s.map f).finite_le)
  exact Subtype.ext (mapCoverOverlap_section f s.ε s.c s.g s.h)

private theorem infinityMap_ideal :
    s.infinityIdeal ≤ (s.map f).infinityIdeal.comap (s.infinityMap f) := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change _ ∈ (s.map f).infinityIdeal
  convert Ideal.mem_span_singleton_self
    (infinityEquation _ _ _ _ (s.map f).c_degree n (s.map f).infinity_le)
  apply Subtype.ext
  apply QuadraticAlgebra.ext
  · change mapLaurent f (T (-n) * (s.h + s.ε • s.g)) =
      T (-n) * (mapLaurent f s.h + f s.ε • mapLaurent f s.g)
    rw [map_mul, mapLaurent_T, map_add, mapLaurent_smul]
  · change mapLaurent f (T (-n) * s.g) = T (-n) * mapLaurent f s.g
    rw [map_mul, mapLaurent_T]

private theorem overlapMap_ideal :
    s.overlapIdeal ≤ (s.map f).overlapIdeal.comap (mapCoverOverlap f s.ε s.c) := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change _ ∈ (s.map f).overlapIdeal
  rw [mapCoverOverlap_section]
  exact Ideal.mem_span_singleton_self _

private def quotientMap {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (g : R →+* S) (hg : I ≤ J.comap g) : R ⧸ I →+* S ⧸ J :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp g) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hg hx)

private noncomputable abbrev finiteQuotMap :=
  quotientMap (s.finiteMap f) (s.finiteMap_ideal f)

private noncomputable abbrev infinityQuotMap :=
  quotientMap (s.infinityMap f) (s.infinityMap_ideal f)

private noncomputable abbrev overlapQuotMap :=
  quotientMap (mapCoverOverlap f s.ε s.c) (s.overlapMap_ideal f)

private noncomputable abbrev finiteRestriction :=
  chartRestriction s.finiteRing s.finiteIdeal s.overlapIdeal
    (finiteEquation_le_overlap s.ε s.c s.g s.h s.c_nonneg s.finite_le)

private noncomputable abbrev infinityRestriction :=
  chartRestriction s.infinityRing s.infinityIdeal s.overlapIdeal
    (infinityEquation_le_overlap s.ε s.c s.g s.h s.c_degree n s.infinity_le)

private theorem finite_square (x : s.finiteRing ⧸ s.finiteIdeal) :
    (s.map f).finiteRestriction (s.finiteQuotMap f x) = s.overlapQuotMap f (s.finiteRestriction x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem infinity_square (x : s.infinityRing ⧸ s.infinityIdeal) :
    (s.map f).infinityRestriction (s.infinityQuotMap f x) =
      s.overlapQuotMap f (s.infinityRestriction x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Specialize an actual glued section by applying the ring map on each chart. -/
@[no_expose] noncomputable def specialize : s.Sections →+* (s.map f).Sections :=
  ((s.finiteQuotMap f).prodMap (s.infinityQuotMap f)).comp s.Sections.val.toRingHom
    |>.codRestrict _ fun x => by
      change (s.map f).finiteRestriction (s.finiteQuotMap f x.val.1) =
        (s.map f).infinityRestriction (s.infinityQuotMap f x.val.2)
      rw [s.finite_square f, s.infinity_square f]
      exact congrArg (s.overlapQuotMap f) x.property

/-- The window-valued connecting map of the glued section ring. -/
noncomputable abbrev coordinates (hi : Function.Injective (mulSection s.ε s.c s.g s.h)) :=
  algebraSectionCoordinates s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le hi

private theorem preimage_eq {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {m : M →ₗ[A] N} {U V : Submodule A N}
    (hi : Function.Injective m) (x : Compatible m U V) (z : M)
    (hz : m z = difference U V x.val) : preimage m hi U V x = z := by
  let e := LinearEquiv.ofBijective m.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict m⟩
  apply e.injective
  change e (e.symm ⟨difference U V x.val, x.property⟩) = e z
  rw [e.apply_symm_apply]
  exact Subtype.ext hz.symm

private theorem coordinates_of_representatives
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h)) (x : s.Sections)
    (a : s.finiteRing) (b : s.infinityRing) (z : LaurentPolynomial A × LaurentPolynomial A)
    (ha : Ideal.Quotient.mk s.finiteIdeal a = x.val.1)
    (hb : Ideal.Quotient.mk s.infinityIdeal b = x.val.2)
    (hz : mulSection s.ε s.c s.g s.h z =
      overlapCoordinates s.ε s.c a.val - overlapCoordinates s.ε s.c b.val) :
    (s.coordinates hi x).val =
      (cut (Set.Ioo (-n) 0) z.1, cut (Set.Ioo (-n - 2) 0) z.2) := by
  let m := mulSection s.ε s.c s.g s.h
  let w : Compatible m (finiteChart A) (infinityChart A 0) :=
    ⟨(finiteChartCoordinates s.ε s.c s.c_nonneg a,
      infinityChartCoordinates s.ε s.c s.c_degree b), ⟨z, hz⟩⟩
  let e := sectionAlgebraEquiv s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
  let E := sectionsEquiv m s.finite_le s.infinity_le
  have he : e x = Submodule.Quotient.mk w := by
    apply E.injective
    have he' : E (e x) =
        ⟨productQuotientCoordinates s.ε s.c s.g s.h s.c_nonneg s.c_degree n
          s.finite_le s.infinity_le x.val,
          (mem_sectionAlgebra_iff s.ε s.c s.g s.h s.c_nonneg s.c_degree n
            s.finite_le s.infinity_le x.val).mp x.property⟩ :=
      E.apply_symm_apply _
    rw [he']
    apply Subtype.ext
    apply Prod.ext
    · change quotientCoordinates (finiteChartCoordinates s.ε s.c s.c_nonneg) s.finiteIdeal
        (chartEquation m s.finite_le).range (finiteChartEquation_range s.ε s.c s.g s.h s.c_nonneg s.finite_le) x.val.1 =
        Submodule.Quotient.mk (finiteChartCoordinates s.ε s.c s.c_nonneg a)
      rw [← ha, quotientCoordinates_mk]
      rfl
    · change quotientCoordinates (infinityChartCoordinates s.ε s.c s.c_degree) s.infinityIdeal
        (chartEquation m s.infinity_le).range
        (infinityChartEquation_range s.ε s.c s.g s.h s.c_degree n s.infinity_le) x.val.2 =
        Submodule.Quotient.mk (infinityChartCoordinates s.ε s.c s.c_degree b)
      rw [← hb, quotientCoordinates_mk]
      rfl
  change ((windowRepresentative n) (boundary m hi s.finite_le s.infinity_le (e x))).val = _
  rw [he]
  change ((windowRepresentative n) ((finiteChart A ⊔ infinityChart A n).mkQ
    (preimage m hi _ _ w))).val = _
  rw [preimage_eq hi w z hz]
  rfl

private theorem mapLaurent_cut (U : Set ℤ) (p : LaurentPolynomial A) :
    mapLaurent f (cut U p) = cut U (mapLaurent f p) := by
  apply LaurentPolynomial.ext
  intro k
  rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_cut, coeff_cut, AddMonoidAlgebra.coeff_mapRingHom]
  split_ifs <;> simp

/-- The connecting map commutes with coefficient specialization when both equations are regular. -/
theorem coordinates_specialize
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    (hj : Function.Injective (mulSection (s.map f).ε (s.map f).c (s.map f).g (s.map f).h))
    (x : s.Sections) :
    ((s.map f).coordinates hj (s.specialize f x)).val =
      (mapLaurent f (s.coordinates hi x).val.1, mapLaurent f (s.coordinates hi x).val.2) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val.1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.val.2
  have he : s.finiteRestriction (Ideal.Quotient.mk s.finiteIdeal a) =
      s.infinityRestriction (Ideal.Quotient.mk s.infinityIdeal b) := by
    rw [ha, hb]
    exact x.property
  change Ideal.Quotient.mk s.overlapIdeal a.val = Ideal.Quotient.mk s.overlapIdeal b.val at he
  rw [Ideal.Quotient.eq, mem_overlapEquation_iff, LinearMap.mem_range] at he
  obtain ⟨z, hz⟩ := he
  rw [map_sub] at hz
  have hm : mulSection (s.map f).ε (s.map f).c (s.map f).g (s.map f).h
      (mapLaurent f z.1, mapLaurent f z.2) =
      overlapCoordinates (s.map f).ε (s.map f).c (s.finiteMap f a).val -
        overlapCoordinates (s.map f).ε (s.map f).c (s.infinityMap f b).val := by
    rw [mulSection_apply] at hz ⊢
    apply Prod.ext
    · have h := congrArg (fun w : LaurentPolynomial A × LaurentPolynomial A =>
          mapLaurent f w.1) hz
      change mapLaurent f ((s.h + s.ε • s.g) * z.1 + (s.c * s.g) * z.2) =
        mapLaurent f (a.val.re - b.val.re) at h
      change _ = mapLaurent f a.val.re - mapLaurent f b.val.re
      simpa only [map_add, map_sub, map_mul, mapLaurent_smul] using h
    · have h := congrArg (fun w : LaurentPolynomial A × LaurentPolynomial A =>
          mapLaurent f w.2) hz
      change mapLaurent f (s.g * z.1 + s.h * z.2) =
        mapLaurent f (a.val.im - b.val.im) at h
      change _ = mapLaurent f a.val.im - mapLaurent f b.val.im
      simpa only [map_add, map_sub, map_mul] using h
  have ha' : Ideal.Quotient.mk (s.map f).finiteIdeal (s.finiteMap f a) =
      (s.specialize f x).val.1 := by
    change s.finiteQuotMap f (Ideal.Quotient.mk s.finiteIdeal a) = s.finiteQuotMap f x.val.1
    rw [ha]
  have hb' : Ideal.Quotient.mk (s.map f).infinityIdeal (s.infinityMap f b) =
      (s.specialize f x).val.2 := by
    change s.infinityQuotMap f (Ideal.Quotient.mk s.infinityIdeal b) = s.infinityQuotMap f x.val.2
    rw [hb]
  rw [s.coordinates_of_representatives hi x a b z ha hb hz,
    (s.map f).coordinates_of_representatives hj _ _ _ _ ha' hb' hm,
    mapLaurent_cut, mapLaurent_cut]

/-- The specialization of a scalar is the scalar obtained by changing its base. -/
theorem specialize_algebraMap (a : A) :
    s.specialize f (algebraMap A s.Sections a) =
      algebraMap B (s.map f).Sections (f a) := by
  have he : mapCoverOverlap f s.ε s.c (algebraMap A (Overlap s.ε s.c) a) =
      algebraMap B (Overlap (s.map f).ε (s.map f).c) (f a) :=
    QuadraticAlgebra.ext (mapLaurent_C f a) (map_zero _)
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (Ideal.Quotient.mk (s.map f).finiteIdeal)
      (Subtype.ext he : s.finiteMap f (algebraMap A s.finiteRing a) =
        algebraMap B (s.map f).finiteRing (f a))
  · exact congrArg (Ideal.Quotient.mk (s.map f).infinityIdeal)
      (Subtype.ext he : s.infinityMap f (algebraMap A s.infinityRing a) =
        algebraMap B (s.map f).infinityRing (f a))

/-- Specialization along an algebra map, viewed as an algebra homomorphism over the base. -/
@[no_expose] noncomputable def specializeₐ [Algebra A B] :
    letI : Algebra A (s.map (algebraMap A B)).Sections := Algebra.compHom _ (algebraMap A B)
    s.Sections →ₐ[A] (s.map (algebraMap A B)).Sections :=
  letI : Algebra A (s.map (algebraMap A B)).Sections := Algebra.compHom _ (algebraMap A B)
  { s.specialize (algebraMap A B) with
    commutes' := s.specialize_algebraMap (algebraMap A B) }

private theorem scalar_of_mem_both_charts {w : LaurentPolynomial A × LaurentPolynomial A}
    (hw : w ∈ finiteChart A ⊓ infinityChart A 0) : w = (C (w.1.coeff 0), 0) := by
  apply Prod.ext
  · apply LaurentPolynomial.ext
    intro k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [mem_supported.mp hw.1.1 k (by change ¬ 0 ≤ k; omega), C_apply, ite_eq_right hk.ne]
    · rw [C_apply, ite_eq_left rfl]
    · rw [mem_supported.mp hw.2.1 k (by change ¬ k ≤ 0; omega), C_apply,
        ite_eq_right hk.ne']
  · apply LaurentPolynomial.ext
    intro k
    change w.2.coeff k = 0
    by_cases hk : 0 ≤ k
    · exact mem_supported.mp hw.2.2 k (by change ¬ k ≤ -(0 : ℤ) - 2; omega)
    · exact mem_supported.mp hw.1.2 k hk

private theorem sectionAlgebraEquiv_scalar (a : A)
    (w : ↥(finiteChart A ⊓ infinityChart A 0)) (hw : w.val = (C a, 0)) :
    let m := mulSection s.ε s.c s.g s.h
    sectionAlgebraEquiv s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
      (algebraMap A s.Sections a) = toSections m s.finite_le s.infinity_le w := by
  let m := mulSection s.ε s.c s.g s.h
  let e := sectionAlgebraEquiv s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
  let E := sectionsEquiv m s.finite_le s.infinity_le
  change e (algebraMap A s.Sections a) = _
  apply E.injective
  have he' : E (e (algebraMap A s.Sections a)) =
      ⟨productQuotientCoordinates s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
        (algebraMap A s.Sections a).val,
        (mem_sectionAlgebra_iff s.ε s.c s.g s.h s.c_nonneg s.c_degree n
          s.finite_le s.infinity_le _).mp (algebraMap A s.Sections a).property⟩ :=
    E.apply_symm_apply _
  rw [he']
  apply Subtype.ext
  apply Prod.ext
  · change quotientCoordinates (finiteChartCoordinates s.ε s.c s.c_nonneg) s.finiteIdeal
      (chartEquation m s.finite_le).range (finiteChartEquation_range s.ε s.c s.g s.h s.c_nonneg s.finite_le)
      (Ideal.Quotient.mk s.finiteIdeal (algebraMap A s.finiteRing a)) =
        (chartEquation m s.finite_le).range.mkQ ⟨w.val, w.property.1⟩
    rw [quotientCoordinates_mk]
    congr 1
    exact Subtype.ext hw.symm
  · change quotientCoordinates (infinityChartCoordinates s.ε s.c s.c_degree) s.infinityIdeal
      (chartEquation m s.infinity_le).range
      (infinityChartEquation_range s.ε s.c s.g s.h s.c_degree n s.infinity_le)
      (Ideal.Quotient.mk s.infinityIdeal (algebraMap A s.infinityRing a)) =
        (chartEquation m s.infinity_le).range.mkQ ⟨w.val, w.property.2⟩
    rw [quotientCoordinates_mk]
    congr 1
    exact Subtype.ext hw.symm

/-- A zero connecting class is the restriction of a single base scalar. -/
theorem eq_scalar_of_coordinates_eq_zero
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    {x : s.Sections} (hx : s.coordinates hi x = 0) :
    ∃ a : A, algebraMap A s.Sections a = x := by
  let e := sectionAlgebraEquiv s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
  have hh : e x ∈ (sectionCoordinates s.ε hi s.finite_le s.infinity_le).ker := hx
  rw [ker_sectionCoordinates] at hh
  obtain ⟨w, hw⟩ := hh
  let a := w.val.1.coeff 0
  have hs : w.val = (C a, 0) := scalar_of_mem_both_charts w.property
  exact ⟨a, e.injective ((s.sectionAlgebraEquiv_scalar a w hs).trans hw)⟩

private noncomputable def scalarInCharts (a : A) : ↥(finiteChart A ⊓ infinityChart A 0) :=
  ⟨(C a, 0), (finiteChartAlgebra s.ε s.c s.c_nonneg).algebraMap_mem a,
    (infinityChartAlgebra s.ε s.c s.c_degree).algebraMap_mem a⟩

/-- In a positive twist, scalars inject into the section algebra when its equation is regular. -/
theorem algebraMap_injective (hn : 0 < n)
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h)) :
    Function.Injective (algebraMap A s.Sections) := by
  intro a b hab
  let e := sectionAlgebraEquiv s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
  have h := congrArg e hab
  change sectionAlgebraEquiv s.ε s.c s.g s.h s.c_nonneg s.c_degree n s.finite_le s.infinity_le
    (algebraMap A s.Sections a) = _ at h
  rw [s.sectionAlgebraEquiv_scalar a (s.scalarInCharts a) rfl,
    s.sectionAlgebraEquiv_scalar b (s.scalarInCharts b) rfl] at h
  have h' := (toSections_injective _ hi s.finite_le s.infinity_le (disjoint_charts n hn)) h
  have h'' := congrArg (fun w : ↥(finiteChart A ⊓ infinityChart A 0) => w.val.1.coeff 0) h'
  simpa only [scalarInCharts, C_apply, eq_self, ite_true] using h''

private theorem eq_zero_of_specialize (hf : Function.Injective f)
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    (hj : Function.Injective (mulSection (s.map f).ε (s.map f).c (s.map f).g (s.map f).h))
    (hB : Function.Injective (algebraMap B (s.map f).Sections))
    (x : s.Sections) (hx : s.specialize f x = 0) : x = 0 := by
  have h := s.coordinates_specialize f hi hj x
  rw [hx, map_zero] at h
  have hmap : Function.Injective (mapLaurent f) := by
    intro u v huv
    apply LaurentPolynomial.ext
    intro k
    apply hf
    exact congrArg (fun q : LaurentPolynomial B => q.coeff k) huv
  have he : s.coordinates hi x = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · apply hmap
      change mapLaurent f _ = mapLaurent f 0
      rw [map_zero]
      exact (congrArg Prod.fst h).symm
    · apply hmap
      change mapLaurent f _ = mapLaurent f 0
      rw [map_zero]
      exact (congrArg Prod.snd h).symm
  obtain ⟨a, rfl⟩ := s.eq_scalar_of_coordinates_eq_zero hi he
  rw [s.specialize_algebraMap f, ← map_zero (algebraMap B (s.map f).Sections)] at hx
  rw [← map_zero f] at hx
  rw [hf (hB hx), map_zero]
/-- The specialization of a regular section along an injective coefficient map is injective
when the target contains the coefficient ring faithfully. -/
theorem specialize_injective (hf : Function.Injective f)
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    (hj : Function.Injective (mulSection (s.map f).ε (s.map f).c (s.map f).g (s.map f).h))
    (hB : Function.Injective (algebraMap B (s.map f).Sections)) :
    Function.Injective (s.specialize f) := by
  let G : s.Sections →+* (s.map f).Sections := s.specialize f
  intro x y he
  have hh : G (x - y) = 0 := by
    have H := G.map_add (x - y) y
    have heq : G (x - y + y) = G x := congrArg G (sub_add_cancel x y)
    exact add_right_cancel (H.symm.trans (heq.trans (he.trans (zero_add (G y)).symm)))
  exact sub_eq_zero.mp (s.eq_zero_of_specialize f hf hi hj hB (x - y) hh)

section Composition

variable {C' : Type*} [CommRing C'] (j : B →+* C')

private theorem mapLaurent_comp (p : LaurentPolynomial A) :
    mapLaurent j (mapLaurent f p) = mapLaurent (j.comp f) p := by
  apply LaurentPolynomial.ext
  intro k
  simp only [AddMonoidAlgebra.coeff_mapRingHom, RingHom.comp_apply]

/-- Successive coefficient changes give the section of the composite map. -/
theorem map_comp : (s.map f).map j = s.map (j.comp f) := by
  cases s
  dsimp only [map]
  congr 1 <;> exact mapLaurent_comp f j _

/-- Identify the section algebras of equal Laurent presentations. -/
noncomputable def congrSections {u v : CoverSection A n} (h : u = v) :
    u.Sections ≃ₐ[A] v.Sections := by
  subst v
  exact AlgEquiv.refl

/-- Equal presentations have the same Laurent connecting map. -/
theorem coordinates_congrSections {u v : CoverSection A n} (h : u = v)
    (hi : Function.Injective (mulSection u.ε u.c u.g u.h))
    (hj : Function.Injective (mulSection v.ε v.c v.g v.h)) (x : u.Sections) :
    v.coordinates hj (congrSections h x) = u.coordinates hi x := by
  subst v
  rfl

private theorem congrSections_ext {u v : CoverSection C' n} (h : u = v)
    (x : u.Sections) (y : v.Sections)
    (a : u.finiteRing) (a' : v.finiteRing) (b : u.infinityRing) (b' : v.infinityRing)
    (ha : Ideal.Quotient.mk u.finiteIdeal a = x.val.1)
    (ha' : Ideal.Quotient.mk v.finiteIdeal a' = y.val.1)
    (hb : Ideal.Quotient.mk u.infinityIdeal b = x.val.2)
    (hb' : Ideal.Quotient.mk v.infinityIdeal b' = y.val.2)
    (hre : a.val.re = a'.val.re) (him : a.val.im = a'.val.im)
    (hre' : b.val.re = b'.val.re) (him' : b.val.im = b'.val.im) :
    congrSections h x = y := by
  subst v
  apply Subtype.ext
  apply Prod.ext
  · have H : a = a' := Subtype.ext (QuadraticAlgebra.ext hre him)
    exact ha.symm.trans (H ▸ ha')
  · have H : b = b' := Subtype.ext (QuadraticAlgebra.ext hre' him')
    exact hb.symm.trans (H ▸ hb')

/-- Specializing a section twice agrees with specialization along the composite ring map. -/
theorem specialize_comp (x : s.Sections) :
    congrSections (s.map_comp f j) ((s.map f).specialize j (s.specialize f x)) =
      s.specialize (j.comp f) x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val.1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.val.2
  have ha₁ : Ideal.Quotient.mk ((s.map f).map j).finiteIdeal
      ((s.map f).finiteMap j (s.finiteMap f a)) =
        ((s.map f).specialize j (s.specialize f x)).val.1 := by
    change (s.map f).finiteQuotMap j (s.finiteQuotMap f (Ideal.Quotient.mk s.finiteIdeal a)) =
      (s.map f).finiteQuotMap j (s.finiteQuotMap f x.val.1)
    rw [ha]
  have ha₂ : Ideal.Quotient.mk (s.map (j.comp f)).finiteIdeal (s.finiteMap (j.comp f) a) =
      (s.specialize (j.comp f) x).val.1 := by
    change s.finiteQuotMap (j.comp f) (Ideal.Quotient.mk s.finiteIdeal a) =
      s.finiteQuotMap (j.comp f) x.val.1
    rw [ha]
  have hb₁ : Ideal.Quotient.mk ((s.map f).map j).infinityIdeal
      ((s.map f).infinityMap j (s.infinityMap f b)) =
        ((s.map f).specialize j (s.specialize f x)).val.2 := by
    change (s.map f).infinityQuotMap j (s.infinityQuotMap f (Ideal.Quotient.mk s.infinityIdeal b)) =
      (s.map f).infinityQuotMap j (s.infinityQuotMap f x.val.2)
    rw [hb]
  have hb₂ : Ideal.Quotient.mk (s.map (j.comp f)).infinityIdeal (s.infinityMap (j.comp f) b) =
      (s.specialize (j.comp f) x).val.2 := by
    change s.infinityQuotMap (j.comp f) (Ideal.Quotient.mk s.infinityIdeal b) =
      s.infinityQuotMap (j.comp f) x.val.2
    rw [hb]
  exact congrSections_ext (s.map_comp f j) _ _ _ _ _ _ ha₁ ha₂ hb₁ hb₂
    (mapLaurent_comp f j a.val.re) (mapLaurent_comp f j a.val.im)
    (mapLaurent_comp f j b.val.re) (mapLaurent_comp f j b.val.im)

end Composition

end CoverSection

end DartLean.J2JapaneseSection

end

section

/-! ## A section whose row contains the two pencil coefficients and the cuts -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A B : Type*} [CommRing A] [CommRing B]

noncomputable abbrev mono (j : ℤ) (a : A) : LaurentPolynomial A :=
  AddMonoidAlgebra.single j a

private theorem mono_coeff (j k : ℤ) (x : A) :
    (mono j x).coeff k = if j = k then x else 0 :=
  Finsupp.single_apply

private theorem mono_mem {U : Set ℤ} {j : ℤ} (hj : j ∈ U) (x : A) :
    mono j x ∈ supported A U := by
  rw [mem_supported]
  intro k hk
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  rw [mono_coeff, ite_eq_right hjk]

/-- The two surviving coefficients are the constant and top coefficient.
The intermediate coefficients encode the cuts in their given order. -/
noncomputable def pencilPolynomial (cuts : List A) (a b : A) (n : ℕ) :
    LaurentPolynomial A :=
  mono 0 a + mono n (-b) + ∑ i : Fin cuts.length, mono (i.val + 1 : ℤ) cuts[i]

theorem pencilPolynomial_coeff_zero (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n) :
    (pencilPolynomial cuts a b n).coeff 0 = a := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hi (i : Fin cuts.length) : (i.val + 1 : ℤ) ≠ 0 := by omega
  simp only [pencilPolynomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.finsetSum_apply, mono_coeff,
    ite_true, hn0, hi, ite_false, Finset.sum_const_zero, add_zero]

theorem pencilPolynomial_coeff_top (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n) :
    (pencilPolynomial cuts a b n).coeff n = -b := by
  have hn0 : (0 : ℤ) ≠ n := by omega
  have hi (i : Fin cuts.length) : (i.val + 1 : ℤ) ≠ n := by omega
  simp only [pencilPolynomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.finsetSum_apply, mono_coeff,
    ite_true, hn0, hi, ite_false, Finset.sum_const_zero, add_zero, zero_add]

theorem pencilPolynomial_coeff_cut (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n)
    (i : Fin cuts.length) :
    (pencilPolynomial cuts a b n).coeff (i.val + 1 : ℤ) = cuts[i] := by
  have hi₀ : (0 : ℤ) ≠ i.val + 1 := by omega
  have hi₁ : (n : ℤ) ≠ i.val + 1 := by omega
  simp only [pencilPolynomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.finsetSum_apply, mono_coeff,
    hi₀, hi₁, ite_false, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    have hji : (j.val + 1 : ℤ) ≠ i.val + 1 := by
      intro h
      exact hj (Fin.ext (by omega))
    rw [ite_eq_right hji]
  · simp

theorem pencilPolynomial_nonneg (cuts : List A) (a b : A) (n : ℕ) :
    pencilPolynomial cuts a b n ∈ supported A (Set.Ici 0) := by
  refine add_mem (add_mem (mono_mem (by change 0 ≤ (0 : ℤ); omega) _) (mono_mem (by change 0 ≤ (n : ℤ); omega) _))
    (Submodule.sum_mem _ fun i _ => mono_mem ?_ _)
  change 0 ≤ (i.val + 1 : ℤ)
  omega

theorem pencilPolynomial_degree (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n) :
    pencilPolynomial cuts a b n ∈ supported A (Set.Iic (n : ℤ)) := by
  refine add_mem (add_mem (mono_mem (by change (0 : ℤ) ≤ n; omega) _) (mono_mem (by change (n : ℤ) ≤ n; omega) _))
    (Submodule.sum_mem _ fun i _ => mono_mem ?_ _)
  change (i.val + 1 : ℤ) ≤ n
  omega

/-- On a base where the cuts vanish, only the pencil terms survive. -/
theorem map_pencilPolynomial (f : A →+* B) (cuts : List A) (a b : A) (n : ℕ)
    (hf : ∀ i : Fin cuts.length, f cuts[i] = 0) :
    mapLaurent f (pencilPolynomial cuts a b n) = mono 0 (f a) + mono n (-f b) := by
  simp only [pencilPolynomial, mapLaurent, map_add, map_sum, AddMonoidAlgebra.mapRingHom_single,
    map_neg, hf, AddMonoidAlgebra.single_zero, Finset.sum_const_zero, add_zero]

private theorem pairWindow_mem_single {n : ℤ} {j : ℤ}
    (hj : j ∈ Set.Ioo (-n - 2) 0) (x : A) : (0, mono j x) ∈ pairWindow A n :=
  ⟨zero_mem _, mono_mem hj x⟩

private noncomputable def pencilRelationTail (cuts : List A) (u : Fin cuts.length → A) :
    LaurentPolynomial A :=
  ∑ i : Fin cuts.length, mono (-1 - (i.val + 1 : ℤ)) (u i)

private theorem pencilRelationTail_coeff_left (cuts : List A) (u : Fin cuts.length → A) :
    (pencilRelationTail cuts u).coeff (-1) = 0 := by
  simp only [pencilRelationTail, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (-1 - (i.val + 1 : ℤ)) ≠ -1 := by omega
  rw [mono_coeff, ite_eq_right hi]

private theorem pencilRelationTail_coeff_right (cuts : List A) (u : Fin cuts.length → A)
    {n : ℕ} (hn : cuts.length < n) :
    (pencilRelationTail cuts u).coeff (-1 - n) = 0 := by
  simp only [pencilRelationTail, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (-1 - (i.val + 1 : ℤ)) ≠ -1 - n := by omega
  rw [mono_coeff, ite_eq_right hi]

/-- Every pair relation modulo the cuts gives a Laurent row relation over the original ring. -/
theorem exists_pencilRow_relation (cuts : List A) (a b x z : A) {n : ℕ} (hn : cuts.length < n)
    (hx : a * x + b * z ∈ Ideal.ofList cuts) :
    ∃ r : pairWindow A (n : ℤ),
      coefficientRow 0 (pencilPolynomial cuts a b n) r.val = 0 ∧
        r.val.2.coeff (-1) = x ∧ -r.val.2.coeff (-1 - n) = z := by
  rw [Ideal.ofList_eq_span_range_getElem, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨u, hu⟩ := hx
  let r := mono (-1) x + mono (-1 - (n : ℤ)) (-z) +
    pencilRelationTail cuts (fun i => -u i)
  have he (j : ℤ) (hj : j ∈ Set.Ioo (-(n : ℤ) - 2) 0) (x : A) :=
    (pairWindow_mem_single (n := (n : ℤ)) hj x).2
  have hr : r ∈ supported A (Set.Ioo (-(n : ℤ) - 2) 0) := by
    refine add_mem (add_mem (he _ ⟨by omega, by omega⟩ _) (he _ ⟨by omega, by omega⟩ _)) ?_
    apply Submodule.sum_mem
    intro i _
    exact he _ ⟨by omega, by omega⟩ _
  refine ⟨⟨(0, r), ⟨zero_mem _, hr⟩⟩, ?_, ?_, ?_⟩
  · simp only [coefficientRow_apply, zero_mul, zero_add]
    simp only [r, pencilRelationTail, mul_add, Finset.mul_sum, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_sum, Finsupp.add_apply, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_mul_single_apply]
    have hn' : (-1 : ℤ) + -(-1 - (n : ℤ)) = n := by omega
    simp only [neg_neg, show (-1 : ℤ) + 1 = 0 by decide, hn', pencilPolynomial_coeff_zero cuts a b hn,
      pencilPolynomial_coeff_top cuts a b hn, neg_mul_neg]
    have hcut (i : Fin cuts.length) :
        (-1 : ℤ) + -(-1 - (i.val + 1 : ℤ)) = i.val + 1 := by omega
    simp only [hcut, pencilPolynomial_coeff_cut cuts a b hn, mul_neg,
      Finset.sum_neg_distrib]
    exact add_neg_eq_zero.mpr (hu.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
  · have hn0 : (-1 - (n : ℤ)) ≠ -1 := by omega
    simp only [r, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      mono_coeff, eq_self, ite_true, ite_eq_right hn0,
      pencilRelationTail_coeff_left, add_zero]
  · have hn0 : (-1 : ℤ) ≠ -1 - n := by omega
    simp only [r, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      mono_coeff, eq_self, ite_true, ite_eq_right hn0,
      pencilRelationTail_coeff_right cuts _ hn, zero_add, add_zero, neg_neg]

/-- The pencil equation on the quadratic cover. -/
noncomputable def pencilSection (ε : A) (c : LaurentPolynomial A)
    (hc₀ : c ∈ supported A (Set.Ici 0)) (hc₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n) :
    CoverSection A (n : ℤ) where
  ε := ε
  c := c
  g := 0
  h := pencilPolynomial cuts a b n
  c_nonneg := hc₀
  c_degree := hc₁
  g_nonneg := zero_mem _
  g_degree := zero_mem _
  h_nonneg := pencilPolynomial_nonneg cuts a b n
  h_degree := pencilPolynomial_degree cuts a b hn

/-- A scalar section with a nonzero equation acts regularly over a domain. -/
theorem CoverSection.injective_mulSection_of_scalar [IsDomain A] {n : ℤ}
    (s : CoverSection A n) (hg : s.g = 0) (hh : s.h ≠ 0) :
    Function.Injective (mulSection s.ε s.c s.g s.h) := by
  apply mulSection_injective
  simp only [hg, smul_zero, add_zero, mul_zero, sub_zero, mem_nonZeroDivisors_iff_ne_zero]
  exact mul_ne_zero hh hh

/-- Injectivity of a pencil equation can be checked on the surviving top coefficient. -/
theorem pencilSection_map_injective [IsDomain B] (f : A →+* B) (ε : A)
    (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0)) (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n) (hb : f b ≠ 0) :
    let s := (pencilSection ε c c₀ c₁ cuts a b hn).map f
    Function.Injective (mulSection s.ε s.c s.g s.h) := by
  intro s
  apply s.injective_mulSection_of_scalar ((mapLaurent f).map_zero)
  intro h
  have H := congrArg (fun p : LaurentPolynomial B => p.coeff (n : ℤ)) h
  change (mapLaurent f (pencilPolynomial cuts a b n)).coeff (n : ℤ) = 0 at H
  rw [AddMonoidAlgebra.coeff_mapRingHom, pencilPolynomial_coeff_top cuts a b hn, map_neg] at H
  exact hb (neg_eq_zero.mp H)

/-- The original pencil equation acts regularly over a domain. -/
theorem pencilSection_injective [IsDomain A] (ε : A)
    (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0)) (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n) (hb : b ≠ 0) :
    let s := pencilSection ε c c₀ c₁ cuts a b hn
    Function.Injective (mulSection s.ε s.c s.g s.h) := by
  intro s
  apply s.injective_mulSection_of_scalar rfl
  intro h
  have H := congrArg (fun p : LaurentPolynomial A => p.coeff (n : ℤ)) h
  change (pencilPolynomial cuts a b n).coeff (n : ℤ) = 0 at H
  rw [pencilPolynomial_coeff_top cuts a b hn] at H
  exact hb (neg_eq_zero.mp H)

/-- Extract the constant and top entries of the row in their chosen signs. -/
noncomputable def pencilPairCoordinates (n : ℕ) : pairWindow A (n : ℤ) →ₗ[A] A × A where
  toFun x := (x.val.2.coeff (-1), -x.val.2.coeff (-1 - n))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact neg_add _ _
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · exact (smul_neg a _).symm

/-- The selected entries of the row commute with specialization. -/
theorem pencilPairCoordinates_specialize (f : A →+* B) (n : ℕ) (s : CoverSection A (n : ℤ))
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h))
    (hj : Function.Injective (mulSection (s.map f).ε (s.map f).c (s.map f).g (s.map f).h))
    (x : s.Sections) :
    pencilPairCoordinates n ((s.map f).coordinates hj (s.specialize f x)) =
      (f (pencilPairCoordinates n (s.coordinates hi x)).1,
        f (pencilPairCoordinates n (s.coordinates hi x)).2) := by
  have he := s.coordinates_specialize f hi hj x
  apply Prod.ext
  · change ((s.map f).coordinates hj (s.specialize f x)).val.2.coeff (-1) =
      f ((s.coordinates hi x).val.2.coeff (-1))
    rw [he, AddMonoidAlgebra.coeff_mapRingHom]
  · change -((s.map f).coordinates hj (s.specialize f x)).val.2.coeff (-1 - n) =
      f (-((s.coordinates hi x).val.2.coeff (-1 - n)))
    rw [he, AddMonoidAlgebra.coeff_mapRingHom, map_neg]

/-- The two pencil entries of a section over a base on which the cuts vanish give a pair relation. -/
theorem pencilPairCoordinates_is_relation (f : A →+* B)
    (ε : A) (c : LaurentPolynomial A) (hc₀ : c ∈ supported A (Set.Ici 0))
    (hc₁ : c ∈ supported A (Set.Iic 3)) (cuts : List A) (a b : A)
    {n : ℕ} (hn : cuts.length < n) (hf : ∀ i : Fin cuts.length, f cuts[i] = 0)
    : let s := (pencilSection ε c hc₀ hc₁ cuts a b hn).map f
    ∀ (hi : Function.Injective (mulSection s.ε s.c s.g s.h)) (x : s.Sections),
    f a * (pencilPairCoordinates n (s.coordinates hi x)).1 +
      f b * (pencilPairCoordinates n (s.coordinates hi x)).2 = 0 := by
  intro s hi x
  let z := (s.coordinates hi x).val
  have he := algebraSectionCoordinates_is_relation s.ε s.c s.g s.h
    s.c_nonneg s.c_degree (n : ℤ) s.finite_le s.infinity_le hi x
  have hg : s.g = 0 := (mapLaurent f).map_zero
  have hh : s.h = mono 0 (f a) + mono n (-f b) := map_pencilPolynomial f cuts a b n hf
  change coefficientRow s.g s.h z = 0 at he
  rw [coefficientRow_apply, hg, hh, zero_mul, zero_add, add_mul, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply] at he
  have h₀ : (mono 0 (f a) * z.2).coeff (-1) = f a * z.2.coeff (-1) :=
    AddMonoidAlgebra.coeff_single_zero_mul z.2 (f a) (-1)
  have h₁ : (mono n (-f b) * z.2).coeff (-1) = (-f b) * z.2.coeff (-1 - n) := by
    convert AddMonoidAlgebra.coeff_single_mul_add z.2 (- f b) (n : ℤ) (-1 - n) using 2; omega
  rw [h₀, h₁, neg_mul, ← mul_neg] at he
  exact he

/-- Lift the chosen pair to the section algebra whenever its row error belongs to the cuts. -/
theorem exists_pencilSection_relation (ε : A) (c : LaurentPolynomial A)
    (hc₀ : c ∈ supported A (Set.Ici 0)) (hc₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (a b x z : A) {n : ℕ} (hn : cuts.length < n)
    : let s := pencilSection ε c hc₀ hc₁ cuts a b hn
    ∀ (hi : Function.Injective (mulSection s.ε s.c s.g s.h)),
    a * x + b * z ∈ Ideal.ofList cuts →
    ∃ t : s.Sections, pencilPairCoordinates n (s.coordinates hi t) = (x, z) := by
  intro s hi hx
  obtain ⟨r, hr, h₁, h₂⟩ := exists_pencilRow_relation cuts a b x z hn hx
  obtain ⟨t, ht⟩ := exists_algebraSection_for_row_relation s.ε s.c s.g s.h
    s.c_nonneg s.c_degree (n : ℤ) s.finite_le s.infinity_le hi r hr
  exact ⟨t, congrArg (pencilPairCoordinates n) ht |>.trans (Prod.ext h₁ h₂)⟩

end DartLean.J2JapaneseSection

end
