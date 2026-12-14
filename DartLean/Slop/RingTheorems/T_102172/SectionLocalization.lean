module

public import DartLean.Slop.RingTheorems.T_102172.SectionSpecialization
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! # Localization and factorization of section maps -/

section

/-! ## Localizing a section algebra at the coefficients -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem mapLaurent_injective (hf : Function.Injective (algebraMap A B)) :
    Function.Injective (mapLaurent (algebraMap A B)) := by
  intro x y he
  apply LaurentPolynomial.ext
  intro k
  apply hf
  exact congrArg (fun p : LaurentPolynomial B => p.coeff k) he

private theorem lift_laurent_multiple (b : A) (p : LaurentPolynomial B) {U : Set ℤ}
    (hp : p ∈ supported B U)
    (h : ∀ i ∈ p.coeff.support, IsLocalization.IsInteger A (b • p.coeff i)) :
    ∃ r ∈ supported A U, mapLaurent (algebraMap A B) r = algebraMap A B b • p := by
  classical
  choose v hv using h
  let r : LaurentPolynomial A := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset p.coeff.support (fun i => if hi : i ∈ p.coeff.support then v i hi else 0)
      (by intro i hi; by_contra hn; exact hi (dite_eq_right hn)))
  have hd (i : ℤ) :
      r.coeff i = if hi : i ∈ p.coeff.support then v i hi else 0 := rfl
  refine ⟨r, mem_supported.mpr fun i hi => ?_, LaurentPolynomial.ext fun i => ?_⟩
  · have hm : i ∉ p.coeff.support := Finsupp.notMem_support_iff.mpr (mem_supported.mp hp i hi)
    rw [hd, dite_eq_right hm]
  · rw [AddMonoidAlgebra.coeff_mapRingHom, hd]
    by_cases hi : i ∈ p.coeff.support
    · rw [dite_eq_left hi, hv i hi]
      exact Algebra.smul_def b (p.coeff i)
    · rw [dite_eq_right hi, map_zero]
      change 0 = algebraMap A B b * p.coeff i
      rw [Finsupp.notMem_support_iff.mp hi, mul_zero]

private theorem lift_window_multiple {n : ℤ} (M : Submonoid A) [IsLocalization M B]
    (p : pairWindow B n) :
    ∃ b : M, ∃ r : pairWindow A n,
      mapLaurent (algebraMap A B) r.val.1 = algebraMap A B b • p.val.1 ∧
        mapLaurent (algebraMap A B) r.val.2 = algebraMap A B b • p.val.2 := by
  classical
  let F := p.val.1.coeff.support.image p.val.1.coeff ∪ p.val.2.coeff.support.image p.val.2.coeff
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset M F
  obtain ⟨r, hr, h₁⟩ := lift_laurent_multiple (b : A) p.val.1 p.property.1 fun k hk =>
    hb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
  obtain ⟨z, hz, h₂⟩ := lift_laurent_multiple (b : A) p.val.2 p.property.2 fun k hk =>
    hb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  exact ⟨b, ⟨(r, z), ⟨hr, hz⟩⟩, h₁, h₂⟩

private theorem mapLaurent_coefficientRow (g h : LaurentPolynomial A)
    (r : LaurentPolynomial A × LaurentPolynomial A) :
    coefficientRow (mapLaurent (algebraMap A B) g) (mapLaurent (algebraMap A B) h)
      (mapLaurent (algebraMap A B) r.1, mapLaurent (algebraMap A B) r.2) =
      algebraMap A B (coefficientRow g h r) := by
  simp only [coefficientRow_apply, ← map_mul, ← map_add, AddMonoidAlgebra.coeff_mapRingHom]

/-- Every section over a coefficient localization comes from a section over the base
after multiplying by a denominator. -/
theorem CoverSection.exists_specialize_multiple {n : ℤ} (s : CoverSection A n)
    (M : Submonoid A) [IsLocalization M B] (hA : Function.Injective (algebraMap A B))
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h)) :
    let f := algebraMap A B
    let t := s.map f
    ∀ (_hj : Function.Injective (mulSection t.ε t.c t.g t.h)) (x : t.Sections),
      ∃ (d : M) (y : s.Sections), s.specialize f y = algebraMap B t.Sections (f d) * x := by
  intro f t hj x
  let p := t.coordinates hj x
  obtain ⟨d, r, hr₁, hr₂⟩ := lift_window_multiple M p
  have hr : coefficientRow s.g s.h r.val = 0 := by
    apply hA
    rw [map_zero, ← mapLaurent_coefficientRow]
    change coefficientRow t.g t.h (mapLaurent f r.val.1, mapLaurent f r.val.2) = 0
    rw [hr₁, hr₂]
    change coefficientRow t.g t.h (f d • p.val) = _
    rw [map_smul]
    exact (congrArg (f d • ·)
      (algebraSectionCoordinates_is_relation t.ε t.c t.g t.h t.c_nonneg t.c_degree n
        t.finite_le t.infinity_le hj x)).trans (smul_zero _)
  obtain ⟨y, hy⟩ := exists_algebraSection_for_row_relation s.ε s.c s.g s.h s.c_nonneg s.c_degree
    n s.finite_le s.infinity_le hi r hr
  let z := f d • x - s.specialize f y
  have hz : t.coordinates hj z = 0 := by
    change t.coordinates hj (f d • x - s.specialize f y) = 0
    have H₁ := (t.coordinates hj).map_sub (f d • x) (s.specialize f y)
    rw [H₁, (t.coordinates hj).map_smul (f d) x, sub_eq_zero]
    apply Subtype.ext
    have H := s.coordinates_specialize f hi hj y
    change (t.coordinates hj (s.specialize f y)).val = _ at H
    change (s.coordinates hi y) = r at hy
    rw [hy, hr₁, hr₂] at H
    exact H.symm
  obtain ⟨a, ha⟩ := t.eq_scalar_of_coordinates_eq_zero hj hz
  obtain ⟨e, ⟨b, hb⟩⟩ := IsLocalization.exists_integer_multiple M a
  refine ⟨e * d, algebraMap A s.Sections e * y + algebraMap A s.Sections b, ?_⟩
  have hrel : algebraMap B t.Sections a + s.specialize f y =
      algebraMap B t.Sections (f d) * x := by
    rw [ha]
    have H := sub_add_cancel (f d • x) (s.specialize f y)
    change z + s.specialize f y = _
    exact H.trans (Algebra.smul_def (f d) x)
  rw [(s.specialize f).map_add, (s.specialize f).map_mul, s.specialize_algebraMap,
    s.specialize_algebraMap, hb, Algebra.smul_def (e : A) a]
  change algebraMap B t.Sections (f e) * s.specialize f y +
    algebraMap B t.Sections (f e * a) = algebraMap B t.Sections (f (e.val * d.val)) * x
  rw [map_mul f, (algebraMap B t.Sections).map_mul, (algebraMap B t.Sections).map_mul]
  let R : Type _ := t.Sections
  let : CommRing R := inferInstanceAs (CommRing t.Sections)
  have heq (a b c d : R) (h : c + b = d) : a * b + a * c = a * d := by rw [← mul_add, add_comm b, h]
  exact ((heq _ _ _ _ hrel).trans (mul_assoc _ _ _).symm)

/-- The actual section specialization over a localization is the localization of the
section algebra at the scalar denominators. -/
theorem CoverSection.isLocalization_specialize {n : ℤ} (s : CoverSection A n)
    (M : Submonoid A) [IsLocalization M B] (hA : Function.Injective (algebraMap A B))
    (hi : Function.Injective (mulSection s.ε s.c s.g s.h)) :
    let f := algebraMap A B
    let t := s.map f
    letI : Algebra s.Sections t.Sections := (s.specialize f).toAlgebra' (fun r x => mul_comm (s.specialize f r) x)
    Function.Injective (mulSection t.ε t.c t.g t.h) →
    Function.Injective (algebraMap B t.Sections) →
      IsLocalization (R := s.Sections) (Algebra.algebraMapSubmonoid s.Sections M) t.Sections := by
  intro f t hj hB
  let : Algebra s.Sections t.Sections := (s.specialize f).toAlgebra' (fun r x => mul_comm (s.specialize f r) x)
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨u, d, hd, rfl⟩
    change IsUnit (s.specialize f (algebraMap A s.Sections d))
    rw [s.specialize_algebraMap]
    exact (IsLocalization.map_units B (⟨d, hd⟩ : M)).map (algebraMap B t.Sections)
  · intro x
    obtain ⟨d, y, hy⟩ := s.exists_specialize_multiple M hA hi hj x
    refine ⟨(y, ⟨algebraMap A s.Sections d, d, d.property, rfl⟩), ?_⟩
    change x * s.specialize f (algebraMap A s.Sections d) = s.specialize f y
    rw [s.specialize_algebraMap]
    exact (mul_comm x (algebraMap B t.Sections (f d))).trans hy.symm
  · intro x y he
    have H := s.specialize_injective f hA hi hj hB he
    exact ⟨1, congrArg ((1 : s.Sections) * ·) H⟩

end DartLean.J2JapaneseSection

end

section

/-! ## Restriction from the finite chart to the overlap -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A : Type*} [CommRing A] (ε : A) (c : LaurentPolynomial A)
  (hc : c ∈ supported A (Set.Ici 0))

/-- The parameter of the finite chart. -/
noncomputable def finiteParameter : finiteChartAlgebra ε c hc :=
  ⟨algebraMap (LaurentPolynomial A) (Overlap ε c) (T 1), ⟨by
    change T (1 : ℤ) ∈ supported A (Set.Ici 0)
    rw [mem_supported]
    intro k hk
    have hne : (1 : ℤ) ≠ k := fun he => hk (he ▸ Set.mem_Ici.mpr zero_le_one)
    rw [T_apply, ite_eq_right hne], zero_mem _⟩⟩

theorem finiteParameter_pow_val (m : ℕ) :
    ((finiteParameter ε c hc ^ m : finiteChartAlgebra ε c hc) : Overlap ε c) =
      algebraMap (LaurentPolynomial A) (Overlap ε c) (T (m : ℤ)) := by
  rw [Subalgebra.coe_pow]
  change ((algebraMap (LaurentPolynomial A) (Overlap ε c)) (T 1)) ^ m = _
  rw [← map_pow, T_pow, mul_one]

private theorem exists_mul_finiteParameter_mem (x : Overlap ε c) :
    ∃ m : ℕ, (finiteParameter ε c hc ^ m : Overlap ε c) * x ∈ finiteChartAlgebra ε c hc := by
  classical
  let F := insert 0 ((x.re.coeff.support ∪ x.im.coeff.support).image Neg.neg)
  have hF : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let M := F.max' hF
  have hM : 0 ≤ M := F.le_max' _ (Finset.mem_insert_self _ _)
  let m := M.toNat
  have hm : (m : ℤ) = M := Int.toNat_of_nonneg hM
  have hbound {p : LaurentPolynomial A}
      (hp : p.coeff.support ⊆ x.re.coeff.support ∪ x.im.coeff.support) :
      p ∈ supported A (Set.Ici (-(m : ℤ))) := by
    refine mem_supported.mpr fun k hk => Finsupp.notMem_support_iff.mp fun h => ?_
    have hmax := F.le_max' (-k)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Neg.neg (hp h)))
    apply hk
    change -(m : ℤ) ≤ k
    omega
  have hT : (T (m : ℤ) : LaurentPolynomial A) ∈ supported A (Set.Ici (m : ℤ)) := by
    refine mem_supported.mpr fun k hk => ?_
    have hne : (m : ℤ) ≠ k := fun he => hk (he ▸ Set.mem_Ici.mpr le_rfl)
    rw [T_apply, ite_eq_right hne]
  refine ⟨m, ?_⟩
  change overlapCoordinates ε c (((finiteParameter ε c hc ^ m : finiteChartAlgebra ε c hc) :
    Overlap ε c) * x) ∈ finiteChart A
  rw [finiteParameter_pow_val, ← Algebra.smul_def, coordinates_laurent_smul]
  constructor
  · have hh : x.re ∈ supported A (Set.Ici (-(m : ℤ))) := hbound Finset.subset_union_left
    change T (m : ℤ) * x.re ∈ supported A (Set.Ici 0)
    simpa only [add_neg_cancel] using mul_mem_supported_Ici hT hh
  · have hh : x.im ∈ supported A (Set.Ici (-(m : ℤ))) := hbound Finset.subset_union_right
    change T (m : ℤ) * x.im ∈ supported A (Set.Ici 0)
    simpa only [add_neg_cancel] using mul_mem_supported_Ici hT hh

/-- An invertible finite parameter makes the finite quotient equal to the overlap. -/
theorem bijective_finiteRestriction_of_isUnit {n : ℤ} (s : CoverSection A n)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le})
      (finiteParameter s.ε s.c s.c_nonneg))) :
    Function.Bijective (chartRestriction (finiteChartAlgebra s.ε s.c s.c_nonneg)
      (Ideal.span {finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le})
      (Ideal.span {sectionEquation s.ε s.c s.g s.h})
      (finiteEquation_le_overlap s.ε s.c s.g s.h s.c_nonneg s.finite_le)) := by
  let V := finiteChartAlgebra s.ε s.c s.c_nonneg
  let w := finiteParameter s.ε s.c s.c_nonneg
  let t := finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le
  let J : Ideal V := Ideal.span {t}
  let I : Ideal (Overlap s.ε s.c) := Ideal.span {sectionEquation s.ε s.c s.g s.h}
  let φ := chartRestriction V J I (finiteEquation_le_overlap s.ε s.c s.g s.h s.c_nonneg s.finite_le)
  refine ⟨(injective_iff_map_eq_zero φ).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ (Ideal.Quotient.mk J x) = 0 at hx
    rw [chartRestriction_mk] at hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    obtain ⟨m, hm⟩ := exists_mul_finiteParameter_mem s.ε s.c s.c_nonneg z
    let b : V := ⟨(w ^ m : V).val * z, hm⟩
    have he : b * t = w ^ m * x := by
      apply Subtype.ext
      change ((w ^ m : V).val * z) * (t : Overlap s.ε s.c) =
        (w ^ m : V).val * (x : Overlap s.ε s.c)
      rw [mul_assoc]
      exact congrArg (((w ^ m : V).val) * ·) hz
    have hzero : (Ideal.Quotient.mk J w) ^ m * Ideal.Quotient.mk J x = 0 := by
      rw [← map_pow, ← map_mul, ← he, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self t), mul_zero]
    exact ((hu.pow m).smul_eq_zero).mp hzero
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨m, hm⟩ := exists_mul_finiteParameter_mem s.ε s.c s.c_nonneg x
    let b : V := ⟨(w ^ m : V).val * x, hm⟩
    obtain ⟨u, hunit⟩ := hu.pow m
    refine ⟨↑u⁻¹ * Ideal.Quotient.mk J b, ?_⟩
    change φ (↑u⁻¹ * Ideal.Quotient.mk J b) = Ideal.Quotient.mk I x
    have he : φ (Ideal.Quotient.mk J b) = φ (u : V ⧸ J) * Ideal.Quotient.mk I x := by
      rw [hunit, map_pow, chartRestriction_mk, chartRestriction_mk]
      change Ideal.Quotient.mk I ((w ^ m : V).val * x) = (Ideal.Quotient.mk I (w : Overlap s.ε s.c)) ^ m * _
      rw [Subalgebra.coe_pow, map_mul, map_pow]
    rw [map_mul, he, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- If the finite restriction is an isomorphism, the section algebra is the infinity chart. -/
noncomputable def sectionAlgebraEquivInfinity_of_isUnit {n : ℤ} (s : CoverSection A n)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le})
      (finiteParameter s.ε s.c s.c_nonneg))) :
    s.Sections ≃ₐ[A] (infinityChartAlgebra s.ε s.c s.c_degree ⧸ Ideal.span
      {infinityEquation s.ε s.c s.g s.h s.c_degree n s.infinity_le}) := by
  let f₀ := chartRestriction _ _ _
    (finiteEquation_le_overlap s.ε s.c s.g s.h s.c_nonneg s.finite_le)
  let f₁ := chartRestriction _ _ _
    (infinityEquation_le_overlap s.ε s.c s.g s.h s.c_degree n s.infinity_le)
  have hf := bijective_finiteRestriction_of_isUnit s hu
  refine AlgEquiv.ofBijective ((AlgHom.snd A _ _).comp s.Sections.val) ⟨?_, ?_⟩
  · intro x y heq
    have hx : f₀ x.val.1 = f₁ x.val.2 := x.property
    have hy : f₀ y.val.1 = f₁ y.val.2 := y.property
    exact Subtype.ext (Prod.ext (hf.1 (hx.trans ((congrArg f₁ heq).trans hy.symm))) heq)
  · intro x
    obtain ⟨y, hy⟩ := hf.2 (f₁ x)
    exact ⟨⟨(y, x), hy⟩, rfl⟩

/-- The nonzero slope chart with invertible constant term makes the finite
parameter a unit even when the top coefficient is not invertible. -/
theorem finiteParameter_isUnit_of_pencil {n : ℕ} (hn : 0 < n) (s : CoverSection A (n : ℤ))
    {a b : A} (ha : IsUnit a) (hg : s.g = 0)
    (hh : s.h = C a - C b * T (n : ℤ)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le})
      (finiteParameter s.ε s.c s.c_nonneg)) := by
  let V := finiteChartAlgebra s.ε s.c s.c_nonneg
  let t := finiteEquation s.ε s.c s.g s.h s.c_nonneg s.finite_le
  let J : Ideal V := Ideal.span {t}
  let x := finiteParameter s.ε s.c s.c_nonneg
  let φ := Ideal.Quotient.mk J
  have he : algebraMap A V a = t + algebraMap A V b * x ^ n := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, finiteParameter_pow_val]
    change (⟨C a, 0⟩ : Overlap s.ε s.c) =
      ⟨s.h + s.ε • s.g, s.g⟩ + ⟨C b, 0⟩ * ⟨T (n : ℤ), 0⟩
    rw [hg, hh, smul_zero, add_zero]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
      exact (sub_add_cancel _ _).symm
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
  have hhq := congrArg φ he
  rw [map_add, map_mul, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self t), zero_add] at hhq
  have hunit := (ha.map (algebraMap A V)).map φ
  rw [hhq] at hunit
  change IsUnit (φ x)
  exact (isUnit_pow_iff hn.ne').mp (isUnit_of_dvd_unit ⟨φ (algebraMap A V b), mul_comm (φ (algebraMap A V b)) (φ x ^ n)⟩ hunit)

end DartLean.J2JapaneseSection

end

section

/-! ## Section specialization through an intermediate base -/

namespace DartLean.J2JapaneseSection

variable {A R F : Type*} [CommRing A] [CommRing R] [CommRing F] [Algebra A R] [Algebra A F]

/-- View the second specialization along a factorization as an algebra homomorphism
over the original coefficient ring. -/
noncomputable def CoverSection.specializeThrough {n : ℤ} (s : CoverSection A n)
    (j : R →+* F) (hj : j.comp (algebraMap A R) = algebraMap A F) :
    let u := s.map (algebraMap A R)
    let t := s.map (algebraMap A F)
    letI : Algebra A u.Sections := Algebra.compHom _ (algebraMap A R)
    letI : Algebra A t.Sections := Algebra.compHom _ (algebraMap A F)
    u.Sections →ₐ[A] t.Sections := by
  intro u t
  let : Algebra A u.Sections := Algebra.compHom _ (algebraMap A R)
  let : Algebra A t.Sections := Algebra.compHom _ (algebraMap A F)
  have he : u.map j = t :=
    (s.map_comp (algebraMap A R) j).trans (congrArg (fun g => s.map g) hj)
  let e := CoverSection.congrSections he
  refine { e.toRingHom.comp (u.specialize j) with commutes' := fun a => ?_ }
  change e (u.specialize j (algebraMap R u.Sections (algebraMap A R a))) =
    algebraMap F t.Sections (algebraMap A F a)
  rw [u.specialize_algebraMap, e.commutes]
  exact congrArg (algebraMap F t.Sections) (DFunLike.congr_fun hj a)

/-- The factorized specialization maps an intermediate scalar to its scalar in the final base. -/
theorem CoverSection.specializeThrough_scalar {n : ℤ} (s : CoverSection A n)
    (j : R →+* F) (hj : j.comp (algebraMap A R) = algebraMap A F) (a : R) :
    s.specializeThrough j hj (algebraMap R (s.map (algebraMap A R)).Sections a) =
      algebraMap F (s.map (algebraMap A F)).Sections (j a) := by
  let u := s.map (algebraMap A R)
  have he : u.map j = s.map (algebraMap A F) :=
    (s.map_comp (algebraMap A R) j).trans (congrArg (fun g => s.map g) hj)
  change CoverSection.congrSections he (u.specialize j (algebraMap R u.Sections a)) = _
  rw [u.specialize_algebraMap, (CoverSection.congrSections he).commutes]

omit [Algebra A F] in
theorem CoverSection.specialize_comp_of_eq {n : ℤ} (s : CoverSection A n)
    (j : R →+* F) (k : A →+* F) (h : j.comp (algebraMap A R) = k) (x : s.Sections) :
    CoverSection.congrSections ((s.map_comp (algebraMap A R) j).trans (congrArg (fun g => s.map g) h))
      ((s.map (algebraMap A R)).specialize j (s.specialize (algebraMap A R) x)) =
      s.specialize k x := by
  subst k
  exact s.specialize_comp (algebraMap A R) j x

/-- The factorized specialization agrees with the direct specialization on global sections. -/
theorem CoverSection.specializeThrough_comp {n : ℤ} (s : CoverSection A n)
    (j : R →+* F) (hj : j.comp (algebraMap A R) = algebraMap A F) (x : s.Sections) :
    s.specializeThrough j hj (s.specialize (algebraMap A R) x) =
      s.specialize (algebraMap A F) x := by
  let u := s.map (algebraMap A R)
  let t := s.map (algebraMap A F)
  have he : u.map j = t :=
    (s.map_comp (algebraMap A R) j).trans (congrArg (fun g => s.map g) hj)
  change CoverSection.congrSections he (u.specialize j (s.specialize (algebraMap A R) x)) = _
  exact s.specialize_comp_of_eq j (algebraMap A F) hj x

/-- Injectivity of a factorized specialization follows from the second coefficient map. -/
theorem CoverSection.specializeThrough_injective {n : ℤ} (s : CoverSection A n)
    (j : R →+* F) (hj : j.comp (algebraMap A R) = algebraMap A F)
    (hi : Function.Injective j) (hn : 0 < n)
    (hu : Function.Injective (mulSection (s.map (algebraMap A R)).ε (s.map (algebraMap A R)).c
      (s.map (algebraMap A R)).g (s.map (algebraMap A R)).h))
    (ht : Function.Injective (mulSection (s.map (algebraMap A F)).ε (s.map (algebraMap A F)).c
      (s.map (algebraMap A F)).g (s.map (algebraMap A F)).h)) :
    Function.Injective (s.specializeThrough j hj) := by
  let u := s.map (algebraMap A R)
  let t := s.map (algebraMap A F)
  have he : u.map j = t :=
    (s.map_comp (algebraMap A R) j).trans (congrArg (fun g => s.map g) hj)
  have hv : Function.Injective (mulSection (u.map j).ε (u.map j).c (u.map j).g (u.map j).h) := by
    rw [he]
    exact ht
  change Function.Injective (CoverSection.congrSections he ∘ u.specialize j)
  exact (CoverSection.congrSections he).injective.comp
    (u.specialize_injective j hi hu hv ((u.map j).algebraMap_injective hn hv))

end DartLean.J2JapaneseSection

end
