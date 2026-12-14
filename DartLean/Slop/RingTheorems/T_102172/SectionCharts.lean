module

public import DartLean.Slop.RingTheorems.T_102172.SectionAlgebra
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! # Finite and infinity charts of a quadratic cover -/

section

/-! ## The polynomial model of the finite chart

Laurent polynomials supported in nonnegative degrees are ordinary polynomials.
The identification on both coordinates identifies the finite chart of the
quadratic cover with its polynomial model, before and after imposing the section.
-/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A : Type*} [CommRing A]

theorem toLaurent_mem_nonnegative (p : Polynomial A) :
    p.toLaurent ∈ supported A (Set.Ici 0) := by
  rw [mem_supported]
  intro k hk
  apply Finsupp.notMem_support_iff.mp
  rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map]
  rintro ⟨j, -, rfl⟩
  exact hk (by simp)

/-- Every Laurent polynomial with nonnegative exponents is an ordinary polynomial. -/
theorem exists_polynomial_of_mem_nonnegative {p : LaurentPolynomial A}
    (hp : p ∈ supported A (Set.Ici 0)) : ∃ q : Polynomial A, q.toLaurent = p := by
  classical
  refine ⟨∑ k ∈ p.coeff.support, Polynomial.monomial k.toNat (p.coeff k), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  change ∑ k ∈ p.coeff.support, (Polynomial.monomial k.toNat (p.coeff k)).toLaurent =
    ∑ k ∈ p.coeff.support, AddMonoidAlgebra.single k (p.coeff k)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk₀ : 0 ≤ k := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hk) (mem_supported.mp hp k hn)
  rw [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hk₀, ← single_eq_C_mul_T]

/-- The quadratic algebra over the ordinary polynomial ring is the finite chart. -/
noncomputable def finiteChartPolynomialEquiv (ε : A) (c : Polynomial A) :
    QuadraticAlgebra (Polynomial A) c (-Polynomial.C ε) ≃ₐ[A]
      finiteChartAlgebra ε c.toLaurent (toLaurent_mem_nonnegative c) := by
  let F : QuadraticAlgebra (Polynomial A) c (-Polynomial.C ε) →ₐ[A]
      finiteChartAlgebra ε c.toLaurent (toLaurent_mem_nonnegative c) :=
    { toFun := fun x => ⟨⟨x.re.toLaurent, x.im.toLaurent⟩,
        ⟨toLaurent_mem_nonnegative _, toLaurent_mem_nonnegative _⟩⟩
      map_one' := Subtype.ext (QuadraticAlgebra.ext (map_one _) (map_zero _))
      map_zero' := Subtype.ext (QuadraticAlgebra.ext (map_zero _) (map_zero _))
      map_add' := fun x y => Subtype.ext (QuadraticAlgebra.ext (map_add _ _ _) (map_add _ _ _))
      map_mul' := fun x y => Subtype.ext (by
        change (⟨(x * y).re.toLaurent, (x * y).im.toLaurent⟩ : Overlap ε c.toLaurent) =
          ⟨x.re.toLaurent, x.im.toLaurent⟩ * ⟨y.re.toLaurent, y.im.toLaurent⟩
        apply QuadraticAlgebra.ext <;>
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_neg,
          Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap])
      commutes' := fun r => Subtype.ext (by
        change (⟨(Polynomial.C r).toLaurent, (0 : Polynomial A).toLaurent⟩ : Overlap ε c.toLaurent) =
          ⟨LaurentPolynomial.C r, 0⟩
        rw [Polynomial.toLaurent_C, map_zero]) }
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y he
    have he' := congrArg Subtype.val he
    exact QuadraticAlgebra.ext
      (Polynomial.toLaurent_injective (congrArg QuadraticAlgebra.re he'))
      (Polynomial.toLaurent_injective (congrArg QuadraticAlgebra.im he'))
  · intro x
    have hx : (x.val.re, x.val.im) ∈ finiteChart A := x.property
    obtain ⟨r, hr⟩ := exists_polynomial_of_mem_nonnegative hx.1
    obtain ⟨s, hs⟩ := exists_polynomial_of_mem_nonnegative hx.2
    exact ⟨⟨r, s⟩, Subtype.ext (QuadraticAlgebra.ext hr hs)⟩

@[simp]
theorem finiteChartPolynomialEquiv_apply (ε : A) (c : Polynomial A)
    (x : QuadraticAlgebra (Polynomial A) c (-Polynomial.C ε)) :
    (finiteChartPolynomialEquiv ε c x).val = ⟨x.re.toLaurent, x.im.toLaurent⟩ :=
  rfl

/-- Imposing the same section on the polynomial model gives the finite chart quotient. -/
noncomputable def finiteChartPolynomialQuotientEquiv (ε : A) (c f g : Polynomial A)
    (h₀ : finiteChart A ≤ (finiteChart A).comap
      (mulSection ε c.toLaurent g.toLaurent (f - Polynomial.C ε * g).toLaurent)) :
    (QuadraticAlgebra (Polynomial A) c (-Polynomial.C ε) ⧸
      Ideal.span {(⟨f, g⟩ : QuadraticAlgebra (Polynomial A) c (-Polynomial.C ε))}) ≃ₐ[A]
      (finiteChartAlgebra ε c.toLaurent (toLaurent_mem_nonnegative c) ⧸ Ideal.span
        {finiteEquation ε c.toLaurent g.toLaurent (f - Polynomial.C ε * g).toLaurent
          (toLaurent_mem_nonnegative c) h₀}) := by
  refine Ideal.quotientEquivAlg _ _ (finiteChartPolynomialEquiv ε c) ?_
  rw [Ideal.map_span, Set.image_singleton]
  congr 1
  rw [Set.singleton_eq_singleton_iff]
  apply Subtype.ext
  change sectionEquation ε c.toLaurent g.toLaurent (f - Polynomial.C ε * g).toLaurent =
    ⟨f.toLaurent, g.toLaurent⟩
  apply QuadraticAlgebra.ext
  · change (f - Polynomial.C ε * g).toLaurent + ε • g.toLaurent = f.toLaurent
    rw [map_sub, map_mul, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap,
      Algebra.smul_def, sub_add_cancel]
  · rfl

/-- In the quotient by a quadratic section, the parameter is a unit whenever the
constant coefficient of the section norm is a unit. -/
theorem isUnit_parameter_of_norm_coeff_zero {c b : Polynomial A}
    (s : QuadraticAlgebra (Polynomial A) c b) (hs : IsUnit (s.norm.coeff 0)) :
    IsUnit
      (Ideal.Quotient.mk (Ideal.span {s}) (algebraMap (Polynomial A) _ Polynomial.X)) := by
  let B := QuadraticAlgebra (Polynomial A) c b
  let J : Ideal B := Ideal.span {s}
  let φ : Polynomial A →+* B ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap (Polynomial A) B)
  have hnorm : φ s.norm = 0 := by
    change Ideal.Quotient.mk J (algebraMap (Polynomial A) B s.norm) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self s)
  obtain ⟨q, hq⟩ : Polynomial.X ∣ s.norm - Polynomial.C (s.norm.coeff 0) :=
    Polynomial.X_dvd_sub_C
  have h := congrArg φ hq
  rw [map_sub, hnorm, zero_sub, map_mul] at h
  have hu : IsUnit (φ (Polynomial.C (s.norm.coeff 0))) := hs.map (φ.comp Polynomial.C)
  exact isUnit_of_mul_isUnit_left (h ▸ hu.neg)

/-- The chart at infinity has invertible parameter when both quadratic coefficients
vanish at zero and the real coordinate of the section has unit constant term. -/
theorem isUnit_parameter_of_infinityEquation {c b f g : Polynomial A}
    (hc : c.coeff 0 = 0) (hb : b.coeff 0 = 0) (hf : IsUnit (f.coeff 0)) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {(⟨f, g⟩ : QuadraticAlgebra (Polynomial A) c b)})
      (algebraMap (Polynomial A) _ Polynomial.X)) := by
  apply isUnit_parameter_of_norm_coeff_zero
  rw [QuadraticAlgebra.norm_def]
  change IsUnit ((f * f + b * f * g - c * g * g).coeff 0)
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero,
    hc, hb, zero_mul, add_zero, sub_zero] using hf.mul hf

end DartLean.J2JapaneseSection

end

section

/-! ## Restriction from the infinity chart to the overlap

Powers of the infinity parameter move every Laurent coordinate into the infinity chart.
Once the parameter is a unit in the local section ring, restriction to the overlap
is bijective and the global sections are the finite chart quotient.
-/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A : Type*} [CommRing A]
variable (ε : A) (c : LaurentPolynomial A) (hc₁ : c ∈ supported A (Set.Iic 3))

/-- The infinity parameter `w = x⁻¹`. -/
noncomputable def infinityParameter : infinityChartAlgebra ε c hc₁ :=
  ⟨algebraMap (LaurentPolynomial A) (Overlap ε c) (T (-1)), by
    change (T (-1), 0) ∈ infinityChart A 0
    refine ⟨?_, zero_mem _⟩
    change (T (-1) : LaurentPolynomial A) ∈ supported A (Set.Iic 0)
    rw [mem_supported]
    intro k hk
    have hn : (-1 : ℤ) ≠ k := fun h => hk (h ▸ by decide)
    rw [T_apply, ite_eq_right hn]⟩

theorem infinityParameter_pow_val (m : ℕ) :
    ((infinityParameter ε c hc₁ ^ m : infinityChartAlgebra ε c hc₁) : Overlap ε c) =
      algebraMap (LaurentPolynomial A) (Overlap ε c) (T (-(m : ℤ))) := by
  rw [Subalgebra.coe_pow]
  change (algebraMap (LaurentPolynomial A) (Overlap ε c) (T (-1))) ^ m = _
  rw [← map_pow, T_pow, mul_neg_one]

/-- Every overlap element can be cleared into the infinity chart by a power of its parameter. -/
theorem exists_mul_infinityParameter_mem (x : Overlap ε c) :
    ∃ m : ℕ, (infinityParameter ε c hc₁ ^ m : Overlap ε c) * x ∈ infinityChartAlgebra ε c hc₁ := by
  classical
  let F := insert 0 (x.re.coeff.support ∪ x.im.coeff.support.image (fun i => i + 2))
  have hF : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let M := F.max' hF
  have hM : 0 ≤ M := F.le_max' _ (Finset.mem_insert_self _ _)
  let m := M.toNat
  have hm : (m : ℤ) = M := Int.toNat_of_nonneg hM
  have hx : overlapCoordinates ε c x ∈ infinityChart A (-(m : ℤ)) := by
    refine ⟨mem_supported.mpr ?_, mem_supported.mpr ?_⟩
    · intro k hk
      apply Finsupp.notMem_support_iff.mp
      intro h
      apply hk
      change k ≤ -(-(m : ℤ))
      rw [neg_neg, hm]
      exact F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    · intro k hk
      apply Finsupp.notMem_support_iff.mp
      intro h
      have hmax := F.le_max' (k + 2)
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
      apply hk
      change k ≤ -(-(m : ℤ)) - 2
      omega
  refine ⟨m, ?_⟩
  change overlapCoordinates ε c
    (((infinityParameter ε c hc₁ ^ m : infinityChartAlgebra ε c hc₁) : Overlap ε c) * x) ∈
      infinityChart A 0
  rw [infinityParameter_pow_val, ← Algebra.smul_def, coordinates_laurent_smul]
  have hm' := scale_infinityChart (-(m : ℤ)) hx
  rwa [sub_self] at hm'

variable (g h : LaurentPolynomial A) (n : ℕ)
  (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h))

private theorem coeff_zero_toLaurent (f : Polynomial A) : f.toLaurent.coeff 0 = f.coeff 0 := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ 0

private theorem mul_coeff_zero_nonpositive {x z : LaurentPolynomial A}
    (hx : x ∈ supported A (Set.Iic 0)) (hz : z ∈ supported A (Set.Iic 0)) :
    (x * z).coeff 0 = x.coeff 0 * z.coeff 0 := by
  have invMem {p : LaurentPolynomial A} (hp : p ∈ supported A (Set.Iic 0)) :
      invert p ∈ supported A (Set.Ici 0) := by
    rw [mem_supported]
    intro k hk
    rw [invert_apply]
    apply mem_supported.mp hp
    change ¬ -k ≤ 0
    have h : ¬ 0 ≤ k := hk
    omega
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_nonnegative (invMem hx)
  obtain ⟨q, hq⟩ := exists_polynomial_of_mem_nonnegative (invMem hz)
  calc
    (x * z).coeff 0 = (invert (x * z)).coeff 0 := by rw [invert_apply, neg_zero]
    _ = (p * q).toLaurent.coeff 0 := by rw [map_mul, map_mul, hp, hq]
    _ = p.toLaurent.coeff 0 * q.toLaurent.coeff 0 := by
      rw [coeff_zero_toLaurent, Polynomial.mul_coeff_zero, coeff_zero_toLaurent, coeff_zero_toLaurent]
    _ = x.coeff 0 * z.coeff 0 := by simp [hp, hq]

/-- A unit constant term of the rescaled real section makes the infinity parameter invertible
in the section quotient. The other terms of the norm have strictly negative Laurent degree. -/
theorem isUnit_infinityParameter_of_section_constant
    (hu : IsUnit ((infinityEquation ε c g h hc₁ n h₁).val.re.coeff 0)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {infinityEquation ε c g h hc₁ n h₁})
      (infinityParameter ε c hc₁)) := by
  let V := infinityChartAlgebra ε c hc₁
  let w := infinityParameter ε c hc₁
  let t := infinityEquation ε c g h hc₁ n h₁
  let J : Ideal V := Ideal.span {t}
  let b := -algebraMap A (LaurentPolynomial A) ε
  have htre : t.val.re ∈ supported A (Set.Iic 0) := t.property.1
  have htim : t.val.im ∈ supported A (Set.Iic (-2)) := t.property.2
  have hb : b ∈ supported A (Set.Iic 0) := by
    rw [mem_supported]
    intro k hk
    have hne : k ≠ 0 := fun h => hk (Set.mem_Iic.mpr h.le)
    change -((LaurentPolynomial.C ε).coeff k) = 0
    rw [C_apply, ite_eq_right hne, neg_zero]
  have hmul := mul_mem_supported_Iic hb htim
  have hre : t.val.re * t.val.re ∈ supported A (Set.Iic 0) := by
    simpa only [add_zero] using mul_mem_supported_Iic htre htre
  have hcross : b * t.val.re * t.val.im ∈ supported A (Set.Iic (-1)) :=
    supported_mono (fun k hk => (show k ≤ 0 + 0 + -2 from hk).trans (by decide))
      (mul_mem_supported_Iic (mul_mem_supported_Iic hb htre) htim)
  have hquad : c * t.val.im * t.val.im ∈ supported A (Set.Iic (-1)) := by
    have hq := mul_mem_supported_Iic (mul_mem_supported_Iic hc₁ htim) htim
    exact hq
  have hrest := sub_mem hcross hquad
  have hn : t.val.norm ∈ supported A (Set.Iic 0) := by
    rw [QuadraticAlgebra.norm_def, add_sub_assoc]
    exact add_mem hre (supported_mono (fun k hk => (show k ≤ -1 from hk).trans (by decide)) hrest)
  have hnt : t.val.norm.coeff 0 = t.val.re.coeff 0 * t.val.re.coeff 0 := by
    rw [QuadraticAlgebra.norm_def, add_sub_assoc]
    change (t.val.re * t.val.re).coeff 0 +
      (b * t.val.re * t.val.im - c * t.val.im * t.val.im).coeff 0 =
        t.val.re.coeff 0 * t.val.re.coeff 0
    rw [mem_supported.mp hrest 0 (by decide), add_zero, mul_coeff_zero_nonpositive htre htre]
  let B := Overlap ε c
  let σ : V := ⟨star t.val, by
    refine ⟨?_, ?_⟩
    · change (star t.val).re ∈ supported A (Set.Iic 0)
      rw [QuadraticAlgebra.re_star]
      exact add_mem htre
        (supported_mono (fun k hk => (show k ≤ 0 + -2 from hk).trans (by decide)) hmul)
    · change (star t.val).im ∈ supported A (Set.Iic (-2))
      exact neg_mem htim⟩
  let N : V := ⟨algebraMap (LaurentPolynomial A) B t.val.norm, ⟨hn, zero_mem _⟩⟩
  have hN : N ∈ J := by
    have he : N = σ * t := by
      apply Subtype.ext
      change algebraMap (LaurentPolynomial A) B t.val.norm = star t.val * t.val
      rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, mul_comm]
    rw [he]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t)
  let a := t.val.norm.coeff 0
  let p := t.val.norm - LaurentPolynomial.C a
  have hp : p ∈ supported A (Set.Iic (-1)) := by
    rw [mem_supported]
    intro k hk
    change t.val.norm.coeff k - (LaurentPolynomial.C a).coeff k = 0
    rw [C_apply]
    by_cases h : k = 0
    · simp [h, a]
    · rw [ite_eq_right h, sub_zero]
      apply mem_supported.mp hn
      change ¬ k ≤ (0 : ℤ)
      have hh : ¬ k ≤ (-1 : ℤ) := hk
      omega
  have hp' : T 1 * p ∈ supported A (Set.Iic 0) := by
    have hT : (T (1 : ℤ) : LaurentPolynomial A) ∈ supported A (Set.Iic 1) := by
      rw [mem_supported]
      intro k hk
      exact (T_apply k 1).trans (ite_eq_right (fun he => hk (Set.mem_Iic.mpr he.ge)))
    exact mul_mem_supported_Iic hT hp
  let v : V := ⟨algebraMap (LaurentPolynomial A) B (T 1 * p), by
    change (T 1 * p, 0) ∈ infinityChart A 0
    exact ⟨hp', zero_mem _⟩⟩
  have he : N - algebraMap A V a = w * v := by
    apply Subtype.ext
    change algebraMap (LaurentPolynomial A) B t.val.norm -
      algebraMap (LaurentPolynomial A) B (LaurentPolynomial.C a) =
        algebraMap (LaurentPolynomial A) B (T (-1)) * algebraMap (LaurentPolynomial A) B (T 1 * p)
    rw [← map_sub, ← map_mul, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
  have ha : IsUnit a := by
    change IsUnit (t.val.norm.coeff 0)
    rw [hnt]
    exact hu.mul hu
  have h0 := congrArg (Ideal.Quotient.mk J) he
  rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hN, zero_sub, map_mul] at h0
  have hunit : IsUnit (-(Ideal.Quotient.mk J (algebraMap A V a))) :=
    (ha.map ((Ideal.Quotient.mk J).comp (algebraMap A V))).neg
  change IsUnit (Ideal.Quotient.mk J w)
  have hcomm : Commute (Ideal.Quotient.mk J w) (Ideal.Quotient.mk J v) := by
    change Ideal.Quotient.mk J w * Ideal.Quotient.mk J v =
      Ideal.Quotient.mk J v * Ideal.Quotient.mk J w
    rw [← map_mul, ← map_mul, mul_comm w v]
  exact (hcomm.isUnit_mul_iff.mp (h0 ▸ hunit)).1

/-- After imposing the section, the infinity chart restricts isomorphically to the
overlap whenever the infinity parameter is a unit. -/
theorem bijective_infinityRestriction_of_isUnit
    (hw : IsUnit (Ideal.Quotient.mk (Ideal.span {infinityEquation ε c g h hc₁ n h₁})
      (infinityParameter ε c hc₁))) :
    Function.Bijective (chartRestriction (infinityChartAlgebra ε c hc₁)
      (Ideal.span {infinityEquation ε c g h hc₁ n h₁}) (Ideal.span {sectionEquation ε c g h})
      (infinityEquation_le_overlap ε c g h hc₁ n h₁)) := by
  let V := infinityChartAlgebra ε c hc₁
  let w := infinityParameter ε c hc₁
  let s := sectionEquation ε c g h
  let t := infinityEquation ε c g h hc₁ n h₁
  let J : Ideal V := Ideal.span {t}
  let I : Ideal (Overlap ε c) := Ideal.span {s}
  let φ := chartRestriction V J I (infinityEquation_le_overlap ε c g h hc₁ n h₁)
  have ht : (t : Overlap ε c) = (w ^ n : V).val * s := by
    rw [infinityParameter_pow_val, ← Algebra.smul_def]
    rfl
  refine ⟨(injective_iff_map_eq_zero φ).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ (Ideal.Quotient.mk J x) = 0 at hx
    rw [chartRestriction_mk] at hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    obtain ⟨m, hm⟩ := exists_mul_infinityParameter_mem ε c hc₁ z
    let b : V := ⟨(w ^ m : V).val * z, hm⟩
    have he : b * t = w ^ (m + n) * x := by
      apply Subtype.ext
      change ((w ^ m : V).val * z) * (t : Overlap ε c) =
        ((w ^ (m + n) : V).val) * (x : Overlap ε c)
      rw [ht, pow_add, Subalgebra.coe_mul, ← hz]
      ac_rfl
    have hzero : (Ideal.Quotient.mk J w) ^ (m + n) * Ideal.Quotient.mk J x = 0 := by
      rw [← map_pow, ← map_mul, ← he, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self t), mul_zero]
    exact ((hw.pow (m + n)).smul_eq_zero).mp hzero
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨m, hm⟩ := exists_mul_infinityParameter_mem ε c hc₁ x
    let b : V := ⟨(w ^ m : V).val * x, hm⟩
    obtain ⟨u, hu⟩ := hw.pow m
    refine ⟨↑u⁻¹ * Ideal.Quotient.mk J b, ?_⟩
    change φ (↑u⁻¹ * Ideal.Quotient.mk J b) = Ideal.Quotient.mk I x
    have hφb : φ (Ideal.Quotient.mk J b) = φ (u : V ⧸ J) * Ideal.Quotient.mk I x := by
      rw [hu, map_pow, chartRestriction_mk, chartRestriction_mk]
      change Ideal.Quotient.mk I ((w ^ m : V).val * x) =
        (Ideal.Quotient.mk I (w : Overlap ε c)) ^ m * _
      rw [Subalgebra.coe_pow, map_mul, map_pow]
    rw [map_mul, hφb, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- If the leading coefficient of the real section is a unit, the overlap
determines the infinity coordinate, so global sections equal the finite chart. -/
noncomputable def sectionAlgebraEquivFinite_of_isUnit
    (hc₀ : c ∈ supported A (Set.Ici 0))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (hu : IsUnit ((h + ε • g).coeff (n : ℤ))) :
    sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁ ≃ₐ[A]
      (finiteChartAlgebra ε c hc₀ ⧸ Ideal.span {finiteEquation ε c g h hc₀ h₀}) := by
  have hw : IsUnit ((infinityEquation ε c g h hc₁ n h₁).val.re.coeff 0) := by
    change IsUnit ((T (-(n : ℤ)) * (h + ε • g)).coeff 0)
    have hcoeff : (T (-(n : ℤ)) * (h + ε • g)).coeff 0 = (h + ε • g).coeff (n : ℤ) := by
      rw [T]
      simpa only [neg_add_cancel, one_mul] using
        AddMonoidAlgebra.coeff_single_mul_add (h + ε • g) (1 : A) (-(n : ℤ)) (n : ℤ)
    rwa [hcoeff]
  exact chartGluingEquivFinite (finiteChartAlgebra ε c hc₀) (infinityChartAlgebra ε c hc₁)
    (Ideal.span {finiteEquation ε c g h hc₀ h₀}) (Ideal.span {infinityEquation ε c g h hc₁ n h₁})
    (Ideal.span {sectionEquation ε c g h}) (finiteEquation_le_overlap ε c g h hc₀ h₀)
    (infinityEquation_le_overlap ε c g h hc₁ n h₁)
    (bijective_infinityRestriction_of_isUnit ε c hc₁ g h n h₁
      (isUnit_infinityParameter_of_section_constant ε c hc₁ g h n h₁ hw))

end DartLean.J2JapaneseSection

end
