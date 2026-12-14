module

public import DartLean.Slop.RingTheorems.T_102172.SectionSpecialization
public import DartLean.Slop.RingTheorems.T_102172.SectionCharts
public import DartLean.Slop.RingTheorems.T_102172.ChartOrders
public import DartLean.Slop.RingTheorems.T_102172.ChoosePencil
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import DartLean.Slop.RingTheorems.T_102172.SectionLocalization

@[expose] public section

/-! # The local orders of the pencil -/

section

/-! ## The finite local order of the pencil -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial Polynomial

variable {A : Type*} [CommRing A]

/-- On a base where the top coefficient is a unit the pencil section ring is the
ordinary polynomial chart quotient. -/
noncomputable def CoverSection.equivPolynomialSection {n : ℕ} (s : CoverSection A (n : ℤ))
    (c f : A[X]) (hc : s.c = c.toLaurent) (hg : s.g = 0) (hf : s.h = f.toLaurent)
    (hu : IsUnit (s.h.coeff (n : ℤ))) :
    s.Sections ≃ₐ[A] PolynomialSection s.ε c f 0 := by
  refine (sectionAlgebraEquivFinite_of_isUnit s.ε s.c s.c_degree s.g s.h n
    s.infinity_le s.c_nonneg s.finite_le (by simpa only [hg, smul_zero, add_zero] using hu)).trans ?_
  cases s with
  | mk ε c' g h hc₀ hc₁ hg₀ hg₁ hh₀ hh₁ =>
    change c' = c.toLaurent at hc
    change g = 0 at hg
    change h = f.toLaurent at hf
    subst c' g h
    let H := finiteChart_le_comap ε hc₀ hg₀ hh₀
    have hm : Ideal.map (finiteChartPolynomialEquiv ε c).toRingHom
        (Ideal.span {(⟨f, 0⟩ : PolynomialChart ε c)}) =
        Ideal.span {finiteEquation ε c.toLaurent 0 f.toLaurent hc₀ H} := by
      rw [Ideal.map_span, Set.image_singleton]
      congr 1
      rw [Set.singleton_eq_singleton_iff]
      apply Subtype.ext
      change ((finiteChartPolynomialEquiv ε c) (⟨f, 0⟩ : PolynomialChart ε c)).val = _
      rw [finiteChartPolynomialEquiv_apply]
      apply QuadraticAlgebra.ext
      · change f.toLaurent = f.toLaurent + ε • (0 : LaurentPolynomial A)
        rw [smul_zero, add_zero]
      · change (0 : Polynomial A).toLaurent = 0
        rw [map_zero]
    exact (Ideal.quotientEquivAlg _ _ (finiteChartPolynomialEquiv ε c) hm.symm).symm

/-- Write a Laurent-bounded polynomial as an ordinary polynomial, preserving its degree. -/
theorem exists_polynomial_of_supported_bounds {p : LaurentPolynomial A} {n : ℕ}
    (h₀ : p ∈ supported A (Set.Ici 0)) (h₁ : p ∈ supported A (Set.Iic (n : ℤ))) :
    ∃ f : A[X], f.toLaurent = p ∧ f.natDegree ≤ n := by
  obtain ⟨f, rfl⟩ := exists_polynomial_of_mem_nonnegative h₀
  refine ⟨f, rfl, natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_⟩
  have he := (mem_supported.mp h₁) (k : ℤ)
    (fun h => (Nat.not_le.mpr hk) (by exact_mod_cast (show (k : ℤ) ≤ n from h)))
  rw [coeff_toLaurent] at he
  exact (Finsupp.mapDomain_apply_of_injective
    (Nat.castEmbedding (R := ℤ)).injective (AddMonoidAlgebra.coeff f) k).symm.trans he

/-- A nonzero top Laurent coefficient gives the leading coefficient of the ordinary polynomial. -/
theorem leadingCoeff_of_laurent_bound [Nontrivial A] {f : A[X]} {n : ℕ}
    (hn : f.natDegree ≤ n) (hu : IsUnit (f.toLaurent.coeff (n : ℤ))) :
    f.natDegree = n ∧ IsUnit f.leadingCoeff := by
  have h : f.toLaurent.coeff (n : ℤ) = f.coeff n := by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective
      (Nat.castEmbedding (R := ℤ)).injective (AddMonoidAlgebra.coeff f) n
  rw [h] at hu
  have he := natDegree_eq_of_le_of_coeff_ne_zero hn hu.ne_zero
  exact ⟨he, by rw [leadingCoeff, he]; exact hu⟩

/-- When its residue section is étale, a pencil with unit top coefficient gives a finite
étale order over the local base. The residue criterion may be checked after a field extension. -/
theorem CoverSection.finite_etale_of_residue_chart [IsLocalRing A]
    {n : ℕ} (hn : 2 ≤ n) (s : CoverSection A (n : ℤ))
    (hg : s.g = 0) (hu : IsUnit (s.h.coeff (n : ℤ))) (c f : A[X])
    (hc : s.c = c.toLaurent) (hf : s.h = f.toLaurent) (hcd : c.natDegree ≤ 3) (hfd : f.natDegree ≤ n)
    (K : Type*) [Field K] [Algebra (IsLocalRing.ResidueField A) K]
    (he : let ρ := (algebraMap (IsLocalRing.ResidueField A) K).comp
           (algebraMap A (IsLocalRing.ResidueField A))
         Algebra.Etale K (PolynomialSection (ρ s.ε) (c.map ρ) (f.map ρ) ((0 : A[X]).map ρ))) :
    Module.Finite A s.Sections ∧ Algebra.Etale A s.Sections := by
  let e := s.equivPolynomialSection c f hc hg hf hu
  have ⟨hfn, hfu⟩ := leadingCoeff_of_laurent_bound hfd (hf ▸ hu)
  let : Module.Free A (PolynomialSection s.ε c f 0) :=
    free_polynomialSection s.ε hn hfn (by simp) hcd hfu
  let : Module.Finite A (PolynomialSection s.ε c f 0) :=
    Module.Finite.of_basis (polynomialSectionBasis s.ε hn hfn (by simp) hcd hfu)
  let : Algebra.Etale A (PolynomialSection s.ε c f 0) :=
    etale_polynomialSection_of_residue_extension K s.ε hn hfn (by simp) hcd hfu
      he
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Algebra.Etale.of_equiv e.symm⟩

end DartLean.J2JapaneseSection

end

section

/-! ## The finite étale order at the specialization prime -/

namespace DartLean.J2JapaneseSection

open IsLocalRing LaurentPolynomial Polynomial

variable {A R F : Type*} [CommRing A] [CommRing R] [Field F]

/-- There are arbitrarily large odd degrees that are units in a given local ring. -/
theorem exists_pencil_degree (R : Type*) [CommRing R] [IsLocalRing R] (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 2 ≤ n ∧ Odd n ∧ IsUnit (n : R) := by
  let p := ringChar (ResidueField R)
  let k := if p = 0 then 1 else p
  let n := 2 * ((N + 1) * k) + 1
  have hk : 0 < k := by by_cases h : p = 0 <;> simp [k, h, Nat.pos_of_ne_zero]
  have hN : N + 1 ≤ (N + 1) * k := Nat.le_mul_of_pos_right _ hk
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, ⟨(N + 1) * k, rfl⟩, ?_⟩
  · apply (residue_ne_zero_iff_isUnit (n : R)).mp
    rw [map_natCast]
    by_cases h : p = 0
    · let : CharP (ResidueField R) p := ringChar.charP _
      let : CharP (ResidueField R) 0 := h ▸ (ringChar.charP _)
      let : CharZero (ResidueField R) := CharP.charP_to_charZero _
      exact Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
    · simp [n, k, h]

/-- The nonnegative powers of an ordinary polynomial remain nonnegative in its
Laurent expansion. -/
theorem toLaurent_nonneg (p : A[X]) : p.toLaurent ∈ supported A (Set.Ici 0) := by
  rw [mem_supported]
  intro j hj
  rw [← Finsupp.notMem_support_iff, support_coeff_toLaurent]
  intro hj'
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj'
  exact hj (Int.natCast_nonneg i)

/-- The ordinary degree also bounds the Laurent support. -/
theorem toLaurent_degree {p : A[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    p.toLaurent ∈ supported A (Set.Iic (n : ℤ)) := by
  rw [mem_supported]
  intro j hj
  rw [← Finsupp.notMem_support_iff, support_coeff_toLaurent]
  intro hj'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj'
  apply hj
  change (i : ℤ) ≤ n
  exact_mod_cast (le_natDegree_of_mem_supp i hi).trans h

/-- Polynomial and Laurent expansion commute with coefficient maps. -/
theorem mapLaurent_toLaurent (f : A →+* R) (p : A[X]) :
    mapLaurent f p.toLaurent = (p.map f).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, toLaurent_C, toLaurent_X_pow,
      mapLaurent_C, mapLaurent_T]

/-- The pencil over the localization at the specialization kernel is a finite
étale order when its polynomial fibre is étale. -/
theorem finite_etale_pencil_at_ker (φ : A →+* F) (ε : A) (c : A[X])
    (hc : c.natDegree ≤ 3) (cuts : List A) (a b : A) {n : ℕ} (hn : cuts.length < n)
    (hn₂ : 2 ≤ n) (hb : φ b ≠ 0) (hcut : ∀ i : Fin cuts.length, φ cuts[i] = 0)
    (he : Algebra.Etale F (PolynomialSection (φ ε) (c.map φ)
      (Polynomial.C (φ a) - Polynomial.C (φ b) * Polynomial.X ^ n) 0)) :
    let r := RingHom.ker φ
    letI : r.IsPrime := RingHom.ker_isPrime φ
    let R := Localization.AtPrime r
    let s := pencilSection ε c.toLaurent (toLaurent_nonneg c) (toLaurent_degree hc) cuts a b hn
    Module.Finite R (s.map (algebraMap A R)).Sections ∧
      Algebra.Etale R (s.map (algebraMap A R)).Sections := by
  intro r R s
  let : r.IsPrime := RingHom.ker_isPrime φ
  let g := algebraMap A R
  let t := s.map g
  let ψ := Ideal.ResidueField.lift r φ le_rfl (fun x hx =>
    (IsUnit.mk0 _ hx))
  let : Algebra (ResidueField R) F := ψ.toAlgebra
  let θ := (algebraMap (ResidueField R) F).comp (residue R)
  have heq : θ.comp g = φ := by
    ext x
    exact Ideal.ResidueField.lift_algebraMap r φ le_rfl (fun y hy => IsUnit.mk0 _ hy) x
  have hbR : IsUnit (g b) := (IsLocalization.AtPrime.isUnit_to_map_iff R r b).mpr hb
  have htLead : IsUnit (t.h.coeff (n : ℤ)) := by
    change IsUnit ((mapLaurent g (pencilPolynomial cuts a b n)).coeff (n : ℤ))
    rw [AddMonoidAlgebra.coeff_mapRingHom, pencilPolynomial_coeff_top cuts a b hn, map_neg]
    exact hbR.neg
  have hcR : t.c = (c.map g).toLaurent := mapLaurent_toLaurent g c
  obtain ⟨h, hh, hhdeg⟩ := exists_polynomial_of_supported_bounds t.h_nonneg t.h_degree
  have hfR : t.h = h.toLaurent := hh.symm
  have hθ : h.map θ = Polynomial.C (φ a) - Polynomial.C (φ b) * Polynomial.X ^ n := by
    apply Polynomial.toLaurent_injective
    rw [← mapLaurent_toLaurent, ← hfR]
    change ((AddMonoidAlgebra.mapRingHom ℤ θ).comp (AddMonoidAlgebra.mapRingHom ℤ g))
      (pencilPolynomial cuts a b n) = _
    rw [← AddMonoidAlgebra.mapRingHom_comp, heq, map_pencilPolynomial φ cuts a b n hcut]
    simp [mono, LaurentPolynomial.single_eq_C_mul_T, sub_eq_add_neg]
  apply t.finite_etale_of_residue_chart hn₂ (by change mapLaurent g 0 = 0; exact map_zero _)
    htLead (c.map g) h hcR hfR (Polynomial.natDegree_map_le.trans hc) hhdeg F
  change Algebra.Etale F (PolynomialSection (θ (g ε)) ((c.map g).map θ)
    (h.map θ) ((0 : R[X]).map θ))
  rw [hθ, Polynomial.map_map, heq, Polynomial.map_zero]
  rw [← RingHom.comp_apply, heq]
  exact he

section Slope

open J2JapaneseSemiNoetherian

variable {T : Type*} [CommRing T] [IsDomain T] [IsLocalRing T]
  {f : A →+* T} {J : Ideal A} {n : ℕ}

omit [IsDomain T] [IsLocalRing T] in
private theorem map_pencil_nonzero {x : T} (hx : x ≠ 0) :
    algebraMap T (FractionRing T) x ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective T _)).mpr hx

/-- A squarefree pencil gives the odd quadratic cover an étale generic fibre. -/
theorem SquarefreePencil.etale_odd (P : SquarefreePencil f J n) (ho : Odd n)
    (hn : IsUnit (n : T)) (h2 : IsUnit (2 : T)) :
    let F := FractionRing T
    let a := algebraMap T F (f P.a)
    let b := algebraMap T F (f P.b)
    Algebra.Etale F (PolynomialSection (0 : F) (X ^ 3 - X) (Polynomial.C a - Polynomial.C b * X ^ n) 0) := by
  intro F a b
  have ha : a ≠ 0 := map_pencil_nonzero P.a_ne
  have hb : b ≠ 0 := map_pencil_nonzero P.b_ne
  apply etale_polynomialSection_slope_odd a b hb n ho
    (by simpa using map_pencil_nonzero hn.ne_zero)
    (by rw [← map_ofNat (algebraMap T F) 2]; exact map_pencil_nonzero h2.ne_zero) (div_ne_zero ha hb)
  · intro h
    have hh := (div_eq_iff hb).mp h
    have hne := map_pencil_nonzero P.sub_ne
    rw [map_sub] at hne
    change a - b ≠ 0 at hne
    exact hne (sub_eq_zero.mpr (by simpa using hh))
  · intro h
    have hh := (div_eq_iff hb).mp h
    have hne := map_pencil_nonzero P.add_ne
    rw [map_add] at hne
    change a + b ≠ 0 at hne
    exact hne (by simpa using congrArg (· + b) hh)

/-- A squarefree pencil gives the even quadratic cover an étale generic fibre. -/
theorem SquarefreePencil.etale_even (P : SquarefreePencil f J n) (ho : Odd n)
    (hn : IsUnit (n : T)) (h2 : ¬ IsUnit (2 : T)) :
    let F := FractionRing T
    let a := algebraMap T F (f P.a)
    let b := algebraMap T F (f P.b)
    Algebra.Etale F (PolynomialSection (1 : F) (X ^ 3) (Polynomial.C a - Polynomial.C b * X ^ n) 0) := by
  intro F a b
  have ha : a ≠ 0 := map_pencil_nonzero P.a_ne
  have hb : b ≠ 0 := map_pencil_nonzero P.b_ne
  apply etale_polynomialSection_slope_even a b hb n ho
    (by simpa using map_pencil_nonzero hn.ne_zero) (div_ne_zero ha hb)
  intro h
  have hh := congrArg (· * b ^ 3) h
  have hne := map_pencil_nonzero (P.cubic_ne h2)
  apply hne
  rw [map_add, map_mul, map_pow, map_pow, map_pow, map_ofNat]
  simpa [div_pow, add_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hb)] using hh

end Slope

end DartLean.J2JapaneseSection

end

section

/-! ## The polynomial chart at infinity -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial Polynomial

variable {A : Type*} [CommRing A]

/-- Write a polynomial in the Laurent variable x⁻¹. -/
noncomputable def toInverseLaurent : A[X] →+* LaurentPolynomial A :=
  (invert (R := A)).toRingHom.comp Polynomial.toLaurent

theorem toInverseLaurent_C (a : A) :
    toInverseLaurent (Polynomial.C a) = LaurentPolynomial.C a := by
  change invert (Polynomial.C a).toLaurent = _
  rw [Polynomial.toLaurent_C, invert_C]

theorem toInverseLaurent_X : toInverseLaurent (X : A[X]) = T (-1) := by
  change invert (X : A[X]).toLaurent = _
  rw [Polynomial.toLaurent_X, invert_T]

theorem toInverseLaurent_injective :
    Function.Injective (toInverseLaurent : A[X] →+* LaurentPolynomial A) :=
  invert.injective.comp Polynomial.toLaurent_injective

theorem toInverseLaurent_mem_nonpositive (p : A[X]) :
    toInverseLaurent p ∈ supported A (Set.Iic 0) := by
  rw [mem_supported]
  intro k hk
  change (invert p.toLaurent).coeff k = 0
  rw [invert_apply]
  exact mem_supported.mp (toLaurent_mem_nonnegative p) (-k)
    (fun h => hk (show k ≤ 0 by change 0 ≤ -k at h; omega))

theorem exists_polynomial_of_mem_nonpositive {p : LaurentPolynomial A}
    (hp : p ∈ supported A (Set.Iic 0)) : ∃ q : A[X], toInverseLaurent q = p := by
  have hn : invert p ∈ supported A (Set.Ici 0) := by
    rw [mem_supported]
    intro k hk
    rw [invert_apply]
    exact mem_supported.mp hp (-k)
      (fun h => hk (show 0 ≤ k by change -k ≤ 0 at h; omega))
  obtain ⟨q, hq⟩ := exists_polynomial_of_mem_nonnegative hn
  refine ⟨q, LaurentPolynomial.ext fun k => ?_⟩
  change (invert q.toLaurent).coeff k = _
  rw [hq, invert_apply, invert_apply, neg_neg]

private theorem inverseLaurent_scaled_mem (p : A[X]) :
    (T (-2) * toInverseLaurent p) ∈ supported A (Set.Iic (-0 - 2)) := by
  have ht : (T (-2) : LaurentPolynomial A) ∈ supported A (Set.Iic (-2)) := by
    rw [mem_supported]
    intro k hk
    rw [T_apply, ite_eq_right (fun (h : (-2 : ℤ) = k) => hk (h ▸ Set.mem_Iic.mpr (le_refl (_ : ℤ))))]
  simpa only [add_zero, neg_zero, zero_sub] using
    mul_mem_supported_Iic ht (toInverseLaurent_mem_nonpositive p)

/-- The chart at infinity is a quadratic polynomial chart in the inverse coordinate.
The two compatibility equations express the rescaling z' = x⁻² z. -/
@[no_expose] noncomputable def infinityChartPolynomialEquiv (ε : A) (c : LaurentPolynomial A)
    (hc : c ∈ supported A (Set.Iic 3)) (d e : A[X])
    (hd : toInverseLaurent d = T (-4) * c)
    (he : toInverseLaurent e = T (-2) * -LaurentPolynomial.C ε) :
    QuadraticAlgebra A[X] d e ≃ₐ[A] infinityChartAlgebra ε c hc := by
  let F : QuadraticAlgebra A[X] d e →ₐ[A] infinityChartAlgebra ε c hc :=
    { toFun := fun x => ⟨⟨toInverseLaurent x.re, T (-2) * toInverseLaurent x.im⟩,
        ⟨toInverseLaurent_mem_nonpositive _, inverseLaurent_scaled_mem _⟩⟩
      map_one' := Subtype.ext (QuadraticAlgebra.ext (map_one _) (by change T (-2) * toInverseLaurent 0 = 0; rw [map_zero, mul_zero]))
      map_zero' := Subtype.ext (QuadraticAlgebra.ext (map_zero _) (by simp))
      map_add' := fun x y => Subtype.ext
        (QuadraticAlgebra.ext (map_add _ _ _) (by
          change T (-2) * toInverseLaurent (x.im + y.im) =
            T (-2) * toInverseLaurent x.im + T (-2) * toInverseLaurent y.im
          rw [map_add, mul_add]))
      map_mul' := fun x y => Subtype.ext (by
        change (⟨toInverseLaurent (x * y).re, T (-2) * toInverseLaurent (x * y).im⟩ : Overlap ε c) =
          ⟨toInverseLaurent x.re, T (-2) * toInverseLaurent x.im⟩ *
            ⟨toInverseLaurent y.re, T (-2) * toInverseLaurent y.im⟩
        have hT : (T (-4) : LaurentPolynomial A) = T (-2) * T (-2) := by rw [← T_add]; rfl
        apply QuadraticAlgebra.ext <;>
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, hd, he,
            hT, LaurentPolynomial.C_eq_algebraMap] <;> ring)
      commutes' := fun a => Subtype.ext
        (QuadraticAlgebra.ext (toInverseLaurent_C a) (by
          change T (-2) * toInverseLaurent 0 = 0
          rw [map_zero, mul_zero])) }
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y heq
    have hr := congrArg (fun q : infinityChartAlgebra ε c hc => q.val.re) heq
    have hi := congrArg (fun q : infinityChartAlgebra ε c hc => q.val.im) heq
    refine QuadraticAlgebra.ext (toInverseLaurent_injective hr) (toInverseLaurent_injective ?_)
    change T (-2) * toInverseLaurent x.im = T (-2) * toInverseLaurent y.im at hi
    have hT : (T 2 : LaurentPolynomial A) * T (-2) = 1 := by rw [← T_add]; exact T_zero
    simpa only [← mul_assoc, hT, one_mul] using congrArg (fun p => (T 2 : LaurentPolynomial A) * p) hi
  · intro x
    have hx : (x.val.re, x.val.im) ∈ infinityChart A 0 := x.property
    obtain ⟨a, ha⟩ := exists_polynomial_of_mem_nonpositive hx.1
    have ht : (T 2 : LaurentPolynomial A) ∈ supported A (Set.Iic 2) := by
      rw [mem_supported]
      intro k hk
      rw [T_apply, ite_eq_right (fun (h : (2 : ℤ) = k) => hk (h ▸ Set.mem_Iic.mpr (le_refl (_ : ℤ))))]
    have hs : T 2 * x.val.im ∈ supported A (Set.Iic 0) :=
      mul_mem_supported_Iic ht hx.2
    obtain ⟨b, hb⟩ := exists_polynomial_of_mem_nonpositive hs
    refine ⟨⟨a, b⟩, Subtype.ext (QuadraticAlgebra.ext ha ?_)⟩
    change T (-2) * toInverseLaurent b = x.val.im
    rw [hb, ← mul_assoc, ← T_add, show (-2 : ℤ) + 2 = 0 by decide, T_zero, one_mul]

theorem infinityChartPolynomialEquiv_apply (ε : A) (c : LaurentPolynomial A)
    (hc : c ∈ supported A (Set.Iic 3)) (d e : A[X])
    (hd : toInverseLaurent d = T (-4) * c)
    (he : toInverseLaurent e = T (-2) * -LaurentPolynomial.C ε)
    (q : QuadraticAlgebra A[X] d e) :
    (infinityChartPolynomialEquiv ε c hc d e hd he q).val =
      ⟨toInverseLaurent q.re, T (-2) * toInverseLaurent q.im⟩ := by
  rfl

/-- The infinity quotient for a scalar section is the quotient by its reversed polynomial. -/
noncomputable def infinityChartPolynomialQuotientEquiv {n : ℤ} (s : CoverSection A n)
    (d e p : A[X]) (hd : toInverseLaurent d = T (-4) * s.c)
    (he : toInverseLaurent e = T (-2) * -LaurentPolynomial.C s.ε)
    (hg : s.g = 0) (hp : toInverseLaurent p = T (-n) * s.h) :
    (QuadraticAlgebra A[X] d e ⧸
      Ideal.span {(⟨p, 0⟩ : QuadraticAlgebra A[X] d e)}) ≃ₐ[A]
      (infinityChartAlgebra s.ε s.c s.c_degree ⧸ Ideal.span
        {infinityEquation s.ε s.c s.g s.h s.c_degree n s.infinity_le}) := by
  let E := infinityChartPolynomialEquiv s.ε s.c s.c_degree d e hd he
  refine Ideal.quotientEquivAlg _ _ E ?_
  symm
  rw [Ideal.map_span, Set.image_singleton]
  congr 1
  rw [Set.singleton_eq_singleton_iff]
  apply Subtype.ext
  change (E (⟨p, 0⟩ : QuadraticAlgebra A[X] d e)).val = _
  rw [infinityChartPolynomialEquiv_apply]
  apply QuadraticAlgebra.ext
  · change toInverseLaurent p = T (-n) * (s.h + s.ε • s.g)
    rw [hp, hg, smul_zero, add_zero]
  · change T (-2) * toInverseLaurent 0 = T (-n) * s.g
    rw [hg, map_zero, mul_zero, mul_zero]

end DartLean.J2JapaneseSection

end

section

/-! ## The simple-extension tower in each pencil chart -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A : Type*} [CommRing A]

private theorem toLaurent_pencil (a b : A) (n : ℕ) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X ^ n).toLaurent =
      C a - C b * T (n : ℤ) := by
  rw [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_C,
    Polynomial.toLaurent_X, T_pow, mul_one]

private theorem inverseLaurent_reverse_pencil (a b : A) (n : ℕ) :
    toInverseLaurent (Polynomial.C (-b) - Polynomial.C (-a) * Polynomial.X ^ n) =
      T (-(n : ℤ)) * (C a - C b * T (n : ℤ)) := by
  have ht : (T (-(n : ℤ)) : LaurentPolynomial A) * T (n : ℤ) = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  rw [map_sub, map_mul, map_pow, toInverseLaurent_C, toInverseLaurent_C, toInverseLaurent_X,
    T_pow, mul_neg_one, map_neg, map_neg, mul_sub]
  rw [mul_left_comm (T (-(n : ℤ))) (C b), ht, mul_one]
  ring

/-- Where the top coefficient is a unit the pencil order is the monic slope tower. -/
@[no_expose] noncomputable def finitePencilTower {n : ℕ} (hn : 0 < n) (s : CoverSection A (n : ℤ))
    (c : Polynomial A) (hc : s.c = c.toLaurent) {a b u : A}
    (hb : IsUnit b) (hu : b * u = a)
    (hg : s.g = 0) (hh : s.h = C a - C b * T (n : ℤ)) :
    let p := Polynomial.X ^ n - Polynomial.C u
    s.Sections ≃ₐ[A] AdjoinRoot (Polynomial.X ^ 2 -
      Polynomial.C (AdjoinRoot.mk p (-Polynomial.C s.ε)) * Polynomial.X -
        Polynomial.C (AdjoinRoot.mk p c)) := by
  let f := Polynomial.C a - Polynomial.C b * Polynomial.X ^ n
  have hf : s.h = f.toLaurent := hh.trans (toLaurent_pencil a b n).symm
  have ht : s.h.coeff (n : ℤ) = -b := by
    have H := pencilPolynomial_coeff_top ([] : List A) a b hn
    rw [hh]
    have hp : pencilPolynomial ([] : List A) a b n = C a - C b * T (n : ℤ) := by
      simp only [pencilPolynomial, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        single_eq_C_mul_T, T_zero, mul_one, map_neg, neg_mul, sub_eq_add_neg]
    rwa [hp] at H
  exact (s.equivPolynomialSection c f hc hg hf (ht ▸ hb.neg)).trans <|
    (scalarQuadraticQuotientEquivSlope c (-Polynomial.C s.ε) a b u hb hu n).trans
      (scalarQuadraticQuotientEquivTower c (-Polynomial.C s.ε) _)

/-- Where the constant coefficient is a unit the infinity order is the tower for the reciprocal
slope, with the rescaled quadratic equation. -/
@[no_expose] noncomputable def infinityPencilTower {n : ℕ} (hn : 0 < n) (s : CoverSection A (n : ℤ))
    (d e : Polynomial A) (hd : toInverseLaurent d = T (-4) * s.c)
    (he : toInverseLaurent e = T (-2) * -C s.ε) {a b v : A}
    (ha : IsUnit a) (hv : a * v = b)
    (hg : s.g = 0) (hh : s.h = C a - C b * T (n : ℤ)) :
    let p := Polynomial.X ^ n - Polynomial.C v
    s.Sections ≃ₐ[A] AdjoinRoot (Polynomial.X ^ 2 -
      Polynomial.C (AdjoinRoot.mk p e) * Polynomial.X -
        Polynomial.C (AdjoinRoot.mk p d)) := by
  let f := Polynomial.C (-b) - Polynomial.C (-a) * Polynomial.X ^ n
  have hf : toInverseLaurent f = T (-(n : ℤ)) * s.h :=
    (inverseLaurent_reverse_pencil a b n).trans (congrArg (T (-(n : ℤ)) * ·) hh.symm)
  have hv' : (-a) * v = -b := by rw [neg_mul, hv]
  exact (sectionAlgebraEquivInfinity_of_isUnit s (finiteParameter_isUnit_of_pencil hn s ha hg hh)).trans <|
    (infinityChartPolynomialQuotientEquiv s d e f hd he hg hf).symm.trans <|
    (scalarQuadraticQuotientEquivSlope d e (-b) (-a) v ha.neg hv' n).trans
      (scalarQuadraticQuotientEquivTower d e _)

end DartLean.J2JapaneseSection

end

section

/-! ## Normality of the two pencil chart orders over a DVR -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial Polynomial

/-- The maximal localizations of an order are integrally closed domains. -/
abbrev NormalMaximalLocalizations (R : Type*) [CommRing R] : Prop :=
  ∀ (q : Ideal R) [q.IsMaximal],
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)

private theorem normalMaximalLocalizations_of_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : NormalMaximalLocalizations R) : NormalMaximalLocalizations S := by
  intro q hq
  let : Algebra R S := e.toRingHom.toAlgebra
  let : IsLocalization (⊥ : Submonoid R) R := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid R) S :=
    IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofCommutes (e := e) fun _ => rfl)
  let p := q.under R
  let : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.surjective
  let := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (⊥ : Submonoid R)
    (Localization.AtPrime q) q
  let E : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    (IsLocalization.algEquiv p.primeCompl _ (Localization.AtPrime q)).toRingEquiv
  obtain ⟨_, _⟩ := hR p
  exact ⟨E.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E⟩

variable {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

/-- At a height-one point where the leading coefficient is a unit, the odd model is normal
at every maximal localization when the origin and both nonzero branch values are simple. -/
theorem normal_maximal_localizations_finite_odd {n : ℕ} (hn : Odd n)
    (s : CoverSection V (n : ℤ)) (hε : s.ε = 0)
    (hc : s.c = (Polynomial.X ^ 3 - Polynomial.X : V[X]).toLaurent)
    {a b u : V} (hb : IsUnit b) (hu : b * u = a)
    (hg : s.g = 0) (hh : s.h = LaurentPolynomial.C a - LaurentPolynomial.C b * T (n : ℤ))
    (h2 : IsUnit (2 : V)) (hn' : IsUnit (n : V))
    (hzero : IsUnit u ∨ Irreducible u)
    (hm : IsUnit (u - 1) ∨ Irreducible (u - 1)) (hp : IsUnit (u + 1) ∨ Irreducible (u + 1)) :
    NormalMaximalLocalizations (↥s.Sections) := by
  let p := Polynomial.X ^ n - Polynomial.C u
  let x := AdjoinRoot.root p
  let E := finitePencilTower hn.pos s (Polynomial.X ^ 3 - Polynomial.X) hc hb hu hg hh
  have he : (Polynomial.X ^ 2 - Polynomial.C (AdjoinRoot.mk p (-Polynomial.C s.ε)) * Polynomial.X -
        Polynomial.C (AdjoinRoot.mk p (Polynomial.X ^ 3 - Polynomial.X))) =
      (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)) := by
    simp only [hε, neg_zero, map_zero, zero_mul, sub_zero, map_sub, map_pow, AdjoinRoot.mk_X, x]
  let e := E.trans ((AdjoinRoot.algEquivOfEq (AdjoinRoot p) _ _ he).restrictScalars V)
  apply normalMaximalLocalizations_of_equiv e.symm.toRingEquiv
  rcases hzero with hu' | hu'
  · exact normal_localizations_unit_slope_odd hn hn' hu' h2 hm hp
  · obtain ⟨_, _, hroot⟩ := dvr_adjoinRoot_slope hu' hn.pos
    obtain ⟨_, _⟩ := dvr_adjoinRoot_origin_odd hroot
    intro q hq
    exact ⟨inferInstance, inferInstance⟩

/-- At a height-one point where the leading coefficient is a unit, the even model is normal
when its origin and discriminant zeros are simple. -/
theorem normal_maximal_localizations_finite_even {n : ℕ} (hn : Odd n)
    (s : CoverSection V (n : ℤ)) (hε : s.ε = 1)
    (hc : s.c = (Polynomial.X ^ 3 : V[X]).toLaurent)
    {a b u : V} (hb : IsUnit b) (hu : b * u = a)
    (hg : s.g = 0) (hh : s.h = LaurentPolynomial.C a - LaurentPolynomial.C b * T (n : ℤ))
    (hn' : IsUnit (n : V)) (hzero : IsUnit u ∨ Irreducible u)
    (hd : IsUnit (1 + 4 ^ n * u ^ 3) ∨ Irreducible (1 + 4 ^ n * u ^ 3)) :
    NormalMaximalLocalizations (↥s.Sections) := by
  let p := Polynomial.X ^ n - Polynomial.C u
  let x := AdjoinRoot.root p
  let E := finitePencilTower hn.pos s (Polynomial.X ^ 3) hc hb hu hg hh
  have he : (Polynomial.X ^ 2 - Polynomial.C (AdjoinRoot.mk p (-Polynomial.C s.ε)) * Polynomial.X -
        Polynomial.C (AdjoinRoot.mk p (Polynomial.X ^ 3))) =
      (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (x ^ 3)) := by
    simp only [hε, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, map_pow,
      AdjoinRoot.mk_X, x]
  let e := E.trans ((AdjoinRoot.algEquivOfEq (AdjoinRoot p) _ _ he).restrictScalars V)
  apply normalMaximalLocalizations_of_equiv e.symm.toRingEquiv
  rcases hzero with hu' | hu'
  · exact normal_localizations_unit_slope_even hn hn' hu' hd
  · obtain ⟨_, _, (hroot : Irreducible x)⟩ := dvr_adjoinRoot_slope hu' hn.pos
    have := etale_adjoinRoot_origin_even ((IsLocalRing.mem_maximalIdeal _).mpr hroot.not_isUnit)
    intro q hq
    exact ⟨TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed (AdjoinRoot p) q,
      TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (AdjoinRoot p) q⟩

/-- At a zero of the leading coefficient the reciprocal slope is a uniformizer, and
the odd quadratic at infinity is Eisenstein. -/
theorem normal_maximal_localizations_infinity_odd {n : ℕ} (hn : 0 < n)
    (s : CoverSection V (n : ℤ)) (hε : s.ε = 0) (hc : s.c = T 3 - T 1)
    {a b v : V} (ha : IsUnit a) (hv : a * v = b) (hv' : Irreducible v)
    (hg : s.g = 0) (hh : s.h = LaurentPolynomial.C a - LaurentPolynomial.C b * T (n : ℤ)) :
    NormalMaximalLocalizations (↥s.Sections) := by
  let p := Polynomial.X ^ n - Polynomial.C v
  let w := AdjoinRoot.root p
  have hd : toInverseLaurent (Polynomial.X - Polynomial.X ^ 3 : V[X]) = T (-4) * s.c := by
    rw [hc, map_sub, map_pow, toInverseLaurent_X, T_pow, mul_neg_one, mul_sub, ← T_add, ← T_add]
    rfl
  have hlin : toInverseLaurent (0 : V[X]) = T (-2) * -LaurentPolynomial.C s.ε := by simp [hε]
  let E := infinityPencilTower hn s (Polynomial.X - Polynomial.X ^ 3) 0 hd hlin ha hv hg hh
  have he : (Polynomial.X ^ 2 - Polynomial.C (AdjoinRoot.mk p 0) * Polynomial.X -
        Polynomial.C (AdjoinRoot.mk p (Polynomial.X - Polynomial.X ^ 3))) =
      (Polynomial.X ^ 2 - Polynomial.C (w - w ^ 3)) := by
    simp only [map_zero, zero_mul, sub_zero, map_sub, map_pow, AdjoinRoot.mk_X, w]
  let e := E.trans ((AdjoinRoot.algEquivOfEq (AdjoinRoot p) _ _ he).restrictScalars V)
  apply normalMaximalLocalizations_of_equiv e.symm.toRingEquiv
  obtain ⟨_, _, hroot⟩ := dvr_adjoinRoot_slope hv' hn
  obtain ⟨_, _⟩ := dvr_adjoinRoot_infinity_odd hroot
  intro q hq
  exact ⟨inferInstance, inferInstance⟩

/-- The reciprocal slope gives the Eisenstein infinity branch in the even model as well. -/
theorem normal_maximal_localizations_infinity_even {n : ℕ} (hn : 0 < n)
    (s : CoverSection V (n : ℤ)) (hε : s.ε = 1) (hc : s.c = T 3)
    {a b v : V} (ha : IsUnit a) (hv : a * v = b) (hv' : Irreducible v)
    (hg : s.g = 0) (hh : s.h = LaurentPolynomial.C a - LaurentPolynomial.C b * T (n : ℤ)) :
    NormalMaximalLocalizations (↥s.Sections) := by
  let p := Polynomial.X ^ n - Polynomial.C v
  let w := AdjoinRoot.root p
  have hd : toInverseLaurent (Polynomial.X : V[X]) = T (-4) * s.c := by
    rw [hc, toInverseLaurent_X, ← T_add]
    rfl
  have hlin : toInverseLaurent (-(Polynomial.X ^ 2) : V[X]) = T (-2) * -LaurentPolynomial.C s.ε := by
    rw [hε, map_neg, map_pow, toInverseLaurent_X, T_pow, mul_neg_one]
    simp
  let E := infinityPencilTower hn s Polynomial.X (-(Polynomial.X ^ 2)) hd hlin ha hv hg hh
  have he :
      (Polynomial.X ^ 2 - Polynomial.C (AdjoinRoot.mk p (-(Polynomial.X ^ 2))) * Polynomial.X -
        Polynomial.C (AdjoinRoot.mk p Polynomial.X)) =
      (Polynomial.X ^ 2 + Polynomial.C (w ^ 2) * Polynomial.X - Polynomial.C w) := by
    simp only [map_neg, map_pow, AdjoinRoot.mk_X, map_neg, neg_mul, sub_neg_eq_add, w]
  let e := E.trans ((AdjoinRoot.algEquivOfEq (AdjoinRoot p) _ _ he).restrictScalars V)
  apply normalMaximalLocalizations_of_equiv e.symm.toRingEquiv
  obtain ⟨_, _, hroot⟩ := dvr_adjoinRoot_slope hv' hn
  obtain ⟨_, _⟩ := dvr_adjoinRoot_infinity_even hroot
  intro q hq
  exact ⟨inferInstance, inferInstance⟩

end DartLean.J2JapaneseSection

end

section

/-! ## The squarefree pencil gives normal local orders at height one -/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing J2JapaneseSection LaurentPolynomial
open scoped Polynomial

variable {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

private theorem unit_or_irreducible_of_notMem_square {x : V}
    (hx : x ∉ maximalIdeal V ^ 2) : IsUnit x ∨ Irreducible x := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  cases k with
  | zero => exact Or.inl (by simpa only [pow_zero, mul_one] using u.isUnit)
  | succ k =>
    cases k with
    | zero => exact Or.inr (by simpa only [Nat.zero_add, pow_one] using
        (irreducible_units_mul u).mpr hπ)
    | succ k =>
      exfalso
      apply hx
      rw [show k + 1 + 1 = 2 + k by omega, pow_add, ← mul_assoc, mul_comm (↑u : V)]
      exact Ideal.mul_mem_right _ _
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ((mem_maximalIdeal _).mpr hπ.not_isUnit) 2))

omit [IsDomain V] [IsDiscreteValuationRing V] in
private theorem unit_or_irreducible_of_mul_unit {x b : V} (hb : IsUnit b)
    (h : IsUnit (b * x) ∨ Irreducible (b * x)) : IsUnit x ∨ Irreducible x :=
  h.imp (fun hu => isUnit_of_dvd_unit ⟨b, mul_comm b x⟩ hu)
    ((irreducible_isUnit_mul hb).mp)

variable {A T : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsLocalRing T]
  [Algebra A T]

omit [IsDomain T] [IsLocalRing T] in
private theorem isUnit_at_heightOne {P : KrullSections.HeightOne T} {a : T}
    (ha : a ∉ P.val) : IsUnit (algebraMap T (KrullSections.Loc P) a) :=
  IsLocalization.map_units _ (⟨a, ha⟩ : P.val.primeCompl)

/-- The specialized chart order is normal at each maximal localization over a height-one DVR. -/
theorem SquarefreePencil.normal_local_orders {J : Ideal A} {n : ℕ}
    (Pencil : SquarefreePencil (algebraMap A T) J n)
    (hT : IsKrullDomainPred T) (hn : Odd n) (hnT : IsUnit (n : T))
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (hlen : cuts.length < n)
    (hcut : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0)
    (hcase :
      (IsUnit (2 : T) ∧ ε = 0 ∧ c = (Polynomial.X ^ 3 - Polynomial.X : A[X]).toLaurent) ∨
      (¬ IsUnit (2 : T) ∧ ε = 1 ∧ c = (Polynomial.X ^ 3 : A[X]).toLaurent))
    (P : KrullSections.HeightOne T) :
    let V := KrullSections.Loc P
    let i := (algebraMap T V).comp (algebraMap A T)
    let s := (pencilSection ε c c₀ c₁ cuts Pencil.a Pencil.b hlen).map i
    NormalMaximalLocalizations (↥s.Sections) := by
  intro V i s
  let : IsDiscreteValuationRing V := hT.1 _ P.property.1 P.property.2
  let j := algebraMap T V
  let a := i Pencil.a
  let b := i Pencil.b
  have hscomp (x : A) : i x = j (algebraMap A T x) := rfl
  have hns : IsUnit (n : V) := by simpa only [map_natCast] using hnT.map j
  have hg : s.g = 0 := (mapLaurent i).map_zero
  have hh : s.h = C a - C b * LaurentPolynomial.T (n : ℤ) := by
    change mapLaurent i (pencilPolynomial cuts Pencil.a Pencil.b n) = _
    rw [map_pencilPolynomial i cuts Pencil.a Pencil.b n
      (fun k => by rw [hscomp, hcut k, map_zero])]
    simp only [mono, single_eq_C_mul_T, T_zero, mul_one, map_neg, neg_mul, sub_eq_add_neg, a, b]
  have haSq : IsUnit a ∨ Irreducible a := by
    apply unit_or_irreducible_of_notMem_square
    change i Pencil.a ∉ _
    rw [hscomp]
    exact Pencil.a_squarefree P
  have hbSq : IsUnit b ∨ Irreducible b := by
    apply unit_or_irreducible_of_notMem_square
    change i Pencil.b ∉ _
    rw [hscomp]
    exact Pencil.b_squarefree P
  have normFinite (hb : IsUnit b) : NormalMaximalLocalizations (↥s.Sections) := by
    let u := hb.unit
    let x := (↑u⁻¹ : V) * a
    have hu : b * x = a := by
      rw [← hb.unit_spec]
      change (u : V) * (↑u⁻¹ * a) = a
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have hx : IsUnit x ∨ Irreducible x :=
      unit_or_irreducible_of_mul_unit hb (hu ▸ haSq)
    rcases hcase with ⟨h2, hε, hc⟩ | ⟨h2, hε, hc⟩
    · have hε' : s.ε = 0 := by change i ε = 0; rw [hε, map_zero]
      have hc' : s.c = (Polynomial.X ^ 3 - Polynomial.X : V[X]).toLaurent := by
        change mapLaurent i c = _
        simp only [hc, map_sub, map_pow, Polynomial.toLaurent_X, mapLaurent_T]
      have hminus : IsUnit (a - b) ∨ Irreducible (a - b) := by
        apply unit_or_irreducible_of_notMem_square
        change a - b ∉ maximalIdeal V ^ 2
        rw [show a - b = j (algebraMap A T Pencil.a - algebraMap A T Pencil.b) by
          rw [map_sub]; exact congrArg₂ (· - ·) (hscomp _) (hscomp _)]
        exact Pencil.sub_squarefree h2 P
      have hplus : IsUnit (a + b) ∨ Irreducible (a + b) := by
        apply unit_or_irreducible_of_notMem_square
        change a + b ∉ maximalIdeal V ^ 2
        rw [show a + b = j (algebraMap A T Pencil.a + algebraMap A T Pencil.b) by
          rw [map_add]; exact congrArg₂ (· + ·) (hscomp _) (hscomp _)]
        exact Pencil.add_squarefree h2 P
      have hm : IsUnit (x - 1) ∨ Irreducible (x - 1) :=
        unit_or_irreducible_of_mul_unit hb (by rw [mul_sub, hu, mul_one]; exact hminus)
      have hp : IsUnit (x + 1) ∨ Irreducible (x + 1) :=
        unit_or_irreducible_of_mul_unit hb (by rw [mul_add, hu, mul_one]; exact hplus)
      exact normal_maximal_localizations_finite_odd hn s hε' hc' hb hu hg hh
        (by simpa only [map_ofNat] using h2.map j) hns hx hm hp
    · have hε' : s.ε = 1 := by change i ε = 1; rw [hε, map_one]
      have hc' : s.c = (Polynomial.X ^ 3 : V[X]).toLaurent := by
        change mapLaurent i c = _
        simp only [hc, map_pow, Polynomial.toLaurent_X, mapLaurent_T]
      have hd : IsUnit (1 + 4 ^ n * x ^ 3) ∨ Irreducible (1 + 4 ^ n * x ^ 3) := by
        by_cases htwo : (2 : T) ∈ P.val
        · left
          have hm : (2 : V) ∈ maximalIdeal V := by
            rw [← map_ofNat j]
            exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V P.val _).mpr htwo
          have hm' : (4 : V) ∈ maximalIdeal V := by
            rw [show (4 : V) = 2 ^ 2 by norm_num]
            exact (maximalIdeal V).pow_mem_of_mem hm 2 (by decide)
          refine notMem_maximalIdeal.mp fun hsum => ?_
          have hmul := (maximalIdeal V).mul_mem_right (x ^ 3)
            ((maximalIdeal V).pow_mem_of_mem hm' n hn.pos)
          exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr (by
            simpa only [add_sub_cancel_right] using (maximalIdeal V).sub_mem hsum hmul))
        · have h3 : IsUnit (3 : T) := by
            refine IsLocalRing.notMem_maximalIdeal.mp fun h3 => ?_
            have h2m : (2 : T) ∈ maximalIdeal T := (IsLocalRing.mem_maximalIdeal _).mpr h2
            have hh := (maximalIdeal T).sub_mem h3 h2m
            rw [show (3 : T) - 2 = 1 by ring] at hh
            exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr hh)
          apply unit_or_irreducible_of_mul_unit (hb.pow 3)
          have heq : b ^ 3 * (1 + 4 ^ n * x ^ 3) = b ^ 3 + 4 ^ n * a ^ 3 := by
            rw [mul_add, mul_one, mul_left_comm _ (4 ^ n), ← mul_pow, hu]
          rw [heq]
          apply unit_or_irreducible_of_notMem_square
          change b ^ 3 + 4 ^ n * a ^ 3 ∉ maximalIdeal V ^ 2
          rw [show b ^ 3 + 4 ^ n * a ^ 3 = j ((algebraMap A T Pencil.b) ^ 3 +
                4 ^ n * (algebraMap A T Pencil.a) ^ 3) by
              simp only [map_add, map_mul, map_pow, map_ofNat, a, b, hscomp]]
          exact Pencil.cubic_squarefree h2 P htwo (fun hm => P.property.1.ne_top
            (Ideal.eq_top_of_isUnit_mem _ hm h3))
      exact normal_maximal_localizations_finite_even hn s hε' hc' hb hu hg hh hns hx hd
  rcases Pencil.disjoint P with ha | hb
  · have hau : IsUnit a := by
      change IsUnit (i Pencil.a)
      rw [hscomp]
      exact isUnit_at_heightOne ha
    rcases hbSq with hbu | hbi
    · exact normFinite hbu
    · let u := hau.unit
      let v := (↑u⁻¹ : V) * b
      have hv : a * v = b := by
        rw [← hau.unit_spec]
        change (u : V) * (↑u⁻¹ * b) = b
        rw [← mul_assoc, Units.mul_inv, one_mul]
      have hvi : Irreducible v := (irreducible_isUnit_mul hau).mp (hv ▸ hbi)
      rcases hcase with ⟨_, hε, hc⟩ | ⟨_, hε, hc⟩
      · have hε' : s.ε = 0 := by change i ε = 0; rw [hε, map_zero]
        have hc' : s.c = LaurentPolynomial.T 3 - LaurentPolynomial.T 1 := by
          change mapLaurent i c = _
          simp only [hc, map_sub, map_pow, Polynomial.toLaurent_X, mapLaurent_T, T_pow, mul_one]
          rfl
        exact normal_maximal_localizations_infinity_odd hn.pos s hε' hc' hau hv hvi hg hh
      · have hε' : s.ε = 1 := by change i ε = 1; rw [hε, map_one]
        have hc' : s.c = LaurentPolynomial.T 3 := by
          change mapLaurent i c = _
          simp only [hc, map_pow, Polynomial.toLaurent_X, mapLaurent_T, T_pow, mul_one]
          rfl
        exact normal_maximal_localizations_infinity_even hn.pos s hε' hc' hau hv hvi hg hh
  · apply normFinite
    change IsUnit (i Pencil.b)
    rw [hscomp]
    exact isUnit_at_heightOne hb

end DartLean.J2JapaneseSemiNoetherian

end
